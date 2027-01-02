//! Draft public synthesis dispatch for ordinary, independent and mutual TDSyn
//! backends. Return the original linked core with verified substitutions;
//! never execute the completed program or mark a compiled artifact checked.
use crate::{
    ast::{DecimalInt, Term, TermNode, Type, TypeNode, default_location},
    bounded_cnf::{CnfCheckEnd, check_program},
    compilation::{CompilationSession, CompileOutcome},
    decorators::GoalKind,
    joint_assessment::{JointAssessmentReport, JointRandomEnd},
    name::Name,
    search_walk::WalkError,
    synthesis_assessment::verification_observation,
    synthesis_problem::{raw_hole_targets, without_main_placeholder},
    theorem_completion::get_holes,
    verification_driver::{CheckOptions, CheckedCore},
};
use num_bigint::BigInt;
use std::{
    collections::{HashMap, HashSet},
    time::Duration,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OrdinaryBackend {
    RandomSearch,
    Enumerative,
    Tdsyn {
        random: bool,
        both: bool,
        lazy: bool,
    },
}

pub struct SynthesisOptions<'a> {
    pub backend: OrdinaryBackend,
    pub seed: &'a BigInt,
    pub tdsyn_expansion_seed: &'a BigInt,
    pub budget: Duration,
    pub timeout_ms: u32,
    pub strict_decidable: bool,
}

#[derive(Debug)]
pub struct CompletedSynthesis {
    pub terms: Vec<(Name, Term)>,
    pub core: Term,
}

#[derive(Debug)]
pub enum SynthesisFailure {
    NoHoles,
    TdsynBudgetExhausted,
    Unfilled(Vec<Name>),
    /// A complete genuine fallback mapping returned by the source schedule,
    /// but rejected by its whole-program acceptance gate. Never a completed
    /// synthesis; callers may display the candidates for diagnosis only.
    RejectedMutual {
        terms: Vec<(Name, Term)>,
        reason: crate::joint_acceptance::JointEnd,
    },
    Unsupported(String),
    SourceUnsupportedGoal(String),
    NativeGuard(JointRandomEnd),
    Search(WalkError),
    Unverified(String),
}

impl From<WalkError> for SynthesisFailure {
    fn from(error: WalkError) -> Self {
        Self::Search(error)
    }
}

fn unsupported(reason: impl Into<String>) -> SynthesisFailure {
    SynthesisFailure::Unsupported(reason.into())
}

pub(crate) type OwnerSite = (Name, Name);
pub(crate) type OwnerGroup = Vec<OwnerSite>;

/// Source visits ungrouped owners and singleton groups first, then true
/// mutual groups in insertion order. Only the first hole per owner is visited.
pub(crate) fn owner_groups(core: &Term, targets: &[(Name, Vec<Name>)]) -> Vec<OwnerGroup> {
    let mut group_ids = HashMap::new();
    let mut cur = core;
    while let TermNode::Rec {
        var_name,
        mutual_group_id,
        body,
        ..
    } = &*cur.node
    {
        if let Some(id) = mutual_group_id {
            group_ids.insert(var_name.clone(), id.clone());
        }
        cur = body;
    }
    let mut singles = Vec::new();
    let mut groups: Vec<(DecimalInt, Vec<(Name, Name)>)> = Vec::new();
    for (owner, holes) in targets {
        let Some(first) = holes.first() else { continue };
        let item = (owner.clone(), first.clone());
        if let Some(id) = group_ids.get(owner) {
            if let Some((_, members)) = groups.iter_mut().find(|(gid, _)| gid == id) {
                members.push(item);
            } else {
                groups.push((id.clone(), vec![item]));
            }
        } else {
            singles.push(vec![item]);
        }
    }
    let mut mutual = Vec::new();
    for (_, members) in groups {
        if members.len() > 1 {
            mutual.push(members);
        } else {
            singles.push(members);
        }
    }
    singles.extend(mutual);
    singles
}

pub fn synthesize(
    session: &mut CompilationSession,
    outcome: &CompileOutcome,
    options: SynthesisOptions<'_>,
) -> Result<CompletedSynthesis, SynthesisFailure> {
    if !outcome.accepted() {
        return Err(SynthesisFailure::Unverified("rejected compilation".into()));
    }
    let unit = outcome
        .unit
        .as_deref()
        .ok_or_else(|| SynthesisFailure::Unverified("missing unit".into()))?;
    let linked = session
        .link_unit(unit)
        .map_err(|e| unsupported(format!("{e:?}")))?;
    let targets = raw_hole_targets(&linked.core).map_err(|e| unsupported(format!("{e:?}")))?;
    let mut names = Vec::new();
    let mut seen = HashSet::new();
    for (_, holes) in &targets {
        for h in holes {
            if seen.insert(h.clone()) {
                names.push(h.clone());
            }
        }
    }
    if names.is_empty() {
        return Err(SynthesisFailure::NoHoles);
    }
    // A caller cannot use this draft entry point to waive compilation.
    if !unit.is_main || !unit.deferred.is_empty() {
        return Err(SynthesisFailure::Unverified(
            "incomplete compilation".into(),
        ));
    }
    // Source ordinary backends cannot solve hard constraint goals. Explicit
    // tactic scripts take a different backend, not an ordinary search.
    for (owner, entry) in &linked.metadata.functions {
        if entry
            .goals
            .iter()
            .flatten()
            .any(|g| g.kind == GoalKind::Constraint)
        {
            return Err(unsupported(
                "hard constraint goals require another synthesizer",
            ));
        }
        if targets.iter().any(|(target, _)| target == owner)
            && entry.tactic_scripts.as_ref().is_some_and(|s| !s.is_empty())
        {
            return Err(unsupported(
                "explicit tactic script requires its own backend",
            ));
        }
    }
    let external_goals = linked.metadata.functions.iter().any(|(owner, entry)| {
        entry.goals.as_ref().is_some_and(|goals| !goals.is_empty())
            && !targets.iter().any(|(target, _)| target == owner)
    });
    let joint =
        options.backend == OrdinaryBackend::RandomSearch && (names.len() > 1 || external_goals);
    if matches!(options.backend, OrdinaryBackend::Tdsyn { .. })
        && linked
            .metadata
            .functions
            .iter()
            .any(|(_, entry)| entry.cluster.is_some())
    {
        return Err(unsupported(
            "native TDSyn cluster metadata is not implemented",
        ));
    }
    let independent = !joint && (names.len() != 1 || targets.len() != 1);
    let mut rejected_mutual = None;
    let terms = if independent {
        if options.backend == OrdinaryBackend::RandomSearch {
            return Err(unsupported(
                "repeated hole identity requires distinct owner judgments",
            ));
        }
        if names.len() > 1
            && linked
                .metadata
                .functions
                .iter()
                .any(|(_, m)| m.bounded_cnf.is_some())
        {
            return Err(SynthesisFailure::SourceUnsupportedGoal(
                "multiple @bounded_cnf holes require a joint synthesizer".into(),
            ));
        }
        let ordered = owner_groups(&linked.core, &targets);
        let has_mutual = ordered.iter().any(|g| g.len() > 1);
        if names.len() > 1
            && ordered.iter().any(|g| g.len() == 1)
            && linked.metadata.functions.iter().any(|(_, m)| {
                m.goals.as_ref().is_some_and(|g| !g.is_empty()) || m.property.is_some()
            })
        {
            return Err(SynthesisFailure::SourceUnsupportedGoal(
                "This backend cannot evaluate objectives or properties over multiple open holes; use a joint backend (random_search, gp, smt or sygus).".into(),
            ));
        }
        // Only a single closed scalar group with ordinary metadata uses the
        // objective-bearing route. Keep multiple/open groups guarded until
        // the wider schedule has a verified public acceptance contract.
        let mutual_objectives = has_mutual
            && linked.metadata.functions.iter().any(|(_, m)| {
                m.goals.as_ref().is_some_and(|g| !g.is_empty())
                    || m.property.is_some()
                    || m.examples.as_ref().is_some_and(|e| !e.is_empty())
                    || m.io_examples.as_ref().is_some_and(|e| !e.is_empty())
                    || m.constructor_io_examples
                        .as_ref()
                        .is_some_and(|e| !e.is_empty())
                    || m.csv_examples.as_ref().is_some_and(|e| !e.is_empty())
                    || m.training_data.as_ref().is_some_and(|e| !e.is_empty())
                    || m.error_fitness.is_some()
                    || m.cluster.is_some()
            });
        // Identical spellings with distinct bound Name IDs are independent;
        // the same actual hole identity across two owners is still a guard.
        let mut owners = HashMap::new();
        for (owner, holes) in &targets {
            for hole in holes {
                if let Some(previous) = owners.insert(hole, owner)
                    && previous != owner
                {
                    return Err(unsupported("repeated hole identity across owners"));
                }
            }
        }
        let mapping = if mutual_objectives {
            let report = session.synthesis_mutual_scalar_diagnostic(unit, &options)?;
            if report.mapping.iter().all(|(_, value)| value.is_some()) {
                // All genuine fills necessarily triggered the final joint gate.
                // A missing gate is an invariant failure, not acceptance.
                let gate = report
                    .rounds
                    .into_iter()
                    .next()
                    .and_then(|mut rounds| rounds.pop())
                    .and_then(|round| round.gate)
                    .ok_or_else(|| {
                        SynthesisFailure::Unverified(
                            "complete mutual mapping has no final joint gate".into(),
                        )
                    })?;
                if !gate.accepted() {
                    if !gate.conclusive() {
                        return Err(SynthesisFailure::Unverified(format!(
                            "inconclusive final mutual gate: {:?}",
                            gate.end
                        )));
                    }
                    rejected_mutual = Some(gate.end);
                }
            }
            report.mapping
        } else {
            session.synthesis_owner_groups(unit, &ordered, &options)?
        };
        mapping
            .into_iter()
            .filter_map(|(name, term)| term.map(|value| (name, value)))
            .collect::<Vec<_>>()
    } else {
        let selected = if let OrdinaryBackend::Tdsyn { random, both, lazy } = options.backend {
            let run = session.synthesis_public_tdsyn(
                unit,
                options.seed,
                options.tdsyn_expansion_seed,
                crate::search_walk::FullSearchOptions {
                    budget: options.budget,
                    timeout_ms: options.timeout_ms,
                    both,
                    recursive_guidance: false,
                },
                random,
                lazy,
            )?;
            if run.report.selected.is_none()
                && run.report.archive.is_empty()
                && !run.report.events.iter().any(|e| {
                    matches!(
                        e,
                        crate::synthesis_assessment::AssessmentOutcome::Accepted { .. }
                    )
                })
            {
                return Err(SynthesisFailure::TdsynBudgetExhausted);
            }
            run.report.selected.map(|term| vec![term])
        } else {
            let (report, end): (JointAssessmentReport, JointRandomEnd) = if joint {
                let run = session.synthesis_joint_random_search(
                    unit,
                    options.seed,
                    options.budget,
                    options.timeout_ms,
                    4096,
                    4096,
                )?;
                (run.report, run.end)
            } else {
                let run = session.synthesis_single_search(
                    unit,
                    options.seed,
                    options.budget,
                    options.timeout_ms,
                    options.backend == OrdinaryBackend::RandomSearch,
                    4096,
                    4096,
                    65536,
                )?;
                (run.report, run.end)
            };
            if matches!(
                end,
                JointRandomEnd::AttemptLimit
                    | JointRandomEnd::PrefixLimit
                    | JointRandomEnd::ExpansionLimit
                    | JointRandomEnd::WorklistLimit
            ) {
                return Err(SynthesisFailure::NativeGuard(end));
            }
            if report.names != names {
                return Err(SynthesisFailure::Unverified(
                    "search returned a different target set".into(),
                ));
            }
            report.selected
        };
        let Some(terms) = selected else {
            let unfinished = without_main_placeholder(&linked.core)
                .map_err(|e| unsupported(format!("{e:?}")))?;
            return Err(SynthesisFailure::Unfilled(
                get_holes(&unfinished).map_err(|e| unsupported(format!("{e:?}")))?,
            ));
        };
        if terms.len() != names.len() {
            return Err(SynthesisFailure::Unverified(
                "search returned an incomplete assignment".into(),
            ));
        }
        names.into_iter().zip(terms).collect::<Vec<_>>()
    };
    let mut core = linked.core.clone();
    for (name, value) in &terms {
        core = crate::search_worklist::substitute_holes_map(
            &core,
            &HashMap::from([(name.clone(), value.clone())]),
        )
        .map_err(WalkError::from)?;
    }
    let checking = without_main_placeholder(&core).map_err(|e| unsupported(format!("{e:?}")))?;
    let remaining = get_holes(&checking).map_err(|e| unsupported(format!("{e:?}")))?;
    if !remaining.is_empty() {
        return Err(SynthesisFailure::Unfilled(remaining));
    }
    if let Some(reason) = rejected_mutual {
        return Err(SynthesisFailure::RejectedMutual { terms, reason });
    }
    if !matches!(
        check_program(&checking, &linked.metadata).end,
        CnfCheckEnd::Passed
    ) {
        return Err(SynthesisFailure::Unverified(
            "final bounded CNF check failed".into(),
        ));
    }
    // Independently check the actual expanded, simplified, substituted core
    // with its original lexical context, not a validation-only shared copy.
    let mut fresh = session.display_counter();
    let checked = CheckedCore::check(
        &linked.context,
        &checking,
        &Type::new(TypeNode::Top, default_location()),
        &mut fresh,
        &unit.registry,
        CheckOptions {
            timeout_ms: options.timeout_ms,
            source_path: None,
            strict_decidable: options.strict_decidable,
        },
    );
    let observed = verification_observation(&checked);
    if !observed.value || !observed.conclusive {
        return Err(SynthesisFailure::Unverified(format!(
            "{:?}",
            checked.diagnostics
        )));
    }
    Ok(CompletedSynthesis { terms, core })
}
