//! Draft public synthesis dispatch for explicitly selected ordinary grammar
//! backends. Return the original linked core with verified substitutions;
//! never execute the completed program or mark a compiled artifact checked.
use crate::{
    ast::{Term, Type, TypeNode, default_location},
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
}

pub struct SynthesisOptions<'a> {
    pub backend: OrdinaryBackend,
    pub seed: &'a BigInt,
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
    Unfilled(Vec<Name>),
    Unsupported(String),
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
    // The source per-hole path supports independent partial and mutual
    // scheduling. Neither can yet be exposed as a complete native run.
    if !joint && (names.len() != 1 || targets.len() != 1) {
        return Err(unsupported(
            "multi-site ordinary enumeration or repeated owners require native per-hole scheduling",
        ));
    }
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
    let Some(terms) = report.selected else {
        let unfinished =
            without_main_placeholder(&linked.core).map_err(|e| unsupported(format!("{e:?}")))?;
        return Err(SynthesisFailure::Unfilled(
            get_holes(&unfinished).map_err(|e| unsupported(format!("{e:?}")))?,
        ));
    };
    if terms.len() != names.len() {
        return Err(SynthesisFailure::Unverified(
            "search returned an incomplete assignment".into(),
        ));
    }
    let terms = names.into_iter().zip(terms).collect::<Vec<_>>();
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
