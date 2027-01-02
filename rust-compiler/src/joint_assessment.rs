//! Atomic whole-program validation and scoring of an ordered joint product.
//! No independent per-hole runtime evaluation or proof reuse across programs.
use crate::{
    ast::{DecimalInt, Term, Type, TypeNode, default_location},
    core_typing::TypingContext,
    decorators::{Goal, GoalKind, GoalLength, Metadata},
    inductives::ConstructorRegistry,
    name::{FreshCounter, Name},
    property_sampling::PropertyPlan,
    runtime::BundledFitness,
    search_walk::{
        EnumerationOptions, EnumerativeStream, JointRandomStream, JointSite, LazyWalker,
        RandomStream, SearchEnd, WalkError, WalkOptions, initial_partial,
    },
    synthesis_assessment::{
        ArchiveResult, AssessmentFault, ParetoArchive, minimize_flags, prepare_candidate,
        runtime_fitness_fault, runtime_fitness_setup, typed_key, verification_observation,
    },
    synthesis_problem::HoleSpec,
    synthesis_typeclasses::{
        PreparationOptions, TypeclassComponents, prepare_typeclass_components,
        simplify_boolean_conditionals,
    },
};
use num_bigint::BigInt;
use serde::Serialize;
use std::{
    collections::{HashMap, HashSet, VecDeque},
    time::{Duration, Instant},
};

type Result<T> = std::result::Result<T, WalkError>;
type Product = Vec<Term>;

/// The verifier's scope, expected type and proof options are fixed for the
/// life of this cache; only the full, unprepared typed program varies.
#[derive(Debug, Default, Serialize)]
pub struct JointCacheStats {
    pub hits: usize,
    pub misses: usize,
    pub bypassed: usize,
    pub inconclusive: usize,
}
#[derive(Default)]
pub(crate) struct TypeCache {
    values: HashMap<String, bool>,
    order: VecDeque<String>,
    stats: JointCacheStats,
}
impl TypeCache {
    pub(crate) fn lookup(&mut self, key: &Option<String>) -> Option<bool> {
        let Some(key) = key else {
            self.stats.bypassed += 1;
            return None;
        };
        if let Some(&value) = self.values.get(key) {
            self.order.retain(|old| old != key);
            self.order.push_back(key.clone());
            self.stats.hits += 1;
            Some(value)
        } else {
            self.stats.misses += 1;
            None
        }
    }
    pub(crate) fn remember(&mut self, key: Option<String>, value: bool, conclusive: bool) {
        if let Some(key) = key {
            if !conclusive {
                self.stats.inconclusive += 1;
                return;
            }
            self.order.push_back(key.clone());
            self.values.insert(key, value);
            if self.order.len() > 256
                && let Some(old) = self.order.pop_front()
            {
                self.values.remove(&old);
            }
        }
    }
}

#[derive(Debug, Serialize)]
pub struct JointEvent {
    pub terms: Product,
    /// Absent score is the source UI's "Invalid"; a valid unoptimized
    /// product has an empty vector, as does a successful mandatory-only one.
    pub score_bits: Option<Vec<String>>,
    pub joined: bool,
}
#[derive(Debug, Serialize)]
pub struct JointAssessmentReport {
    pub names: Vec<Name>,
    pub goals: Vec<Goal>,
    pub events: Vec<JointEvent>,
    pub archive: Vec<ArchiveResult<Product>>,
    pub selected: Option<Product>,
    pub cache: JointCacheStats,
}

#[derive(Clone, Copy, Debug, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum JointRandomEnd {
    FirstValid,
    PrefixLimit,
    AttemptLimit,
    Budget,
    Exhausted,
    ExpansionLimit,
    WorklistLimit,
}

#[derive(Debug, Serialize)]
pub struct JointRandomReport {
    pub report: JointAssessmentReport,
    pub attempts: usize,
    /// No end reason claims enumeration of the candidate language.
    pub end: JointRandomEnd,
}

/// Actual source ordinary driver (one site) versus product driver. Both use
/// native_search.drive_candidates, but their entrypoint preparation and final
/// validators differ. A single stream is never dispatched as a joint backend.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DriverKind {
    Joint,
    SingleRandom,
    SingleEnumerative,
}

#[derive(Debug, Serialize)]
pub struct SingleSearchReport {
    pub report: JointAssessmentReport,
    pub attempts: usize,
    pub expanded: usize,
    pub end: JointRandomEnd,
}

pub(crate) struct JointAssessment<'registry> {
    program: Term,
    context: TypingContext,
    metadata: Metadata,
    sites: Vec<(HoleSpec, TypeclassComponents)>,
    goals: Vec<Goal>,
    minimize: Vec<bool>,
    fitness: BundledFitness<'registry>,
    registry: &'registry ConstructorRegistry,
    cache: TypeCache,
    // Source cache separates timeout configuration, so native validation
    // uses this same bound for every computation, not a changing cache key.
    timeout_ms: u32,
    remaining_budget: Option<Duration>,
    kind: DriverKind,
    independent_siblings: Option<Vec<Name>>,
}
impl<'registry> JointAssessment<'registry> {
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn new(
        program: Term,
        context: TypingContext,
        holes: Vec<HoleSpec>,
        metadata: Metadata,
        plan: PropertyPlan,
        registry: &'registry ConstructorRegistry,
        fresh: &mut FreshCounter,
        timeout_ms: u32,
        source_budget: Option<Duration>,
        kind: DriverKind,
        include_other_benchmarks: bool,
    ) -> Result<Self> {
        let anchor = holes
            .first()
            .ok_or_else(|| WalkError::from("joint assessment requires holes".to_string()))?
            .function
            .clone();
        let mut metadata = metadata;
        let mut goals = if kind == DriverKind::Joint {
            vec![]
        } else {
            if holes.len() != 1 {
                return Err("ordinary search requires exactly one hole"
                    .to_string()
                    .into());
            }
            metadata
                .get(&anchor)
                .and_then(|m| m.goals.clone())
                .unwrap_or_default()
        };
        for (function, entry) in &metadata.functions {
            for goal in entry.goals.iter().flatten() {
                if kind == DriverKind::SingleRandom && function != &anchor {
                    return Err(WalkError::Unsupported {
                        reason: "external goals require joint random dispatch".into(),
                    });
                }
                if (kind == DriverKind::Joint
                    || (kind == DriverKind::SingleEnumerative
                        && include_other_benchmarks
                        && goal.kind != GoalKind::Size))
                    && !goals.contains(goal)
                {
                    goals.push(goal.clone());
                }
            }
        }
        if kind != DriverKind::Joint {
            if metadata
                .get(&anchor)
                .and_then(|m| m.tactic_scripts.as_ref())
                .is_some_and(|scripts| !scripts.is_empty())
            {
                return Err(WalkError::Unsupported {
                    reason: "explicit tactic script requires its own backend".into(),
                });
            }
            if goals.iter().any(|g| g.kind == GoalKind::Constraint) {
                return Err(WalkError::Unsupported {
                    reason: "ordinary search does not support hard constraint goals".into(),
                });
            }
        }
        // Public non-joint single-site dispatch copies external non-size
        // goals to the owner before shadowing. Derived property goals are
        // appended only after the single-site grammar scope is shadowed.
        if kind == DriverKind::SingleEnumerative {
            metadata.entry(&anchor).goals = Some(goals.clone());
        }
        let corpora = match plan {
            PropertyPlan::Ready { corpora } => corpora,
            PropertyPlan::Unsupported { reason } => return Err(WalkError::Unsupported { reason }),
            PropertyPlan::ResourceLimit => return Err(WalkError::ResourceLimit),
            PropertyPlan::Timeout => return Err(WalkError::Timeout),
        };
        goals.extend(corpora.iter().map(|corpus| Goal {
            minimize: true,
            length: GoalLength::Integer(DecimalInt(1.into())),
            function: corpus.name.clone(),
            kind: GoalKind::Property,
        }));
        let mut synthesis_metadata = metadata.clone();
        if kind == DriverKind::Joint {
            synthesis_metadata.entry(&Name::new("$joint", 0)).goals = Some(goals.clone());
        }
        let exclude = holes
            .iter()
            .map(|h| h.function.clone())
            .collect::<HashSet<_>>();
        let prepared_at = Instant::now();
        let deadline = prepared_at + Duration::from_millis(timeout_ms.into());
        let source_deadline = source_budget
            .map(|budget| {
                prepared_at
                    .checked_add(budget)
                    .ok_or(WalkError::ResourceLimit)
            })
            .transpose()?;
        let preparation_deadline = source_deadline.map_or(deadline, |d| d.min(deadline));
        let mut sites = vec![];
        for spec in holes {
            let scope = crate::synthesis_scope::prepare_scope(&spec.ctx, &synthesis_metadata);
            let components = prepare_typeclass_components(
                &scope,
                &spec.ty,
                registry,
                fresh,
                PreparationOptions {
                    exclude: &exclude,
                    owner: (kind == DriverKind::Joint).then_some(&spec.function),
                    deadline: Some(preparation_deadline),
                    timeout_ms,
                },
            )?;
            sites.push((spec, components));
        }
        let remaining_budget = source_budget.map(|b| b.saturating_sub(prepared_at.elapsed()));
        let fitness = BundledFitness::with_properties(
            &program, &anchor, &goals, &corpora, registry, timeout_ms,
        )
        .map_err(runtime_fitness_setup)?;
        let minimize = minimize_flags(&goals)?;
        Ok(Self {
            program,
            context,
            metadata,
            sites,
            goals,
            minimize,
            fitness,
            registry,
            cache: TypeCache::default(),
            timeout_ms,
            remaining_budget,
            kind,
            independent_siblings: None,
        })
    }

    /// The non-joint source validator sees other original holes. Only
    /// objective-free independent FIFO is allowed to check such a sketch;
    /// the joint and normal single-site drivers still demand completeness.
    pub(crate) fn with_independent_siblings(mut self) -> Result<Self> {
        if self.kind != DriverKind::SingleEnumerative
            || !self.goals.is_empty()
            || self
                .metadata
                .functions
                .iter()
                .any(|(_, m)| m.bounded_cnf.is_some() || m.property.is_some())
        {
            return Err("unsupported independent FIFO objective or guard"
                .to_string()
                .into());
        }
        let name = &self.sites[0].0.name;
        self.independent_siblings = Some(
            crate::theorem_completion::get_holes(&self.program)
                .map_err(|_| WalkError::ResourceLimit)?
                .into_iter()
                .filter(|h| h != name)
                .collect(),
        );
        Ok(self)
    }

    fn expand(&self, candidate: &[Term]) -> Result<Option<Product>> {
        if candidate.len() != self.sites.len() {
            return Ok(None);
        }
        self.sites
            .iter()
            .zip(candidate)
            .map(|((_, components), term)| components.expand(term).map_err(Into::into))
            .collect::<Result<Product>>()
            .map(Some)
    }

    fn replace(&self, candidate: &[Term]) -> Result<Option<Term>> {
        let Some(expanded) = self.expand(candidate)? else {
            return Ok(None);
        };
        let mut completed = self.program.clone();
        // Source does sequential substitution, not one simultaneous map.
        for ((spec, _), term) in self.sites.iter().zip(expanded) {
            completed = crate::search_worklist::substitute_holes_map(
                &completed,
                &HashMap::from([(spec.name.clone(), term)]),
            )?;
        }
        let remaining = crate::theorem_completion::get_holes(&completed)
            .map_err(|_| WalkError::ResourceLimit)?;
        // Exactly the original unrelated holes may remain; introducing a
        // new hole, or dropping another one, is not a completed site.
        if match &self.independent_siblings {
            Some(siblings) => remaining != *siblings,
            None => !remaining.is_empty(),
        } {
            return Ok(None);
        }
        Ok(Some(completed))
    }

    fn validate(&mut self, candidate: &[Term], fresh: &mut FreshCounter) -> Result<Option<Term>> {
        let Some(completed) = self.replace(candidate)? else {
            return Ok(None);
        };
        if !crate::linearity::check_linearity(&completed, Some(&self.context))
            .map_err(|e| format!("{e:?}"))?
            .is_empty()
        {
            return Ok(None);
        }
        use crate::bounded_cnf::CnfCheckEnd;
        match crate::bounded_cnf::check_program(&completed, &self.metadata).end {
            CnfCheckEnd::Passed => {}
            CnfCheckEnd::Rejected { .. } => return Ok(None),
            CnfCheckEnd::ResourceLimit { .. } => return Err(WalkError::ResourceLimit),
            CnfCheckEnd::Skipped { reason } => return Err(WalkError::Unsupported { reason }),
        }
        let key = typed_key(&completed);
        let valid = if let Some(value) = self.cache.lookup(&key) {
            value
        } else {
            // Single source wraps the validator in alias expansion, hence
            // sharing is performed *after* expansion. Joint prepares each raw
            // candidate before expanding its per-site component definitions.
            let checking = if self.kind == DriverKind::Joint {
                let prepared = candidate
                    .iter()
                    .map(|term| prepare_candidate(term, self.registry, fresh))
                    .collect::<Result<Product>>()?;
                let Some(checking) = self.replace(&prepared)? else {
                    return Ok(None);
                };
                checking
            } else {
                let Some(expanded) = self.expand(candidate)? else {
                    return Ok(None);
                };
                let prepared = prepare_candidate(&expanded[0], self.registry, fresh)?;
                crate::search_worklist::substitute_holes_map(
                    &self.program,
                    &HashMap::from([(self.sites[0].0.name.clone(), prepared)]),
                )?
            };
            let report = crate::verification_driver::CheckedCore::check(
                &self.context,
                &checking,
                &Type::new(TypeNode::Top, default_location()),
                fresh,
                self.registry,
                crate::verification_driver::CheckOptions {
                    timeout_ms: self.timeout_ms,
                    source_path: None,
                    strict_decidable: false,
                },
            );
            let observed = verification_observation(&report);
            self.cache
                .remember(key, observed.value, observed.conclusive);
            observed.value && observed.conclusive
        };
        if !valid {
            return Ok(None);
        }
        match self
            .fitness
            .check_requirements(&completed, self.timeout_ms)
            .map_err(runtime_fitness_fault)
        {
            Ok(()) => Ok(Some(completed)),
            Err(AssessmentFault::Invalid) => Ok(None),
            Err(AssessmentFault::Hard(e)) => Err(e),
        }
    }

    /// Fixed finite stream; validate every product including repetitions,
    /// reuse only proven typing and exact typed raw fitness results, and
    /// return the first valid product or seeded Pareto choice.
    pub(crate) fn assess(
        self,
        candidates: &[Product],
        seed: &BigInt,
        fresh: &mut FreshCounter,
    ) -> Result<JointAssessmentReport> {
        let mut candidates = candidates.iter().cloned();
        self.assess_stream(seed, fresh, None, &mut |_| Ok(candidates.next()))
            .map(|(report, _)| report)
    }

    pub(crate) fn random(
        self,
        seed: &BigInt,
        fresh: &mut FreshCounter,
        max_attempts: usize,
        limit: usize,
    ) -> Result<JointRandomReport> {
        // Unlike the TDSyn proposal seam, source _synthesize_joint with
        // RandomSearchSynthesizer does not install recursive TDSyn guidance.
        // Clone the immutable component contexts, preserving all identities.
        let sites = self
            .sites
            .iter()
            .map(|(spec, components)| JointSite {
                name: spec.name.clone(),
                goal: spec.ty.clone(),
                context: components.context.snapshot(),
                policy: crate::search_components::SkipPolicy {
                    target: spec.function.clone(),
                    recursion: self
                        .metadata
                        .get(&spec.function)
                        .and_then(|m| m.recursion)
                        .unwrap_or(false),
                    unavailable: vec![],
                },
                components: TypeclassComponents {
                    context: components.context.snapshot(),
                    definitions: components.definitions.clone(),
                },
            })
            .collect::<Vec<_>>();
        let program = self.program.clone();
        let context = self.context.snapshot();
        let registry = self.registry;
        let budget = self.remaining_budget;
        let mut stream = JointRandomStream::with_budget(
            &sites,
            &program,
            &context,
            fresh,
            registry,
            WalkOptions {
                timeout_ms: self.timeout_ms,
                eager: true,
                ..WalkOptions::default()
            },
            max_attempts,
            budget,
        )?;
        let mut walker = LazyWalker::new(seed)?;
        let mut pulls = 0usize;
        let (report, driver_end) = self.assess_stream(seed, fresh, budget, &mut |fresh| {
            if pulls == limit {
                return Ok(None);
            }
            let candidate = stream.next_candidate(&mut walker, fresh, registry)?;
            if candidate.is_some() {
                pulls += 1;
            }
            Ok(candidate)
        })?;
        Ok(JointRandomReport {
            report,
            attempts: stream.attempted(),
            end: match stream.end {
                Some(SearchEnd::Budget) => JointRandomEnd::Budget,
                Some(SearchEnd::AttemptLimit) => JointRandomEnd::AttemptLimit,
                Some(_) => {
                    return Err(WalkError::Unsupported {
                        reason: "unexpected joint random stream termination".into(),
                    });
                }
                None => driver_end,
            },
        })
    }

    pub(crate) fn single(
        self,
        seed: &BigInt,
        fresh: &mut FreshCounter,
        limit: usize,
        max_steps: usize,
        max_worklist: usize,
    ) -> Result<SingleSearchReport> {
        let (site, components) = &self.sites[0];
        let context = components.context.snapshot();
        let component_defs = TypeclassComponents {
            context: context.snapshot(),
            definitions: components.definitions.clone(),
        };
        let program = self.program.clone();
        let original = self.context.snapshot();
        let name = site.name.clone();
        let goal = site.ty.clone();
        let policy = crate::search_components::SkipPolicy {
            target: site.function.clone(),
            recursion: self
                .metadata
                .get(&site.function)
                .and_then(|m| m.recursion)
                .unwrap_or(false),
            unavailable: vec![],
        };
        let registry = self.registry;
        let budget = self.remaining_budget;
        let timeout_ms = self.timeout_ms;
        let kind = self.kind;
        let gate = |term: &Term| {
            crate::search_walk::linked_feasible(
                &program,
                &original,
                &HashMap::from([(name.clone(), component_defs.expand(term)?)]),
            )
        };
        let mut walker = LazyWalker::new(seed)?;
        let mut random = None;
        let mut enumerative = None;
        let mut pulls = 0;
        let source_started = Instant::now();
        // The source initializes its iterator lazily on the first pull,
        // not during the wrapper setup. Do not initialize at prefix 0.
        let (report, driver_end) = self.assess_stream(seed, fresh, budget, &mut |fresh| {
            if pulls == limit {
                return Ok(None);
            }
            if random.is_none() && enumerative.is_none() {
                let initial = initial_partial(&context, &goal, false, fresh, registry)?;
                if kind == DriverKind::SingleRandom {
                    random = Some(RandomStream::with_budget(
                        initial,
                        WalkOptions {
                            timeout_ms,
                            ..WalkOptions::default()
                        },
                        Some(max_steps),
                        budget.map(|b| b.saturating_sub(source_started.elapsed())),
                    ));
                } else {
                    enumerative = Some(EnumerativeStream::new(
                        &context,
                        initial,
                        EnumerationOptions {
                            max_depth: 5,
                            max_expansions: Some(max_steps),
                            max_worklist: Some(max_worklist),
                            budget,
                            timeout_ms,
                        },
                        Some(&gate),
                    )?);
                }
            }
            let candidate = if let Some(stream) = &mut random {
                stream.next_candidate(
                    &mut walker,
                    &context,
                    &policy,
                    fresh,
                    registry,
                    Some(&gate),
                )?
            } else if let Some(stream) = &mut enumerative {
                stream.next_candidate(
                    &mut walker,
                    &context,
                    &policy,
                    fresh,
                    registry,
                    Some(&gate),
                )?
            } else {
                unreachable!("iterator initialized")
            };
            if candidate.is_some() {
                pulls += 1;
            }
            Ok(candidate.map(|term| vec![term]))
        })?;
        let source_end = random
            .as_ref()
            .and_then(|s| s.end)
            .or_else(|| enumerative.as_ref().and_then(|s| s.end));
        Ok(SingleSearchReport {
            report,
            attempts: random.as_ref().map_or(0, RandomStream::attempted),
            expanded: enumerative.as_ref().map_or(0, EnumerativeStream::expanded),
            end: match source_end {
                Some(SearchEnd::Budget) => JointRandomEnd::Budget,
                Some(SearchEnd::AttemptLimit) => JointRandomEnd::AttemptLimit,
                Some(SearchEnd::Exhausted) => JointRandomEnd::Exhausted,
                Some(SearchEnd::ExpansionLimit) => JointRandomEnd::ExpansionLimit,
                Some(SearchEnd::WorklistLimit) => JointRandomEnd::WorklistLimit,
                None => driver_end,
            },
        })
    }

    fn assess_stream(
        mut self,
        seed: &BigInt,
        fresh: &mut FreshCounter,
        budget: Option<Duration>,
        pull: &mut impl FnMut(&mut FreshCounter) -> Result<Option<Product>>,
    ) -> Result<(JointAssessmentReport, JointRandomEnd)> {
        let started = Instant::now();
        let mut end = JointRandomEnd::PrefixLimit;
        let mut archive = ParetoArchive::<Product>::new(self.minimize.clone());
        let mut events = vec![];
        let mut selected = None;
        // The source pool-backed evaluator caches up to 4096 results for raw
        // products independently of the verifier. Use exact typed identity
        // here (never conflate distinct annotations or unsupported payloads).
        // The fixed and streamed seams have an explicit 4096 product
        // bound, with independent snapshot byte limits.
        let mut scores: HashMap<Vec<String>, Option<Vec<f64>>> = HashMap::new();
        let mut key_bytes = 0usize;
        while let Some(candidate) = pull(fresh)? {
            let mut event = JointEvent {
                terms: candidate.clone(),
                score_bits: None,
                joined: false,
            };
            if let Some(completed) = self.validate(&candidate, fresh)? {
                if self.minimize.is_empty() {
                    event.score_bits = Some(vec![]);
                    event.joined = true;
                    selected = Some(candidate.clone());
                } else {
                    // Source wraps the evaluator in a second complete validator
                    // for bounded CNF and mandatory goals. A proof-cache hit
                    // does not waive QTT or runtime checks.
                    let guarded = self
                        .metadata
                        .functions
                        .iter()
                        .any(|(_, m)| m.bounded_cnf.is_some())
                        || self.goals.iter().any(|g| g.kind == GoalKind::Require);
                    if guarded && self.validate(&candidate, fresh)?.is_none() {
                        events.push(event);
                        if budget.is_some_and(|b| started.elapsed() >= b) {
                            end = JointRandomEnd::Budget;
                            break;
                        }
                        continue;
                    }
                    let key = if self.kind == DriverKind::Joint {
                        candidate.iter().map(typed_key).collect::<Option<Vec<_>>>()
                    } else {
                        self.expand(&candidate)?
                            .and_then(|terms| terms.iter().map(typed_key).collect())
                    };
                    let cached = key.as_ref().and_then(|key| scores.get(key)).cloned();
                    let score = if let Some(cached) = cached {
                        cached
                    } else {
                        let score = match self
                            .fitness
                            .evaluate_scores(&completed, self.timeout_ms)
                            .map_err(runtime_fitness_fault)
                        {
                            Ok(score) if score.iter().all(|v| v.is_finite()) => Some(score),
                            Ok(_) | Err(AssessmentFault::Invalid) => None,
                            Err(AssessmentFault::Hard(e)) => return Err(e),
                        };
                        if let Some(key) = key {
                            let bytes = key.iter().map(String::len).sum::<usize>();
                            // Bound the exact snapshot storage. Bypassing the
                            // score cache cannot bypass mandatory validation.
                            if scores.len() < 4096
                                && key_bytes.saturating_add(bytes) <= 64 * 1024 * 1024
                            {
                                key_bytes += bytes;
                                scores.insert(key, score.clone());
                            }
                        }
                        score
                    };
                    if let Some(score) = score {
                        event.score_bits =
                            Some(score.iter().map(|v| v.to_bits().to_string()).collect());
                        event.joined = archive.update(score, candidate.clone()).map_err(|_| WalkError::Unsupported {
                                reason: "fitness vectors and objective directions must have equal lengths".into(),
                            })?;
                    }
                }
            }
            events.push(event);
            if selected.is_some() {
                end = JointRandomEnd::FirstValid;
                break;
            }
            if budget.is_some_and(|b| started.elapsed() >= b) {
                end = JointRandomEnd::Budget;
                break;
            }
        }
        if selected.is_none() {
            selected = archive.pick(seed)?;
        }
        // Final whole-candidate validation; simplify raw terms before expanding
        // their local definitions, as in the actual source joint entrypoint.
        let selected = if self.kind == DriverKind::Joint {
            match selected {
                Some(candidate) if self.validate(&candidate, fresh)?.is_some() => {
                    let simplified = candidate
                        .iter()
                        .map(|term| simplify_boolean_conditionals(term).map_err(Into::into))
                        .collect::<Result<Product>>()?;
                    self.expand(&simplified)?
                }
                _ => None,
            }
        } else if let Some(candidate) = selected {
            let bounded = self
                .metadata
                .functions
                .iter()
                .any(|(_, m)| m.bounded_cnf.is_some());
            let requires = self.goals.iter().any(|g| g.kind == GoalKind::Require);
            let aliases = !self.sites[0].1.definitions.is_empty();
            if bounded && self.validate(&candidate, fresh)?.is_none() {
                return Err(
                    "returned candidate violates its type, @bounded_cnf or @require"
                        .to_string()
                        .into(),
                );
            }
            if (requires || aliases) && self.validate(&candidate, fresh)?.is_none() {
                None
            } else {
                let expanded = self.expand(&candidate)?.expect("single candidate");
                Some(
                    expanded
                        .iter()
                        .map(|term| simplify_boolean_conditionals(term).map_err(Into::into))
                        .collect::<Result<Product>>()?,
                )
            }
        } else {
            None
        };
        Ok((
            JointAssessmentReport {
                names: self
                    .sites
                    .iter()
                    .map(|(spec, _)| spec.name.clone())
                    .collect(),
                goals: self.goals,
                selected,
                events,
                archive: archive.report(),
                cache: self.cache.stats,
            },
            end,
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn type_cache_keeps_definitive_results_and_evicts_lru() {
        let mut cache = TypeCache::default();
        for n in 0..256 {
            let key = Some(n.to_string());
            assert_eq!(cache.lookup(&key), None);
            cache.remember(key, n != 1, true);
        }
        assert_eq!(cache.lookup(&Some("0".into())), Some(true));
        assert_eq!(cache.lookup(&Some("1".into())), Some(false));
        cache.remember(Some("new".into()), true, true);
        assert!(cache.values.contains_key("0"));
        assert!(cache.values.contains_key("1"));
        assert!(!cache.values.contains_key("2"));
        assert_eq!(cache.lookup(&Some("uncertain".into())), None);
        cache.remember(Some("uncertain".into()), false, false);
        assert_eq!(cache.lookup(&Some("uncertain".into())), None);
        assert_eq!(cache.lookup(&None), None);
        cache.remember(None, false, false);
        assert_eq!(cache.stats.hits, 2);
        assert_eq!(cache.stats.misses, 258);
        assert_eq!(cache.stats.bypassed, 1);
        assert_eq!(cache.stats.inconclusive, 1);
    }
}
