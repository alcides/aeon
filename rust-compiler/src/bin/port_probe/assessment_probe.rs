use super::core_typing_probe::Entry;
use aeon_compiler::{
    ast::{DecimalInt, Term},
    core_typing::TypingContext,
    inductives::ConstructorRegistry,
    name::{FreshCounter, Name},
    search_walk::WalkError,
    search_worklist::Partial,
    synthesis_assessment::{
        self as sa, AssessmentFault, AssessmentOutcome, AssessmentState, Observed, ParetoArchive,
        SizePlan, drive_candidates,
    },
};
use serde::Deserialize;
use serde_json::{Value, json};
use std::{cell::Cell, time::Duration};

#[derive(Deserialize)]
pub struct Scored {
    term: Term,
    score_bits: Vec<String>,
}
#[derive(Deserialize)]
pub struct Feedback {
    validate: String,
    #[serde(default)]
    score_bits: Vec<String>,
    #[serde(default)]
    evaluation: String,
}
#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Request {
    Sharing {
        term: Term,
        validation_only: bool,
        #[serde(default)]
        registry: ConstructorRegistry,
    },
    ObjectiveVector {
        value: aeon_compiler::ast::CoreValue,
        tuple: bool,
        length: aeon_compiler::decorators::GoalLength,
    },
    BundledFitness {
        original: Term,
        function: Name,
        goals: Vec<aeon_compiler::decorators::Goal>,
        #[serde(default)]
        corpora: Vec<aeon_compiler::property_sampling::PropertyCorpus>,
        completed: Vec<Term>,
        #[serde(default)]
        registry: ConstructorRegistry,
    },
    ResourcePowercap {
        initial: Vec<Option<String>>,
        before: Vec<Option<String>>,
        after: Vec<Option<String>>,
        fail_thunk: bool,
    },
    ResourceBackend,
    TypedKeys {
        terms: Vec<Term>,
    },
    Pareto {
        minimize: Vec<bool>,
        candidates: Vec<Scored>,
        seed: DecimalInt,
    },
    Size {
        program: Term,
        completed: Term,
        function: Name,
        terms: Vec<Term>,
    },
    Assess {
        entries: Vec<Entry>,
        candidates: Vec<Partial>,
        feedback: Vec<Feedback>,
        has_goals: bool,
        minimize: Vec<bool>,
        capacity: Option<usize>,
        seed: DecimalInt,
        #[serde(default)]
        registry: ConstructorRegistry,
    },
    Drive {
        candidates: Vec<Term>,
        feedback: Vec<Feedback>,
        minimize: Vec<bool>,
        seed: DecimalInt,
        zero_budget: bool,
    },
    FullEager {
        entries: Vec<Entry>,
        goal: aeon_compiler::ast::Type,
        policy: aeon_compiler::search_components::SkipPolicy,
        seed: DecimalInt,
        accept_after: usize,
        both: bool,
        recursive_guidance: bool,
        budget_ms: u32,
        #[serde(default)]
        random: bool,
        #[serde(default)]
        lazy: bool,
        #[serde(default)]
        registry: ConstructorRegistry,
    },
    LazyPrefix {
        entries: Vec<Entry>,
        goal: aeon_compiler::ast::Type,
        policy: aeon_compiler::search_components::SkipPolicy,
        seed: DecimalInt,
        both: bool,
        limit: usize,
        #[serde(default)]
        registry: ConstructorRegistry,
    },
    SourceFullEager {
        cwd: std::path::PathBuf,
        package: std::path::PathBuf,
        path: std::path::PathBuf,
        seed: DecimalInt,
        both: bool,
        budget_ms: u32,
        #[serde(default)]
        random: bool,
        #[serde(default)]
        lazy: bool,
    },
    SourceSingleSearch {
        cwd: std::path::PathBuf,
        package: std::path::PathBuf,
        path: std::path::PathBuf,
        seed: DecimalInt,
        budget_ms: u32,
        random: bool,
        max_steps: usize,
        max_worklist: usize,
        limit: usize,
    },
    SourceJointRandom {
        cwd: std::path::PathBuf,
        package: std::path::PathBuf,
        path: std::path::PathBuf,
        seed: DecimalInt,
        budget_ms: u32,
        max_attempts: usize,
        limit: usize,
    },
    SourceJoint {
        cwd: std::path::PathBuf,
        package: std::path::PathBuf,
        path: std::path::PathBuf,
        candidates: Vec<Vec<Term>>,
        seed: DecimalInt,
    },
    Source {
        cwd: std::path::PathBuf,
        package: std::path::PathBuf,
        path: std::path::PathBuf,
        candidates: Vec<Term>,
        capacity: Option<usize>,
        seed: DecimalInt,
    },
}
fn score(bits: &[String]) -> Result<Vec<f64>, WalkError> {
    bits.iter()
        .map(|s| {
            s.parse::<u64>()
                .map(f64::from_bits)
                .map_err(|_| WalkError::Unsupported {
                    reason: "invalid score bits".into(),
                })
        })
        .collect()
}
fn feedback_at(f: &[Feedback], index: usize) -> Result<&Feedback, AssessmentFault> {
    f.get(index)
        .ok_or(AssessmentFault::Hard(WalkError::Unsupported {
            reason: "missing assessment feedback".into(),
        }))
}
fn check_feedback(f: &Feedback) -> Result<Observed<bool>, AssessmentFault> {
    match f.validate.as_str() {
        "valid" => Ok(Observed {
            value: true,
            conclusive: true,
        }),
        "invalid" => Ok(Observed {
            value: false,
            conclusive: true,
        }),
        "uncertain" => Ok(Observed {
            value: false,
            conclusive: false,
        }),
        "error" => Err(AssessmentFault::Invalid),
        "watchdog" => Err(AssessmentFault::Hard(WalkError::Timeout)),
        _ => Err(AssessmentFault::Hard(WalkError::Unsupported {
            reason: "invalid validation feedback".into(),
        })),
    }
}
fn eval_feedback(f: &Feedback) -> Result<Observed<Vec<f64>>, AssessmentFault> {
    match f.evaluation.as_str() {
        "error" => Err(AssessmentFault::Invalid),
        "watchdog" => Err(AssessmentFault::Hard(WalkError::Timeout)),
        _ => Ok(Observed {
            value: score(&f.score_bits).map_err(AssessmentFault::Hard)?,
            conclusive: f.evaluation != "uncertain",
        }),
    }
}
pub fn run(request: Request) -> Value {
    let result = (|| -> Result<Value, WalkError> {
        match request {
            Request::Sharing {
                term,
                validation_only,
                registry,
            } => {
                let mut fresh = FreshCounter::default();
                let out = if validation_only {
                    sa::prepare_candidate(&term, &registry, &mut fresh)?
                } else {
                    sa::bind_constructor_arguments(&term, &registry, &mut fresh)?
                };
                Ok(
                    json!({"changed":!std::sync::Arc::ptr_eq(&term.node,&out.node),"term":out,"fresh":fresh.count().to_string()}),
                )
            }
            Request::ObjectiveVector {
                value,
                tuple,
                length,
            } => match aeon_compiler::runtime::objective_bits(&value, tuple, &length) {
                Ok(bits) => Ok(json!({"status":"passed","score_bits":bits})),
                Err(end) => Ok(json!({"end":end})),
            },
            Request::BundledFitness {
                original,
                function,
                goals,
                corpora,
                completed,
                registry,
            } => {
                use aeon_compiler::runtime::BundledFitness;
                match BundledFitness::with_properties(
                    &original, &function, &goals, &corpora, &registry, 5000,
                ) {
                    Ok(mut fitness) => {
                        let (setup_bindings, setup_output) = fitness.take_setup_effects();
                        let scores: Vec<_> = completed
                            .iter()
                            .map(|p| fitness.evaluate(p, 5000))
                            .collect();
                        Ok(
                            json!({"setup_output":setup_output,"setup_bindings":setup_bindings,"scores":scores}),
                        )
                    }
                    Err(end) => Ok(json!({"setup_end":end})),
                }
            }
            Request::ResourceBackend => {
                use aeon_compiler::resource_meters as m;
                let backend = m::default_energy_backend();
                let mut calls = 0;
                let cpu = m::measure_cputime(|| {
                    calls += 1;
                    Ok::<_, ()>(())
                });
                let energy = m::measure_energy(|| {
                    calls += 1;
                    Ok::<_, ()>(())
                });
                Ok(json!({"backend": backend, "calls": calls,
                    "cpu": cpu.ok().map(|v| v.to_bits().to_string()),
                    "energy": energy.ok().map(|v| v.to_bits().to_string())}))
            }
            Request::ResourcePowercap {
                initial,
                before,
                after,
                fail_thunk,
            } => {
                use aeon_compiler::resource_meters as m;
                use std::sync::atomic::{AtomicU64, Ordering};
                static NEXT: AtomicU64 = AtomicU64::new(0);
                let root = std::env::temp_dir().join(format!(
                    "aeon-meter-{}-{}",
                    std::process::id(),
                    NEXT.fetch_add(1, Ordering::Relaxed)
                ));
                std::fs::create_dir(&root).map_err(|e| e.to_string())?;
                struct Cleanup(std::path::PathBuf);
                impl Drop for Cleanup {
                    fn drop(&mut self) {
                        let _ = std::fs::remove_dir_all(&self.0);
                    }
                }
                let _cleanup = Cleanup(root.clone());
                let count = initial.len().max(before.len()).max(after.len());
                let install = |values: &[Option<String>]| -> std::io::Result<()> {
                    for i in 0..count {
                        let zone = root.join(format!("intel-rapl:{i}"));
                        std::fs::create_dir_all(&zone)?;
                        let path = zone.join("energy_uj");
                        if let Some(Some(value)) = values.get(i) {
                            std::fs::write(path, value)?;
                        } else if path.exists() {
                            std::fs::remove_file(path)?;
                        }
                    }
                    Ok(())
                };
                install(&initial).map_err(|e| e.to_string())?;
                let backend = m::select_energy_backend(&root);
                install(&before).map_err(|e| e.to_string())?;
                let mut calls = 0;
                let thunk = || {
                    calls += 1;
                    install(&after).map_err(|_| ())?;
                    if fail_thunk { Err(()) } else { Ok(()) }
                };
                let result = match backend {
                    m::EnergyBackend::Powercap => m::measure_powercap(&root, thunk),
                    m::EnergyBackend::CpuTimeProxy => {
                        m::measure_cputime(thunk).map(|v| v * m::DEFAULT_POWER_W)
                    }
                };
                let (status, bits) = match result {
                    Ok(v) => ("passed", Some(v.to_bits().to_string())),
                    Err(m::MeterError::Evaluation(_)) => ("evaluation_error", None),
                    Err(m::MeterError::Read(_)) => ("read_error", None),
                    Err(m::MeterError::Unavailable(_)) => ("unavailable", None),
                };
                Ok(json!({"backend":backend, "calls":calls, "status":status, "score_bits":bits}))
            }
            Request::TypedKeys { terms } => {
                let mut keys = vec![];
                let mut classes = vec![];
                for term in terms {
                    let Some(key) = sa::typed_key(&term) else {
                        classes.push(None);
                        continue;
                    };
                    let idx = keys.iter().position(|k| k == &key).unwrap_or_else(|| {
                        keys.push(key);
                        keys.len() - 1
                    });
                    classes.push(Some(idx));
                }
                Ok(json!({"classes":classes}))
            }
            Request::Pareto {
                minimize,
                candidates,
                seed,
            } => {
                let mut archive = ParetoArchive::new(minimize);
                let mut joined = vec![];
                for c in candidates {
                    joined.push(archive.update(score(&c.score_bits)?, c.term).ok());
                }
                Ok(
                    json!({"joined":joined,"archive":archive.report(),"selected":archive.pick(&seed.0)?}),
                )
            }
            Request::Size {
                program,
                completed,
                function,
                terms,
            } => {
                let plan = SizePlan::new(&program, &function)?;
                let sizes = terms
                    .iter()
                    .map(|t| sa::expression_size(t).ok())
                    .collect::<Vec<_>>();
                Ok(json!({"sizes":sizes,"fitness":plan.score(&completed).ok()}))
            }
            Request::Assess {
                entries,
                candidates,
                feedback,
                has_goals,
                minimize,
                capacity,
                seed,
                registry,
            } => {
                let ctx = TypingContext::new(entries.into_iter().map(Entry::binder).collect());
                let mut fresh = FreshCounter::default();
                let mut assessor = AssessmentState::new(has_goals, minimize, capacity, 10_000)?;
                let index = Cell::new(0usize);
                let mut validate =
                    |_: &Term, _: &mut FreshCounter, _: &ConstructorRegistry, _: u32| {
                        let i = index.get();
                        index.set(i + 1);
                        check_feedback(feedback_at(&feedback, i)?)
                    };
                let mut evaluate =
                    |_: &Term, _: &mut FreshCounter, _: &ConstructorRegistry, _: u32| {
                        eval_feedback(feedback_at(&feedback, index.get().saturating_sub(1))?)
                    };
                let mut events = vec![];
                for partial in candidates {
                    let e = assessor.assess(
                        &partial,
                        &ctx,
                        &mut fresh,
                        &registry,
                        None,
                        &mut validate,
                        &mut evaluate,
                    )?;
                    let accepted = matches!(e, AssessmentOutcome::Accepted { .. });
                    events.push(e);
                    if accepted {
                        break;
                    }
                }
                Ok(
                    json!({"report":assessor.finish(events,&seed.0)?,"validated":index.get(),"fresh":fresh.count().to_string()}),
                )
            }
            Request::Drive {
                candidates,
                feedback,
                minimize,
                seed,
                zero_budget,
            } => {
                let index = Cell::new(0usize);
                let report = drive_candidates(
                    candidates.into_iter().map(Ok),
                    minimize,
                    if zero_budget {
                        Duration::ZERO
                    } else {
                        Duration::from_secs(10)
                    },
                    &seed.0,
                    |_| {
                        let i = index.get();
                        index.set(i + 1);
                        check_feedback(
                            feedback_at(&feedback, i).map_err(|_| WalkError::ResourceLimit)?,
                        )
                        .map(|p| p.value)
                        .map_err(|_| WalkError::Unsupported {
                            reason: "validation error".into(),
                        })
                    },
                    |_| {
                        Ok(
                            eval_feedback(feedback_at(&feedback, index.get().saturating_sub(1))?)?
                                .value,
                        )
                    },
                )?;
                Ok(json!({"report":report,"validated":index.get()}))
            }
            Request::FullEager {
                entries,
                goal,
                policy,
                seed,
                accept_after,
                both,
                recursive_guidance,
                budget_ms,
                random,
                lazy,
                registry,
            } => {
                use aeon_compiler::search_walk::{
                    FullSearchOptions, LazyWalker, full_enumerative_search, initial_partial,
                };
                let ctx = TypingContext::new(entries.into_iter().map(Entry::binder).collect());
                let mut fresh = FreshCounter::default();
                let mut walker = LazyWalker::new(&seed.0)?;
                let initial = initial_partial(&ctx, &goal, false, &mut fresh, &registry)?;
                let count = Cell::new(0);
                let mut validate =
                    |_: &Term, _: &mut FreshCounter, _: &ConstructorRegistry, _: u32| {
                        count.set(count.get() + 1);
                        Ok(Observed {
                            value: count.get() >= accept_after,
                            conclusive: true,
                        })
                    };
                let mut evaluate =
                    |_: &Term, _: &mut FreshCounter, _: &ConstructorRegistry, _: u32| {
                        Ok(Observed {
                            value: vec![],
                            conclusive: true,
                        })
                    };
                let options = FullSearchOptions {
                    budget: Duration::from_millis(budget_ms.into()),
                    timeout_ms: budget_ms.saturating_add(5_000),
                    both,
                    recursive_guidance,
                };
                let result = if random {
                    aeon_compiler::search_walk::full_random_search(
                        &mut walker,
                        &ctx,
                        &initial,
                        &policy,
                        &mut fresh,
                        &registry,
                        options,
                        &seed.0,
                        lazy,
                        false,
                        vec![],
                        Some(4096),
                        None,
                        &mut validate,
                        &mut evaluate,
                    )?
                } else {
                    full_enumerative_search(
                        &mut walker,
                        &ctx,
                        &initial,
                        &policy,
                        &mut fresh,
                        &registry,
                        options,
                        &seed.0,
                        lazy,
                        false,
                        vec![],
                        Some(4096),
                        None,
                        &mut validate,
                        &mut evaluate,
                    )?
                };
                Ok(json!({"full":result,"validated":count.get()}))
            }
            Request::LazyPrefix {
                entries,
                goal,
                policy,
                seed,
                both,
                limit,
                registry,
            } => {
                use aeon_compiler::search_walk::{LazyWalker, WalkOptions, initial_partial};
                let ctx = TypingContext::new(entries.into_iter().map(Entry::binder).collect());
                let mut fresh = FreshCounter::default();
                let mut walker = LazyWalker::new(&seed.0)?;
                let initial = initial_partial(&ctx, &goal, false, &mut fresh, &registry)?;
                let result = walker.deterministic_prefix(
                    &ctx,
                    &initial,
                    0,
                    &policy,
                    &mut fresh,
                    &registry,
                    WalkOptions {
                        max_depth: usize::MAX,
                        both,
                        eager: true,
                        timeout_ms: 5000,
                    },
                    limit,
                )?;
                Ok(json!({"prefix":result,"random_witness":walker.random_witness().to_string()}))
            }
            Request::SourceFullEager {
                cwd,
                package,
                path,
                seed,
                both,
                budget_ms,
                random,
                lazy,
            } => {
                use aeon_compiler::{
                    compilation::{CompilationSession, CompileOptions},
                    module_resolution::{CompilationOptions, SourceSession, package_libraries_dir},
                    search_walk::FullSearchOptions,
                };
                let mut session = CompilationSession::new(SourceSession::new(
                    cwd,
                    package_libraries_dir(&package),
                    vec![],
                    CompilationOptions::default(),
                ));
                let outcome = session.compile_file(
                    &path,
                    CompileOptions {
                        is_main: true,
                        is_main_hole: Some(false),
                        ..Default::default()
                    },
                );
                if !outcome.accepted() {
                    return Ok(
                        json!({"error":"SourceRejected","reason":format!("{:?}",outcome.errors)}),
                    );
                }
                let full = session.synthesis_full_search(
                    &outcome.unit.expect("accepted unit"),
                    &seed.0,
                    Some(4096),
                    FullSearchOptions {
                        budget: Duration::from_millis(budget_ms.into()),
                        timeout_ms: budget_ms.saturating_add(5_000),
                        both,
                        recursive_guidance: false,
                    },
                    random,
                    lazy,
                )?;
                Ok(json!({"full":full}))
            }
            Request::SourceSingleSearch {
                cwd,
                package,
                path,
                seed,
                budget_ms,
                random,
                max_steps,
                max_worklist,
                limit,
            } => {
                use aeon_compiler::{
                    compilation::{CompilationSession, CompileOptions},
                    module_resolution::{CompilationOptions, SourceSession, package_libraries_dir},
                };
                let mut session = CompilationSession::new(SourceSession::new(
                    cwd,
                    package_libraries_dir(&package),
                    vec![],
                    CompilationOptions::default(),
                ));
                let outcome = session.compile_file(
                    &path,
                    CompileOptions {
                        is_main: true,
                        is_main_hole: Some(false),
                        ..Default::default()
                    },
                );
                if !outcome.accepted() {
                    return Ok(
                        json!({"error":"SourceRejected","reason":format!("{:?}",outcome.errors)}),
                    );
                }
                let report = session.synthesis_single_search(
                    &outcome.unit.expect("accepted unit"),
                    &seed.0,
                    Duration::from_millis(budget_ms.into()),
                    // Keep the independent hard timeout generous for a
                    // source finite prefix under concurrent CI load.
                    60_000,
                    random,
                    limit,
                    max_steps,
                    max_worklist,
                )?;
                Ok(json!(report))
            }
            Request::SourceJointRandom {
                cwd,
                package,
                path,
                seed,
                budget_ms,
                max_attempts,
                limit,
            } => {
                use aeon_compiler::{
                    compilation::{CompilationSession, CompileOptions},
                    module_resolution::{CompilationOptions, SourceSession, package_libraries_dir},
                };
                let mut session = CompilationSession::new(SourceSession::new(
                    cwd,
                    package_libraries_dir(&package),
                    vec![],
                    CompilationOptions::default(),
                ));
                let outcome = session.compile_file(
                    &path,
                    CompileOptions {
                        is_main: true,
                        is_main_hole: Some(false),
                        ..Default::default()
                    },
                );
                if !outcome.accepted() {
                    return Ok(
                        json!({"error":"SourceRejected","reason":format!("{:?}",outcome.errors)}),
                    );
                }
                let report = session.synthesis_joint_random_search(
                    &outcome.unit.expect("accepted unit"),
                    &seed.0,
                    Duration::from_millis(budget_ms.into()),
                    10_000,
                    max_attempts,
                    limit,
                )?;
                Ok(json!(report))
            }
            Request::SourceJoint {
                cwd,
                package,
                path,
                candidates,
                seed,
            } => {
                use aeon_compiler::{
                    compilation::{CompilationSession, CompileOptions},
                    module_resolution::{CompilationOptions, SourceSession, package_libraries_dir},
                };
                let mut session = CompilationSession::new(SourceSession::new(
                    cwd,
                    package_libraries_dir(&package),
                    vec![],
                    CompilationOptions::default(),
                ));
                let outcome = session.compile_file(
                    &path,
                    CompileOptions {
                        is_main: true,
                        is_main_hole: Some(false),
                        ..Default::default()
                    },
                );
                if !outcome.accepted() {
                    return Ok(
                        json!({"error":"SourceRejected","reason":format!("{:?}",outcome.errors)}),
                    );
                }
                let report = session.synthesis_assess_joint_candidates(
                    &outcome.unit.expect("accepted unit"),
                    &candidates,
                    &seed.0,
                    10_000,
                )?;
                Ok(json!({"report":report}))
            }
            Request::Source {
                cwd,
                package,
                path,
                candidates,
                capacity,
                seed,
            } => {
                use aeon_compiler::{
                    compilation::{CompilationSession, CompileOptions},
                    module_resolution::{CompilationOptions, SourceSession, package_libraries_dir},
                };
                let mut session = CompilationSession::new(SourceSession::new(
                    cwd,
                    package_libraries_dir(&package),
                    vec![],
                    CompilationOptions::default(),
                ));
                let outcome = session.compile_file(
                    &path,
                    CompileOptions {
                        is_main: true,
                        is_main_hole: Some(false),
                        ..Default::default()
                    },
                );
                if !outcome.accepted() {
                    return Ok(
                        json!({"error":"SourceRejected","reason":format!("{:?}",outcome.errors)}),
                    );
                }
                let report = session.synthesis_assess_candidates(
                    &outcome.unit.expect("accepted unit"),
                    &candidates,
                    &seed.0,
                    capacity,
                    10_000,
                )?;
                Ok(json!({"report":report}))
            }
        }
    })();
    result.unwrap_or_else(|error| json!({"error":error}))
}
