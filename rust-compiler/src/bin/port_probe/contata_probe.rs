use aeon_compiler::{
    ast::{Literal, Term, TermNode, Type, default_location},
    compilation::{CompilationSession, CompileOptions},
    contata_refinement::{
        self, Call, Edge, Fact, RefinementReport, RelIr, ScalarTraceEntry, TraceAccumulator,
    },
    module_resolution::{CompilationOptions, SourceSession, package_libraries_dir},
};
use serde::Deserialize;
use serde_json::{Value, json};
use std::{collections::HashMap, path::PathBuf};

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Request {
    Accumulate {
        traces: Vec<Vec<ScalarTraceEntry>>,
    },
    Solve {
        spec: Vec<Fact>,
        observed: Vec<Fact>,
        symbolic: Vec<Edge>,
        members: Vec<String>,
        relational: Vec<RelIr>,
        timeout_ms: u32,
        #[serde(default)]
        rlimit: Option<u32>,
        #[serde(default)]
        detail: bool,
    },
    MemberFitness {
        cwd: PathBuf,
        package: PathBuf,
        path: PathBuf,
        owner: String,
        sibling_fills: Vec<(String, Literal)>,
        candidates: Vec<Literal>,
        #[serde(default)]
        adapter_budget_ms: Option<u32>,
        timeout_ms: u32,
    },
    JointAcceptance {
        cwd: PathBuf,
        package: PathBuf,
        path: PathBuf,
        fills: Vec<(String, Literal)>,
        timeout_ms: u32,
        #[serde(default)]
        detail: bool,
    },
    Source {
        cwd: PathBuf,
        package: PathBuf,
        path: PathBuf,
        members: Vec<String>,
        timeout_ms: u32,
        #[serde(default)]
        detail: bool,
    },
}
fn call(call: &Call, exact: bool) -> Value {
    json!({"name":if exact{json!(call.name)}else{json!(call.name.pretty())},"args":call.args})
}
fn fact(f: &Fact, exact: bool) -> Value {
    json!({"call":call(&f.call,exact),"result":f.result})
}
fn edge(e: &Edge, exact: bool) -> Value {
    json!({"parent":call(&e.parent,exact),"child":call(&e.child,exact)})
}
fn sorted(mut v: Vec<Value>) -> Vec<Value> {
    v.sort_by_key(Value::to_string);
    v
}
fn normalize(report: RefinementReport) -> Value {
    json!({
        "spec":report.spec.iter().map(|f|fact(f,false)).collect::<Vec<_>>(),
        "observed":sorted(report.observed.iter().map(|f|fact(f,false)).collect()),
        "symbolic":sorted(report.symbolic.iter().map(|e|edge(e,false)).collect()),
        "relational":report.relational,
        "added":sorted(report.added.iter().map(|f|fact(f,false)).collect()),
    })
}
pub fn run(req: Request) -> Value {
    match req {
        Request::Accumulate { traces } => {
            let mut a = TraceAccumulator::default();
            for trace in traces {
                if let Err(e) = a.accumulate(&trace) {
                    return json!({"error":e});
                }
            }
            json!({"observed":a.observed,"symbolic":a.symbolic})
        }
        Request::Solve {
            spec,
            observed,
            symbolic,
            members,
            relational,
            timeout_ms,
            rlimit,
            detail,
        } => {
            match contata_refinement::solve_obligations(
                &spec,
                &observed,
                &symbolic,
                &members,
                &relational,
                timeout_ms,
                rlimit,
            ) {
                Ok(r) if detail => json!(r),
                Ok(r) => {
                    json!({"obligations":sorted(r.obligations.iter().map(|f|fact(f,true)).collect())})
                }
                Err(e) => json!({"error":e}),
            }
        }
        Request::MemberFitness {
            cwd,
            package,
            path,
            owner,
            sibling_fills,
            candidates,
            adapter_budget_ms,
            timeout_ms,
        } => {
            use aeon_compiler::{
                ast::TypeNode,
                property_sampling::{PropertyPlan, TargetPropertyScope, prepare_for_targets},
                runtime::{BundledFitness, RuntimeSpecEnd},
                search_worklist::substitute_holes_map,
                synthesis_assessment::{linked_goals, verification_observation},
                synthesis_examples::adapt_examples,
                synthesis_problem::{raw_hole_targets, without_main_placeholder},
                verification_driver::{CheckOptions, CheckedCore},
            };
            use std::collections::HashSet;
            let mut s = CompilationSession::new(SourceSession::new(
                cwd,
                package_libraries_dir(&package),
                vec![],
                CompilationOptions::default(),
            ));
            let outcome = s.compile_file(
                &path,
                CompileOptions {
                    is_main: true,
                    is_main_hole: Some(false),
                    ..Default::default()
                },
            );
            if !outcome.accepted() {
                return json!({"compile_errors":format!("{:?}",outcome.errors)});
            }
            let unit = outcome.unit.unwrap();
            let Ok(linked) = s.link_unit(&unit) else {
                return json!({"link_error":true});
            };
            let Ok(targets) = raw_hole_targets(&linked.core) else {
                return json!({"missing_targets":true});
            };
            let Some((function, holes)) = targets.iter().find(|(n, _)| n.pretty() == owner) else {
                return json!({"missing_owner":true});
            };
            if holes.len() != 1 {
                return json!({"ambiguous_member":true});
            }
            let hole = &holes[0];
            let literal = |value: Literal| {
                let ty = Type::builtin(match &value {
                    Literal::Bool(_) => "Bool",
                    Literal::Int(_) => "Int",
                    Literal::Float(_) => "Float",
                    Literal::String(_) => "String",
                    Literal::Unit => "Unit",
                });
                Term::new(
                    TermNode::Literal {
                        literal: value.into(),
                        ty,
                    },
                    default_location(),
                )
            };
            let Ok(mut sketch) = without_main_placeholder(&linked.core) else {
                return json!({"missing_core":true});
            };
            for (name, value) in sibling_fills {
                let mut matching = targets
                    .iter()
                    .flat_map(|(_, hs)| hs)
                    .filter(|n| n.pretty() == name);
                let Some(n) = matching.next() else {
                    return json!({"missing_fill":true});
                };
                if n == hole || matching.any(|other| other != n) {
                    return json!({"ambiguous_fill":true});
                }
                let Ok(next) =
                    substitute_holes_map(&sketch, &HashMap::from([(n.clone(), literal(value))]))
                else {
                    return json!({"fill_error":true});
                };
                sketch = next;
            }
            let original_targets = targets
                .iter()
                .map(|(n, _)| n.clone())
                .collect::<HashSet<_>>();
            let plan = prepare_for_targets(
                &linked.context,
                &sketch,
                &linked.metadata,
                &unit.registry,
                &s.display_counter(),
                timeout_ms,
                TargetPropertyScope {
                    selected: &HashSet::from([function.clone()]),
                    originally_open: &original_targets,
                },
            );
            let PropertyPlan::Ready { corpora } = plan else {
                return json!({"property_plan":plan});
            };
            // The independently compared local adapter supplies mutable
            // local metadata only; shared specification data is unchanged.
            if let Some(budget_ms) = adapter_budget_ms {
                let entry = linked.metadata.get(function).cloned().unwrap_or_default();
                return match adapt_examples(
                    &sketch,
                    function,
                    &entry,
                    &corpora,
                    &unit.registry,
                    budget_ms,
                ) {
                    Ok(report) => {
                        let meta = report.metadata;
                        let params = meta
                            .io_params
                            .as_ref()
                            .map(|ns| ns.iter().map(|n| n.pretty()).collect::<Vec<_>>());
                        json!({
                            "evaluated_examples":report.evaluated_examples,
                            "property_examples":report.property_examples,
                            "io_examples":meta.io_examples,
                            "constructor_io_examples":meta.constructor_io_examples,
                            "training_data":meta.training_data,
                            "io_params":params,
                            "budget_exhausted":report.budget_exhausted,
                        })
                    }
                    Err(error) => json!({"adapter_error":error}),
                };
            }
            let goals = linked_goals(&linked.metadata, function, &corpora, false);
            let kinds = goals.iter().map(|g| json!(g.kind)).collect::<Vec<_>>();
            let property_names = corpora.iter().map(|c| c.name.pretty()).collect::<Vec<_>>();
            let mut fitness = match BundledFitness::with_properties(
                &sketch,
                function,
                &goals,
                &corpora,
                &unit.registry,
                timeout_ms,
            ) {
                Ok(f) => f,
                Err(end) => return json!({"setup_end":end}),
            };
            let (_, setup) = fitness.take_setup_effects();
            let mut results = vec![];
            for value in candidates {
                let Ok(completed) =
                    substitute_holes_map(&sketch, &HashMap::from([(hole.clone(), literal(value))]))
                else {
                    return json!({"fill_error":true});
                };
                let Ok(remaining) = aeon_compiler::theorem_completion::get_holes(&completed) else {
                    return json!({"inventory_error":true});
                };
                if !remaining.is_empty() {
                    return json!({"unfilled":true});
                }
                let checked = CheckedCore::check(
                    &linked.context,
                    &completed,
                    &Type::new(TypeNode::Top, default_location()),
                    &mut s.display_counter(),
                    &unit.registry,
                    CheckOptions {
                        timeout_ms,
                        source_path: None,
                        strict_decidable: false,
                    },
                );
                let observation = verification_observation(&checked);
                if !observation.conclusive {
                    return json!({"unverified":true});
                }
                if !observation.value {
                    results.push(json!({"status":"type_rejected","score_bits":[],"output":""}));
                    continue;
                }
                let report = fitness.evaluate(&completed, timeout_ms);
                let status = match &report.end {
                    RuntimeSpecEnd::Passed => "passed",
                    RuntimeSpecEnd::Rejected { .. } => "rejected",
                    RuntimeSpecEnd::Error { .. } => "invalid",
                    _ => return json!({"guard":report.end}),
                };
                results.push(
                    json!({"status":status,"score_bits":report.score_bits,"output":report.output}),
                );
            }
            json!({"goals":kinds,"properties":property_names,"setup_output":setup,"scores":results})
        }
        Request::JointAcceptance {
            cwd,
            package,
            path,
            fills,
            timeout_ms,
            detail,
        } => {
            let mut s = CompilationSession::new(SourceSession::new(
                cwd,
                package_libraries_dir(&package),
                vec![],
                CompilationOptions::default(),
            ));
            let outcome = s.compile_file(
                &path,
                CompileOptions {
                    is_main: true,
                    is_main_hole: Some(true),
                    ..Default::default()
                },
            );
            if !outcome.accepted() {
                return json!({"compile_errors":format!("{:?}",outcome.errors)});
            }
            let unit = outcome.unit.unwrap();
            let Ok(linked) = s.link_unit(&unit) else {
                return json!({"link_error":true});
            };
            let Ok(mut core) =
                aeon_compiler::synthesis_problem::without_main_placeholder(&linked.core)
            else {
                return json!({"missing_core":true});
            };
            let Ok(targets) = aeon_compiler::synthesis_problem::raw_hole_targets(&linked.core)
            else {
                return json!({"missing_targets":true});
            };
            for (hole, value) in fills {
                let mut matching = targets
                    .iter()
                    .flat_map(|(_, holes)| holes)
                    .filter(|n| n.pretty() == hole);
                let Some(name) = matching.next() else {
                    return json!({"missing_hole":hole});
                };
                if matching.any(|other| other != name) {
                    return json!({"ambiguous_hole":hole});
                }
                let ty = Type::builtin(match &value {
                    Literal::Bool(_) => "Bool",
                    Literal::Int(_) => "Int",
                    Literal::Float(_) => "Float",
                    Literal::String(_) => "String",
                    Literal::Unit => "Unit",
                });
                let candidate = Term::new(
                    TermNode::Literal {
                        literal: value.into(),
                        ty,
                    },
                    default_location(),
                );
                let Ok(filled) = aeon_compiler::search_worklist::substitute_holes_map(
                    &core,
                    &HashMap::from([(name.clone(), candidate)]),
                ) else {
                    return json!({"fill_error":true});
                };
                core = filled;
            }
            let report = aeon_compiler::joint_acceptance::check(
                &linked.context,
                &core,
                &linked.metadata,
                &unit.registry,
                &mut s.display_counter(),
                aeon_compiler::verification_driver::CheckOptions {
                    timeout_ms,
                    source_path: None,
                    strict_decidable: false,
                },
            );
            if detail || !report.conclusive() {
                json!(report)
            } else {
                use aeon_compiler::joint_acceptance::CheckTrial;
                json!({
                    "accepted": report.accepted(),
                    "examples": report.examples.iter().map(|e|json!([e.owner.pretty(),e.index,e.outcome==CheckTrial::Passed])).collect::<Vec<_>>(),
                    "properties": report.properties.iter().map(|p|json!([p.name.pretty(),p.trials.len(),p.trials.iter().all(|t|*t==CheckTrial::Passed)])).collect::<Vec<_>>(),
                    "skipped": report.skipped_properties.iter().map(|n|n.pretty()).collect::<Vec<_>>(),
                })
            }
        }
        Request::Source {
            cwd,
            package,
            path,
            members,
            timeout_ms,
            detail,
        } => {
            let mut s = CompilationSession::new(SourceSession::new(
                cwd,
                package_libraries_dir(&package),
                vec![],
                CompilationOptions::default(),
            ));
            let outcome = s.compile_file(
                &path,
                CompileOptions {
                    is_main: true,
                    is_main_hole: Some(true),
                    ..Default::default()
                },
            );
            if !outcome.accepted() {
                return json!({"compile_errors":format!("{:?}",outcome.errors)});
            }
            let unit = outcome.unit.unwrap();
            let Ok(linked) = s.link_unit(&unit) else {
                return json!({"link_error":true});
            };
            let mut names = vec![];
            let mut core = &linked.core;
            while let TermNode::Rec { var_name, body, .. } = &*core.node {
                names.push(var_name.clone());
                core = body;
            }
            let members = members
                .iter()
                .map(|s| names.iter().rev().find(|n| n.pretty() == s).cloned())
                .collect::<Option<Vec<_>>>();
            let Some(members) = members else {
                return json!({"missing_member":true});
            };
            let mut metadata = linked.metadata;
            match contata_refinement::refine_obligations(
                &linked.core,
                &members,
                &mut metadata,
                &unit.registry,
                timeout_ms,
                None,
            ) {
                Ok(r) if detail => json!({"report":r,"metadata":metadata}),
                Ok(r) => normalize(r),
                Err(e) => json!({"error":e}),
            }
        }
    }
}
