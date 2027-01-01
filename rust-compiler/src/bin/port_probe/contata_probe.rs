use aeon_compiler::{
    ast::TermNode,
    compilation::{CompilationSession, CompileOptions},
    contata_refinement::{
        self, Call, Edge, Fact, RefinementReport, RelIr, ScalarTraceEntry, TraceAccumulator,
    },
    module_resolution::{CompilationOptions, SourceSession, package_libraries_dir},
};
use serde::Deserialize;
use serde_json::{Value, json};
use std::path::PathBuf;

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
