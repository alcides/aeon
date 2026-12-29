use aeon_compiler::{
    ast::{Term, TermNode},
    compilation::{CompilationSession, CompileOptions, CompileOutcome, CompileProblem},
    module_resolution::{CompilationOptions, SourceSession, package_libraries_dir},
};
use serde::Deserialize;
use serde_json::{Value, json};
use std::path::PathBuf;
#[derive(Deserialize)]
pub struct Request {
    cwd: PathBuf,
    package: PathBuf,
    path: PathBuf,
    #[serde(default)]
    library: bool,
    #[serde(default)]
    module_path: Option<String>,
    #[serde(default)]
    strict: bool,
    #[serde(default)]
    evaluate: bool,
    #[serde(default)]
    main_hole: Option<bool>,
    #[serde(default)]
    overrides: Vec<Vec<(PathBuf, String)>>,
    #[serde(default)]
    exact: bool,
}
fn spine(term: &Term, exact: bool) -> Vec<Value> {
    let mut names = vec![];
    let mut t = term;
    while let TermNode::Rec { var_name, body, .. } = &*t.node {
        names.push(if exact {
            json!(var_name)
        } else {
            json!(var_name.pretty())
        });
        t = body;
    }
    names
}
fn summarize(r: CompileOutcome, s: &CompilationSession, req: &Request) -> Value {
    let accepted = r.accepted();
    let errors: Vec<_> = r
        .errors
        .iter()
        .map(|p| match p {
            CompileProblem::Issue(i) => json!({"error":i.category,"loc":i.location}),
            CompileProblem::Diagnostic(d) => super::verification_driver_probe::diagnostic(d),
        })
        .collect();
    if !accepted {
        return json!({"accepted":false,"errors":errors,"deferred":r.unit.as_ref().map(|u|u.deferred.clone()).unwrap_or_default()});
    }
    let u = r.unit.expect("accepted unit");
    let linked = match s.link_unit(&u) {
        Ok(p) => p,
        Err(e) => return json!({"accepted":false,"link_error":format!("{e:?}")}),
    };
    let exports: Vec<_> = u
        .exports
        .iter()
        .map(|(n, e)| {
            if req.exact {
                json!([n, e.internal_name, e.core_type, e.sugar_type])
            } else {
                json!([n, e.internal_name.pretty()])
            }
        })
        .collect();
    let cached: Vec<_> = linked
        .dependency_order
        .iter()
        .filter_map(|n| {
            s.cached_module(n).map(|d| {
                json!([
                    n,
                    d.source,
                    d.exports
                        .iter()
                        .map(|(n, e)| json!([n, e.internal_name.pretty()]))
                        .collect::<Vec<_>>(),
                    spine(&d.core_spine, false)
                ])
            })
        })
        .collect();
    json!({
        "accepted":true,"module":u.module_path,"source":u.source,
        "exports":exports,"dependencies":u.dependencies,"dependency_sources":u.dependency_sources,
        "dependency_order":linked.dependency_order,"cached":cached,
        "spine":spine(&u.core_spine,req.exact),"linked_spine":spine(&linked.core,req.exact),
        "holes":u.remaining_holes.iter().map(|n|n.pretty()).collect::<Vec<_>>(),
        "false_parameter_warnings":r.false_parameter_warnings,"decidability_warnings":r.warnings,
        "runtime":if req.evaluate{super::runtime_probe::connected(&linked.core,&u.registry)}else{Value::Null}
    })
}
pub fn run(req: Request) -> Value {
    let mut s = CompilationSession::new(SourceSession::new(
        req.cwd.clone(),
        package_libraries_dir(&req.package),
        vec![],
        CompilationOptions::default(),
    ));
    let options = CompileOptions {
        is_main: !req.library,
        module_path: req.module_path.clone(),
        is_main_hole: req.main_hole,
        strict_decidable: req.strict,
        ..CompileOptions::default()
    };
    let first = s.compile_file(&req.path, options.clone());
    if req.overrides.is_empty() {
        return summarize(first, &s, &req);
    }
    let mut results = vec![summarize(first, &s, &req)];
    for edits in &req.overrides {
        for (path, text) in edits {
            s.source.source_overrides.insert(path.clone(), text.clone());
        }
        let result = s.compile_file(&req.path, options.clone());
        results.push(summarize(result, &s, &req));
    }
    json!({"results":results})
}

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum LinkRequest {
    Spines {
        spines: Vec<Term>,
        local: Term,
        reconcile: bool,
    },
    Contexts {
        contexts: Vec<Vec<super::core_typing_probe::Entry>>,
        filter: Option<Vec<aeon_compiler::name::Name>>,
    },
}
pub fn run_link(req: LinkRequest) -> Value {
    use aeon_compiler::{core_typing::TypingContext, module_link};
    match req {
        LinkRequest::Spines {
            spines,
            local,
            reconcile,
        } => {
            let linked = module_link::link_rec_spines(&spines, &local);
            if reconcile {
                match module_link::reconcile_linked_names(&linked) {
                    Ok(t) => json!({"term":t}),
                    Err(e) => json!({"error":format!("{e:?}")}),
                }
            } else {
                json!({"term":linked})
            }
        }
        LinkRequest::Contexts { contexts, filter } => {
            let mut contexts: Vec<_> = contexts
                .into_iter()
                .map(|entries| {
                    TypingContext::new(entries.into_iter().map(|e| e.binder()).collect())
                })
                .collect();
            let merged = if let Some(filter) = filter {
                let local = contexts.pop().unwrap_or_else(|| TypingContext::new(vec![]));
                module_link::link_typing_context(&contexts, &local, &filter.into_iter().collect())
            } else {
                module_link::merge_typing_contexts(&contexts)
            };
            json!({"entries":super::context_bind_probe::encode(&merged.scope)})
        }
    }
}
