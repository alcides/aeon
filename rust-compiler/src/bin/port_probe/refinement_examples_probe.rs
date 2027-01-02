use aeon_compiler::{
    ast::TermNode,
    compilation::{CompilationSession, CompileOptions},
    decorators::{FunctionMetadata, GroundValue},
    module_resolution::{CompilationOptions, SourceSession, package_libraries_dir},
    name::Name,
    refinement_examples::{ExampleOptions, OwnerExampleRequest, adapt_owner_examples},
    synthesis_problem::without_main_placeholder,
};
use serde::Deserialize;
use serde_json::{Value, json};
use std::path::PathBuf;
#[derive(Deserialize)]
pub struct Request {
    cwd: PathBuf,
    package: PathBuf,
    path: PathBuf,
    owner: String,
    hole: Option<String>,
    max_examples: usize,
    budget_ms: u32,
    seed: u32,
    requires_examples: bool,
    #[serde(default)]
    semantic_validation: bool,
    entry: Option<FunctionMetadata>,
    #[serde(default)]
    alternate_delta: Option<i64>,
    #[serde(default)]
    alternate_scalar_values: Vec<aeon_compiler::ast::Literal>,
}
pub fn run(r: Request) -> Value {
    if r.semantic_validation && !cfg!(feature = "parity-probe") {
        return json!({"status":"unsupported","reason":"semantic validation requires parity-probe"});
    }
    let mut s = CompilationSession::new(SourceSession::new(
        r.cwd,
        package_libraries_dir(&r.package),
        vec![],
        CompilationOptions::default(),
    ));
    let outcome = s.compile_file(
        &r.path,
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
    let Ok(core) = without_main_placeholder(&linked.core) else {
        return json!({"missing_core":true});
    };
    let mut t = &core;
    let owner = loop {
        match &*t.node {
            TermNode::Rec { var_name, body, .. } | TermNode::Let { var_name, body, .. } => {
                if var_name.pretty() == r.owner {
                    break var_name.clone();
                }
                t = body;
            }
            _ => break Name::unresolved(&r.owner),
        }
    };
    let hole = r.hole.as_ref().map(|name| {
        unit.remaining_holes
            .iter()
            .find(|h| h.pretty() == name)
            .cloned()
            .unwrap_or_else(|| Name::unresolved(name))
    });
    let mut fresh = s.display_counter();
    let entry = r
        .entry
        .or_else(|| linked.metadata.get(&owner).cloned())
        .unwrap_or_default();
    let started = std::time::Instant::now();
    let outcome = adapt_owner_examples(
        OwnerExampleRequest {
            context: &linked.context,
            program: &core,
            owner: &owner,
            hole: hole.as_ref(),
            entry: &entry,
            corpora: &[],
            requires_examples: r.requires_examples,
            options: ExampleOptions {
                max_examples: r.max_examples,
                budget_ms: r.budget_ms,
                seed: r.seed,
                #[cfg(feature = "parity-probe")]
                semantic_validation: r.semantic_validation,
            },
        },
        &mut fresh,
        &unit.registry,
    );
    let adapter_ms = started.elapsed().as_secs_f64() * 1000.0;
    match outcome {
        Ok(result) => {
            let matches = result.derived.as_ref().map(|d| {
                let outs = d
                    .refinement_examples
                    .iter()
                    .map(|(_, v)| v.clone())
                    .collect::<Vec<_>>();
                let alternative = outs
                    .iter()
                    .map(|v| {
                        if let GroundValue::Scalar(observed) = v
                            && let Some(other) = r
                                .alternate_scalar_values
                                .iter()
                                .find(|other| *other != observed)
                        {
                            return GroundValue::Scalar(other.clone());
                        }
                        match v {
                            GroundValue::Scalar(aeon_compiler::ast::Literal::Int(n)) => {
                                GroundValue::Scalar(aeon_compiler::ast::Literal::Int(
                                    aeon_compiler::ast::DecimalInt(
                                        &n.0 + r.alternate_delta.unwrap_or(1),
                                    ),
                                ))
                            }
                            GroundValue::Scalar(aeon_compiler::ast::Literal::Bool(b)) => {
                                GroundValue::Scalar(aeon_compiler::ast::Literal::Bool(!b))
                            }
                            GroundValue::Scalar(aeon_compiler::ast::Literal::Float(bits)) => {
                                GroundValue::Scalar(aeon_compiler::ast::Literal::from_float(
                                    f64::from_bits(*bits) + r.alternate_delta.unwrap_or(1) as f64,
                                ))
                            }
                            GroundValue::Scalar(aeon_compiler::ast::Literal::String(s)) => {
                                GroundValue::Scalar(aeon_compiler::ast::Literal::String(format!(
                                    "{s}_"
                                )))
                            }
                            GroundValue::Scalar(aeon_compiler::ast::Literal::Unit) => {
                                GroundValue::Scalar(aeon_compiler::ast::Literal::Bool(false))
                            }
                            v => v.clone(),
                        }
                    })
                    .collect::<Vec<_>>();
                let wrong_types = outs
                    .iter()
                    .map(|v| match v {
                        GroundValue::Scalar(aeon_compiler::ast::Literal::Unit) => {
                            GroundValue::Scalar(aeon_compiler::ast::Literal::Bool(false))
                        }
                        _ => GroundValue::Scalar(aeon_compiler::ast::Literal::Unit),
                    })
                    .collect::<Vec<_>>();
                json!({"wrong_types":d.matches(&wrong_types,&mut fresh,&unit.registry),
                      "witness":d.matches(&outs,&mut fresh,&unit.registry),
                      "alternative":d.matches(&alternative,&mut fresh,&unit.registry),
                      "alternative_outputs":alternative,
                      "empty":d.matches(&[],&mut fresh,&unit.registry)})
            });
            json!({"status":"ok","result":result,"matches":matches,"adapter_ms":adapter_ms})
        }
        Err(e) => {
            let mut value = serde_json::to_value(e).unwrap();
            value["adapter_ms"] = json!(adapter_ms);
            value
        }
    }
}
