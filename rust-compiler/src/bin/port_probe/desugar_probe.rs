use super::{
    desugar_types_probe::encode_context,
    inductive_probe::inductive_error,
    interfaces_probe::{UnitSpec, load_units},
    module_probe::{err as resolve_error, source_error},
};
use aeon_compiler::{
    decorators::DecoratorError,
    desugar::{DesugarError, DesugarOptions, DesugarSession},
    desugar_proofs::ProofPrepError,
    desugar_types::RefinementInferenceError,
    inductives::ConstructorRegistry,
    module_resolution::{CompilationOptions, SourceSession, package_libraries_dir},
    name::{FreshCounter, Name},
    source_imports::InlineError,
    surface_prepare::{self, PreparationError},
    surface_substitute::SubstitutionError,
    surface_transform::{parse_program, parse_type},
    typeclasses::Registry,
};
use serde::Deserialize;
use serde_json::{Value, json};
use std::path::PathBuf;
#[derive(Deserialize)]
pub struct Request {
    source: String,
    cwd: PathBuf,
    package: PathBuf,
    main_hole: bool,
    module: Option<String>,
    #[serde(default)]
    units: Vec<UnitSpec>,
    #[serde(default)]
    extra_vars: Vec<(Name, String)>,
    #[serde(default)]
    bind_result: bool,
    #[serde(default)]
    elaborate: bool,
    #[serde(default)]
    complete_elaboration: bool,
    #[serde(default)]
    lower: bool,
    #[serde(default)]
    wellformed: bool,
    #[serde(default)]
    subtyping: bool,
    #[serde(default)]
    check_bodies: bool,
    #[serde(default)]
    check_recursive: bool,
    #[serde(default)]
    check_linearity: bool,
    #[serde(default)]
    check_entailment: bool,
    #[serde(default)]
    check_smt: bool,
    #[serde(default)]
    check_horn: bool,
    #[serde(default)]
    check_reachability: bool,
    #[serde(default)]
    check_preconditions: bool,
    #[serde(default)]
    evaluate_core: bool,
    #[serde(default)]
    execute_refinements: bool,
    #[serde(default)]
    check_core: bool,
    #[serde(default)]
    strict_decidable: bool,
}
fn error(e: DesugarError) -> Value {
    match e {
        DesugarError::Prelude(e) => json!({"error":"PreludeError","message":e.to_string()}),
        DesugarError::Inline(InlineError::Resolve(e)) => resolve_error(e),
        DesugarError::Inductive(e) | DesugarError::Inline(InlineError::Inductive(e)) => {
            inductive_error(e)
        }
        DesugarError::Class(e) => {
            json!({"semantic":{"category":"TypeClassError","cause":null,"message":e.message,"loc":e.loc}})
        }
        DesugarError::Resolution(e) | DesugarError::Inline(InlineError::Resolution(e)) => {
            json!({"error":"NameResolutionError","message":e.message,"loc":e.loc})
        }
        DesugarError::ProofPrep(ProofPrepError::TypeError(msg))
        | DesugarError::Refinement(RefinementInferenceError::TypeError(msg)) => {
            json!({"error":"TypeError","message":msg})
        }
        DesugarError::ProofPrep(ProofPrepError::ValueError(msg))
        | DesugarError::Substitution(SubstitutionError::ValueError(msg)) => {
            json!({"error":"ValueError","message":msg})
        }
        DesugarError::ProofPrep(ProofPrepError::AssertionError)
        | DesugarError::Substitution(SubstitutionError::AssertionError) => {
            json!({"error":"AssertionError"})
        }
        DesugarError::ProofPrep(ProofPrepError::ExpansionLimit) => json!({"error":"ResourceLimit"}),
        DesugarError::Decorator(e) => {
            if let Some(raw) = e.generated_type_error {
                use aeon_compiler::surface_parser::{SurfaceStart, syntax_diagnostic_for};
                let (source, error) = *raw;
                let diagnostic =
                    syntax_diagnostic_for(&error, &source, "<prelude>", SurfaceStart::Type);
                let rendered = diagnostic.as_ref().map(|d| d.render());
                json!({"syntax":{"error":error,"diagnostic":diagnostic,"rendered":rendered}})
            } else if matches!(e.category.as_str(), "ValueError" | "TypeError" | "KeyError") {
                json!({"error":e.category,"message":e.message})
            } else if e.category == "AssertionError" {
                json!({"error":e.category})
            } else {
                json!({"error":e.category,"message":e.message,"loc":e.loc})
            }
        }
        DesugarError::Lift(e) => json!({"error":e}),
        DesugarError::MissingInterfaces => json!({"error":"MissingInterfaces"}),
    }
}
pub fn run(req: Request) -> Result<Value, String> {
    let mut fresh = FreshCounter::default();
    let mut constructors = ConstructorRegistry::default();
    let mut classes = Registry::default();
    let deps = load_units(req.units, &mut fresh)?;
    let mut source = SourceSession::new(
        req.cwd.clone(),
        package_libraries_dir(&req.package),
        vec![],
        CompilationOptions::default(),
    );
    let filename = req.cwd.join("Main.ae").to_string_lossy().to_string();
    let mut extra_vars = req
        .extra_vars
        .into_iter()
        .map(|(n, s)| {
            Ok((
                n,
                parse_type(&s, &filename, &mut fresh).map_err(|e| e.to_string())?,
            ))
        })
        .collect::<Result<Vec<_>, String>>()?;
    let result = (|| {
        let p = match parse_program(&req.source, &filename, &mut fresh) {
            Ok(p) => p,
            Err(e) => return source_error(e, &req.source, &filename),
        };
        let imported: Vec<_> = deps
            .values()
            .flat_map(|u| u.inductive_decls.iter().cloned())
            .collect();
        let p = match surface_prepare::prepare_program(&p, &imported, &mut fresh) {
            Ok(p) => p,
            Err(PreparationError::Statement(e)) => {
                return json!({"error":"IncompleteTheoremError","message":e.to_string(),"loc":e.loc});
            }
            Err(PreparationError::Induction(e)) => {
                return json!({"semantic":{"category":"ProofElaborationError","cause":null,"message":e.message,"loc":e.loc}});
            }
            Err(PreparationError::Binding(_)) => return json!({"error":"AssertionError"}),
        };
        let theorem_names: Vec<_> = p
            .definitions
            .iter()
            .filter(|d| d.is_theorem)
            .map(|d| d.name.pretty().to_owned())
            .collect();
        let mut d = match (DesugarSession {
            source: &mut source,
            constructors: &mut constructors,
            classes: &mut classes,
            fresh: &mut fresh,
        })
        .desugar(
            &p,
            DesugarOptions {
                is_main_hole: req.main_hole,
                module_export_name: req.module.as_deref(),
                dependencies: &deps,
            },
            &mut extra_vars,
            |n| {
                // Only fixture-relative names; production callers own path policy.
                if !n
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'-'))
                    || matches!(n, "" | "." | "..")
                {
                    return Err(DecoratorError::new("UnsupportedFixturePath", ""));
                }
                std::fs::read_to_string(req.cwd.join(n))
                    .map(|s| s.replace("\r\n", "\n").replace('\r', "\n"))
                    .map_err(|e| {
                        if e.kind() == std::io::ErrorKind::NotFound {
                            DecoratorError::new(
                                "FileNotFoundError",
                                format!("[Errno 2] No such file or directory: '{n}'"),
                            )
                        } else {
                            DecoratorError::new("IOError", e.to_string())
                        }
                    })
            },
        ) {
            Ok(d) => d,
            Err(e) => return error(e),
        };
        let before = json!({"program":d.program,"context":encode_context(&d.elabcontext),"metadata":d.metadata,"constructor_to_type":d.constructor_to_type,"constructor_defs":d.constructor_defs,"inductive_decls":d.inductive_decls,"local_inductive_decls":d.local_inductive_decls});
        if req.bind_result && surface_prepare::bind_desugared(&mut d, &mut fresh).is_err() {
            return json!({"error":"AssertionError"});
        }
        if req.lower {
            if !req.bind_result {
                return json!({"error":"LoweringRequiresBinding"});
            }
            return super::lowering_probe::connected(
                &d.elabcontext,
                &d.program,
                &mut fresh,
                &classes,
                &constructors,
                if req.check_core {
                    super::lowering_probe::ConnectedStage::CheckCore {
                        strict: req.strict_decidable,
                    }
                } else if req.execute_refinements {
                    super::lowering_probe::ConnectedStage::RefinementExec
                } else if req.evaluate_core {
                    super::lowering_probe::ConnectedStage::Runtime
                } else if req.check_preconditions {
                    super::lowering_probe::ConnectedStage::Preconditions
                } else if req.check_reachability {
                    super::lowering_probe::ConnectedStage::Reachability
                } else if req.check_horn {
                    super::lowering_probe::ConnectedStage::Horn
                } else if req.check_smt {
                    super::lowering_probe::ConnectedStage::Smt
                } else if req.check_entailment {
                    super::lowering_probe::ConnectedStage::Entailment
                } else if req.check_linearity {
                    super::lowering_probe::ConnectedStage::Linearity
                } else if req.check_recursive {
                    super::lowering_probe::ConnectedStage::Recursive
                } else if req.check_bodies {
                    super::lowering_probe::ConnectedStage::Bodies
                } else if req.subtyping {
                    super::lowering_probe::ConnectedStage::Subtyping
                } else if req.wellformed {
                    super::lowering_probe::ConnectedStage::Wellformed
                } else {
                    super::lowering_probe::ConnectedStage::Lower
                },
                &filename,
                &theorem_names,
                &d.metadata,
                req.module.as_deref(),
            );
        }
        if req.elaborate {
            if !req.bind_result {
                return json!({"error":"ElaborationRequiresBinding"});
            }
            return super::elaborate_term_probe::connected(
                &d.elabcontext,
                &d.program,
                &mut fresh,
                req.complete_elaboration,
                &classes,
            );
        }
        json!({"desugared":before,"bound_program":if req.bind_result{json!(d.program)}else{Value::Null},"bound_context":if req.bind_result{encode_context(&d.elabcontext)}else{Value::Null}})
    })();
    Ok(
        json!({"result":result,"fresh":if req.check_smt || req.check_horn || req.check_reachability || req.check_preconditions || req.execute_refinements || req.check_core{Value::Null}else{json!(fresh.count().to_string())},"registry":constructors,"typeclasses":classes,"extra_vars":extra_vars}),
    )
}
