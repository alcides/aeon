use super::{
    context_bind_probe::{Entry, encode, entries},
    elaborate_term_probe::error,
    inference_probe::labels,
};
use aeon_compiler::{
    ast::{Term, Type},
    bindings::Scope,
    core_bind, core_liquid, core_parser,
    elaborate_term::{Elaborator, Scope as ElabScope},
    elaboration_remove::Elaborated,
    elaboration_types::elaborate_foralls,
    import_interfaces::ElaborationScope,
    inductives::ConstructorRegistry,
    lowering::{LowerError, Lowerer, Result, basic_type, uninterpreted_binder_type},
    name::{FreshCounter, Name},
    surface_ast::{STerm, SType},
    surface_transform::{parse_expression, parse_type},
    typeclasses::Registry,
};
use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::BTreeMap;
#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Request {
    Surface {
        domain: String,
        source: String,
        #[serde(default)]
        available: Vec<(Name, String)>,
    },
    Context {
        entries: Vec<Entry>,
    },
    Core {
        domain: String,
        value: Term,
        #[serde(default)]
        groups: BTreeMap<String, Vec<String>>,
        #[serde(default)]
        fields: BTreeMap<String, Vec<String>>,
    },
    CoreType {
        domain: String,
        value: Type,
    },
    SubstituteTerm {
        value: Term,
        replacement: Term,
        target: Name,
    },
    SubstituteType {
        value: Type,
        replacement: Type,
        target: Name,
    },
    SubstituteTypeInTerm {
        value: Term,
        replacement: Type,
        target: Name,
    },
}
fn err(err: LowerError) -> Value {
    match err {
        LowerError::Assertion | LowerError::Binding => json!({"error":"AssertionError"}),
        LowerError::ValueError(msg) => json!({"error":"ValueError","message":msg}),
        LowerError::Liquefaction(msg) => json!({"error":"LiquefactionException","message":msg}),
        LowerError::UnableToLiquefy => json!({"error":"Exception"}),
        LowerError::ResourceLimit => json!({"error":"ResourceLimit"}),
        LowerError::UnresolvedInference => json!({"error":"UnresolvedInference"}),
    }
}
fn value<T: serde::Serialize>(r: Result<T>) -> Value {
    r.map(|t| json!({"value":t})).unwrap_or_else(err)
}
pub fn run(req: Request) -> Value {
    let mut fresh = FreshCounter::default();
    let registry = ConstructorRegistry::default();
    let result = match req {
        Request::Surface {
            domain,
            source,
            available,
        } => {
            let mut av = vec![];
            for (n, t) in available {
                let Ok(t) = core_parser::parse_type(&t) else {
                    return json!({"error":"ParseError"});
                };
                av.push((n, t));
            }
            if domain == "type" {
                let Ok(t) = parse_type(&source, "test.ae", &mut fresh) else {
                    return json!({"error":"ParseError"});
                };
                value(Lowerer::new(&mut fresh, &registry).type_to_core(&t, &av))
            } else {
                let Ok(t) = parse_expression(&source, "test.ae", &mut fresh) else {
                    return json!({"error":"ParseError"});
                };
                let mut l = Lowerer::new(&mut fresh, &registry);
                if domain == "liquid" {
                    value(l.liquefy(&t, &av))
                } else {
                    value(l.lower_to_core(&t))
                }
            }
        }
        Request::Context { entries: spec } => {
            let Ok(entries) = entries(spec, |s| {
                parse_type(s, "test.ae", &mut fresh).map_err(|e| e.to_string())
            }) else {
                return json!({"error":"ParseError"});
            };
            let ctx = ElaborationScope {
                entries: Scope::new(entries),
                constructor_to_type: Default::default(),
                constructor_defs: Default::default(),
                instances: vec![],
            };
            match Lowerer::new(&mut fresh, &registry).lower_context(&ctx) {
                Ok(c) => json!({"value":encode(&c)}),
                Err(e) => err(e),
            }
        }
        Request::Core {
            domain,
            value: t,
            groups,
            fields,
        } => {
            let r = ConstructorRegistry {
                groups,
                fields,
                ..ConstructorRegistry::default()
            };
            match domain.as_str() {
                "inline" => value(core_liquid::inline_lets(&t).map_err(Into::into)),
                "predicate" => value(core_liquid::predicate_from_term(&t, &r).map_err(Into::into)),
                _ => value(core_liquid::liquefy(&t, &r).map_err(Into::into)),
            }
        }
        Request::CoreType { domain, value: t } => {
            if domain == "basic" {
                value(basic_type(&t))
            } else {
                value(uninterpreted_binder_type(t))
            }
        }
        Request::SubstituteTerm {
            value: t,
            replacement,
            target,
        } => value(core_liquid::substitute_term(&t, &replacement, &target).map_err(Into::into)),
        Request::SubstituteType {
            value: t,
            replacement,
            target,
        } => value(core_liquid::substitute_vartype(&t, &replacement, &target).map_err(Into::into)),
        Request::SubstituteTypeInTerm {
            value: t,
            replacement,
            target,
        } => value(
            core_liquid::substitute_vartype_in_term(&t, &replacement, &target).map_err(Into::into),
        ),
    };
    json!({"result":result,"fresh":fresh.count().to_string()})
}
#[derive(Copy, Clone)]
pub enum ConnectedStage {
    Lower,
    Wellformed,
    Subtyping,
    Bodies,
    Recursive,
    Linearity,
    Entailment,
    Smt,
    Horn,
    Reachability,
    Preconditions,
    Runtime,
    RefinementExec,
    CheckCore { strict: bool },
}
#[allow(clippy::too_many_arguments)] // Test-only connected phase boundary.
pub fn connected(
    ctx: &ElaborationScope,
    term: &STerm,
    fresh: &mut FreshCounter,
    classes: &Registry,
    registry: &ConstructorRegistry,
    stage: ConnectedStage,
    source_path: &str,
    theorem_names: &[String],
    metadata: &aeon_compiler::decorators::Metadata,
    export_prefix: Option<&str>,
) -> Value {
    let mut e = Elaborator::new(fresh);
    let scope = ElabScope::from_surface(ctx, &mut e.graph);
    let term = match elaborate_foralls(term) {
        Ok(t) => t,
        Err(_) => return json!({"stage":"elaboration","error":"AssertionError"}),
    };
    let expected = e.graph.import_surface(&SType::builtin("Top"));
    let first = e.check_program_spine(&scope, &term, expected);
    let result = first.and_then(|p| e.complete(&scope, classes, p));
    let ids = labels(&e.graph);
    let term = match result {
        Ok(Elaborated::Ready(t)) => match t.to_surface(&e.graph) {
            Ok(t) => t,
            Err(_) => return json!({"stage":"export","error":"UnresolvedInference"}),
        },
        Ok(Elaborated::Rejected(errors)) => {
            return json!({"stage":"elaboration","errors":errors.into_iter().map(|x|error(&e.graph,x,&ids)["error"].clone()).collect::<Vec<_>>()});
        }
        Err(x) => return json!({"stage":"elaboration","error":error(&e.graph,x,&ids)["error"]}),
    };
    // This is the lowering seam, not precondition checking or evaluation.
    let mut l = Lowerer::new(e.fresh, registry);
    let corectx = match l.lower_context(ctx) {
        Ok(t) => t,
        Err(e) => return json!({"stage":"context","result":err(e)}),
    };
    if matches!(
        stage,
        ConnectedStage::Preconditions
            | ConnectedStage::RefinementExec
            | ConnectedStage::CheckCore { .. }
    ) {
        use aeon_compiler::preconditions::{Precheck, PreconditionError};
        let typed_ctx = aeon_compiler::core_typing::TypingContext::from_initialized_scope(corectx);
        let result = match Precheck::new(l.fresh, registry, 1000, Some(source_path))
            .check(&term, &typed_ctx)
        {
            Ok(()) => json!({"stage":"preconditions","status":"valid"}),
            Err(PreconditionError::Call {
                function,
                predicate,
                loc,
                ..
            }) => {
                json!({"stage":"preconditions","status":"rejected","function":function.pretty(),"function_id":function,"predicate":predicate.to_string(),"predicate_ast":predicate,"loc":loc})
            }
            Err(_) => json!({"stage":"preconditions","status":"unsupported"}),
        };
        if matches!(stage, ConnectedStage::Preconditions) || result["status"] != "valid" {
            return result;
        }
        use aeon_compiler::refinement_exec::{FoldError, Folder, has_user_hole};
        let (folded, status, output, deferred) = match has_user_hole(&term) {
            Ok(true)
                if matches!(stage, ConnectedStage::CheckCore { .. })
                    && export_prefix.is_some()
                    && theorem_names.is_empty() =>
            {
                return json!({"stage":"theorem_completion","error":"RefinementExecutionHoleError","loc":aeon_compiler::location::Location::File{file:source_path.into(),start:aeon_compiler::location::Position::ZERO,end:aeon_compiler::location::Position::ZERO}});
            }
            Ok(true) => (term.clone(), "skipped_open_hole", String::new(), vec![]),
            Ok(false) => match Folder::new(&term, &[], registry, l.fresh).run() {
                Ok(r) => (r.term, "folded", r.output, r.deferred),
                Err(FoldError::OpenHole) => {
                    return json!({"stage":"refinement_execution","status":"HoleEvaluationError"});
                }
                Err(FoldError::ResourceLimit) => {
                    return json!({"stage":"refinement_execution","status":"ResourceLimit"});
                }
            },
            Err(_) => return json!({"stage":"refinement_execution","status":"ResourceLimit"}),
        };
        // Repeat lowering of the lexical context as in the actual driver.
        let mut l = Lowerer::new(l.fresh, registry);
        let c = match l.lower_context(ctx) {
            Ok(t) => t,
            Err(e) => return json!({"stage":"context","result":err(e)}),
        };
        let core = match l.lower_to_core(&folded) {
            Ok(t) => t,
            Err(e) => return json!({"stage":"term","result":err(e)}),
        };
        let (bctx, bt) = match core_bind::bind_ids(&c, &core, l.fresh) {
            Ok(v) => v,
            Err(_) => return json!({"stage":"binding","result":err(LowerError::Binding)}),
        };
        if let ConnectedStage::CheckCore { strict } = stage {
            use aeon_compiler::{
                ast::{TypeNode, default_location},
                verification_driver::{CheckOptions, CheckedCore},
            };
            let ctx = aeon_compiler::core_typing::TypingContext::from_initialized_scope(bctx);
            let bt = core_bind::populate_mutual_companions(&bt);
            use aeon_compiler::theorem_completion::{ProofError, complete_theorems};
            let bt = match complete_theorems(
                &bt,
                &ctx,
                theorem_names,
                metadata,
                export_prefix,
                l.fresh,
                registry,
                1000,
            ) {
                Ok(bt) => bt,
                Err(ProofError::Incomplete { name, loc, detail }) => {
                    return json!({"stage":"theorem_completion","error":"IncompleteTheoremError","message":format!("Theorem '{name}' is incomplete: {detail}"),"loc":loc});
                }
                Err(ProofError::Diagnostic(d)) => {
                    return json!({"stage":"theorem_completion","diagnostic":super::verification_driver_probe::diagnostic(&d)});
                }
                Err(e) => {
                    return json!({"stage":"theorem_completion","error":"Unsupported","reason":format!("{e:?}")});
                }
            };
            let holes = match aeon_compiler::theorem_completion::get_holes(&bt) {
                Ok(h) => h,
                Err(e) => {
                    return json!({"stage":"theorem_completion","error":"Unsupported","reason":format!("{e:?}")});
                }
            };
            if export_prefix.is_some() && !holes.is_empty() {
                return json!({"stage":"theorem_completion","error":"RefinementExecutionHoleError","loc":aeon_compiler::location::Location::File{file:source_path.into(),start:aeon_compiler::location::Position::ZERO,end:aeon_compiler::location::Position::ZERO}});
            }
            let report = CheckedCore::check(
                &ctx,
                &bt,
                &Type::new(TypeNode::Top, default_location()),
                l.fresh,
                registry,
                CheckOptions {
                    timeout_ms: 1000,
                    source_path: Some(source_path),
                    strict_decidable: strict,
                },
            );
            let mut result = super::verification_driver_probe::report(&report);
            result["accepted"] = json!(report.accepted() && deferred.is_empty());
            result["output"] = json!(output);
            result["deferred"] = json!(deferred);
            if !theorem_names.is_empty() {
                result["remaining_holes"] = json!(
                    holes
                        .into_iter()
                        .map(|n| n.pretty().to_owned())
                        .collect::<Vec<_>>()
                );
            }
            return result;
        }
        return json!({"stage":"refinement_execution","status":status,"term":folded,"output":output,"deferred":deferred,"bound_context":encode(&bctx),"bound_core":core_bind::populate_mutual_companions(&bt)});
    }
    let core = match l.lower_to_core(&term) {
        Ok(t) => t,
        Err(e) => return json!({"stage":"term","result":err(e)}),
    };
    let (bctx, bt) = match core_bind::bind_ids(&corectx, &core, l.fresh) {
        Ok(v) => v,
        Err(_) => return json!({"stage":"binding","result":err(LowerError::Binding)}),
    };
    if matches!(stage, ConnectedStage::Runtime) {
        return super::runtime_probe::connected(
            &core_bind::populate_mutual_companions(&bt),
            registry,
        );
    }
    if matches!(
        stage,
        ConnectedStage::Smt | ConnectedStage::Horn | ConnectedStage::Reachability
    ) {
        return super::smt_prepare_probe::connected(
            bctx,
            &core_bind::populate_mutual_companions(&bt),
            l.fresh,
            registry,
            matches!(stage, ConnectedStage::Horn | ConnectedStage::Reachability),
            matches!(stage, ConnectedStage::Reachability),
        );
    }
    if matches!(stage, ConnectedStage::Entailment) {
        return super::subtyping_probe::connected_entailment(
            bctx,
            &core_bind::populate_mutual_companions(&bt),
            l.fresh,
            registry,
        );
    }
    if matches!(stage, ConnectedStage::Linearity) {
        return super::ownership_probe::connected(
            bctx,
            &core_bind::populate_mutual_companions(&bt),
        );
    }
    if matches!(stage, ConnectedStage::Recursive) {
        return super::subtyping_probe::connected_recursive(
            bctx,
            &core_bind::populate_mutual_companions(&bt),
            l.fresh,
            registry,
        );
    }
    if matches!(stage, ConnectedStage::Bodies) {
        return super::subtyping_probe::connected_bodies(
            bctx,
            &core_bind::populate_mutual_companions(&bt),
            l.fresh,
            registry,
        );
    }
    if matches!(stage, ConnectedStage::Subtyping) {
        return super::subtyping_probe::connected(
            bctx,
            &core_bind::populate_mutual_companions(&bt),
            l.fresh,
            registry,
        );
    }
    if matches!(stage, ConnectedStage::Wellformed) {
        return super::core_typing_probe::connected(
            bctx,
            &core_bind::populate_mutual_companions(&bt),
            l.fresh,
        );
    }
    json!({"stage":"lowered","context":encode(&corectx),"core":core,"bound_context":encode(&bctx),"bound_core":core_bind::populate_mutual_companions(&bt)})
}
