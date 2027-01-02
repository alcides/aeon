use super::core_typing_probe::value;
use aeon_compiler::{
    ast::{Liquid, Type},
    core_typing::Result,
    inductives::ConstructorRegistry,
    name::{FreshCounter, Name},
    smt_prepare::{self as smt, Clause, Scope, ScopeSnapshot, Specializer, Substitution},
    vcs::Constraint,
};
use serde::Deserialize;
use serde_json::{Value, json};
#[derive(Deserialize)]
pub struct Request {
    #[serde(default)]
    registry: ConstructorRegistry,
    scope: Option<ScopeSnapshot>,
    action: Action,
}
#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum Action {
    Verify {
        vc: Constraint,
        timeout_ms: u32,
    },
    Horn {
        vc: Constraint,
        entries: Option<Vec<super::core_typing_probe::Entry>>,
        atoms: Option<Vec<Liquid>>,
        initial: bool,
    },
    SolverVersion,
    ExpandSets {
        premise: Liquid,
        conclusion: Liquid,
    },
    SharedConstructor {
        expr: Liquid,
        expected: Vec<Type>,
    },
    Guarded,
    Ple {
        expr: Liquid,
        max_steps: usize,
    },
    Reflection {
        vc: Constraint,
    },
    Rename {
        vc: Constraint,
        old: Name,
        new: Name,
    },
    Flatten {
        vc: Constraint,
        phase: String,
    },
    Contracts {
        expr: Liquid,
    },
    Contract {
        expr: Liquid,
        ty: Type,
    },
    Mangle {
        ty: Type,
    },
    SpecializeType {
        ty: Type,
        subst: Substitution,
    },
    TermType {
        expr: Liquid,
    },
    SpecializeTerms {
        terms: Vec<Liquid>,
    },
}
fn wire(c: Clause) -> Value {
    json!({"scope":c.scope.snapshot(),"premise":c.premise(),"conclusion":c.conclusion})
}
fn candidate_wire(l: &Liquid) -> Value {
    fn strip_loc(v: &mut Value) {
        match v {
            Value::Object(m) => {
                m.remove("loc");
                for v in m.values_mut() {
                    strip_loc(v);
                }
            }
            Value::Array(a) => {
                for v in a {
                    strip_loc(v);
                }
            }
            _ => {}
        }
    }
    let mut v = json!(l);
    strip_loc(&mut v);
    v
}
pub fn run(req: Request) -> Value {
    let mut fresh = FreshCounter::default();
    let mut scope = req.scope.map(Scope::from_snapshot).unwrap_or_default();
    let reg = &req.registry;
    let r: Result<Value> = match req.action {
        Action::Verify { vc, timeout_ms } => {
            let verdict =
                aeon_compiler::smt_solver::verify(&vc, scope, &mut fresh, reg, timeout_ms);
            let wire = json!(verdict);
            // Counterexample models and the precise search reason are not
            // deterministic across implementations; test their presence
            // separately. Source validity's lazy early exit may also differ
            // in fresh allocation count from eager native preparation.
            return json!({"result":{"value":{"status":wire["status"]}}});
        }
        Action::Horn {
            vc,
            entries,
            atoms,
            initial,
        } => {
            use aeon_compiler::{core_typing::TypingContext, horn_solver};
            let ctx = entries.map(|es| {
                TypingContext::new(
                    es.into_iter()
                        .map(super::core_typing_probe::Entry::binder)
                        .collect(),
                )
            });
            let (assignment, status) = if initial {
                match horn_solver::initial_assignment(
                    &vc,
                    ctx.as_ref(),
                    atoms.as_deref().unwrap_or(&[]),
                ) {
                    Ok(a) => (a, "initial"),
                    Err(_) => {
                        return json!({"result":{"value":{"assignment":[],"status":"unsupported"}}});
                    }
                }
            } else {
                let (a, v) =
                    horn_solver::solve(&vc, ctx.as_ref(), atoms.as_deref(), &mut fresh, reg, 1000);
                (
                    a,
                    match v {
                        aeon_compiler::smt_solver::Verdict::Valid => "valid",
                        aeon_compiler::smt_solver::Verdict::Invalid { .. } => "invalid",
                        aeon_compiler::smt_solver::Verdict::Unknown { .. } => "unknown",
                        aeon_compiler::smt_solver::Verdict::Unsupported { .. } => "unsupported",
                    },
                )
            };
            let assignment = assignment
                .into_iter()
                .map(|(n, qs)| {
                    let mut qs: Vec<_> = qs.iter().map(candidate_wire).collect();
                    qs.sort_by_cached_key(Value::to_string);
                    json!([n, qs])
                })
                .collect::<Vec<_>>();
            return json!({"result":{"value":{"assignment":assignment,"status":status}}});
        }
        Action::SolverVersion => Ok(json!(aeon_compiler::smt_solver::solver_version())),
        Action::ExpandSets {
            premise,
            conclusion,
        } => {
            let value =
                aeon_compiler::smt_set_macros::expand_abstract_sets(&premise, &conclusion, &scope);
            return json!({"result":{"value":value.map_or_else(|_|json!("unsupported"),|x|json!(x))}});
        }
        Action::SharedConstructor { expr, expected } => {
            let value =
                aeon_compiler::smt_solver::inspect_shared_constructor(&expr, &expected, reg);
            return json!({"result":{"value":value.map_or_else(|_|json!("unsupported"),|x|json!(x))}});
        }
        Action::Guarded => {
            aeon_compiler::smt_reflect::needs_guarded_evaluation(&scope.reflected).map(|v| json!(v))
        }
        Action::Ple { expr, max_steps } => {
            aeon_compiler::smt_reflect::ple_unfold(&expr, &scope.reflected, max_steps)
                .map(|v| json!(v))
        }
        Action::Reflection { vc } => {
            smt::flatten_prepared(&vc, scope, &mut fresh, reg).and_then(|cs| {
                cs.into_iter()
                    .map(|c| {
                        Ok(match aeon_compiler::smt_reflect::prepare_reflection(c)? {
                            aeon_compiler::smt_reflect::ReflectionPreparation::Acyclic(c) => {
                                json!({"mode":"acyclic","clause":wire(c)})
                            }
                            aeon_compiler::smt_reflect::ReflectionPreparation::Guarded(c) => {
                                json!({"mode":"guarded","clause":wire(c)})
                            }
                        })
                    })
                    .collect::<Result<Vec<_>>>()
                    .map(|v| json!(v))
            })
        }
        Action::Rename { vc, old, new } => {
            smt::rename_constraint(&vc, &old, &new, &mut fresh, reg).map(|c| json!(c))
        }
        Action::Flatten { vc, phase } => {
            if phase == "scoped" {
                smt::flatten_scoped(&vc, scope, &mut fresh, reg)
                    .map(|cs| json!(cs.into_iter().map(wire).collect::<Vec<_>>()))
            } else if phase == "contracts" {
                smt::flatten_scoped(&vc, scope, &mut fresh, reg).and_then(|cs| {
                    cs.into_iter()
                        .map(|mut c| {
                            for p in smt::refined_return_contracts(&c.conclusion, &c.scope, reg)? {
                                c.scope = c.scope.with_premise(p);
                            }
                            Ok(wire(c))
                        })
                        .collect::<Result<Vec<_>>>()
                        .map(|v| json!(v))
                })
            } else {
                smt::flatten_prepared(&vc, scope, &mut fresh, reg)
                    .map(|cs| json!(cs.into_iter().map(wire).collect::<Vec<_>>()))
            }
        }
        Action::Contracts { expr } => {
            smt::refined_return_contracts(&expr, &scope, reg).map(|r| json!(r))
        }
        Action::Contract { expr, ty } => smt::refined_return_contract(&expr, &ty).map(|r| json!(r)),
        Action::Mangle { ty } => Ok(json!(smt::mangle_sort_name(&ty))),
        Action::SpecializeType { ty, subst } => smt::specialize(&ty, &subst).map(|r| json!(r)),
        Action::TermType { expr } => smt::term_type(&expr, &scope, reg).map(|r| json!(r)),
        Action::SpecializeTerms { terms } => {
            let mut s = Specializer::default();
            terms
                .iter()
                .map(|t| s.term(t, &mut scope, reg))
                .collect::<Result<Vec<_>>>()
                .map(|ts| json!({"terms":ts,"scope":scope.snapshot()}))
        }
    };
    json!({"result":value(r),"fresh":fresh.count().to_string()})
}

pub fn connected(
    ctx: aeon_compiler::bindings::Scope<Type>,
    term: &aeon_compiler::ast::Term,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    horn: bool,
    trace_reachability: bool,
) -> Value {
    use aeon_compiler::{
        ast::{TypeNode, default_location},
        core_check::Checker,
        core_typing::TypingContext,
        entailment::entailment_context,
    };
    let ctx = TypingContext::from_initialized_scope(ctx);
    // Raw values returned by future synthesis solvers are checked separately
    // from ordinary source Array constructor code. Use the genuine bound
    // array result type and library scope, not an invented length function.
    use aeon_compiler::ast::{CoreValue, DecimalInt, Term, TermNode};
    let mut ext = None;
    let mut current = term;
    while let TermNode::Rec {
        var_name,
        var_type,
        var_value,
        body,
        ..
    } = &*current.node
    {
        let local = ext.as_ref().unwrap_or(&ctx);
        if var_name.pretty() == "port_values" {
            let base = var_type.base();
            if matches!(&*base.node,TypeNode::Constructor{name,..} if name.pretty()=="Array") {
                let i = |v: i64| CoreValue::Int(DecimalInt(v.into()));
                let mut samples = vec![
                    vec![],
                    vec![i(1), i(2)],
                    vec![i(1), i(-2)],
                    vec![CoreValue::Bool(true), CoreValue::Bool(false)],
                    vec![
                        CoreValue::Array(vec![i(1)]),
                        CoreValue::Array(vec![i(2), i(3)]),
                    ],
                    vec![
                        CoreValue::Array(vec![i(1)]),
                        CoreValue::Array(vec![CoreValue::Bool(true)]),
                    ],
                ];
                if matches!(&*base.node, TypeNode::Constructor{args,..} if args.first().is_some_and(|a| a.base().source_eq(&Type::builtin("Float"))))
                {
                    let f = CoreValue::from_float;
                    samples = vec![
                        vec![],
                        vec![f(0.1), f(0.2)],
                        vec![f(0.1), f(-0.2)],
                        vec![f(0.0)],
                        vec![i(1), i(2)],
                        vec![CoreValue::Bool(true), CoreValue::Bool(false)],
                    ];
                }
                let mut results = vec![];
                for items in samples {
                    let literal = Term::new(
                        TermNode::Literal {
                            literal: CoreValue::Array(items),
                            ty: base.clone(),
                        },
                        var_value.loc.clone(),
                    );
                    let result = match Checker::new(fresh, registry)
                        .check(local, &literal, var_type)
                    {
                        Ok(c) => match entailment_context(local, c, fresh, registry) {
                            Ok(vc) => {
                                json!({"status":json!(aeon_compiler::smt_solver::verify(&vc,Scope::default(),fresh,registry,1000))["status"]})
                            }
                            Err(e) => {
                                json!({"status":"projection_error","result":super::core_typing_probe::error(e)})
                            }
                        },
                        Err(e) => {
                            json!({"status":"type_error","result":super::subtyping_probe::check_error(e)})
                        }
                    };
                    results.push(result);
                }
                return json!({"stage":"native_array_values","results":results});
            }
        }
        ext = Some(local.with_var(var_name.clone(), var_type.clone()));
        current = body;
    }
    let goal = Type::new(TypeNode::Top, default_location());
    let mut checker = Checker::new(fresh, registry);
    if horn {
        checker = checker.with_native_entailment(1000);
    }
    let checked = checker.check(&ctx, term, &goal);
    let auxiliary = checker
        .auxiliary_results()
        .iter()
        .map(|v| v.proved())
        .collect::<Vec<_>>();
    fn traced(mut v: Value, trace: bool, auxiliary: &[bool]) -> Value {
        if trace {
            v["auxiliary"] = json!(auxiliary);
        }
        v
    }
    let vc = match checked {
        Ok(c) => c,
        Err(e) => {
            let loc = match &e {
                aeon_compiler::core_check::CheckError::UnreachablePattern(loc) => Some(loc.clone()),
                _ => None,
            };
            let mut v =
                json!({"stage":"core_check","result":super::subtyping_probe::check_error(e)});
            if trace_reachability && let Some(loc) = loc {
                v["loc"] = json!(loc);
            }
            return traced(v, trace_reachability, &auxiliary);
        }
    };
    let projected = match entailment_context(&ctx, vc, fresh, registry) {
        Ok(c) => c,
        Err(e) => return json!({"stage":"projection","result":super::core_typing_probe::error(e)}),
    };
    if horn {
        let (_, v) =
            aeon_compiler::horn_solver::solve(&projected, Some(&ctx), None, fresh, registry, 1000);
        return traced(
            json!({"stage":"native_horn","status":json!(v)["status"]}),
            trace_reachability,
            &auxiliary,
        );
    }
    let verdict =
        aeon_compiler::smt_solver::verify(&projected, Scope::default(), fresh, registry, 1000);
    json!({"stage":"native_smt","status":json!(verdict)["status"]})
}
