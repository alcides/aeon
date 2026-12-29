//! Motive-directed checking for generated inductive eliminators. Branch
//! facts and retained relation checks are shared with termination. A branch
//! reachability query can reject only a genuinely proved impossibility.
use crate::{
    ast::{Liquid, LiquidNode, Literal, Term, TermNode, Type, TypeNode, default_location},
    branch_evidence::{
        MatchTarget, match_branch_evidence, match_refinement_obligation, stored_match_predicate,
    },
    core_check::{CheckError, Checker, Result},
    core_typing::{TypingContext, TypingError, type_substitution},
    core_value_substitute::substitution_in_type,
    horn::fresh,
    name::Name,
    refinement_instantiation::{Instantiation, Replacement},
    subtyping::{ensure_refined, implication_constraint},
    termination::peel_application_chain,
    vcs::{Constraint, conjoin},
};
enum Spine<'a> {
    Type(&'a Type),
    Refinement(&'a Term),
}
fn peel<'a>(mut t: &'a Term) -> (&'a Term, Vec<Spine<'a>>) {
    let mut args = vec![];
    loop {
        match &*t.node {
            TermNode::TypeApplication { body, ty } => {
                args.push(Spine::Type(ty));
                t = body;
            }
            TermNode::RefinementApplication { body, refinement } => {
                args.push(Spine::Refinement(refinement));
                t = body;
            }
            _ => break,
        }
    }
    args.reverse();
    (t, args)
}
fn carrier(mut ty: &Type) -> &Type {
    while let TypeNode::Refined { base: body, .. } | TypeNode::Existential { body, .. } = &*ty.node
    {
        ty = body;
    }
    ty
}
fn mk_var(name: Name) -> Term {
    Term::new(TermNode::Var { name }, default_location())
}
fn apply(fun: Term, arg: Term) -> Term {
    Term::new(TermNode::Application { fun, arg }, default_location())
}
pub fn obvious_refinement_contradiction(left: &Liquid, right: &Liquid) -> bool {
    let mut pending = vec![right, left];
    let mut facts = vec![];
    while let Some(p) = pending.pop() {
        if let LiquidNode::App { fun, args } = &*p.node
            && fun.pretty() == "&&"
            && args.len() == 2
        {
            pending.extend(args.iter().rev());
        } else {
            facts.push(p);
        }
    }
    for a in &facts {
        let LiquidNode::App { fun: af, args: aa } = &*a.node else {
            continue;
        };
        if aa.len() != 2 || !matches!(af.pretty(), "==" | ">" | "<") {
            continue;
        }
        let LiquidNode::Literal {
            literal: Literal::Int(av),
        } = &*aa[1].node
        else {
            continue;
        };
        for b in &facts {
            let LiquidNode::App { fun: bf, args: ba } = &*b.node else {
                continue;
            };
            if ba.len() != 2 || std::ptr::eq(*a, *b) || !aa[0].source_eq(&ba[0]) {
                continue;
            }
            let LiquidNode::Literal {
                literal: Literal::Int(bv),
            } = &*ba[1].node
            else {
                continue;
            };
            let (av, bv) = (&av.0, &bv.0);
            if matches!((af.pretty(), bf.pretty()), ("==", ">")) && av <= bv
                || matches!((af.pretty(), bf.pretty()), (">", "==")) && bv <= av
                || matches!((af.pretty(), bf.pretty()), ("==", "<")) && av >= bv
                || matches!((af.pretty(), bf.pretty()), ("<", "==")) && bv >= av
            {
                return true;
            }
        }
    }
    false
}
pub fn try_check_recursor(
    checker: &mut Checker<'_>,
    ctx: &TypingContext,
    t: &Term,
    ty: &Type,
    depth: usize,
) -> Result<Option<Constraint>> {
    if depth > 512 {
        return Err(TypingError::ResourceLimit.into());
    }
    let (cur, args) = peel_application_chain(t);
    if args.is_empty() {
        return Ok(None);
    }
    let (head, spine) = peel(cur);
    let TermNode::Var { name } = &*head.node else {
        return Ok(None);
    };
    let Some(tyname) = name.pretty().strip_suffix("_rec") else {
        return Ok(None);
    };
    if !checker.registry.groups.contains_key(tyname) {
        return Ok(None);
    }
    let Some(rec_type) = ctx.scope.type_of(name) else {
        return Ok(None);
    };
    let scrut = args[0];
    let handlers = &args[1..];
    let scrut_inner = if let TermNode::Annotation { expr, .. } = &*scrut.node {
        expr
    } else {
        scrut
    };
    let TermNode::Var { name: scrut_name } = &*scrut_inner.node else {
        let mut parameter = &rec_type;
        while let TypeNode::Polymorphism { body, .. } = &*parameter.node {
            parameter = body;
        }
        if !matches!(*parameter.node, TypeNode::RefinementPolymorphism { .. }) {
            return Ok(None);
        }
        let (c, actual) = checker.synth_at(ctx, scrut, depth + 1)?;
        let (witnesses, actual) = match &*actual.node {
            TypeNode::Existential { binders, body } => (binders.clone(), body.clone()),
            _ => (vec![], actual),
        };
        let mut local = None;
        for (n, t) in &witnesses {
            local = Some(local.as_ref().unwrap_or(ctx).with_var(n.clone(), t.clone()));
        }
        let witness = Name::new("match_scrutinee", checker.fresh.fresh());
        let mut term = apply(cur.clone(), mk_var(witness.clone()));
        for h in handlers {
            term = apply(term, (*h).clone());
        }
        let next = local
            .as_ref()
            .unwrap_or(ctx)
            .with_var(witness.clone(), actual.clone());
        let Some(mut checked) = try_check_recursor(checker, &next, &term, ty, depth + 1)? else {
            return Ok(None);
        };
        checked = implication_constraint(
            witness,
            &actual,
            checked,
            None,
            None,
            false,
            checker.registry,
        )?;
        for (n, t) in witnesses.into_iter().rev() {
            checked = implication_constraint(n, &t, checked, None, None, false, checker.registry)?;
        }
        return Ok(Some(conjoin(c, checked)));
    };
    let mut res = &rec_type;
    while let TypeNode::Polymorphism { body, .. } | TypeNode::RefinementPolymorphism { body, .. } =
        &*res.node
    {
        res = body;
    }
    while let TypeNode::Abstraction { result, .. } = &*res.node {
        res = result;
    }
    let TypeNode::Var { name: ret_var } = &*res.node else {
        return Ok(None);
    };
    let (mut inst, mut safe) = (rec_type.clone(), rec_type.clone());
    let mut has_refinements = false;
    let (mut predicate_index, mut type_index) = (0, 0);
    let scrutinee_type = ctx.scope.type_of(scrut_name);
    let scrutinee_carrier = scrutinee_type.as_ref().map(carrier);
    for arg in spine {
        match (&*inst.node, arg) {
            (TypeNode::Polymorphism { name, body, .. }, Spine::Type(val)) => {
                let repl = if name == ret_var {
                    ty.clone()
                } else if let Some(TypeNode::Constructor { args, .. }) =
                    scrutinee_carrier.map(|t| &*t.node)
                    && type_index < args.len()
                {
                    let t = args[type_index].clone();
                    type_index += 1;
                    t
                } else {
                    fresh(ctx, val, checker.fresh)?
                };
                inst = type_substitution(body, name, &repl)?;
                let TypeNode::Polymorphism { name, body, .. } = &*safe.node else {
                    return Err(TypingError::Assertion.into());
                };
                safe = type_substitution(body, name, &repl)?;
            }
            (TypeNode::RefinementPolymorphism { name, sort, body }, Spine::Refinement(val)) => {
                has_refinements = true;
                let TypeNode::RefinementPolymorphism {
                    name: safe_name,
                    sort: safe_sort,
                    body: safe_body,
                } = &*safe.node
                else {
                    return Err(TypingError::Assertion.into());
                };
                let actual = ctx
                    .scope
                    .type_of(scrut_name)
                    .unwrap_or_else(|| Type::new(TypeNode::Top, default_location()));
                let stored = stored_match_predicate(
                    &actual,
                    predicate_index,
                    safe_sort,
                    checker.fresh,
                    checker.registry,
                )?;
                safe = Instantiation {
                    target: safe_name,
                    replacement: Replacement::Predicate(&stored),
                    fresh: checker.fresh,
                    registry: checker.registry,
                }
                .ty(safe_body)?;
                let retained = matches!(&*carrier(&actual).node,TypeNode::Constructor{refinements,..} if predicate_index<refinements.len());
                predicate_index += 1;
                inst = match &*val.node {
                    TermNode::ImplicitRefinementHole { .. } if retained => Instantiation {
                        target: name,
                        replacement: Replacement::Predicate(&stored),
                        fresh: checker.fresh,
                        registry: checker.registry,
                    }
                    .ty(body)?,
                    TermNode::ImplicitRefinementHole { .. } => {
                        let horn = Name::new("match_predicate", checker.fresh.fresh());
                        Instantiation {
                            target: name,
                            replacement: Replacement::Horn { sort, name: &horn },
                            fresh: checker.fresh,
                            registry: checker.registry,
                        }
                        .ty(body)?
                    }
                    TermNode::Abstraction { .. } => Instantiation {
                        target: name,
                        replacement: Replacement::Lambda(val),
                        fresh: checker.fresh,
                        registry: checker.registry,
                    }
                    .ty(body)?,
                    _ => return Ok(None),
                };
            }
            _ => return Ok(None),
        }
    }
    let TypeNode::Abstraction {
        var_name,
        var_type,
        result,
        ..
    } = &*inst.node
    else {
        return Ok(None);
    };
    let mut rest = substitution_in_type(
        result,
        scrut_inner,
        var_name,
        checker.fresh,
        checker.registry,
    )?;
    let TypeNode::Abstraction {
        var_name: safe_name,
        result: safe_result,
        ..
    } = &*safe.node
    else {
        return Err(TypingError::Assertion.into());
    };
    let mut safe_rest = substitution_in_type(
        safe_result,
        scrut_inner,
        safe_name,
        checker.fresh,
        checker.registry,
    )?;
    let mut constraints = vec![checker.check_at(ctx, scrut, var_type, depth + 1)?.0];
    for h in handlers {
        let TypeNode::Abstraction {
            var_name,
            var_type: case_type,
            result,
            ..
        } = &*rest.node
        else {
            return Ok(None);
        };
        let (case_name, case_type, next) = (var_name.clone(), case_type.clone(), result.clone());
        rest = next;
        let TypeNode::Abstraction {
            var_type: safe_case,
            result,
            ..
        } = &*safe_rest.node
        else {
            return Ok(None);
        };
        if has_refinements {
            constraints.push(match_refinement_obligation(
                ctx,
                h,
                safe_case,
                &case_type,
                MatchTarget {
                    tyname,
                    case_name: &case_name,
                    scrut: scrut_name,
                },
                checker.fresh,
                checker.registry,
            )?);
        }
        safe_rest = result.clone();
        constraints.push(check_branch(
            checker,
            ctx,
            h,
            &case_type,
            MatchTarget {
                tyname,
                case_name: &case_name,
                scrut: scrut_name,
            },
            depth + 1,
        )?);
    }
    Ok(constraints.into_iter().reduce(conjoin))
}
fn check_branch(
    checker: &mut Checker<'_>,
    ctx: &TypingContext,
    handler: &Term,
    case: &Type,
    target: MatchTarget<'_>,
    depth: usize,
) -> Result<Constraint> {
    let Some(e) =
        match_branch_evidence(ctx, handler, case, target, checker.fresh, checker.registry)?
    else {
        return Ok(checker.check_at(ctx, handler, case, depth + 1)?.0);
    };
    if let Some(t) = ctx.scope.type_of(target.scrut) {
        let t = ensure_refined(&t, checker.fresh);
        if let TypeNode::Refined {
            name, refinement, ..
        } = &*t.node
            && !matches!(
                *refinement.node,
                LiquidNode::Literal {
                    literal: Literal::Bool(true)
                }
            )
        {
            let r = refinement.substitute(&Liquid::variable(target.scrut.clone()), name)?;
            let impossible = obvious_refinement_contradiction(&r, &e.fact)
                || checker.prove_auxiliary(
                    ctx,
                    Constraint::liquid(
                        crate::core_typing::app(Name::new("!", 0), vec![e.fact.clone()]),
                        None,
                    ),
                )?;
            if impossible {
                return Err(CheckError::UnreachablePattern(handler.loc.clone()));
            }
            // A non-proof does not establish reachability; the authoritative
            // body check below retains constructor and field hypotheses.
        }
    }
    let mut local = None;
    for (n, t) in &e.fields {
        local = Some(local.as_ref().unwrap_or(ctx).with_var(n.clone(), t.clone()));
    }
    let c = checker
        .check_at(
            local.as_ref().unwrap_or(ctx),
            &e.body,
            &e.body_type,
            depth + 1,
        )?
        .0;
    let hyp = Name::new("_hyp", checker.fresh.fresh());
    let hyp_ty = Type::new(
        TypeNode::Refined {
            name: Name::new("_hypu", checker.fresh.fresh()),
            base: Type::builtin("Unit"),
            refinement: e.fact,
        },
        default_location(),
    );
    let mut c = implication_constraint(hyp, &hyp_ty, c, None, None, false, checker.registry)?;
    for (n, t) in e.fields.into_iter().rev() {
        c = implication_constraint(n, &t, c, None, None, false, checker.registry)?;
    }
    Ok(c)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{ast::DecimalInt, core_typing::app};
    fn fact(op: &str, value: i64) -> Liquid {
        app(
            Name::new(op, 0),
            vec![
                Liquid::variable(Name::new("measure", 10)),
                Liquid::literal(Literal::Int(DecimalInt(value.into()))),
            ],
        )
    }
    #[test]
    fn syntactic_reachability_is_narrow() {
        assert!(obvious_refinement_contradiction(
            &fact(">", 0),
            &fact("==", 0)
        ));
        assert!(obvious_refinement_contradiction(
            &fact("<", 2),
            &fact("==", 2)
        ));
        assert!(!obvious_refinement_contradiction(
            &fact(">", 0),
            &fact("==", 1)
        ));
        assert!(!obvious_refinement_contradiction(
            &fact(">", 0),
            &fact("<", 0)
        ));
    }
    #[test]
    fn auxiliary_nonproof_keeps_field_and_constructor_hypotheses_and_checks_bad_handler() {
        use crate::{
            ast::CoreValue,
            core_check::AuxiliaryEntailment,
            core_typing::abstraction,
            inductives::ConstructorRegistry,
            location::{Location, Position},
            name::FreshCounter,
            smt_solver::Verdict,
        };
        let i = Type::builtin("Int");
        let d = Type::builtin("D");
        let field = Name::new("field", 90);
        let x = Name::new("x", 91);
        let this = Name::new("v", 92);
        let n = Name::new("n", 93);
        let m = Name::new("measure", 94);
        let ctor = Name::new("D_cons", 95);
        let c = Name::new("case_cons", 96);
        let lit = |v: i64| Liquid::literal(Literal::Int(DecimalInt(v.into())));
        let compare = |op, a, b| app(Name::new(op, 0), vec![a, b]);
        let refine = |name, base, refinement| {
            Type::new(
                TypeNode::Refined {
                    name,
                    base,
                    refinement,
                },
                default_location(),
            )
        };
        let field_type = refine(
            n.clone(),
            i.clone(),
            compare(">=", Liquid::variable(n.clone()), lit(0)),
        );
        let ctor_result = refine(
            this.clone(),
            d.clone(),
            compare(
                "==",
                app(m.clone(), vec![Liquid::variable(this.clone())]),
                lit(1),
            ),
        );
        let scrut = refine(
            this.clone(),
            d.clone(),
            compare(
                ">=",
                app(m.clone(), vec![Liquid::variable(this.clone())]),
                lit(0),
            ),
        );
        let mut parameter_fresh = FreshCounter::default();
        let ge = Name::new(">=", 0);
        let eq = Name::new("==", 0);
        let land = Name::new("&&", 0);
        let ctx = TypingContext::new(vec![])
            .with_binding(
                Name::new("D", 0),
                crate::bindings::BinderData::TypeConstructor {
                    args: vec![],
                    arg_kinds: vec![],
                    rforalls: vec![],
                    linear: false,
                    is_typeclass: false,
                },
            )
            .with_var(
                ge.clone(),
                crate::core_typing::prim_op(ge, &mut parameter_fresh).unwrap(),
            )
            .with_var(
                eq.clone(),
                crate::core_typing::prim_op(eq, &mut parameter_fresh).unwrap(),
            )
            .with_var(
                land.clone(),
                crate::core_typing::prim_op(land, &mut parameter_fresh).unwrap(),
            )
            .with_var(m.clone(), abstraction(n.clone(), d.clone(), i.clone()))
            .with_var(
                ctor,
                abstraction(n.clone(), field_type.clone(), ctor_result),
            )
            .with_var(x.clone(), scrut);
        let case = abstraction(
            n.clone(),
            field_type,
            refine(
                n.clone(),
                i.clone(),
                compare(">=", Liquid::variable(n), lit(0)),
            ),
        );
        let loc = Location::File {
            file: "branch.ae".into(),
            start: Position { line: 3, column: 5 },
            end: Position { line: 3, column: 9 },
        };
        let handler = |value| {
            Term::new(
                TermNode::Abstraction {
                    var_name: field.clone(),
                    body: value,
                },
                loc.clone(),
            )
        };
        let good = handler(Term::new(
            TermNode::Var {
                name: field.clone(),
            },
            loc.clone(),
        ));
        let bad = handler(Term::new(
            TermNode::Literal {
                literal: CoreValue::Int(DecimalInt((-1).into())),
                ty: i,
            },
            loc.clone(),
        ));
        let reg = ConstructorRegistry::default();
        let target = MatchTarget {
            tyname: "D",
            case_name: &c,
            scrut: &x,
        };
        let inconclusive: [AuxiliaryEntailment; 3] = [
            |_, _, _, _, _| Verdict::Unknown {
                reason: "injected timeout".into(),
            },
            |_, _, _, _, _| Verdict::Unsupported {
                reason: "injected projection failure".into(),
            },
            |_, _, _, _, _| Verdict::Invalid {
                model: None,
                bindings: vec![],
            },
        ];
        for prove in inconclusive {
            for (h, valid) in [(&good, true), (&bad, false)] {
                let mut fresh = FreshCounter::default();
                let mut checker = Checker::new(&mut fresh, &reg);
                checker.auxiliary_entailment = Some((prove, 1000));
                let vc = check_branch(&mut checker, &ctx, h, &case, target, 0).unwrap();
                assert_eq!(checker.auxiliary_results().len(), 1);
                assert!(!checker.auxiliary_results()[0].proved());
                // Both the field refinement and constructor identity really
                // occur in the clause. Only the valid body verifies.
                let text = serde_json::to_string(&vc).unwrap();
                assert!(text.contains("D_cons") && text.contains("field"));
                let verdict = crate::entailment::entailment(&ctx, vc, &mut fresh, &reg, 1000);
                assert_eq!(verdict.proved(), valid, "{verdict:?}");
                if !valid {
                    assert!(matches!(verdict, Verdict::Invalid { .. }));
                }
            }
        }
        let mut fresh = FreshCounter::default();
        let mut checker = Checker::new(&mut fresh, &reg);
        checker.auxiliary_entailment = Some((|_, _, _, _, _| Verdict::Valid, 1000));
        assert!(
            matches!(check_branch(&mut checker,&ctx,&bad,&case,target,0),Err(CheckError::UnreachablePattern(l)) if l==loc)
        );
    }
}
