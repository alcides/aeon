//! Project a lexical typing context into a scoped logical obligation.
//! This is not a validity result. The solver must still check the complete
//! resulting constraint, with qualifier extraction and Horn solving.
use crate::{
    ast::{Liquid, TypeNode},
    bindings::BinderData,
    core_check::op,
    core_typing::{Result, TypingContext, TypingError, abstraction},
    inductives::ConstructorRegistry,
    name::{FreshCounter, Name},
    subtyping::{implication_constraint, is_first_order_function, lower_constraint_type},
    vcs::{Constraint, ConstraintNode},
};
pub fn entailment_context(
    ctx: &TypingContext,
    mut goal: Constraint,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
) -> Result<Constraint> {
    fn declare(
        name: Name,
        ty: crate::ast::Type,
        seq: Constraint,
        is_refinement: bool,
    ) -> Constraint {
        Constraint::new(ConstraintNode::Uninterpreted {
            name,
            ty,
            seq,
            is_refinement,
        })
    }
    for entry in ctx.scope.entries().into_iter().rev() {
        let name = entry.name().value();
        goal = match entry.data() {
            BinderData::Refinement(sort) => {
                if !matches!(*sort.node, TypeNode::Abstraction { .. }) {
                    return Err(TypingError::Assertion);
                }
                declare(name, sort, goal, true)
            }
            BinderData::Variable(t) => match &*t.node {
                TypeNode::Abstraction {
                    var_name,
                    var_type,
                    result,
                    ..
                } => {
                    let sig = abstraction(var_name.clone(), var_type.clone(), result.clone());
                    if (name.id() == &0.into() && op(name.pretty()))
                        || !is_first_order_function(&sig)?
                    {
                        goal
                    } else {
                        declare(name, sig, goal, false)
                    }
                }
                TypeNode::Polymorphism { .. }
                | TypeNode::RefinementPolymorphism { .. }
                | TypeNode::Top => goal,
                _ => {
                    let (binder, base, pred) = t.extract_parts(fresh)?;
                    if !matches!(
                        *base.node,
                        TypeNode::Constructor { .. } | TypeNode::Var { .. }
                    ) {
                        return Err(TypingError::Assertion);
                    }
                    Constraint::new(ConstraintNode::Implication {
                        pred: pred.substitute(&Liquid::variable(name.clone()), &binder)?,
                        name,
                        base,
                        seq: goal,
                        loc: None,
                    })
                }
            },
            BinderData::Uninterpreted(t) => {
                let sig = lower_constraint_type(&t, true)?;
                if matches!(*sig.node, TypeNode::Abstraction { .. }) {
                    declare(name, sig, goal, false)
                } else {
                    goal
                }
            }
            BinderData::Reflected { ty, params, body } => {
                let params: Vec<_> = params.iter().map(|n| n.value()).collect();
                implication_constraint(
                    name,
                    &ty,
                    goal,
                    None,
                    Some((&params, &body)),
                    true,
                    registry,
                )?
            }
            BinderData::TypeVariable(_) | BinderData::TypeConstructor { .. } => goal,
        };
    }
    Ok(goal)
}

/// Genuine native entailment with the same lexical projection and one
/// whole-constraint Horn assignment. Failure is explicit, never a proof.
pub fn entailment(
    ctx: &TypingContext,
    goal: Constraint,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> crate::smt_solver::Verdict {
    match entailment_context(ctx, goal, fresh, registry) {
        Ok(vc) => crate::horn_solver::solve(&vc, Some(ctx), None, fresh, registry, timeout_ms).1,
        Err(e) => crate::smt_solver::Verdict::Unsupported {
            reason: format!("{e:?}"),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ast::{Type, default_location},
        bindings::BinderData,
        core_typing::abstraction,
        multiplicity::Multiplicity,
    };
    #[test]
    fn projection_keeps_exact_variables_and_first_order_contracts() {
        let a = Name::new("x", 1);
        let b = Name::new("x", 2);
        let f = Name::new("f", 3);
        let p = Name::new("p", 4);
        let i = Type::builtin("Int");
        let bty = Type::builtin("Bool");
        let sig = Type::new(
            TypeNode::Abstraction {
                var_name: a.clone(),
                var_type: i.clone(),
                result: i.clone(),
                multiplicity: Multiplicity::One,
            },
            default_location(),
        );
        let ctx = TypingContext::new(vec![])
            .with_var(a.clone(), i.clone())
            .with_var(b.clone(), Type::new(TypeNode::Top, default_location()))
            .with_var(f.clone(), sig)
            .with_binding(
                p.clone(),
                BinderData::Refinement(abstraction(b.clone(), i, bty)),
            );
        let mut fresh = FreshCounter::default();
        let scoped = entailment_context(
            &ctx,
            Constraint::truth(false),
            &mut fresh,
            &ConstructorRegistry::default(),
        )
        .unwrap();
        let ConstraintNode::Implication { name, seq, .. } = &*scoped.0 else {
            panic!("missing variable")
        };
        assert_eq!(name, &a);
        let ConstraintNode::Uninterpreted {
            name,
            ty,
            seq,
            is_refinement,
        } = &*seq.0
        else {
            panic!("missing function")
        };
        assert_eq!(name, &f);
        assert!(!is_refinement);
        assert!(matches!(
            &*ty.node,
            TypeNode::Abstraction {
                multiplicity: Multiplicity::Omega,
                ..
            }
        ));
        assert!(
            matches!(&*seq.0,ConstraintNode::Uninterpreted{name,is_refinement:true,..} if name==&p)
        );
    }
    #[test]
    fn projection_failure_is_an_explicit_nonproof() {
        let ctx = TypingContext::new(vec![]).with_binding(
            Name::new("bad_predicate", 82),
            BinderData::Refinement(Type::builtin("Bool")),
        );
        let verdict = entailment(
            &ctx,
            Constraint::truth(true),
            &mut FreshCounter::default(),
            &ConstructorRegistry::default(),
            1000,
        );
        assert!(matches!(
            verdict,
            crate::smt_solver::Verdict::Unsupported { .. }
        ));
    }
}
