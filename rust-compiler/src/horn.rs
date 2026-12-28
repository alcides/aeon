//! Fresh logical unknowns and occurrence queries. Solving remains a separate
//! obligation; no query here establishes satisfiability or validity.
use crate::{
    ast::{Liquid, LiquidNode, Predicate, Type, TypeNode, default_location},
    core_typing::{Result, TypingContext, TypingError},
    liquid_typing::liquid_admissible,
    name::{FreshCounter, Name},
    vcs::{Constraint, ConstraintNode},
    well_formed::predicate_domains,
};
use std::collections::HashSet;
use std::sync::Arc;

pub fn fresh(ctx: &TypingContext, ty: &Type, counter: &mut FreshCounter) -> Result<Type> {
    fresh_at(ctx, ty, counter, 0)
}
fn fresh_at(
    ctx: &TypingContext,
    ty: &Type,
    counter: &mut FreshCounter,
    depth: usize,
) -> Result<Type> {
    if depth > 512 {
        return Err(TypingError::ResourceLimit);
    }
    let mut rec = |t: &Type| fresh_at(ctx, t, counter, depth + 1);
    let node = match &*ty.node {
        TypeNode::Refined {
            base, refinement, ..
        } if matches!(*refinement.node, LiquidNode::Horn { .. }) => {
            let name = Name::new("√", counter.fresh());
            let hole = Name::new("hole", counter.fresh());
            let argtypes = ctx
                .vars()
                .into_iter()
                .chain([(name.clone(), base.clone())])
                .filter_map(|(n, t)| liquid_admissible(&t).map(|s| (Liquid::variable(n), s)))
                .collect();
            TypeNode::Refined {
                name,
                base: base.clone(),
                refinement: Liquid::new(
                    LiquidNode::Horn {
                        name: hole,
                        argtypes,
                    },
                    Some(default_location()),
                ),
            }
        }
        TypeNode::Refined { .. } | TypeNode::Top | TypeNode::Var { .. } => return Ok(ty.clone()),
        TypeNode::Abstraction {
            var_name,
            var_type,
            result,
            multiplicity,
        } => TypeNode::Abstraction {
            var_name: var_name.clone(),
            var_type: rec(var_type)?,
            result: fresh_at(
                &ctx.with_var(var_name.clone(), var_type.clone()),
                result,
                counter,
                depth + 1,
            )?,
            multiplicity: *multiplicity,
        },
        TypeNode::Polymorphism { name, kind, body } => TypeNode::Polymorphism {
            name: name.clone(),
            kind: kind.clone(),
            body: rec(body)?,
        },
        TypeNode::RefinementPolymorphism { name, sort, body } => TypeNode::RefinementPolymorphism {
            name: name.clone(),
            sort: rec(sort)?,
            body: rec(body)?,
        },
        TypeNode::Constructor {
            name,
            args,
            refinements,
        } => {
            let args = args.iter().map(&mut rec).collect::<Result<_>>()?;
            let result = Type::new(
                TypeNode::Constructor {
                    name: name.clone(),
                    args,
                    refinements: vec![],
                },
                default_location(),
            );
            let sorts = ctx.datatype_predicate_sorts(&result)?;
            let mut predicates = Vec::with_capacity(refinements.len());
            for (i, p) in refinements.iter().enumerate() {
                if !p.implicit {
                    predicates.push(p.clone());
                    continue;
                }
                let sort = sorts.get(i).ok_or_else(|| {
                    TypingError::Value("Unknown datatype predicate parameter".into())
                })?;
                let domains = predicate_domains(sort)
                    .iter()
                    .map(|d| {
                        liquid_admissible(d).ok_or_else(|| {
                            TypingError::Value("Higher-order datatype predicate domain".into())
                        })
                    })
                    .collect::<Result<Vec<_>>>()?;
                let parameters: Vec<_> = domains
                    .iter()
                    .map(|_| Name::new("predicate_arg", counter.fresh()))
                    .collect();
                let argtypes = parameters
                    .iter()
                    .cloned()
                    .map(Liquid::variable)
                    .zip(domains)
                    .collect();
                predicates.push(Predicate {
                    parameters,
                    body: Liquid::new(
                        LiquidNode::Horn {
                            name: Name::new("datatype_predicate", counter.fresh()),
                            argtypes,
                        },
                        Some(default_location()),
                    ),
                    implicit: false,
                });
            }
            let TypeNode::Constructor { args, .. } = &*result.node else {
                unreachable!()
            };
            return Ok(Type::new(
                TypeNode::Constructor {
                    name: name.clone(),
                    args: args.clone(),
                    refinements: predicates,
                },
                ty.loc.clone(),
            ));
        }
        TypeNode::Existential { binders, body } => {
            let mut scope = None;
            let mut new = Vec::with_capacity(binders.len());
            for (n, t) in binders {
                let local = scope.as_ref().unwrap_or(ctx);
                let ft = fresh_at(local, t, counter, depth + 1)?;
                scope = Some(local.with_var(n.clone(), ft.clone()));
                new.push((n.clone(), ft));
            }
            TypeNode::Existential {
                binders: new,
                body: fresh_at(scope.as_ref().unwrap_or(ctx), body, counter, depth + 1)?,
            }
        }
    };
    Ok(Type::new(node, default_location()))
}
/// The occurrence list stops at a Horn application, including nested slots.
pub fn obtain_holes(l: &Liquid) -> Result<Vec<Liquid>> {
    let mut pending = vec![l];
    let mut holes = vec![];
    while let Some(l) = pending.pop() {
        match &*l.node {
            LiquidNode::Horn { .. } => holes.push(l.clone()),
            LiquidNode::App { args, .. } => pending.extend(args.iter().rev()),
            LiquidNode::Literal { .. } | LiquidNode::Var { .. } => {}
            _ => return Err(TypingError::Assertion),
        }
        if holes.len() + pending.len() > 1_000_000 {
            return Err(TypingError::ResourceLimit);
        }
    }
    Ok(holes)
}
pub fn contains_horn(l: &Liquid) -> Result<bool> {
    let mut pending = vec![l];
    let mut seen = HashSet::new();
    while let Some(l) = pending.pop() {
        if !seen.insert(Arc::as_ptr(&l.node)) {
            continue;
        }
        match &*l.node {
            LiquidNode::Horn { .. } => return Ok(true),
            LiquidNode::App { args, .. } => pending.extend(args),
            LiquidNode::Literal { .. } | LiquidNode::Var { .. } => {}
            _ => return Err(TypingError::Assertion),
        }
    }
    Ok(false)
}
pub fn obtain_holes_constraint(c: &Constraint) -> Result<Vec<Liquid>> {
    let mut pending = vec![c];
    let mut holes = vec![];
    while let Some(c) = pending.pop() {
        match &*c.0 {
            ConstraintNode::Liquid { expr, .. } => holes.extend(obtain_holes(expr)?),
            ConstraintNode::Conjunction { left, right, .. } => pending.extend([right, left]),
            ConstraintNode::Implication { pred, seq, .. } => {
                holes.extend(obtain_holes(pred)?);
                pending.push(seq);
            }
            ConstraintNode::Uninterpreted { seq, .. } | ConstraintNode::Reflected { seq, .. } => {
                pending.push(seq)
            }
            _ => return Err(TypingError::Assertion),
        }
        if holes.len() + pending.len() > 1_000_000 {
            return Err(TypingError::ResourceLimit);
        }
    }
    Ok(holes)
}
pub fn contains_horn_constraint(c: &Constraint) -> Result<bool> {
    let mut pending = vec![c];
    let mut seen = HashSet::new();
    while let Some(c) = pending.pop() {
        if !seen.insert(Arc::as_ptr(&c.0)) {
            continue;
        }
        match &*c.0 {
            ConstraintNode::Liquid { expr, .. } => {
                if contains_horn(expr)? {
                    return Ok(true);
                }
            }
            ConstraintNode::Conjunction { left, right, .. } => pending.extend([right, left]),
            ConstraintNode::Implication { pred, seq, .. } => {
                if contains_horn(pred)? {
                    return Ok(true);
                }
                pending.push(seq);
            }
            ConstraintNode::Uninterpreted { seq, .. } => pending.push(seq),
            ConstraintNode::Reflected { body, seq, .. } => {
                if contains_horn(body)? {
                    return Ok(true);
                }
                pending.push(seq);
            }
            _ => return Err(TypingError::Assertion),
        }
    }
    Ok(false)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ast::Literal,
        core_typing::{abstraction, app},
    };
    #[test]
    fn fresh_uses_ordered_context_and_fresh_value_slot() {
        let i = Type::builtin("Int");
        let x = Name::new("x", 7);
        let y = Name::new("y", 8);
        let ctx = TypingContext::new(vec![])
            .with_var(x.clone(), i.clone())
            .with_var(y, abstraction(Name::new("arg", 9), i.clone(), i.clone()));
        let ty = Type::new(
            TypeNode::Refined {
                name: x.clone(),
                base: i.clone(),
                refinement: Liquid::new(
                    LiquidNode::Horn {
                        name: Name::new("old", 7),
                        argtypes: vec![],
                    },
                    Some(default_location()),
                ),
            },
            default_location(),
        );
        let mut counter = FreshCounter::default();
        let out = fresh(&ctx, &ty, &mut counter).unwrap();
        let TypeNode::Refined {
            name, refinement, ..
        } = &*out.node
        else {
            panic!()
        };
        assert_eq!(name, &Name::new("√", 1));
        let LiquidNode::Horn { name, argtypes } = &*refinement.node else {
            panic!()
        };
        assert_eq!(name, &Name::new("hole", 2));
        assert_eq!(
            argtypes,
            &vec![
                (Liquid::variable(x), i.clone()),
                (Liquid::variable(Name::new("√", 1)), i)
            ]
        );
    }
    #[test]
    fn reflected_body_contains_horn_but_is_not_obtained_from_vc() {
        let hole = Liquid::new(
            LiquidNode::Horn {
                name: Name::new("h", 3),
                argtypes: vec![],
            },
            Some(default_location()),
        );
        let c = Constraint::new(ConstraintNode::Reflected {
            name: Name::new("f", 4),
            ty: Type::builtin("Int"),
            params: vec![],
            body: hole.clone(),
            seq: Constraint::truth(true),
        });
        assert!(contains_horn_constraint(&c).unwrap());
        assert!(obtain_holes_constraint(&c).unwrap().is_empty());
        let l = app(
            Name::new("&&", 0),
            vec![
                hole.clone(),
                hole.clone(),
                Liquid::literal(Literal::Bool(true)),
            ],
        );
        assert_eq!(obtain_holes(&l).unwrap(), vec![hole.clone(), hole]);
    }
}
