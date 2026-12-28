//! Substitute a logical value through dependent core types. Unlike the
//! type-variable substituter, this follows value/refinement binders.
use crate::{
    ast::{Liquid, Term, TermNode, Type, TypeNode},
    core_liquid::{self, CoreLiquidError},
    core_typing::{Result, TypingError},
    inductives::ConstructorRegistry,
    name::{FreshCounter, Name},
};

impl From<CoreLiquidError> for TypingError {
    fn from(e: CoreLiquidError) -> Self {
        match e {
            CoreLiquidError::Assertion => Self::Assertion,
            CoreLiquidError::UnableToLiquefy => Self::UnableToLiquefy,
            CoreLiquidError::ValueError(msg) => Self::Value(msg),
            CoreLiquidError::ResourceLimit => Self::ResourceLimit,
        }
    }
}
/// Source term substitution differs from the direct liquid variant at a
/// matching refinement forall: its sort is outside the binder.
pub fn substitution_in_type(
    t: &Type,
    replacement: &Term,
    target: &Name,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
) -> Result<Type> {
    let Some(value) = core_liquid::liquefy(replacement, registry)? else {
        return Ok(t.clone());
    };
    substitute(t, &value, target, true, fresh, 0)
}
pub fn substitution_liquid_in_type(
    t: &Type,
    replacement: &Liquid,
    target: &Name,
    fresh: &mut FreshCounter,
) -> Result<Type> {
    substitute(t, replacement, target, false, fresh, 0)
}
fn substitute(
    t: &Type,
    replacement: &Liquid,
    target: &Name,
    from_term: bool,
    fresh: &mut FreshCounter,
    depth: usize,
) -> Result<Type> {
    if depth > 512 {
        return Err(TypingError::ResourceLimit);
    }
    let mut rec = |t: &Type| substitute(t, replacement, target, from_term, fresh, depth + 1);
    let node = match &*t.node {
        TypeNode::Top | TypeNode::Var { .. } => return Ok(t.clone()),
        TypeNode::Abstraction {
            var_name,
            var_type,
            result,
            multiplicity,
        } => {
            if var_name == target {
                return Ok(t.clone());
            }
            TypeNode::Abstraction {
                var_name: var_name.clone(),
                var_type: rec(var_type)?,
                result: rec(result)?,
                multiplicity: *multiplicity,
            }
        }
        TypeNode::Refined {
            name,
            base,
            refinement,
        } => {
            let base = rec(base)?;
            if !base.is_base() {
                return Err(TypingError::Assertion);
            }
            TypeNode::Refined {
                name: name.clone(),
                base,
                refinement: if name == target {
                    refinement.clone()
                } else {
                    refinement.substitute(replacement, target)?
                },
            }
        }
        TypeNode::Polymorphism { name, kind, body } => TypeNode::Polymorphism {
            name: name.clone(),
            kind: kind.clone(),
            body: rec(body)?,
        },
        TypeNode::RefinementPolymorphism { name, sort, body } => {
            if !from_term && name == target {
                return Ok(t.clone());
            }
            TypeNode::RefinementPolymorphism {
                name: name.clone(),
                sort: rec(sort)?,
                body: if name == target {
                    body.clone()
                } else {
                    rec(body)?
                },
            }
        }
        TypeNode::Constructor {
            name,
            args,
            refinements,
        } => {
            let args = args.iter().map(&mut rec).collect::<Result<_>>()?;
            let refinements = refinements
                .iter()
                .map(|p| p.substitute(replacement, target, fresh).map_err(Into::into))
                .collect::<Result<_>>()?;
            TypeNode::Constructor {
                name: name.clone(),
                args,
                refinements,
            }
        }
        TypeNode::Existential { binders, body } => {
            let mut shadowed = false;
            let mut next = Vec::with_capacity(binders.len());
            for (name, ty) in binders {
                next.push((name.clone(), if shadowed { ty.clone() } else { rec(ty)? }));
                if name == target {
                    shadowed = true;
                }
            }
            TypeNode::Existential {
                binders: next,
                body: if shadowed { body.clone() } else { rec(body)? },
            }
        }
    };
    Ok(Type::new(node, t.loc.clone()))
}

/// Substitute only the logical values in embedded core types. Ordinary
/// value binders do not shadow this operation in the source; only an
/// explicit matching refinement abstraction shadows its body.
pub fn substitution_liquid_in_term(
    t: &Term,
    replacement: &Liquid,
    target: &Name,
    fresh: &mut FreshCounter,
) -> Result<Term> {
    substitute_term_at(t, replacement, target, fresh, 0)
}
fn substitute_term_at(
    t: &Term,
    replacement: &Liquid,
    target: &Name,
    fresh: &mut FreshCounter,
    depth: usize,
) -> Result<Term> {
    if depth > 512 {
        return Err(TypingError::ResourceLimit);
    }
    let mut rec = |t: &Term| substitute_term_at(t, replacement, target, fresh, depth + 1);
    let node = match &*t.node {
        TermNode::Var { .. } | TermNode::Hole { .. } | TermNode::ImplicitRefinementHole { .. } => {
            return Ok(t.clone());
        }
        TermNode::Literal { literal, ty } => TermNode::Literal {
            literal: literal.clone(),
            ty: substitution_liquid_in_type(ty, replacement, target, fresh)?,
        },
        TermNode::Application { fun, arg } => TermNode::Application {
            fun: rec(fun)?,
            arg: rec(arg)?,
        },
        TermNode::Abstraction { var_name, body } => TermNode::Abstraction {
            var_name: var_name.clone(),
            body: rec(body)?,
        },
        TermNode::Let {
            var_name,
            var_value,
            body,
            multiplicity,
        } => TermNode::Let {
            var_name: var_name.clone(),
            var_value: rec(var_value)?,
            body: rec(body)?,
            multiplicity: *multiplicity,
        },
        TermNode::Rec {
            var_name,
            var_type,
            var_value,
            body,
            decreasing_by,
            multiplicity,
            mutual_group_id,
            companions,
        } => {
            let var_type = substitution_liquid_in_type(var_type, replacement, target, fresh)?;
            TermNode::Rec {
                var_name: var_name.clone(),
                var_type,
                var_value: substitute_term_at(var_value, replacement, target, fresh, depth + 1)?,
                body: substitute_term_at(body, replacement, target, fresh, depth + 1)?,
                decreasing_by: decreasing_by.clone(),
                multiplicity: *multiplicity,
                mutual_group_id: mutual_group_id.clone(),
                companions: companions.clone(),
            }
        }
        TermNode::Annotation { expr, ty } => {
            let ty = substitution_liquid_in_type(ty, replacement, target, fresh)?;
            TermNode::Annotation {
                expr: substitute_term_at(expr, replacement, target, fresh, depth + 1)?,
                ty,
            }
        }
        TermNode::If {
            cond,
            then,
            otherwise,
        } => TermNode::If {
            cond: rec(cond)?,
            then: rec(then)?,
            otherwise: rec(otherwise)?,
        },
        TermNode::TypeAbstraction { name, kind, body } => TermNode::TypeAbstraction {
            name: name.clone(),
            kind: kind.clone(),
            body: rec(body)?,
        },
        TermNode::RefinementAbstraction { name, sort, body } => {
            let sort = substitution_liquid_in_type(sort, replacement, target, fresh)?;
            TermNode::RefinementAbstraction {
                name: name.clone(),
                sort,
                body: if name == target {
                    body.clone()
                } else {
                    substitute_term_at(body, replacement, target, fresh, depth + 1)?
                },
            }
        }
        TermNode::TypeApplication { body, ty } => {
            let ty = substitution_liquid_in_type(ty, replacement, target, fresh)?;
            TermNode::TypeApplication {
                body: substitute_term_at(body, replacement, target, fresh, depth + 1)?,
                ty,
            }
        }
        TermNode::RefinementApplication { body, refinement } => TermNode::RefinementApplication {
            body: rec(body)?,
            refinement: rec(refinement)?,
        },
    };
    Ok(Term::new(node, t.loc.clone()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ast::{Predicate, default_location},
        core_typing::var,
    };
    #[test]
    fn matching_refinement_forall_sort_scope_differs_between_source_operations() {
        let p = Name::new("p", 1);
        let x = Name::new("x", 2);
        let i = Type::builtin("Int");
        let inner = Type::new(
            TypeNode::Refined {
                name: x.clone(),
                base: i,
                refinement: Liquid::variable(p.clone()),
            },
            default_location(),
        );
        let t = Type::new(
            TypeNode::RefinementPolymorphism {
                name: p.clone(),
                sort: inner.clone(),
                body: inner,
            },
            default_location(),
        );
        let mut fresh = FreshCounter::default();
        let y = Name::new("y", 3);
        let rep = Liquid::variable(y.clone());
        assert_eq!(
            substitution_liquid_in_type(&t, &rep, &p, &mut fresh).unwrap(),
            t
        );
        let term = Term::new(TermNode::Var { name: y }, default_location());
        let actual =
            substitution_in_type(&t, &term, &p, &mut fresh, &ConstructorRegistry::default())
                .unwrap();
        let TypeNode::RefinementPolymorphism { sort, body, .. } = &*actual.node else {
            panic!("expected forall")
        };
        let TypeNode::Refined { refinement, .. } = &*sort.node else {
            panic!("expected refinement")
        };
        assert_eq!(*refinement, rep);
        assert_ne!(sort, body);
    }
    #[test]
    fn predicate_substitution_renames_captured_parameter() {
        let x = Name::new("x", 10);
        let y = Name::new("y", 11);
        let t = Type::new(
            TypeNode::Constructor {
                name: Name::new("Box", 1),
                args: vec![var(Name::new("a", 3))],
                refinements: vec![Predicate {
                    parameters: vec![y.clone()],
                    body: Liquid::variable(x.clone()),
                    implicit: false,
                }],
            },
            default_location(),
        );
        let mut fresh = FreshCounter::default();
        let result =
            substitution_liquid_in_type(&t, &Liquid::variable(y.clone()), &x, &mut fresh).unwrap();
        let TypeNode::Constructor { refinements, .. } = &*result.node else {
            panic!("constructor")
        };
        assert_ne!(refinements[0].parameters[0], y);
        assert_eq!(refinements[0].body, Liquid::variable(y));
        assert_eq!(fresh.count().to_string(), "1");
    }
}
