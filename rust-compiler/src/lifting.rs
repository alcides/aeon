//! Core-to-surface conversion for imported signatures and resugaring.
use crate::{
    ast::{
        Liquid, LiquidNode, Literal, Predicate, Term, TermNode, Type, TypeNode, default_location,
    },
    surface_ast::*,
};
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize)]
pub enum LiftError {
    AssertionError,
    ValueError,
    DeferredNativeArray,
}
type Result<T> = std::result::Result<T, LiftError>;
fn literal_type(l: &Literal) -> &'static str {
    match l {
        Literal::Unit => "Unit",
        Literal::Bool(_) => "Bool",
        Literal::Int(_) => "Int",
        Literal::Float(_) => "Float",
        Literal::String(_) => "String",
    }
}
pub fn lift_liquid(l: &Liquid) -> Result<STerm> {
    let loc = l.loc.as_ref().ok_or(LiftError::AssertionError)?.clone();
    match &*l.node {
        LiquidNode::Literal { literal } => {
            Ok(STerm::literal(literal.clone(), literal_type(literal), loc))
        }
        LiquidNode::Var { name } => Ok(STerm::var(name.clone(), loc)),
        LiquidNode::App { fun, args } => {
            let mut term = STerm::var(fun.clone(), loc.clone());
            for arg in args {
                term = STerm::app(term, lift_liquid(arg)?, loc.clone());
            }
            Ok(term)
        }
        _ => Err(LiftError::AssertionError),
    }
}
/// Source contains_horn iterates a stack in reverse argument order, rejects
/// unknown shapes, and short-circuits on a Horn application.
pub fn contains_horn(l: &Liquid) -> Result<bool> {
    let mut pending = vec![l];
    let mut seen = std::collections::HashSet::new();
    while let Some(l) = pending.pop() {
        if !seen.insert(std::sync::Arc::as_ptr(&l.node)) {
            continue;
        }
        match &*l.node {
            LiquidNode::Horn { .. } => return Ok(true),
            LiquidNode::App { args, .. } => pending.extend(args),
            LiquidNode::Var { .. } | LiquidNode::Literal { .. } => (),
            _ => return Err(LiftError::AssertionError),
        }
    }
    Ok(false)
}
/// Equivalent to predicate_to_term followed by lift: the reference conversion
/// synthesizes locations rather than forwarding the underlying liquid spans.
pub fn lift_predicate(p: &Predicate) -> Result<STerm> {
    fn convert(l: &Liquid) -> Result<STerm> {
        use LiquidNode::*;
        match &*l.node {
            Literal { literal } => Ok(STerm::literal(
                literal.clone(),
                literal_type(literal),
                default_location(),
            )),
            Var { name } => Ok(STerm::var(name.clone(), default_location())),
            App { fun, args } if fun.pretty() == "ite" && args.len() == 3 => {
                Ok(STerm::synthetic(STermNode::SIf {
                    cond: convert(&args[0])?,
                    then: convert(&args[1])?,
                    otherwise: convert(&args[2])?,
                }))
            }
            App { fun, args } => {
                let mut out = STerm::var(fun.clone(), default_location());
                for a in args {
                    out = STerm::app(out, convert(a)?, default_location());
                }
                Ok(out)
            }
            _ => Err(LiftError::ValueError),
        }
    }
    if p.implicit
        && let LiquidNode::Var { name } = &*p.body.node
    {
        return Ok(STerm::synthetic(STermNode::SImplicitRefinementHole {
            name: name.clone(),
        }));
    }
    let mut body = convert(&p.body)?;
    for var_name in p.parameters.iter().rev() {
        body = STerm::synthetic(STermNode::SAbstraction {
            var_name: var_name.clone(),
            body,
        });
    }
    Ok(body)
}
pub fn lift_type(t: &Type) -> Result<SType> {
    let node = match &*t.node {
        TypeNode::Top => return Ok(SType::builtin("Top")),
        TypeNode::Var { name } => STypeNode::STypeVar { name: name.clone() },
        TypeNode::Constructor {
            name,
            args,
            refinements,
        } => {
            let mut has_horn = false;
            for p in refinements {
                if contains_horn(&p.body)? {
                    has_horn = true;
                    break;
                }
            }
            STypeNode::STypeConstructor {
                name: name.clone(),
                args: args.iter().map(lift_type).collect::<Result<_>>()?,
                refinements: if has_horn {
                    vec![]
                } else {
                    refinements
                        .iter()
                        .map(lift_predicate)
                        .collect::<Result<_>>()?
                },
            }
        }
        TypeNode::Abstraction {
            var_name,
            var_type,
            result,
            multiplicity,
        } => STypeNode::SAbstractionType {
            var_name: var_name.clone(),
            var_type: lift_type(var_type)?,
            ty: lift_type(result)?,
            multiplicity: *multiplicity,
            is_instance: false,
        },
        TypeNode::Refined {
            name,
            base,
            refinement,
        } => {
            if matches!(*refinement.node, LiquidNode::Horn { .. }) {
                return lift_type(base);
            }
            STypeNode::SRefinedType {
                name: name.clone(),
                ty: lift_type(base)?,
                refinement: lift_liquid(refinement)?,
            }
        }
        TypeNode::Polymorphism { name, kind, body } => STypeNode::STypePolymorphism {
            name: name.clone(),
            kind: kind.clone(),
            body: lift_type(body)?,
        },
        TypeNode::RefinementPolymorphism { name, sort, body } => {
            STypeNode::SRefinementPolymorphism {
                name: name.clone(),
                sort: lift_type(sort)?,
                body: lift_type(body)?,
            }
        }
        TypeNode::Existential { .. } => return Err(LiftError::AssertionError),
    };
    Ok(SType::new(node, t.loc.clone()))
}
pub fn lift(t: &Term) -> Result<STerm> {
    use STermNode::*;
    let node = match &*t.node {
        TermNode::Literal { literal, ty } => SLiteral {
            value: literal.scalar().ok_or(LiftError::DeferredNativeArray)?,
            ty: lift_type(ty)?,
        },
        TermNode::Var { name } => SVar { name: name.clone() },
        TermNode::Annotation { expr, ty } => SAnnotation {
            expr: lift(expr)?,
            ty: lift_type(ty)?,
        },
        TermNode::Hole { name } => SHole { name: name.clone() },
        TermNode::ImplicitRefinementHole { name } => SImplicitRefinementHole { name: name.clone() },
        TermNode::Application { fun, arg } => SApplication {
            fun: lift(fun)?,
            arg: lift(arg)?,
        },
        TermNode::Abstraction { var_name, body } => SAbstraction {
            var_name: var_name.clone(),
            body: lift(body)?,
        },
        TermNode::Let {
            var_name,
            var_value,
            body,
            multiplicity,
        } => SLet {
            var_name: var_name.clone(),
            var_value: Some(lift(var_value)?),
            body: lift(body)?,
            multiplicity: *multiplicity,
        },
        TermNode::Rec {
            var_name,
            var_type,
            var_value,
            body,
            decreasing_by,
            multiplicity,
            ..
        } => SRec {
            var_name: var_name.clone(),
            var_type: lift_type(var_type)?,
            var_value: lift(var_value)?,
            body: lift(body)?,
            decreasing_by: decreasing_by.iter().map(lift).collect::<Result<_>>()?,
            multiplicity: *multiplicity,
            mutual_group_id: None,
            companions: vec![],
        },
        TermNode::If {
            cond,
            then,
            otherwise,
        } => SIf {
            cond: lift(cond)?,
            then: lift(then)?,
            otherwise: lift(otherwise)?,
        },
        TermNode::TypeAbstraction { name, kind, body } => STypeAbstraction {
            name: name.clone(),
            kind: kind.clone(),
            body: lift(body)?,
        },
        TermNode::RefinementAbstraction { name, sort, body } => SRefinementAbstraction {
            name: name.clone(),
            sort: lift_type(sort)?,
            body: lift(body)?,
        },
        TermNode::TypeApplication { body, ty } => STypeApplication {
            body: lift(body)?,
            ty: lift_type(ty)?,
        },
        TermNode::RefinementApplication { body, refinement } => SRefinementApplication {
            body: lift(body)?,
            refinement: lift(refinement)?,
        },
    };
    Ok(STerm::new(node, t.loc.clone()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::name::Name;
    #[test]
    fn horn_only_refinement_is_not_exposed_in_lifted_signature() {
        let base = Type::builtin("Int");
        let h = Liquid::new(
            LiquidNode::Horn {
                name: Name::unresolved("k"),
                argtypes: vec![],
            },
            Some(default_location()),
        );
        let t = Type::new(
            TypeNode::Refined {
                name: Name::unresolved("v"),
                base: base.clone(),
                refinement: h.clone(),
            },
            default_location(),
        );
        assert_eq!(lift_type(&t).unwrap(), SType::builtin("Int"));
        let container = Type::new(
            TypeNode::Constructor {
                name: Name::unresolved("C"),
                args: vec![base],
                refinements: vec![Predicate {
                    parameters: vec![],
                    body: h,
                    implicit: false,
                }],
            },
            default_location(),
        );
        let result = lift_type(&container).unwrap();
        assert!(
            matches!(&*result.node,STypeNode::STypeConstructor{refinements,..} if refinements.is_empty())
        );
    }
    #[test]
    fn predicate_ite_lifts_to_conditional_not_application() {
        let p = Predicate {
            parameters: vec![],
            body: Liquid::new(
                LiquidNode::App {
                    fun: Name::unresolved("ite"),
                    args: vec![
                        Liquid::literal(Literal::Bool(true)),
                        Liquid::literal(Literal::Bool(false)),
                        Liquid::literal(Literal::Bool(true)),
                    ],
                },
                Some(default_location()),
            ),
            implicit: false,
        };
        assert!(matches!(
            *lift_predicate(&p).unwrap().node,
            STermNode::SIf { .. }
        ));
    }
}
