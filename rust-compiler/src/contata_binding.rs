//! Rebind Contata's actual version-space syntax to a checked lexical context.
//! Like the source adapter, this is a syntactic operation, not a proof.
//! All clients must still perform type/termination and specification checks.
use crate::{
    ast::{DecimalInt, Literal, Term, TermNode, Type, TypeNode, default_location},
    contata_version_space::{Body, BodyNode, DslType},
    core_typing::{TypingContext, TypingError, type_substitution},
    inductives::ConstructorRegistry,
    location::Location,
    name::{FreshCounter, Name},
    refinement_instantiation::{Instantiation, Replacement},
};
use std::collections::BTreeMap;

pub const OPERATORS: &[(&str, &[&str])] = &[
    ("+", &["+"]),
    ("-", &["-"]),
    ("==", &["=="]),
    ("<", &["<"]),
    ("<=", &["<="]),
    (">", &[">"]),
    (">=", &[">="]),
    ("isEmpty", &["isEmpty", "empty", "List_empty"]),
    ("head", &["head"]),
    ("tail", &["tail"]),
    ("nil", &["nil", "List_nil"]),
    ("cons", &["cons", "List_cons"]),
    ("append", &["append", "List_append"]),
];

fn origin(reason: &str) -> Location {
    Location::Synthesized {
        reason: reason.into(),
    }
}
fn var(name: &Name, loc: Location) -> Term {
    Term::new(TermNode::Var { name: name.clone() }, loc)
}
fn literal(literal: Literal, ty: &str) -> Term {
    Term::new(
        TermNode::Literal {
            literal: literal.into(),
            ty: Type::builtin(ty),
        },
        default_location(),
    )
}

pub fn param_type(ctx: &TypingContext, parameter: &Name) -> Option<Type> {
    ctx.vars()
        .into_iter()
        .find(|(n, _)| n == parameter)
        .map(|(_, ty)| ty)
}

fn base_shape(ty: &Type, depth: usize) -> Option<String> {
    if depth > 128 {
        return None;
    }
    match &*ty.node {
        TypeNode::Refined { base, .. } => base_shape(base, depth + 1),
        TypeNode::Var { name } => Some(name.pretty().into()),
        TypeNode::Constructor { name, args, .. } => {
            if args.is_empty() {
                Some(name.pretty().into())
            } else {
                let args = args
                    .iter()
                    .map(|t| base_shape(t, depth + 1))
                    .collect::<Option<Vec<_>>>()?;
                Some(format!("{}<{}>", name.pretty(), args.join(",")))
            }
        }
        // Non-base arguments cannot denote Int or Bool. Preserve the source
        // List<Int... prefix for constructor-shaped arguments only.
        _ => Some(String::new()),
    }
}
pub fn dsl_type(ty: Option<&Type>) -> Option<DslType> {
    match base_shape(ty?, 0)?.as_str() {
        "Int" => Some(DslType::Int),
        "Bool" => Some(DslType::Bool),
        key if key.starts_with("List<Int") => Some(DslType::List),
        _ => None,
    }
}

/// Source monomorphize(..., [Int], max_instantiations=4) has exactly one
/// branch per leading type quantifier. Refinement quantifiers use the
/// actual unary true predicate, not an implicit hole.
fn mono_head(
    name: &Name,
    ty: &Type,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
) -> Result<Term, TypingError> {
    let loc = origin("lta");
    let mut head = var(name, loc.clone());
    let mut ty = ty.clone();
    for _ in 0..128 {
        match &*ty.node {
            TypeNode::Polymorphism { name, body, .. } => {
                let concrete = Type::builtin("Int");
                ty = type_substitution(body, name, &concrete)?;
                head = Term::new(
                    TermNode::TypeApplication {
                        body: head,
                        ty: concrete,
                    },
                    loc.clone(),
                );
            }
            TypeNode::RefinementPolymorphism { name, body, .. } => {
                let predicate = Term::new(
                    TermNode::Abstraction {
                        var_name: Name::new("_lta_rho", fresh.fresh()),
                        body: Term::new(
                            TermNode::Literal {
                                literal: Literal::Bool(true).into(),
                                ty: Type::builtin("Bool"),
                            },
                            loc.clone(),
                        ),
                    },
                    loc.clone(),
                );
                let substituted = Instantiation {
                    target: name,
                    replacement: Replacement::Lambda(&predicate),
                    fresh,
                    registry,
                }
                .ty(body);
                // Source falls back to the original body on inlining errors.
                // Never disguise native resource exhaustion as a successful head.
                ty = match substituted {
                    Ok(t) => t,
                    Err(TypingError::ResourceLimit) => return Err(TypingError::ResourceLimit),
                    Err(_) => body.clone(),
                };
                head = Term::new(
                    TermNode::RefinementApplication {
                        body: head,
                        refinement: predicate,
                    },
                    loc.clone(),
                );
            }
            _ => return Ok(head),
        }
    }
    Err(TypingError::ResourceLimit)
}

pub fn operator_names(
    ctx: &TypingContext,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
) -> Result<BTreeMap<String, Term>, TypingError> {
    // The source uses ctx.vars(), not concrete_vars(); lexical last binding
    // of each textual name wins (including reflected/uninterpreted entries).
    let by_name = ctx
        .vars()
        .into_iter()
        .map(|(n, ty)| (n.pretty().to_owned(), (n, ty)))
        .collect::<BTreeMap<_, _>>();
    let mut operators = BTreeMap::new();
    for (dsl, aliases) in OPERATORS {
        for alias in *aliases {
            let Some((name, ty)) = by_name.get(*alias) else {
                continue;
            };
            let head = if matches!(
                &*ty.node,
                TypeNode::Polymorphism { .. } | TypeNode::RefinementPolymorphism { .. }
            ) {
                mono_head(name, ty, fresh, registry)?
            } else {
                var(name, default_location())
            };
            operators.insert((*dsl).into(), head);
            break;
        }
    }
    Ok(operators)
}

/// The parameter placeholder has priority over member names, which in turn
/// have priority over operator aliases. No new IDs for existing declarations.
pub fn to_core(
    candidate: &Body,
    parameter: &Name,
    members: &BTreeMap<String, Name>,
    operators: &BTreeMap<String, Term>,
) -> Option<Term> {
    let head = |name: &str| {
        if name == "x" {
            Some(var(parameter, default_location()))
        } else if let Some(member) = members.get(name) {
            Some(var(member, default_location()))
        } else {
            operators.get(name).cloned()
        }
    };
    let rec = |body: &Body| to_core(body, parameter, members, operators);
    let loc = origin("contata");
    match candidate.node() {
        BodyNode::Int(n) => Some(literal(Literal::Int(DecimalInt(n.clone())), "Int")),
        BodyNode::Bool(b) => Some(literal(Literal::Bool(*b), "Bool")),
        BodyNode::Var(name) => head(name),
        BodyNode::App(name, args) => {
            let mut term = head(name)?;
            for arg in args {
                term = Term::new(
                    TermNode::Application {
                        fun: term,
                        arg: rec(arg)?,
                    },
                    loc.clone(),
                );
            }
            Some(term)
        }
        BodyNode::If(c, t, e) => Some(Term::new(
            TermNode::If {
                cond: rec(c)?,
                then: rec(t)?,
                otherwise: rec(e)?,
            },
            loc,
        )),
    }
}

/// The source group adapter selects in the DSL first, then binds every
/// result using the first member's operator context. It does not retry when
/// a selected body cannot bind, nor claim that the full assignment is valid.
pub fn group_candidates(
    sites: &[crate::synthesis_problem::HoleSpec],
    metadata: &crate::decorators::Metadata,
    max_size: usize,
    timeout: std::time::Duration,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
) -> Result<Option<Vec<(Name, Term)>>, crate::contata_scalar_cata::CataError> {
    use crate::{
        contata_scalar_cata::{CataError, Example, synthesize_group},
        contata_version_space::{MemberSig, ScalarInput},
        decorators::GroundValue,
    };
    let scalar = |v: &GroundValue| match v {
        GroundValue::Scalar(Literal::Int(DecimalInt(n))) => Some(ScalarInput::Int(n.clone())),
        GroundValue::Scalar(Literal::Bool(b)) => Some(ScalarInput::Bool(*b)),
        _ => None,
    };
    if sites.len() > 32 {
        return Err(CataError::ResourceLimit);
    }
    let Some(first) = sites.first() else {
        return Ok(None);
    };
    let mut signatures = vec![];
    let mut examples = vec![];
    let mut params = vec![];
    let mut member_map = BTreeMap::new();
    for site in sites {
        let Some(meta) = metadata.get(&site.function) else {
            return Ok(None);
        };
        let Some(rows) = meta.io_examples.as_ref().filter(|rows| !rows.is_empty()) else {
            return Ok(None);
        };
        let Some([param]) = meta.io_params.as_deref() else {
            return Ok(None);
        };
        let Some(arg_type) = dsl_type(param_type(&site.ctx, param).as_ref()) else {
            return Ok(None);
        };
        let Some(ret_type) = dsl_type(Some(&site.ty)) else {
            return Ok(None);
        };
        if arg_type == DslType::List || ret_type == DslType::List {
            return Err(CataError::UnsupportedSignature);
        }
        let name = site.function.pretty().to_owned();
        if member_map
            .insert(name.clone(), site.function.clone())
            .is_some()
        {
            return Err(CataError::InvalidMembers);
        }
        params.push(param.clone());
        signatures.push(MemberSig {
            name: name.clone(),
            arg_type,
            ret_type,
        });
        if rows.len() > 4096usize.saturating_sub(examples.len()) {
            return Err(CataError::ResourceLimit);
        }
        for (args, out) in rows {
            let [arg] = args.as_slice() else {
                return Ok(None);
            };
            examples.push(Example {
                member: name.clone(),
                arg: scalar(arg).ok_or(CataError::UnsupportedSignature)?,
                out: scalar(out).ok_or(CataError::UnsupportedSignature)?,
            });
        }
    }
    let Some(result) = synthesize_group(
        &signatures,
        &examples,
        max_size,
        true,
        timeout,
        |_, _| true,
        |_, _| {},
    )?
    else {
        return Ok(None);
    };
    if result.bodies.len() != sites.len() {
        return Err(CataError::UnsupportedShape);
    }
    let operators = operator_names(&first.ctx, fresh, registry).map_err(|e| match e {
        TypingError::ResourceLimit => CataError::ResourceLimit,
        _ => CataError::UnsupportedShape,
    })?;
    Ok(sites
        .iter()
        .zip(params)
        .zip(result.bodies)
        .map(|((site, param), (name, body))| {
            if site.function.pretty() != name {
                return None;
            }
            Some((
                site.name.clone(),
                to_core(&body, &param, &member_map, &operators)?,
            ))
        })
        .collect::<Option<Vec<_>>>())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        contata_version_space::{MemberSig, SpaceOptions, VersionSpace},
        kind::Kind,
    };
    use std::time::Duration;

    #[test]
    fn exact_parameter_and_last_operator_binding() {
        let n = Name::new("x", 10);
        let shadow = Name::new("x", 11);
        let old = Name::new("+", 12);
        let current = Name::new("+", 13);
        let alpha = Name::new("a", 14);
        let poly = Type::new(
            TypeNode::Polymorphism {
                name: alpha.clone(),
                kind: Kind::Base,
                body: Type::new(TypeNode::Var { name: alpha }, default_location()),
            },
            default_location(),
        );
        let ctx = TypingContext::new(vec![])
            .with_var(n.clone(), Type::builtin("Int"))
            .with_var(shadow, Type::builtin("Bool"))
            .with_var(old, Type::builtin("Int"))
            .with_var(current.clone(), poly);
        assert_eq!(dsl_type(param_type(&ctx, &n).as_ref()), Some(DslType::Int));
        let ops = operator_names(
            &ctx,
            &mut FreshCounter::default(),
            &ConstructorRegistry::default(),
        )
        .unwrap();
        let TermNode::TypeApplication { body, ty } = &*ops["+"].node else {
            panic!("expected concrete operator head")
        };
        assert_eq!(ty, &Type::builtin("Int"));
        assert!(matches!(&*body.node,TermNode::Var{name} if name==&current));
        let mut space = VersionSpace::new(
            vec![MemberSig {
                name: "f".into(),
                arg_type: DslType::Int,
                ret_type: DslType::Int,
            }],
            DslType::Int,
            vec![],
            SpaceOptions {
                max_size: 0,
                ..Default::default()
            },
            Duration::from_secs(2),
        )
        .unwrap();
        let body = space.next_body().unwrap().unwrap();
        assert_eq!(body.syntax(), "x");
        let mapped = to_core(
            &body,
            &n,
            &BTreeMap::from([("x".into(), Name::new("wrong", 15))]),
            &ops,
        )
        .unwrap();
        assert!(matches!(&*mapped.node,TermNode::Var{name} if name==&n));
    }

    #[test]
    fn missing_metadata_never_fabricates_candidate() {
        let site = crate::synthesis_problem::HoleSpec {
            name: Name::new("h", 20),
            function: Name::new("f", 21),
            ty: Type::builtin("Int"),
            ctx: TypingContext::new(vec![]),
        };
        let res = group_candidates(
            &[site],
            &crate::decorators::Metadata::default(),
            3,
            Duration::from_secs(1),
            &mut FreshCounter::default(),
            &ConstructorRegistry::default(),
        )
        .unwrap();
        assert!(res.is_none());
    }
}
