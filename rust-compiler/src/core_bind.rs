//! Native binding of core types, terms and liquid expressions.
use crate::{
    ast::{
        Liquid, LiquidNode, MutualCompanion, Predicate, Term, TermNode, Type, TypeNode,
        default_location,
    },
    name::{FreshCounter, Name},
    surface_bind::{BindError, Renamings},
};
type Result<T> = std::result::Result<T, BindError>;

pub fn bind_liquid(l: &Liquid, scope: &Renamings, fresh: &mut FreshCounter) -> Result<Liquid> {
    use LiquidNode::*;
    let node = match &*l.node {
        Literal { .. } => return Ok(l.clone()),
        Var { name } => Var {
            name: scope.resolve(name),
        },
        App { fun, args } => App {
            fun: scope.resolve(fun),
            args: args
                .iter()
                .map(|a| bind_liquid(a, scope, fresh))
                .collect::<Result<_>>()?,
        },
        Horn { name, argtypes } => {
            let args = argtypes
                .iter()
                .map(|(arg, sort)| {
                    let sort = bind_type(sort, scope, fresh)?;
                    if !sort.is_base() {
                        return Err(BindError::UnsupportedTerm);
                    }
                    Ok((bind_liquid(arg, scope, fresh)?, sort))
                })
                .collect::<Result<_>>()?;
            Horn {
                name: scope.resolve(name),
                argtypes: args,
            }
        }
        Hole | Unliquefiable => return Err(BindError::UnsupportedTerm),
    };
    Ok(Liquid::new(node, l.loc.clone()))
}

pub fn bind_type(t: &Type, scope: &Renamings, fresh: &mut FreshCounter) -> Result<Type> {
    use TypeNode::*;
    let node = match &*t.node {
        Top => return Ok(Type::new(Top, default_location())),
        Var { name } => {
            let name = scope.resolve(name);
            if matches!(name.pretty(), "Int" | "Bool") {
                return Err(BindError::UnsupportedTerm);
            }
            Var { name }
        }
        Constructor {
            name,
            args,
            refinements,
        } => {
            let args = args
                .iter()
                .map(|a| bind_type(a, scope, fresh))
                .collect::<Result<_>>()?;
            let refinements = refinements
                .iter()
                .map(|p| {
                    let mut local = scope.clone();
                    let parameters = p
                        .parameters
                        .iter()
                        .map(|n| local.register(n, fresh))
                        .collect();
                    Ok(Predicate {
                        parameters,
                        body: bind_liquid(&p.body, &local, fresh)?,
                        implicit: p.implicit,
                    })
                })
                .collect::<Result<_>>()?;
            Constructor {
                name: scope.resolve(name),
                args,
                refinements,
            }
        }
        Abstraction {
            var_name,
            var_type,
            result,
            multiplicity,
        } => {
            let mut local = scope.clone();
            let var_name = local.register(var_name, fresh);
            Abstraction {
                var_name,
                var_type: bind_type(var_type, scope, fresh)?,
                result: bind_type(result, &local, fresh)?,
                multiplicity: *multiplicity,
            }
        }
        Refined {
            name,
            base,
            refinement,
        } => {
            let base = bind_type(base, scope, fresh)?;
            let mut local = scope.clone();
            let name = local.register(name, fresh);
            let refinement = bind_liquid(refinement, &local, fresh)?;
            if !base.is_base() {
                return Err(BindError::UnsupportedTerm);
            }
            Refined {
                name,
                base,
                refinement,
            }
        }
        Polymorphism { name, kind, body } => {
            let mut local = scope.clone();
            let name = local.register(name, fresh);
            Polymorphism {
                name,
                kind: kind.clone(),
                body: bind_type(body, &local, fresh)?,
            }
        }
        RefinementPolymorphism { name, sort, body } => {
            let sort = bind_type(sort, scope, fresh)?;
            let mut local = scope.clone();
            let name = local.register(name, fresh);
            RefinementPolymorphism {
                name,
                sort,
                body: bind_type(body, &local, fresh)?,
            }
        }
        // The reference binder also rejects this elaboration-introduced node.
        Existential { .. } => return Err(BindError::UnsupportedTerm),
    };
    Ok(Type::new(node, t.loc.clone()))
}

fn metrics_scope(scope: &Renamings, body: &Term) -> Renamings {
    let mut local = scope.clone();
    let mut body = body;
    loop {
        match &*body.node {
            TermNode::Abstraction {
                var_name,
                body: inner,
            }
            | TermNode::TypeAbstraction {
                name: var_name,
                body: inner,
                ..
            }
            | TermNode::RefinementAbstraction {
                name: var_name,
                body: inner,
                ..
            } => {
                local.push(var_name.clone());
                body = inner;
            }
            _ => return local,
        }
    }
}

pub fn bind_term(t: &Term, scope: &Renamings, fresh: &mut FreshCounter) -> Result<Term> {
    use TermNode::*;
    let node = match &*t.node {
        Literal { .. } => return Ok(t.clone()),
        Var { name } => Var {
            name: scope.resolve(name),
        },
        Hole { name } => Hole {
            name: scope.clone().register(name, fresh),
        },
        ImplicitRefinementHole { name } => ImplicitRefinementHole {
            name: scope.clone().register(name, fresh),
        },
        Annotation { expr, ty } => Annotation {
            expr: bind_term(expr, scope, fresh)?,
            ty: bind_type(ty, scope, fresh)?,
        },
        Application { fun, arg } => Application {
            fun: bind_term(fun, scope, fresh)?,
            arg: bind_term(arg, scope, fresh)?,
        },
        Abstraction { var_name, body } => {
            let mut local = scope.clone();
            let var_name = local.register(var_name, fresh);
            Abstraction {
                var_name,
                body: bind_term(body, &local, fresh)?,
            }
        }
        TypeApplication { body, ty } => TypeApplication {
            body: bind_term(body, scope, fresh)?,
            ty: bind_type(ty, scope, fresh)?,
        },
        RefinementApplication { body, refinement } => RefinementApplication {
            body: bind_term(body, scope, fresh)?,
            refinement: bind_term(refinement, scope, fresh)?,
        },
        TypeAbstraction { name, kind, body } => {
            let mut local = scope.clone();
            let name = local.register(name, fresh);
            TypeAbstraction {
                name,
                kind: kind.clone(),
                body: bind_term(body, &local, fresh)?,
            }
        }
        RefinementAbstraction { name, sort, body } => {
            let mut local = scope.clone();
            let name = local.register(name, fresh);
            RefinementAbstraction {
                name,
                sort: bind_type(sort, &local, fresh)?,
                body: bind_term(body, &local, fresh)?,
            }
        }
        If {
            cond,
            then,
            otherwise,
        } => If {
            cond: bind_term(cond, scope, fresh)?,
            then: bind_term(then, scope, fresh)?,
            otherwise: bind_term(otherwise, scope, fresh)?,
        },
        Let {
            var_name,
            var_value,
            body,
            multiplicity,
        } => {
            let mut local = scope.clone();
            let var_name = local.register(var_name, fresh);
            Let {
                var_name,
                var_value: bind_term(var_value, scope, fresh)?,
                body: bind_term(body, &local, fresh)?,
                multiplicity: *multiplicity,
            }
        }
        Rec {
            var_name,
            var_type,
            var_value,
            body,
            decreasing_by,
            multiplicity,
            mutual_group_id,
            ..
        } => {
            let mut local = scope.clone();
            let var_name = local.register(var_name, fresh);
            let var_value = bind_term(var_value, &local, fresh)?;
            let metrics = metrics_scope(&local, &var_value);
            Rec {
                var_name,
                var_type: bind_type(var_type, &local, fresh)?,
                var_value,
                body: bind_term(body, &local, fresh)?,
                decreasing_by: decreasing_by
                    .iter()
                    .map(|m| bind_term(m, &metrics, fresh))
                    .collect::<Result<_>>()?,
                multiplicity: *multiplicity,
                mutual_group_id: mutual_group_id.clone(),
                companions: Vec::new(), // populated only after binding
            }
        }
    };
    Ok(Term::new(node, t.loc.clone()))
}

fn peel_formals(mut t: &Term) -> Vec<Name> {
    while let TermNode::TypeAbstraction { body, .. }
    | TermNode::RefinementAbstraction { body, .. } = &*t.node
    {
        t = body;
    }
    let mut formals = Vec::new();
    while let TermNode::Abstraction { var_name, body } = &*t.node {
        formals.push(var_name.clone());
        t = body;
    }
    formals
}

/// Fill the top-level recursive spine with the bound sibling signatures.
/// The reference groups by ID and excludes all entries equal to the current
/// name, preserving sibling order.
pub fn populate_mutual_companions(t: &Term) -> Term {
    use std::collections::HashMap;
    let mut spine = Vec::new();
    let mut groups = HashMap::<_, Vec<MutualCompanion>>::new();
    let mut cursor = t;
    while let TermNode::Rec {
        var_name,
        var_type,
        var_value,
        body,
        decreasing_by,
        mutual_group_id,
        ..
    } = &*cursor.node
    {
        spine.push(cursor);
        if let Some(id) = mutual_group_id {
            groups.entry(&id.0).or_default().push(MutualCompanion {
                name: var_name.clone(),
                ty: var_type.clone(),
                decreasing_by: decreasing_by.clone(),
                formals: peel_formals(var_value),
                value: Some(var_value.clone()),
            });
        }
        cursor = body;
    }
    if groups.is_empty() {
        return t.clone();
    }
    let mut rebuilt = cursor.clone();
    for term in spine.into_iter().rev() {
        let TermNode::Rec {
            var_name,
            var_type,
            var_value,
            decreasing_by,
            multiplicity,
            mutual_group_id,
            companions,
            ..
        } = &*term.node
        else {
            unreachable!("spine contains only Rec")
        };
        let companions = if let Some(id) = mutual_group_id {
            groups[&id.0]
                .iter()
                .filter(|c| c.name != *var_name)
                .cloned()
                .collect()
        } else {
            companions.clone()
        };
        rebuilt = Term::new(
            TermNode::Rec {
                var_name: var_name.clone(),
                var_type: var_type.clone(),
                var_value: var_value.clone(),
                body: rebuilt,
                decreasing_by: decreasing_by.clone(),
                multiplicity: *multiplicity,
                mutual_group_id: mutual_group_id.clone(),
                companions,
            },
            term.loc.clone(),
        );
    }
    rebuilt
}

/// Introduce missing builtins with the same exact-declaration check and order
/// as TypingContext construction. Existing entries are not resolved anew.
pub fn ensure_builtin_entries(entries: &mut Vec<crate::bindings::Binder<Type>>) {
    use crate::bindings::{Binder, BinderData, SharedName};
    for text in ["Unit", "Bool", "Int", "Float", "String", "Set", "Tensor"]
        .into_iter()
        .rev()
    {
        let name = Name::new(text, 0);
        let args = if text == "Set" {
            vec![SharedName::new(Name::new("elem", 0))]
        } else {
            vec![]
        };
        let exists=entries.iter().any(|e| {
            e.name().value()==name &&
            matches!(e.data(),BinderData::TypeConstructor{args:a,rforalls,linear:false,arg_kinds,is_typeclass:false}
                if rforalls.is_empty() && arg_kinds.is_empty() && a.len()==args.len()
                    && a.iter().zip(&args).all(|(a,b)|a.value()==b.value()))
        });
        if !exists {
            entries.insert(
                0,
                Binder::new(
                    SharedName::new(name),
                    BinderData::TypeConstructor {
                        args,
                        rforalls: vec![],
                        linear: false,
                        arg_kinds: vec![],
                        is_typeclass: false,
                    },
                ),
            );
        }
    }
}

/// Bind the entries of a core typing context. Source bind_ctx resets the
/// incoming substitution list; reflected entries are created only later.
pub fn bind_context(
    ctx: &crate::bindings::Scope<Type>,
    fresh: &mut FreshCounter,
) -> Result<(crate::bindings::Scope<Type>, Renamings)> {
    use crate::bindings::{Binder, BinderData, Scope, SharedName};
    let mut scope = Renamings::default();
    let mut entries = Vec::new();
    for entry in ctx.entries() {
        let original = entry.name();
        let data = entry.data();
        if matches!(data, BinderData::Reflected { .. }) {
            return Err(BindError::UnsupportedTerm);
        }
        let name = scope.register(&original.value(), fresh);
        let name = if name.same_identity(&original.value()) {
            original
        } else {
            SharedName::new(name)
        };
        let data = match data {
            BinderData::Variable(t) => BinderData::Variable(bind_type(&t, &scope, fresh)?),
            BinderData::Refinement(t) => BinderData::Refinement(bind_type(&t, &scope, fresh)?),
            BinderData::Uninterpreted(t) => {
                let t = bind_type(&t, &scope, fresh)?;
                if !matches!(
                    *t.node,
                    TypeNode::Abstraction { .. }
                        | TypeNode::Polymorphism { .. }
                        | TypeNode::RefinementPolymorphism { .. }
                ) {
                    return Err(BindError::UnsupportedTerm);
                }
                BinderData::Uninterpreted(t)
            }
            BinderData::TypeVariable(k) => BinderData::TypeVariable(k),
            BinderData::TypeConstructor {
                args,
                rforalls,
                linear,
                arg_kinds,
                is_typeclass,
            } => {
                let mut local = scope.clone();
                for a in &args {
                    local.push(a.value());
                }
                let rforalls = rforalls
                    .into_iter()
                    .map(|(n, s)| Ok((n, bind_type(&s, &local, fresh)?)))
                    .collect::<Result<_>>()?;
                BinderData::TypeConstructor {
                    args,
                    rforalls,
                    linear,
                    arg_kinds,
                    is_typeclass,
                }
            }
            BinderData::Reflected { .. } => return Err(BindError::UnsupportedTerm),
        };
        entries.push(Binder::new(name, data));
    }
    ensure_builtin_entries(&mut entries);
    Ok((Scope::new(entries), scope))
}

pub fn bind_ids(
    ctx: &crate::bindings::Scope<Type>,
    term: &Term,
    fresh: &mut FreshCounter,
) -> Result<(crate::bindings::Scope<Type>, Term)> {
    let (ctx, scope) = bind_context(ctx, fresh)?;
    Ok((ctx, bind_term(term, &scope, fresh)?))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::core_parser::parse_term;
    #[test]
    fn core_parameter_identity_survives_nested_let() {
        let raw = parse_term("fun x => let y = x in y").unwrap();
        let bound = bind_term(&raw, &Renamings::default(), &mut FreshCounter::default()).unwrap();
        let TermNode::Abstraction { var_name: x, body } = &*bound.node else {
            panic!("lambda")
        };
        let TermNode::Let {
            var_name: y,
            var_value,
            body,
            ..
        } = &*body.node
        else {
            panic!("let")
        };
        let TermNode::Var { name } = &*var_value.node else {
            panic!("initializer")
        };
        assert!(x.same_identity(name));
        let TermNode::Var { name } = &*body.node else {
            panic!("continuation")
        };
        assert!(y.same_identity(name));
    }
}
