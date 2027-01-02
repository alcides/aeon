//! Surface name resolution. The caller supplies the fresh-name counter and the
//! incoming renamings; typeclass expansion is a separate preceding phase.
//! Like the reference binder, this stage resolves names, not types.
use crate::{
    ast::default_location,
    name::{FreshCounter, Name},
    surface_ast::*,
};

#[derive(Clone, Debug, Default)]
pub struct Renamings(Vec<(String, Name)>);
impl Renamings {
    pub fn from_entries(entries: impl IntoIterator<Item = (String, Name)>) -> Self {
        Self(entries.into_iter().collect())
    }
    pub fn lookup(&self, text: &str) -> Option<&Name> {
        self.0
            .iter()
            .rev()
            .find(|(key, _)| key == text)
            .map(|(_, v)| v)
    }
    pub fn resolve(&self, name: &Name) -> Name {
        self.lookup(name.pretty()).unwrap_or(name).clone()
    }
    pub fn push(&mut self, name: Name) {
        self.0.push((name.pretty().into(), name));
    }
    pub fn register(&mut self, name: &Name, fresh: &mut FreshCounter) -> Name {
        let bound = if *name.id() == (-1).into() {
            Name::new(name.pretty(), fresh.fresh())
        } else {
            name.clone()
        };
        self.push(bound.clone());
        bound
    }
    pub fn register_type(&mut self, name: &Name, fresh: &mut FreshCounter) -> Name {
        if *name.id() == (-1).into()
            && matches!(
                name.pretty(),
                "Top" | "Bool" | "Int" | "Float" | "String" | "Unit" | "Set" | "Tensor"
            )
        {
            let bound = Name::new(name.pretty(), 0);
            self.push(bound.clone());
            bound
        } else {
            self.register(name, fresh)
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize)]
pub enum BindError {
    MissingTerm,
    UnsupportedTerm,
}

type Result<T> = std::result::Result<T, BindError>;

pub fn bind_type(ty: &SType, scope: &Renamings, fresh: &mut FreshCounter) -> Result<SType> {
    use STypeNode::*;
    let node = match &*ty.node {
        STypeVar { name } => STypeVar {
            name: scope.resolve(name),
        },
        STypeConstructor {
            name,
            args,
            refinements,
        } => {
            return Ok(SType::new(
                STypeConstructor {
                    name: scope.resolve(name),
                    args: args
                        .iter()
                        .map(|t| bind_type(t, scope, fresh))
                        .collect::<Result<_>>()?,
                    refinements: terms(refinements, scope, fresh)?,
                },
                ty.loc.clone(),
            ));
        }
        SAbstractionType {
            var_name,
            var_type,
            ty,
            multiplicity,
            is_instance,
        } => {
            let mut local = scope.clone();
            let var_name = local.register(var_name, fresh);
            SAbstractionType {
                var_name,
                var_type: bind_type(var_type, scope, fresh)?,
                ty: bind_type(ty, &local, fresh)?,
                multiplicity: *multiplicity,
                is_instance: *is_instance,
            }
        }
        SRefinedType {
            name,
            ty,
            refinement,
        } => {
            let ty = bind_type(ty, scope, fresh)?;
            let mut local = scope.clone();
            let name = local.register(name, fresh);
            SRefinedType {
                name,
                ty,
                refinement: bind_term(refinement, &local, fresh)?,
            }
        }
        STypePolymorphism { name, kind, body } => {
            let mut local = scope.clone();
            let name = local.register(name, fresh);
            STypePolymorphism {
                name,
                kind: kind.clone(),
                body: bind_type(body, &local, fresh)?,
            }
        }
        SRefinementPolymorphism { name, sort, body } => {
            let sort = bind_type(sort, scope, fresh)?;
            let mut local = scope.clone();
            let name = local.register(name, fresh);
            SRefinementPolymorphism {
                name,
                sort,
                body: bind_type(body, &local, fresh)?,
            }
        }
    };
    // These constructors in bind_stype do not forward their locations.
    Ok(SType::synthetic(node))
}
fn terms(ts: &[STerm], scope: &Renamings, fresh: &mut FreshCounter) -> Result<Vec<STerm>> {
    ts.iter().map(|t| bind_term(t, scope, fresh)).collect()
}
fn metric_scope(scope: &Renamings, body: &STerm) -> Renamings {
    let mut local = scope.clone();
    let mut cursor = body;
    loop {
        match &*cursor.node {
            STermNode::SAbstraction { var_name, body }
            | STermNode::STypeAbstraction {
                name: var_name,
                body,
                ..
            }
            | STermNode::SRefinementAbstraction {
                name: var_name,
                body,
                ..
            } => {
                local.push(var_name.clone());
                cursor = body;
            }
            _ => return local,
        }
    }
}
pub fn bind_term(t: &STerm, scope: &Renamings, fresh: &mut FreshCounter) -> Result<STerm> {
    use STermNode::*;
    let node = match &*t.node {
        SLiteral { value, ty } => SLiteral {
            value: value.clone(),
            ty: bind_type(ty, scope, fresh)?,
        },
        SQualifiedVar { .. } | SAnonConstructor { .. } | SMethodSelector { .. } | SBy { .. } => {
            return Ok(t.clone());
        }
        SVar { name } => SVar {
            name: scope.resolve(name),
        },
        SHole { name } => SHole {
            name: scope.clone().register(name, fresh),
        },
        SImplicitRefinementHole { name } => SImplicitRefinementHole {
            name: scope.clone().register(name, fresh),
        },
        SAnnotation { expr, ty } => SAnnotation {
            expr: bind_term(expr, scope, fresh)?,
            ty: bind_type(ty, scope, fresh)?,
        },
        SApplication { fun, arg } => SApplication {
            fun: bind_term(fun, scope, fresh)?,
            arg: bind_term(arg, scope, fresh)?,
        },
        SAbstraction { var_name, body } => {
            let mut local = scope.clone();
            let var_name = local.register(var_name, fresh);
            SAbstraction {
                var_name,
                body: bind_term(body, &local, fresh)?,
            }
        }
        STypeApplication { body, ty } => STypeApplication {
            body: bind_term(body, scope, fresh)?,
            ty: bind_type(ty, scope, fresh)?,
        },
        SRefinementApplication { body, refinement } => SRefinementApplication {
            body: bind_term(body, scope, fresh)?,
            refinement: bind_term(refinement, scope, fresh)?,
        },
        STypeAbstraction { name, kind, body } => {
            let mut local = scope.clone();
            let name = local.register(name, fresh);
            STypeAbstraction {
                name,
                kind: kind.clone(),
                body: bind_term(body, &local, fresh)?,
            }
        }
        SRefinementAbstraction { name, sort, body } => {
            let mut local = scope.clone();
            let name = local.register(name, fresh);
            SRefinementAbstraction {
                name,
                sort: bind_type(sort, &local, fresh)?,
                body: bind_term(body, &local, fresh)?,
            }
        }
        SIf {
            cond,
            then,
            otherwise,
        } => SIf {
            cond: bind_term(cond, scope, fresh)?,
            then: bind_term(then, scope, fresh)?,
            otherwise: bind_term(otherwise, scope, fresh)?,
        },
        SMatch {
            scrutinee,
            branches,
        } => {
            let scrutinee = bind_term(scrutinee, scope, fresh)?;
            let branches = branches
                .iter()
                .map(|br| {
                    let mut local = scope.clone();
                    let binders = br
                        .binders
                        .iter()
                        .map(|b| local.register(b, fresh))
                        .collect();
                    let body = bind_term(&br.body, &local, fresh)?;
                    Ok(SMatchBranch {
                        constructor: scope.resolve(&br.constructor),
                        binders,
                        body,
                        qualifier: br.qualifier.clone(),
                        loc: br.loc.clone(),
                    })
                })
                .collect::<Result<_>>()?;
            SMatch {
                scrutinee,
                branches,
            }
        }
        SLet {
            var_name,
            var_value,
            body,
            multiplicity,
        } => {
            let mut local = scope.clone();
            let var_name = local.register(var_name, fresh);
            SLet {
                var_name,
                var_value: Some(bind_term(
                    var_value.as_ref().ok_or(BindError::MissingTerm)?,
                    scope,
                    fresh,
                )?),
                body: bind_term(body, &local, fresh)?,
                multiplicity: *multiplicity,
            }
        }
        SRec {
            var_name,
            var_type,
            var_value,
            body,
            decreasing_by,
            multiplicity,
            mutual_group_id,
            companions,
        } => {
            let mut local = scope.clone();
            let var_name = local.register(var_name, fresh);
            let var_value = bind_term(var_value, &local, fresh)?;
            let decreasing_by = terms(decreasing_by, &metric_scope(&local, &var_value), fresh)?;
            let companions = companions
                .iter()
                .map(|(n, ty)| Ok((local.resolve(n), bind_type(ty, &local, fresh)?)))
                .collect::<Result<_>>()?;
            SRec {
                var_name,
                var_type: bind_type(var_type, &local, fresh)?,
                var_value,
                body: bind_term(body, &local, fresh)?,
                decreasing_by,
                multiplicity: *multiplicity,
                mutual_group_id: mutual_group_id.clone(),
                companions,
            }
        }
        SInstanceHole { .. } | SInduction { .. } => return Err(BindError::UnsupportedTerm),
    };
    Ok(STerm::new(node, t.loc.clone()))
}
fn types(bs: &TypeBinders, scope: &mut Renamings, fresh: &mut FreshCounter) -> Result<TypeBinders> {
    bs.iter()
        .map(|(n, ty)| {
            let n = scope.register(n, fresh);
            Ok((n, bind_type(ty, scope, fresh)?))
        })
        .collect()
}
fn definition(
    df: &Definition,
    scope: &mut Renamings,
    fresh: &mut FreshCounter,
    prebound: Option<Name>,
) -> Result<Definition> {
    let name = prebound.unwrap_or_else(|| scope.register(&df.name, fresh));
    let foralls = df
        .foralls
        .iter()
        .map(|(n, k)| (scope.register(n, fresh), k.clone()))
        .collect();
    let rforalls = types(&df.rforalls, scope, fresh)?;
    let args = types(&df.args, scope, fresh)?;
    let ty = bind_type(&df.ty, scope, fresh)?;
    let body = bind_term(&df.body, scope, fresh)?;
    let decreasing_by = terms(&df.decreasing_by, &metric_scope(scope, &body), fresh)?;
    let decorators = df
        .decorators
        .iter()
        .map(|d| {
            Ok(Decorator {
                name: d.name.clone(),
                macro_args: terms(&d.macro_args, scope, fresh)?,
                named_args: d
                    .named_args
                    .iter()
                    .map(|(n, t)| Ok((n.clone(), bind_term(t, scope, fresh)?)))
                    .collect::<Result<_>>()?,
                loc: default_location(),
            })
        })
        .collect::<Result<_>>()?;
    Ok(Definition {
        name,
        foralls,
        rforalls,
        args,
        ty,
        body,
        decreasing_by,
        decorators,
        ..df.clone()
    })
}

/// Resolve the already-expanded program (source `bind_program(..., expand_classes=False)`).
/// Typeclass declarations remain as metadata; the default bind_program entrypoint
/// calls the separate expansion phase to generate dictionaries and projections.
pub fn bind_expanded_program(
    program: &Program,
    incoming: &Renamings,
    fresh: &mut FreshCounter,
) -> Result<Program> {
    let mut scope = incoming.clone();
    let mut type_decls = Vec::new();
    for td in &program.type_decls {
        let name = scope.register_type(&td.name, fresh);
        let args = td.args.iter().map(|n| scope.register(n, fresh)).collect();
        let rforalls = types(&td.rforalls, &mut scope, fresh)?;
        type_decls.push(TypeDecl {
            name,
            args,
            rforalls,
            ..td.clone()
        });
    }
    let names: Vec<_> = program
        .inductive_decls
        .iter()
        .map(|ind| scope.register(&ind.name, fresh))
        .collect();
    let mut inductive_decls = Vec::new();
    for (ind, name) in program.inductive_decls.iter().zip(names) {
        let args = ind.args.iter().map(|n| scope.register(n, fresh)).collect();
        let rforalls = types(&ind.rforalls, &mut scope, fresh)?;
        let measures: Vec<_> = ind
            .measures
            .iter()
            .map(|m| scope.register(&m.name, fresh))
            .collect();
        let constructors = ind
            .constructors
            .iter()
            .map(|d| definition(d, &mut scope, fresh, None))
            .collect::<Result<_>>()?;
        let measures = ind
            .measures
            .iter()
            .zip(measures)
            .map(|(d, n)| definition(d, &mut scope, fresh, Some(n)))
            .collect::<Result<_>>()?;
        inductive_decls.push(InductiveDecl {
            name,
            args,
            rforalls,
            constructors,
            measures,
            ..ind.clone()
        });
    }
    let mut definitions = Vec::new();
    let mut remaining = program.definitions.as_slice();
    while let Some(df) = remaining.first() {
        if df.mutual_group_id.is_none() {
            definitions.push(definition(df, &mut scope, fresh, None)?);
            remaining = &remaining[1..];
        } else {
            let len = remaining
                .iter()
                .take_while(|d| d.mutual_group_id == df.mutual_group_id)
                .count();
            let (group, rest) = remaining.split_at(len);
            let names: Vec<_> = group
                .iter()
                .map(|d| scope.register(&d.name, fresh))
                .collect();
            for (d, n) in group.iter().zip(names) {
                definitions.push(definition(d, &mut scope, fresh, Some(n))?);
            }
            remaining = rest;
        }
    }
    Ok(Program {
        type_decls,
        inductive_decls,
        definitions,
        ..program.clone()
    })
}

/// Bind the entries used by elaboration. The constructor registries do not
/// participate in this renaming operation; a later desugaring integration
/// retains them separately. As in bind_ectx, declaration argument names and
/// predicate parameter names are retained rather than newly registered.
pub fn bind_context(
    ctx: &crate::bindings::Scope<SType>,
    incoming: &Renamings,
    fresh: &mut FreshCounter,
) -> Result<(crate::bindings::Scope<SType>, Renamings)> {
    use crate::bindings::{Binder, BinderData, Scope, SharedName};
    let mut scope = incoming.clone();
    let mut entries = Vec::new();
    for entry in ctx.entries() {
        let original = entry.name();
        let data = entry.data();
        if matches!(
            data,
            BinderData::Reflected { .. } | BinderData::Refinement(_)
        ) {
            return Err(BindError::UnsupportedTerm);
        }
        let name = if matches!(data, BinderData::TypeConstructor { .. }) {
            scope.register_type(&original.value(), fresh)
        } else {
            scope.register(&original.value(), fresh)
        };
        let name = if name.same_identity(&original.value()) {
            original
        } else {
            SharedName::new(name)
        };
        let data = match data {
            BinderData::Variable(t) => BinderData::Variable(bind_type(&t, &scope, fresh)?),
            BinderData::Uninterpreted(t) => {
                BinderData::Uninterpreted(bind_type(&t, &scope, fresh)?)
            }
            BinderData::TypeVariable(k) => BinderData::TypeVariable(k),
            BinderData::TypeConstructor {
                args,
                rforalls,
                linear,
                arg_kinds,
                is_typeclass,
            } => {
                let rforalls = rforalls
                    .into_iter()
                    .map(|(n, s)| Ok((n, bind_type(&s, &scope, fresh)?)))
                    .collect::<Result<_>>()?;
                BinderData::TypeConstructor {
                    args,
                    rforalls,
                    linear,
                    arg_kinds,
                    is_typeclass,
                }
            }
            BinderData::Refinement(_) | BinderData::Reflected { .. } => {
                return Err(BindError::UnsupportedTerm);
            }
        };
        entries.push(Binder::new(name, data));
    }
    Ok((Scope::new(entries), scope))
}
pub fn bind(
    ctx: &crate::bindings::Scope<SType>,
    term: &STerm,
    fresh: &mut FreshCounter,
) -> Result<(crate::bindings::Scope<SType>, STerm)> {
    let (ctx, scope) = bind_context(ctx, &Renamings::default(), fresh)?;
    Ok((ctx, bind_term(term, &scope, fresh)?))
}

#[derive(Clone, Debug)]
pub enum ProgramBindError {
    TypeClass(crate::typeclasses::TypeClassError),
    Binding(BindError),
}
/// Full surface program binding: expand class and instance declarations before
/// resolving names, retaining compilation-local registry state for elaboration.
pub fn bind_program(
    program: &Program,
    incoming: &Renamings,
    registry: &mut crate::typeclasses::Registry,
    fresh: &mut FreshCounter,
) -> std::result::Result<Program, ProgramBindError> {
    let expanded = crate::typeclasses::expand_typeclasses(program, registry, fresh)
        .map_err(ProgramBindError::TypeClass)?;
    bind_expanded_program(&expanded, incoming, fresh).map_err(ProgramBindError::Binding)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::surface_transform::{parse_expression, parse_program};

    #[test]
    fn lexical_bindings_resolve_by_text_and_keep_identity() {
        let mut fresh = FreshCounter::default();
        let source = parse_expression("fun x => fun x => x", "test.ae", &mut fresh).unwrap();
        let bound = bind_term(&source, &Renamings::default(), &mut fresh).unwrap();
        let STermNode::SAbstraction {
            var_name: outer,
            body,
        } = &*bound.node
        else {
            panic!("outer lambda")
        };
        let STermNode::SAbstraction {
            var_name: inner,
            body,
        } = &*body.node
        else {
            panic!("inner lambda")
        };
        let STermNode::SVar { name } = &*body.node else {
            panic!("reference")
        };
        assert_ne!(outer, inner);
        assert!(inner.same_identity(name));
        assert!(!outer.same_identity(name));
        let mut incoming = Renamings::default();
        incoming.push(inner.clone());
        assert!(incoming.resolve(&Name::new("x", 900)).same_identity(inner));
    }
    #[test]
    fn mutually_recursive_definitions_share_the_prebound_names() {
        let mut fresh = FreshCounter::default();
        let p = parse_program(
            "mutual def f : Int := g; def g : Int := f; end",
            "test.ae",
            &mut fresh,
        )
        .unwrap();
        let p = bind_expanded_program(&p, &Renamings::default(), &mut fresh).unwrap();
        let (f, g) = (&p.definitions[0], &p.definitions[1]);
        let STermNode::SVar { name } = &*f.body.node else {
            panic!("forward ref")
        };
        assert!(name.same_identity(&g.name));
        let STermNode::SVar { name } = &*g.body.node else {
            panic!("back ref")
        };
        assert!(name.same_identity(&f.name));
    }
}
