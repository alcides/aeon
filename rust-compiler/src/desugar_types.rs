//! Definition-level type preparation. Preserve the source's distinct traversal
//! boundaries and metadata resets; these phases construct types, not proofs.
use crate::{
    bindings::{Binder, BinderData, Scope},
    import_interfaces::ElaborationScope,
    kind::Kind,
    location::Location,
    multiplicity::Multiplicity,
    name::{FreshCounter, Name},
    name_resolution::UnqualifiedScope,
    surface_analysis::get_type_vars,
    surface_ast::*,
    surface_substitute::{self as subst, SubstitutionError, TypeParameter},
    typeclasses::Registry,
};
use std::collections::{HashMap, HashSet};

// A distinct expansion cache per definition shares one fresh argument tuple
// across its signature and body, as opposed to quantifying each occurrence.
struct BareExpander<'a> {
    declarations: &'a HashMap<&'a str, &'a TypeDecl>,
    cache: HashMap<String, SType>,
    fresh: &'a mut FreshCounter,
}
impl BareExpander<'_> {
    fn ty(&mut self, ty: &SType) -> SType {
        use STypeNode::*;
        let node = match &*ty.node {
            STypeVar { name } if self.declarations.contains_key(name.pretty()) => {
                let d = self.declarations[name.pretty()];
                return self
                    .cache
                    .entry(name.pretty().into())
                    .or_insert_with(|| {
                        SType::constructor(
                            d.name.clone(),
                            d.args
                                .iter()
                                .map(|n| {
                                    SType::var(Name::new(
                                        &format!("_{}", n.pretty()),
                                        self.fresh.fresh(),
                                    ))
                                })
                                .collect(),
                        )
                    })
                    .clone();
            }
            STypeVar { .. } => return ty.clone(),
            STypeConstructor {
                name,
                args,
                refinements,
            } => {
                let kinds = self
                    .declarations
                    .get(name.pretty())
                    .map(|d| d.arg_kinds.as_slice())
                    .unwrap_or_default();
                let args = args
                    .iter()
                    .enumerate()
                    .map(|(i, a)| {
                        if matches!(kinds.get(i), Some(Kind::Arrow(..)))
                            && let STypeVar { name: n } = &*a.node
                            && let Some(d) = self.declarations.get(n.pretty())
                        {
                            SType::constructor(d.name.clone(), vec![])
                        } else {
                            self.ty(a)
                        }
                    })
                    .collect();
                STypeConstructor {
                    name: name.clone(),
                    args,
                    refinements: refinements.clone(),
                }
            }
            SAbstractionType {
                var_name,
                var_type,
                ty,
                multiplicity,
                ..
            } => SAbstractionType {
                var_name: var_name.clone(),
                var_type: self.ty(var_type),
                ty: self.ty(ty),
                multiplicity: *multiplicity,
                is_instance: false,
            },
            SRefinedType {
                name,
                ty,
                refinement,
            } => SRefinedType {
                name: name.clone(),
                ty: self.ty(ty),
                refinement: refinement.clone(),
            },
            STypePolymorphism { name, kind, body } => STypePolymorphism {
                name: name.clone(),
                kind: kind.clone(),
                body: self.ty(body),
            },
            SRefinementPolymorphism { name, sort, body } => SRefinementPolymorphism {
                name: name.clone(),
                sort: self.ty(sort),
                body: self.ty(body),
            },
        };
        SType::new(node, ty.loc.clone())
    }
}

/// Canonicalization uses the first textual declaration, with synthetic type
/// locations (unlike bare expansion). It never rewrites predicate terms.
pub fn canonicalize_type(ty: &SType, canonical: &HashMap<String, Name>) -> SType {
    use STypeNode::*;
    let rec = |t: &SType| canonicalize_type(t, canonical);
    SType::synthetic(match &*ty.node {
        STypeVar { .. } => return ty.clone(),
        STypeConstructor {
            name,
            args,
            refinements,
        } => STypeConstructor {
            name: canonical.get(name.pretty()).unwrap_or(name).clone(),
            args: args.iter().map(rec).collect(),
            refinements: refinements.clone(),
        },
        SAbstractionType {
            var_name,
            var_type,
            ty,
            multiplicity,
            is_instance,
        } => SAbstractionType {
            var_name: var_name.clone(),
            var_type: rec(var_type),
            ty: rec(ty),
            multiplicity: *multiplicity,
            is_instance: *is_instance,
        },
        SRefinedType {
            name,
            ty,
            refinement,
        } => SRefinedType {
            name: name.clone(),
            ty: rec(ty),
            refinement: refinement.clone(),
        },
        STypePolymorphism { name, kind, body } => STypePolymorphism {
            name: name.clone(),
            kind: kind.clone(),
            body: rec(body),
        },
        SRefinementPolymorphism { name, sort, body } => SRefinementPolymorphism {
            name: name.clone(),
            sort: rec(sort),
            body: rec(body),
        },
    })
}
fn canonical_names(names: &[Name]) -> HashMap<String, Name> {
    let mut map = HashMap::new();
    for name in names {
        map.entry(name.pretty().into())
            .or_insert_with(|| name.clone());
    }
    map
}

// Each source pass descends through a slightly different subset of terms.
// Share the mechanics, but do not broaden traversal across a source boundary.
enum TypePass<'a> {
    Bare(BareExpander<'a>),
    Definition(&'a HashMap<String, Name>),
    Imported(&'a HashMap<String, Name>),
}
impl TypePass<'_> {
    fn ty(&mut self, t: &SType) -> SType {
        match self {
            Self::Bare(e) => e.ty(t),
            Self::Definition(m) | Self::Imported(m) => canonicalize_type(t, m),
        }
    }
    fn term(&mut self, t: &STerm) -> STerm {
        use STermNode::*;
        let bare = matches!(self, Self::Bare(_));
        let imported = matches!(self, Self::Imported(_));
        let node = match &*t.node {
            SLiteral { value, ty } => SLiteral {
                value: value.clone(),
                ty: self.ty(ty),
            },
            SApplication { fun, arg } => SApplication {
                fun: self.term(fun),
                arg: self.term(arg),
            },
            SAnnotation { expr, ty } if !imported => SAnnotation {
                expr: self.term(expr),
                ty: self.ty(ty),
            },
            SAbstraction { var_name, body } if !imported => SAbstraction {
                var_name: var_name.clone(),
                body: self.term(body),
            },
            SLet {
                var_name,
                var_value,
                body,
                multiplicity,
            } => SLet {
                var_name: var_name.clone(),
                var_value: var_value.as_ref().map(|v| self.term(v)),
                body: self.term(body),
                multiplicity: *multiplicity,
            },
            SRec {
                var_name,
                var_type,
                var_value,
                body,
                decreasing_by,
                multiplicity,
                mutual_group_id,
                companions,
            } => SRec {
                var_name: var_name.clone(),
                var_type: self.ty(var_type),
                var_value: self.term(var_value),
                body: self.term(body),
                decreasing_by: decreasing_by.iter().map(|x| self.term(x)).collect(),
                multiplicity: *multiplicity,
                mutual_group_id: if bare { None } else { mutual_group_id.clone() },
                companions: if bare {
                    vec![]
                } else {
                    companions
                        .iter()
                        .map(|(n, t)| (n.clone(), self.ty(t)))
                        .collect()
                },
            },
            SIf {
                cond,
                then,
                otherwise,
            } => SIf {
                cond: self.term(cond),
                then: self.term(then),
                otherwise: self.term(otherwise),
            },
            STypeApplication { body, ty } => {
                let body = self.term(body);
                let ty = if let Self::Bare(e) = self
                    && let STypeNode::STypeVar { name } = &*ty.node
                    && let Some(d) = e.declarations.get(name.pretty())
                {
                    SType::constructor(d.name.clone(), vec![])
                } else {
                    self.ty(ty)
                };
                STypeApplication { body, ty }
            }
            STypeAbstraction { name, kind, body } if bare => STypeAbstraction {
                name: name.clone(),
                kind: kind.clone(),
                body: self.term(body),
            },
            SRefinementAbstraction { name, sort, body } if bare => SRefinementAbstraction {
                name: name.clone(),
                sort: self.ty(sort),
                body: self.term(body),
            },
            SRefinementApplication { body, refinement } if bare => SRefinementApplication {
                body: self.term(body),
                refinement: self.term(refinement),
            },
            SMatch {
                scrutinee,
                branches,
            } => SMatch {
                scrutinee: self.term(scrutinee),
                branches: branches
                    .iter()
                    .map(|b| SMatchBranch {
                        body: self.term(&b.body),
                        ..b.clone()
                    })
                    .collect(),
            },
            _ => return t.clone(),
        };
        STerm::new(node, t.loc.clone())
    }
    fn definition(&mut self, d: &Definition) -> Definition {
        let args = d
            .args
            .iter()
            .map(|(n, t)| (n.clone(), self.ty(t)))
            .collect();
        let ty = self.ty(&d.ty);
        let body = self.term(&d.body);
        Definition {
            args,
            ty,
            body,
            is_theorem: false,
            is_private: matches!(self, Self::Bare(_)) && d.is_private,
            ..d.clone()
        }
    }
}
pub fn expand_bare_parametric_type_ctors(
    defs: &[Definition],
    types: &[TypeDecl],
    fresh: &mut FreshCounter,
) -> Vec<Definition> {
    let declarations: HashMap<_, _> = types
        .iter()
        .filter(|td| !td.args.is_empty())
        .map(|td| (td.name.pretty(), td))
        .collect();
    if declarations.is_empty() {
        return defs.to_vec();
    }
    defs.iter()
        .map(|d| {
            TypePass::Bare(BareExpander {
                declarations: &declarations,
                cache: HashMap::new(),
                fresh,
            })
            .definition(d)
        })
        .collect()
}
pub fn canonicalize_definitions(defs: &[Definition], types: &[Name]) -> Vec<Definition> {
    let canonical = canonical_names(types);
    let mut pass = TypePass::Definition(&canonical);
    defs.iter().map(|d| pass.definition(d)).collect()
}
fn add_vars(ty: &SType, acc: &mut Vec<SType>, bound: &HashSet<Name>) {
    for v in get_type_vars(ty) {
        if matches!(&*v.node,STypeNode::STypeVar{name} if !bound.contains(name))
            && !acc.iter().any(|t| t.source_eq(&v))
        {
            acc.push(v);
        }
    }
}
fn collect_term_vars(t: &STerm, acc: &mut Vec<SType>, bound: &HashSet<Name>) {
    use STermNode::*;
    match &*t.node {
        SLiteral { ty, .. } => add_vars(ty, acc, bound),
        SAnnotation { expr, ty } => {
            add_vars(ty, acc, bound);
            collect_term_vars(expr, acc, bound);
        }
        SApplication { fun, arg } => {
            collect_term_vars(fun, acc, bound);
            collect_term_vars(arg, acc, bound);
        }
        SAbstraction { body, .. } => collect_term_vars(body, acc, bound),
        SLet {
            var_value, body, ..
        } => {
            if let Some(v) = var_value {
                collect_term_vars(v, acc, bound);
            }
            collect_term_vars(body, acc, bound);
        }
        SRec {
            var_type,
            var_value,
            body,
            decreasing_by,
            ..
        } => {
            add_vars(var_type, acc, bound);
            collect_term_vars(var_value, acc, bound);
            collect_term_vars(body, acc, bound);
            for m in decreasing_by {
                collect_term_vars(m, acc, bound);
            }
        }
        SIf {
            cond,
            then,
            otherwise,
        } => {
            for v in [cond, then, otherwise] {
                collect_term_vars(v, acc, bound);
            }
        }
        STypeApplication { body, ty } => {
            add_vars(ty, acc, bound);
            collect_term_vars(body, acc, bound);
        }
        STypeAbstraction { name, body, .. } => {
            let mut b = bound.clone();
            b.insert(name.clone());
            collect_term_vars(body, acc, &b);
        }
        SRefinementAbstraction { sort, body, .. } => {
            add_vars(sort, acc, bound);
            collect_term_vars(body, acc, bound);
        }
        SRefinementApplication { body, refinement } => {
            collect_term_vars(body, acc, bound);
            collect_term_vars(refinement, acc, bound);
        }
        SMatch {
            scrutinee,
            branches,
        } => {
            collect_term_vars(scrutinee, acc, bound);
            for b in branches {
                collect_term_vars(&b.body, acc, bound);
            }
        }
        _ => (),
    }
}
pub fn introduce_forall(
    defs: &[Definition],
    types: &[TypeDecl],
    known: &HashSet<String>,
    registry: &Registry,
) -> Vec<Definition> {
    let names: HashSet<_> = types
        .iter()
        .map(|t| t.name.pretty())
        .chain(known.iter().map(String::as_str))
        .collect();
    defs.iter()
        .map(|d| {
            let bound: HashSet<_> = d.foralls.iter().map(|(n, _)| n.clone()).collect();
            let bare_bound: HashSet<_> = bound.iter().map(Name::pretty).collect();
            let sig: Vec<_> = d
                .args
                .iter()
                .map(|(_, t)| t)
                .chain(std::iter::once(&d.ty))
                .collect();
            let mut free = vec![];
            for ty in &sig {
                add_vars(ty, &mut free, &HashSet::new());
            }
            collect_term_vars(&d.body, &mut free, &bound);
            let inferred = registry.infer_type_variable_kinds(sig);
            let mut free: Vec<_> = free
                .iter()
                .filter_map(|t| match &*t.node {
                    STypeNode::STypeVar { name } => Some(name),
                    _ => None,
                })
                .collect();
            free.sort_by(|a, b| a.pretty().cmp(b.pretty()).then_with(|| a.compare_id(b)));
            let mut extra = vec![];
            for n in free {
                if !names.contains(n.pretty()) && !bare_bound.contains(n.pretty()) {
                    let entry = (n.clone(), inferred.get(n).cloned().unwrap_or(Kind::Base));
                    if !extra.contains(&entry) {
                        extra.push(entry);
                    }
                }
            }
            let mut foralls = d.foralls.clone();
            foralls.extend(extra);
            Definition {
                foralls,
                is_private: false,
                is_theorem: false,
                mutual_group_id: None,
                ..d.clone()
            }
        })
        .collect()
}

#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize)]
pub enum RefinementInferenceError {
    TypeError(String),
}
fn collect_rho(
    ty: &SType,
    bound: &HashSet<Name>,
    acc: &mut TypeBinders,
) -> Result<(), RefinementInferenceError> {
    use STypeNode::*;
    match &*ty.node {
        SRefinementPolymorphism { name, sort, body } => {
            collect_rho(sort, bound, acc)?;
            let mut b = bound.clone();
            b.insert(name.clone());
            collect_rho(body, &b, acc)?;
        }
        STypePolymorphism { body, .. } => collect_rho(body, bound, acc)?,
        SAbstractionType { var_type, ty, .. } => {
            collect_rho(var_type, bound, acc)?;
            collect_rho(ty, bound, acc)?;
        }
        SRefinedType {
            name,
            ty,
            refinement,
        } => {
            collect_rho(ty, bound, acc)?;
            if let STermNode::SApplication { fun, arg } = &*refinement.node
                && let STermNode::SVar { name: p } = &*fun.node
                && let STermNode::SVar { name: b } = &*arg.node
                && b == name
                && p.id() == &(-1).into()
                && !bound.contains(p)
            {
                let pred = SType::abstraction(
                    Name::unresolved("_"),
                    ty.clone(),
                    SType::builtin("Bool"),
                    Multiplicity::Omega,
                );
                if let Some((_, old)) = acc.iter().find(|(n, _)| n == p) {
                    if !old.source_eq(&pred) {
                        return Err(RefinementInferenceError::TypeError(format!(
                            "Inconsistent sorts for implicit refinement parameter {}: {old} vs {pred}",
                            p.pretty()
                        )));
                    }
                } else {
                    acc.push((p.clone(), pred));
                }
            }
        }
        STypeConstructor { args, .. } => {
            for t in args {
                collect_rho(t, bound, acc)?;
            }
        }
        STypeVar { .. } => (),
    }
    Ok(())
}
pub fn introduce_rforall(
    defs: &[Definition],
    imports: &HashSet<Name>,
) -> Result<Vec<Definition>, RefinementInferenceError> {
    fn source(d: &Definition) -> Option<&str> {
        match &d.loc {
            Location::File { file, .. } => Some(file),
            _ => None,
        }
    }
    let mut by_source: HashMap<Option<&str>, HashSet<Name>> = HashMap::new();
    for d in defs {
        by_source
            .entry(source(d))
            .or_default()
            .insert(Name::unresolved(d.name.pretty()));
    }
    defs.iter()
        .map(|d| {
            let mut bound = imports.clone();
            bound.extend(by_source[&source(d)].iter().cloned());
            let mut acc = vec![];
            for t in d.args.iter().map(|(_, t)| t).chain(std::iter::once(&d.ty)) {
                collect_rho(t, &bound, &mut acc)?;
            }
            let mut rforalls = d.rforalls.clone();
            rforalls.extend(
                acc.into_iter()
                    .filter(|(p, _)| !d.rforalls.iter().any(|(n, _)| n == p)),
            );
            let mut ty = d.ty.clone();
            if !rforalls.is_empty()
                && let STypeNode::STypePolymorphism { name, kind, body } = &*ty.node
            {
                let mut inner = body.clone();
                for (p, s) in rforalls.drain(..) {
                    inner = SType::new(
                        STypeNode::SRefinementPolymorphism {
                            name: p,
                            sort: s,
                            body: inner,
                        },
                        d.loc.clone(),
                    );
                }
                ty = SType::new(
                    STypeNode::STypePolymorphism {
                        name: name.clone(),
                        kind: kind.clone(),
                        body: inner,
                    },
                    ty.loc.clone(),
                );
            }
            Ok(Definition {
                ty,
                rforalls,
                is_private: false,
                is_theorem: false,
                mutual_group_id: None,
                ..d.clone()
            })
        })
        .collect()
}

fn map_entries(
    ctx: &ElaborationScope,
    mut f: impl FnMut(&SType) -> Result<SType, SubstitutionError>,
) -> Result<Scope<SType>, SubstitutionError> {
    Ok(Scope::new(
        ctx.entries
            .entries()
            .into_iter()
            .map(|e| {
                Ok(match e.data() {
                    BinderData::Variable(t) => Binder::new(e.name(), BinderData::Variable(f(&t)?)),
                    BinderData::Uninterpreted(t) => {
                        Binder::new(e.name(), BinderData::Uninterpreted(f(&t)?))
                    }
                    _ => e,
                })
            })
            .collect::<Result<_, SubstitutionError>>()?,
    ))
}
pub fn canonicalize_imported(
    t: &STerm,
    ctx: &ElaborationScope,
    types: &[Name],
) -> (STerm, ElaborationScope) {
    let canonical = canonical_names(types);
    let mut pass = TypePass::Imported(&canonical);
    let term = pass.term(t);
    let entries = map_entries(ctx, |t| Ok(pass.ty(t))).expect("canonicalization is infallible");
    let constructor_to_type = UnqualifiedScope::from_entries(
        ctx.constructor_to_type
            .iter()
            .map(|(k, n)| (k.clone(), canonical.get(n.pretty()).unwrap_or(n).clone())),
    );
    (
        term,
        ElaborationScope {
            entries,
            constructor_to_type,
            constructor_defs: ctx.constructor_defs.clone(),
            instances: vec![],
        },
    )
}

// The source scans all dataclass fields before its two substitution loops.
// Unlike free-variable collection, this includes bound/refinement variables,
// nested refinements, companion signatures and elaboration-only terms.
#[derive(Default)]
struct UsedTypes {
    names: HashSet<Name>,
    nested: bool,
}
impl UsedTypes {
    fn ty(&mut self, t: &SType) {
        use STypeNode::*;
        match &*t.node {
            STypeVar { name } => {
                self.names.insert(name.clone());
            }
            STypeConstructor {
                args, refinements, ..
            } => {
                for a in args {
                    self.ty(a);
                }
                for r in refinements {
                    self.term(r);
                }
            }
            SAbstractionType { var_type, ty, .. } => {
                self.ty(var_type);
                self.ty(ty);
            }
            SRefinedType { ty, refinement, .. } => {
                self.nested |= matches!(&*ty.node, SRefinedType { .. });
                self.ty(ty);
                self.term(refinement);
            }
            STypePolymorphism { body, .. } => self.ty(body),
            SRefinementPolymorphism { sort, body, .. } => {
                self.ty(sort);
                self.ty(body);
            }
        }
    }
    fn term(&mut self, t: &STerm) {
        use STermNode::*;
        match &*t.node {
            SLiteral { ty, .. } => self.ty(ty),
            SAnnotation { expr, ty } => {
                self.term(expr);
                self.ty(ty);
            }
            SInstanceHole { class_type } => self.ty(class_type),
            SApplication { fun, arg } => {
                self.term(fun);
                self.term(arg);
            }
            SAbstraction { body, .. } | STypeAbstraction { body, .. } => self.term(body),
            SLet {
                var_value, body, ..
            } => {
                if let Some(v) = var_value {
                    self.term(v);
                }
                self.term(body);
            }
            SRec {
                var_type,
                var_value,
                body,
                decreasing_by,
                companions,
                ..
            } => {
                self.ty(var_type);
                self.term(var_value);
                self.term(body);
                for m in decreasing_by {
                    self.term(m);
                }
                for (_, t) in companions {
                    self.ty(t);
                }
            }
            SIf {
                cond,
                then,
                otherwise,
            } => {
                self.term(cond);
                self.term(then);
                self.term(otherwise);
            }
            STypeApplication { body, ty } => {
                self.term(body);
                self.ty(ty);
            }
            SRefinementAbstraction { sort, body, .. } => {
                self.ty(sort);
                self.term(body);
            }
            SRefinementApplication { body, refinement } => {
                self.term(body);
                self.term(refinement);
            }
            SMatch {
                scrutinee,
                branches,
            } => {
                self.term(scrutinee);
                for b in branches {
                    self.term(&b.body);
                }
            }
            SInduction { branches, .. } => {
                for b in branches {
                    self.term(&b.body);
                }
            }
            _ => (),
        }
    }
}
fn type_key(n: &str) -> &str {
    n.trim_start_matches('\'').trim_end_matches('?')
}
pub fn replace_concrete_types(
    t: &STerm,
    ctx: &ElaborationScope,
    types: &[Name],
) -> Result<(STerm, ElaborationScope), SubstitutionError> {
    let mut seen = HashSet::new();
    let canonical: Vec<_> = types
        .iter()
        .filter(|n| seen.insert(type_key(n.pretty())))
        .collect();
    let mut used = UsedTypes::default();
    used.term(t);
    let keys: HashSet<_> = used.names.iter().map(|n| type_key(n.pretty())).collect();
    let mut term = t.clone();
    for n in types {
        if used.nested || used.names.contains(n) {
            term = subst::substitute_type_in_term(
                &term,
                &SType::constructor(n.clone(), vec![]),
                TypeParameter::Exact(n),
            )?;
        }
    }
    for n in &canonical {
        if used.nested || keys.contains(type_key(n.pretty())) {
            term = subst::substitute_type_in_term(
                &term,
                &SType::constructor((*n).clone(), vec![]),
                TypeParameter::ByText(n.pretty()),
            )?;
        }
    }
    let entries = map_entries(ctx, |ty| {
        let mut ty = ty.clone();
        for n in types {
            ty = subst::substitute_type(
                &ty,
                &SType::constructor(n.clone(), vec![]),
                TypeParameter::Exact(n),
            )?;
        }
        for n in &canonical {
            ty = subst::substitute_type(
                &ty,
                &SType::constructor((*n).clone(), vec![]),
                TypeParameter::ByText(n.pretty()),
            )?;
        }
        Ok(ty)
    })?;
    Ok((
        term,
        ElaborationScope {
            entries,
            constructor_to_type: ctx.constructor_to_type.clone(),
            constructor_defs: ctx.constructor_defs.clone(),
            instances: vec![],
        },
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::surface_transform::parse_program;
    #[test]
    fn bare_types_share_fresh_args_only_within_a_definition() {
        let mut fresh = FreshCounter::default();
        let p = parse_program(
            "type List a; def f(x:List)(y:List):List := x; def g(x:List):List:=x;",
            "test.ae",
            &mut fresh,
        )
        .unwrap();
        let defs = expand_bare_parametric_type_ctors(&p.definitions, &p.type_decls, &mut fresh);
        assert_eq!(defs[0].args[0].1, defs[0].args[1].1);
        assert_eq!(defs[0].ty, defs[0].args[0].1);
        assert_ne!(defs[0].ty, defs[1].ty);
        let defs = introduce_forall(&defs, &p.type_decls, &HashSet::new(), &Registry::default());
        assert_eq!(defs[0].foralls.len(), 1);
        assert_eq!(defs[1].foralls.len(), 1);
    }
    #[test]
    fn concrete_predicates_are_not_generalized_in_same_source() {
        let mut f = FreshCounter::default();
        let p = parse_program(
            "def f(x:{v:Int | p v}):Int:=x; def p(x:Int):Bool:=true;",
            "A.ae",
            &mut f,
        )
        .unwrap();
        let result = introduce_rforall(&p.definitions, &HashSet::new()).unwrap();
        assert!(result[0].rforalls.is_empty());
        let p2 = parse_program("def p(x:Int):Bool:=true;", "B.ae", &mut f).unwrap();
        let result = introduce_rforall(
            &[p.definitions[0].clone(), p2.definitions[0].clone()],
            &HashSet::new(),
        )
        .unwrap();
        assert_eq!(result[0].rforalls.len(), 1);
        let result = introduce_rforall(
            &[p.definitions[0].clone(), p2.definitions[0].clone()],
            &HashSet::from([Name::unresolved("p")]),
        )
        .unwrap();
        assert!(result[0].rforalls.is_empty());
    }
    #[test]
    fn inconsistent_implicit_sorts_are_errors() {
        let mut f = FreshCounter::default();
        let p = parse_program(
            "def f(x:{v:Int | p v})(y:{v:Bool | p v}):Int:=x;",
            "A.ae",
            &mut f,
        )
        .unwrap();
        assert!(
            matches!(introduce_rforall(&p.definitions,&HashSet::new()),Err(RefinementInferenceError::TypeError(msg)) if msg.contains("Inconsistent sorts"))
        );
    }
    #[test]
    fn canonical_name_uses_first_occurrence() {
        let a = Name::new("List", 42);
        let b = Name::new("List", 43);
        let result = canonicalize_type(
            &SType::constructor(b.clone(), vec![]),
            &canonical_names(&[a.clone(), b]),
        );
        assert!(
            matches!(&*result.node,STypeNode::STypeConstructor{name,..} if name.same_identity(&a))
        );
    }
}
