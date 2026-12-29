//! Imported-name resolution respecting lexical scopes. Qualified scopes retain
//! insertion order because a match pattern can select the first constructor
//! qualifier matching an explicit open.
use crate::{location::Location, name::Name, surface_ast::*};
use serde::{Deserialize, Serialize};
use std::{collections::HashSet, sync::Arc};

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(transparent)]
pub struct Scope<K>(Vec<(K, Name)>);
impl<K> Default for Scope<K> {
    fn default() -> Self {
        Self(Vec::new())
    }
}
impl<K: Eq> Scope<K> {
    pub fn from_entries(entries: impl IntoIterator<Item = (K, Name)>) -> Self {
        let mut s = Self::default();
        for (k, v) in entries {
            s.insert(k, v);
        }
        s
    }
    pub fn get(&self, key: &K) -> Option<&Name> {
        self.0.iter().find(|(k, _)| k == key).map(|(_, n)| n)
    }
    pub fn insert(&mut self, key: K, name: Name) {
        if let Some((_, n)) = self.0.iter_mut().find(|(k, _)| *k == key) {
            *n = name;
        } else {
            self.0.push((key, name));
        }
    }
    pub fn iter(&self) -> impl Iterator<Item = (&K, &Name)> {
        self.0.iter().map(|(k, n)| (k, n))
    }
}
pub type QualifiedScope = Scope<(String, String)>;
pub type UnqualifiedScope = Scope<String>;
pub type Bound = HashSet<String>;

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct ResolutionError {
    pub message: String,
    pub loc: Location,
}
type Result<T> = std::result::Result<T, ResolutionError>;
fn add_bound(bound: &Bound, n: &Name) -> Bound {
    let mut b = bound.clone();
    b.insert(n.pretty().into());
    b
}
fn ambiguous(n: &Name) -> bool {
    n.pretty().starts_with("__ambiguous__")
}
pub fn add_unqualified(scope: &mut UnqualifiedScope, bare: &str, internal: Name) {
    let key = bare.to_owned();
    let value = if scope.get(&key).is_none_or(|old| old == &internal) {
        internal
    } else {
        Name::unresolved(&format!("__ambiguous__{bare}"))
    };
    scope.insert(key, value);
}
pub struct Resolver<'a> {
    pub qualified: &'a QualifiedScope,
    pub unqualified: &'a UnqualifiedScope,
    pub constructors: Option<&'a UnqualifiedScope>,
}
impl Resolver<'_> {
    pub fn term(&self, t: &STerm, bound: &Bound) -> Result<STerm> {
        use STermNode::*;
        let rec = |t: &STerm| self.term(t, bound);
        let node = match &*t.node {
            SAnonConstructor { name } => {
                if let Some(n) = self.constructors.and_then(|m| m.get(name)) {
                    SVar { name: n.clone() }
                } else {
                    return Ok(t.clone());
                }
            }
            SQualifiedVar { qualifier, name } => {
                if let Some(n) = self
                    .qualified
                    .get(&(qualifier.clone(), name.pretty().into()))
                {
                    SVar { name: n.clone() }
                } else if !self.qualified.iter().any(|((q, _), _)| q == qualifier) {
                    let receiver = if let Some((q, n)) = qualifier.rsplit_once('.') {
                        rec(&STerm::qualified(q, n, t.loc.clone()))?
                    } else {
                        STerm::var(Name::unresolved(qualifier), t.loc.clone())
                    };
                    SApplication {
                        fun: STerm::new(
                            SMethodSelector {
                                method: name.clone(),
                            },
                            t.loc.clone(),
                        ),
                        arg: receiver,
                    }
                } else {
                    return Err(ResolutionError {
                        message: format!(
                            "Name '{}' not found in module '{qualifier}'",
                            name.pretty()
                        ),
                        loc: t.loc.clone(),
                    });
                }
            }
            SVar { name } if !bound.contains(name.pretty()) => {
                let Some(n) = self.unqualified.get(&name.pretty().to_owned()) else {
                    return Ok(t.clone());
                };
                if ambiguous(n) {
                    return Err(ResolutionError {
                        message: format!(
                            "Ambiguous unqualified name '{}'; use a module qualifier or import alias",
                            name.pretty()
                        ),
                        loc: t.loc.clone(),
                    });
                }
                SVar { name: n.clone() }
            }
            SApplication { fun, arg } => SApplication {
                fun: rec(fun)?,
                arg: rec(arg)?,
            },
            SAbstraction { var_name, body } => SAbstraction {
                var_name: var_name.clone(),
                body: self.term(body, &add_bound(bound, var_name))?,
            },
            SLet {
                var_name,
                var_value,
                body,
                multiplicity,
            } => SLet {
                var_name: var_name.clone(),
                var_value: var_value.as_ref().map(rec).transpose()?,
                body: self.term(body, &add_bound(bound, var_name))?,
                multiplicity: *multiplicity,
            },
            SRec {
                var_name,
                var_type,
                var_value,
                body,
                decreasing_by,
                multiplicity,
                ..
            } => {
                let inner = add_bound(bound, var_name);
                let decreasing_by = decreasing_by
                    .iter()
                    .map(|m| self.term(m, &inner))
                    .collect::<Result<_>>()?;
                let var_type = self.ty(var_type, bound)?;
                SRec {
                    var_name: var_name.clone(),
                    var_type,
                    var_value: self.term(var_value, &inner)?,
                    body: self.term(body, &inner)?,
                    decreasing_by,
                    multiplicity: *multiplicity,
                    mutual_group_id: None,
                    companions: vec![],
                }
            }
            SIf {
                cond,
                then,
                otherwise,
            } => SIf {
                cond: rec(cond)?,
                then: rec(then)?,
                otherwise: rec(otherwise)?,
            },
            SAnnotation { expr, ty } => {
                let ty = self.ty(ty, bound)?;
                SAnnotation {
                    expr: rec(expr)?,
                    ty,
                }
            }
            STypeApplication { body, ty } => STypeApplication {
                body: rec(body)?,
                ty: ty.clone(),
            },
            SRefinementApplication { body, refinement } => SRefinementApplication {
                body: rec(body)?,
                refinement: rec(refinement)?,
            },
            STypeAbstraction { name, kind, body } => STypeAbstraction {
                name: name.clone(),
                kind: kind.clone(),
                body: rec(body)?,
            },
            SRefinementAbstraction { name, sort, body } => SRefinementAbstraction {
                name: name.clone(),
                sort: sort.clone(),
                body: rec(body)?,
            },
            SMatch {
                scrutinee,
                branches,
            } => {
                let scrutinee = rec(scrutinee)?;
                let branches = branches
                    .iter()
                    .map(|b| {
                        let mut inner = bound.clone();
                        inner.extend(b.binders.iter().map(|n| n.pretty().to_owned()));
                        let body = self.term(&b.body, &inner)?;
                        let qualifier = self.pattern_qualifier(b)?;
                        Ok(SMatchBranch {
                            body,
                            qualifier,
                            ..b.clone()
                        })
                    })
                    .collect::<Result<_>>()?;
                SMatch {
                    scrutinee,
                    branches,
                }
            }
            _ => return Ok(t.clone()),
        };
        Ok(STerm::new(node, t.loc.clone()))
    }
    fn pattern_qualifier(&self, b: &SMatchBranch) -> Result<Option<String>> {
        if b.qualifier.is_some() {
            return Ok(b.qualifier.clone());
        }
        let bare = b.constructor.pretty().to_owned();
        let Some(resolved) = self.unqualified.get(&bare) else {
            return Ok(None);
        };
        if ambiguous(resolved) {
            return Err(ResolutionError {
                message: format!("Ambiguous constructor '{bare}'; use a datatype qualifier"),
                loc: b.loc.clone(),
            });
        }
        for ((qual, member), target) in self.qualified.iter() {
            if member == &bare
                && target == resolved
                && self.qualified.get(&(qual.clone(), "rec".into())).is_some()
            {
                return Ok(Some(qual.clone()));
            }
        }
        Ok(None)
    }
    pub fn ty(&self, t: &SType, bound: &Bound) -> Result<SType> {
        use STypeNode::*;
        let rec = |t: &SType| self.ty(t, bound);
        let node = match &*t.node {
            SRefinedType {
                name,
                ty,
                refinement,
            } => SRefinedType {
                name: name.clone(),
                ty: rec(ty)?,
                refinement: self.term(refinement, &add_bound(bound, name))?,
            },
            SAbstractionType {
                var_name,
                var_type,
                ty,
                multiplicity,
                ..
            } => SAbstractionType {
                var_name: var_name.clone(),
                var_type: rec(var_type)?,
                ty: self.ty(ty, &add_bound(bound, var_name))?,
                multiplicity: *multiplicity,
                is_instance: false,
            },
            STypePolymorphism { name, kind, body } => STypePolymorphism {
                name: name.clone(),
                kind: kind.clone(),
                body: rec(body)?,
            },
            SRefinementPolymorphism { name, sort, body } => SRefinementPolymorphism {
                name: name.clone(),
                sort: rec(sort)?,
                body: rec(body)?,
            },
            STypeConstructor {
                name,
                args,
                refinements,
            } => STypeConstructor {
                name: name.clone(),
                args: args.iter().map(rec).collect::<Result<_>>()?,
                refinements: refinements
                    .iter()
                    .map(|p| self.term(p, bound))
                    .collect::<Result<_>>()?,
            },
            STypeVar { .. } => return Ok(t.clone()),
        };
        Ok(SType::new(node, t.loc.clone()))
    }
    pub fn definition(&self, d: &Definition) -> Result<Definition> {
        let arg_names: Bound = d.args.iter().map(|(n, _)| n.pretty().to_owned()).collect();
        let new_body = self.term(&d.body, &arg_names)?;
        let mut seen = Bound::new();
        let mut new_args = Vec::new();
        for (n, t) in &d.args {
            new_args.push((n.clone(), self.ty(t, &seen)?));
            seen.insert(n.pretty().into());
        }
        let new_type = self.ty(&d.ty, &arg_names)?;
        let empty = Bound::new();
        let new_decorators = d
            .decorators
            .iter()
            .map(|dec| {
                Ok(Decorator {
                    macro_args: dec
                        .macro_args
                        .iter()
                        .map(|t| self.term(t, &empty))
                        .collect::<Result<_>>()?,
                    named_args: dec
                        .named_args
                        .iter()
                        .map(|(n, t)| Ok((n.clone(), self.term(t, &empty)?)))
                        .collect::<Result<_>>()?,
                    ..dec.clone()
                })
            })
            .collect::<Result<Vec<_>>>()?;
        let new_decreasing = d
            .decreasing_by
            .iter()
            .map(|m| self.term(m, &arg_names))
            .collect::<Result<Vec<_>>>()?;
        // Python's identity fast path preserves every field; fresh construction
        // below intentionally mirrors its omitted metadata (not a bug fix).
        let eq_terms = |a: &[STerm], b: &[STerm]| {
            a.len() == b.len() && a.iter().zip(b).all(|(a, b)| a.source_eq(b))
        };
        let unchanged_decorators = new_decorators.iter().zip(&d.decorators).all(|(a, b)| {
            a.name == b.name
                && a.loc == b.loc
                && eq_terms(&a.macro_args, &b.macro_args)
                && a.named_args.len() == b.named_args.len()
                && a.named_args
                    .iter()
                    .zip(&b.named_args)
                    .all(|((an, at), (bn, bt))| an == bn && at.source_eq(bt))
        });
        if Arc::ptr_eq(&new_body.node, &d.body.node)
            && Arc::ptr_eq(&new_type.node, &d.ty.node)
            && new_args
                .iter()
                .zip(&d.args)
                .all(|((an, at), (bn, bt))| an == bn && at.source_eq(bt))
            && unchanged_decorators
            && eq_terms(&new_decreasing, &d.decreasing_by)
        {
            return Ok(d.clone());
        }
        Ok(Definition {
            body: new_body,
            args: new_args,
            ty: new_type,
            decorators: new_decorators,
            decreasing_by: new_decreasing,
            mutual_group_id: None,
            is_private: false,
            is_theorem: false,
            ..d.clone()
        })
    }
}
pub fn bare_name<'a>(module: &str, name: &'a str) -> &'a str {
    name.strip_prefix(&format!("{module}_")).unwrap_or(name)
}
pub fn module_export_name(module: &str) -> String {
    module.replace('.', "_")
}
pub fn is_native_import(d: &Definition) -> bool {
    matches!(&*d.body.node,STermNode::SApplication{fun,..} if matches!(&*fun.node,STermNode::SVar{name} if name.pretty()=="native_import"))
}
pub fn build_module_scopes(
    defs: &[Definition],
    module: &str,
    qualified: &mut QualifiedScope,
    unqualified: &UnqualifiedScope,
    inductives: &[InductiveDecl],
) -> Result<Vec<Definition>> {
    let mut lq = qualified.clone();
    let mut lu = unqualified.clone();
    let names: HashSet<_> = inductives.iter().map(|i| i.name.pretty()).collect();
    for d in defs {
        if is_native_import(d) {
            continue;
        }
        let bare = bare_name(module, d.name.pretty());
        let internal = Name::new(&format!("{module}_{bare}"), d.name.id().clone());
        lq.insert((module.into(), bare.into()), internal.clone());
        lu.insert(bare.into(), internal.clone());
        if let Some((ty, ctor)) = bare.rsplit_once('_')
            && names.contains(ty)
        {
            lq.insert((ty.into(), ctor.into()), internal);
        }
    }
    let resolver = Resolver {
        qualified: &lq,
        unqualified: &lu,
        constructors: None,
    };
    let mut out = Vec::new();
    for d in defs {
        if is_native_import(d) {
            out.push(d.clone());
            continue;
        }
        let bare = bare_name(module, d.name.pretty());
        let internal = Name::new(&format!("{module}_{bare}"), d.name.id().clone());
        let mut resolved = resolver.definition(d)?;
        resolved.name = internal.clone();
        resolved.is_theorem = false;
        qualified.insert((module.into(), bare.into()), internal);
        out.push(resolved);
    }
    Ok(out)
}
pub fn refresh_inductive_constructor_scopes(
    inductives: &[InductiveDecl],
    defs: &[Definition],
    module: &str,
    qualified: &mut QualifiedScope,
    constructors: &mut UnqualifiedScope,
) {
    let def_by_name: std::collections::HashMap<_, _> =
        defs.iter().map(|d| (d.name.pretty(), &d.name)).collect();
    for d in inductives {
        let name = d.name.pretty();
        for candidate in [format!("{module}_{name}_rec"), format!("{name}_rec")] {
            if let Some(n) = def_by_name.get(candidate.as_str()) {
                qualified.insert((name.into(), "rec".into()), (*n).clone());
                break;
            }
        }
        for cons in &d.constructors {
            let bare = cons.name.pretty();
            for candidate in [format!("{module}_{name}_{bare}"), format!("{name}_{bare}")] {
                if let Some(n) = def_by_name.get(candidate.as_str()) {
                    qualified.insert((name.into(), bare.into()), (*n).clone());
                    if name == module || name.starts_with(&format!("{module}_")) {
                        constructors.insert(bare.into(), (*n).clone());
                    }
                    break;
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ast::default_location,
        name::FreshCounter,
        surface_transform::{parse_expression, parse_program},
    };
    #[test]
    fn local_scope_is_never_captured_by_open_import() {
        let q = QualifiedScope::from_entries([(("M".into(), "x".into()), Name::new("M_x", 42))]);
        let u = UnqualifiedScope::from_entries([("x".into(), Name::new("M_x", 42))]);
        let r = Resolver {
            qualified: &q,
            unqualified: &u,
            constructors: None,
        };
        let t = parse_expression("fun x => x", "test.ae", &mut FreshCounter::default()).unwrap();
        assert_eq!(r.term(&t, &Bound::new()).unwrap(), t);
        let missing = STerm::qualified("M", "missing", default_location());
        assert_eq!(
            r.term(&missing, &Bound::new()).unwrap_err().message,
            "Name 'missing' not found in module 'M'"
        );
        let nested = STerm::qualified("x.double", "double", default_location());
        let res = r.term(&nested, &Bound::new()).unwrap();
        let STermNode::SApplication { fun, arg } = &*res.node else {
            panic!("method call")
        };
        assert!(matches!(*fun.node, STermNode::SMethodSelector { .. }));
        assert!(matches!(*arg.node, STermNode::SApplication { .. }));
    }
    #[test]
    fn module_scope_preserves_sibling_shadowing() {
        let p = parse_program(
            "def f(x:Int):Int := x; def g:Int := f 1;",
            "test.ae",
            &mut FreshCounter::default(),
        )
        .unwrap();
        let mut q = QualifiedScope::default();
        let u = UnqualifiedScope::from_entries([("f".into(), Name::new("Other_f", 33))]);
        let defs = build_module_scopes(&p.definitions, "M", &mut q, &u, &[]).unwrap();
        assert_eq!(defs[0].name.pretty(), "M_f");
        let STermNode::SApplication { fun, .. } = &*defs[1].body.node else {
            panic!("application")
        };
        let STermNode::SVar { name } = &*fun.node else {
            panic!("variable")
        };
        assert_eq!(name.pretty(), "M_f");
    }
}
