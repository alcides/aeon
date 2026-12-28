//! Typed predicate terms share the elaborator's inference arena. The reference
//! may insert terms with unsolved annotations into a dependent type; those
//! annotations must survive substitution, not be exported early or erased.
use crate::{
    elaborate_term::{MatchBranch, Term, TermNode},
    elaboration_types::{InferError, Node, Result, TypeGraph, TypeId},
    name::Name,
    surface_ast::{STerm, STermNode},
    surface_equality::{Renaming, term_equality},
};
use std::sync::Arc;

impl Term {
    /// Lift ordinary syntax recursively without allocating new inference
    /// variables. Source type object identity is shared via TypeGraph imports.
    pub(crate) fn from_surface(g: &mut TypeGraph, t: &STerm) -> Self {
        use STermNode::*;
        use TermNode as T;
        let node = match &*t.node {
            SAnnotation { expr, ty } => {
                T::Annotation(Self::from_surface(g, expr), g.import_surface(ty))
            }
            SAbstraction { var_name, body } => {
                T::Abstraction(var_name.clone(), Self::from_surface(g, body))
            }
            SApplication { fun, arg } => {
                T::Application(Self::from_surface(g, fun), Self::from_surface(g, arg))
            }
            STypeApplication { body, ty } => {
                T::TypeApplication(Self::from_surface(g, body), g.import_surface(ty))
            }
            SRefinementApplication { body, refinement } => T::RefinementApplication(
                Self::from_surface(g, body),
                Self::from_surface(g, refinement),
            ),
            STypeAbstraction { name, kind, body } => {
                T::TypeAbstraction(name.clone(), kind.clone(), Self::from_surface(g, body))
            }
            SRefinementAbstraction { name, sort, body } => T::RefinementAbstraction(
                name.clone(),
                g.import_surface(sort),
                Self::from_surface(g, body),
            ),
            SInstanceHole { class_type } => T::InstanceHole(g.import_surface(class_type)),
            SLet {
                var_name,
                var_value: Some(v),
                body,
                multiplicity,
            } => T::Let(
                var_name.clone(),
                Self::from_surface(g, v),
                Self::from_surface(g, body),
                *multiplicity,
            ),
            SRec {
                var_name,
                var_type,
                var_value,
                body,
                decreasing_by,
                multiplicity,
                mutual_group_id,
                companions,
            } => T::Rec {
                name: var_name.clone(),
                ty: g.import_surface(var_type),
                value: Self::from_surface(g, var_value),
                body: Self::from_surface(g, body),
                decreasing_by: decreasing_by
                    .iter()
                    .map(|t| Self::from_surface(g, t))
                    .collect(),
                multiplicity: *multiplicity,
                mutual_group_id: mutual_group_id.clone(),
                companions: companions
                    .iter()
                    .map(|(n, t)| (n.clone(), g.import_surface(t)))
                    .collect(),
            },
            SIf {
                cond,
                then,
                otherwise,
            } => T::If(
                Self::from_surface(g, cond),
                Self::from_surface(g, then),
                Self::from_surface(g, otherwise),
            ),
            SMatch {
                scrutinee,
                branches,
            } => T::Match(
                Self::from_surface(g, scrutinee),
                branches
                    .iter()
                    .map(|b| MatchBranch {
                        constructor: b.constructor.clone(),
                        binders: b.binders.clone(),
                        body: Self::from_surface(g, &b.body),
                        qualifier: b.qualifier.clone(),
                        loc: b.loc.clone(),
                    })
                    .collect(),
            ),
            _ => return Self::original(t),
        };
        Self::new(node, t.loc.clone())
    }
    /// Source value substitution, preserving inserted term identity and every
    /// graph annotation. In particular do not visit the replacement again.
    pub(crate) fn substitute_value(
        &self,
        g: &mut TypeGraph,
        rep: &Self,
        alpha: &Name,
        depth: usize,
    ) -> Result<Self> {
        if depth > 512 {
            return Err(InferError::ResourceLimit);
        }
        use TermNode::*;
        let rec = |g: &mut TypeGraph, t: &Term| t.substitute_value(g, rep, alpha, depth + 1);
        let ty = |g: &mut TypeGraph, id| g.substitute_value(id, rep, alpha, depth + 1);
        let node = match &*self.node {
            Original(t) => match &*t.node {
                STermNode::SVar { name } if name == alpha => return Ok(rep.clone()),
                STermNode::SVar { .. }
                | STermNode::SLiteral { .. }
                | STermNode::SHole { .. }
                | STermNode::SImplicitRefinementHole { .. }
                | STermNode::SBy { .. }
                | STermNode::SQualifiedVar { .. }
                | STermNode::SAnonConstructor { .. }
                | STermNode::SMethodSelector { .. } => return Ok(self.clone()),
                _ => return Err(InferError::Assertion),
            },
            Annotation(e, t) => Annotation(rec(g, e)?, ty(g, *t)?),
            Abstraction(n, b) => {
                if n == alpha {
                    return Ok(self.clone());
                }
                Abstraction(n.clone(), rec(g, b)?)
            }
            Application(f, a) => Application(rec(g, f)?, rec(g, a)?),
            TypeApplication(b, t) => TypeApplication(rec(g, b)?, ty(g, *t)?),
            RefinementApplication(b, p) => RefinementApplication(rec(g, b)?, rec(g, p)?),
            TypeAbstraction(n, k, b) => TypeAbstraction(n.clone(), k.clone(), rec(g, b)?),
            RefinementAbstraction(n, t, b) => {
                if n == alpha {
                    return Ok(self.clone());
                }
                RefinementAbstraction(n.clone(), ty(g, *t)?, rec(g, b)?)
            }
            InstanceHole(_) => return Err(InferError::Assertion),
            Let(n, v, b, m) => Let(
                n.clone(),
                rec(g, v)?,
                if n == alpha { b.clone() } else { rec(g, b)? },
                *m,
            ),
            Rec {
                name,
                ty: t,
                value,
                body,
                decreasing_by,
                multiplicity,
                mutual_group_id,
                companions,
            } => {
                let decreasing_by = decreasing_by
                    .iter()
                    .map(|t| rec(g, t))
                    .collect::<Result<_>>()?;
                let companions = companions
                    .iter()
                    .map(|(n, t)| Ok((n.clone(), ty(g, *t)?)))
                    .collect::<Result<_>>()?;
                Rec {
                    name: name.clone(),
                    ty: ty(g, *t)?,
                    value: rec(g, value)?,
                    body: if name == alpha {
                        body.clone()
                    } else {
                        rec(g, body)?
                    },
                    decreasing_by,
                    multiplicity: *multiplicity,
                    mutual_group_id: mutual_group_id.clone(),
                    companions,
                }
            }
            If(c, t, e) => If(rec(g, c)?, rec(g, t)?, rec(g, e)?),
            Match(s, bs) => Match(
                rec(g, s)?,
                bs.iter()
                    .map(|b| {
                        Ok(MatchBranch {
                            constructor: b.constructor.clone(),
                            binders: b.binders.clone(),
                            body: if b.binders.contains(alpha) {
                                b.body.clone()
                            } else {
                                rec(g, &b.body)?
                            },
                            qualifier: b.qualifier.clone(),
                            loc: b.loc.clone(),
                        })
                    })
                    .collect::<Result<_>>()?,
            ),
        };
        Ok(Self::new(node, self.loc.clone()))
    }
    /// Dataclass equality differs from alpha equality, and compares type
    /// annotations through the graph, including live unification bounds.
    /// The caller shares its cycle guard with the graph type comparator.
    pub(crate) fn source_eq_by(
        &self,
        other: &Self,
        eq_type: &mut impl FnMut(TypeId, TypeId) -> bool,
    ) -> bool {
        if Arc::ptr_eq(&self.node, &other.node) && self.loc == other.loc {
            return true;
        }
        use TermNode::*;
        let eq = |a: &Term, b: &Term, ty: &mut _| a.source_eq_by(b, ty);
        let loc = self.loc == other.loc;
        match (&*self.node, &*other.node) {
            (Original(a), Original(b)) => a.source_eq(b),
            (Annotation(a, _), Annotation(b, _)) => eq(a, b, eq_type),
            (Application(a, x), Application(b, y)) => eq(a, b, eq_type) && eq(x, y, eq_type),
            (Abstraction(a, x), Abstraction(b, y)) => a == b && eq(x, y, eq_type),
            (TypeApplication(a, t), TypeApplication(b, u)) => {
                loc && eq(a, b, eq_type) && eq_type(*t, *u)
            }
            (RefinementApplication(a, x), RefinementApplication(b, y)) => {
                loc && eq(a, b, eq_type) && eq(x, y, eq_type)
            }
            (TypeAbstraction(a, k, x), TypeAbstraction(b, l, y)) => {
                loc && a == b && k == l && eq(x, y, eq_type)
            }
            (RefinementAbstraction(a, t, x), RefinementAbstraction(b, u, y)) => {
                loc && a == b && eq_type(*t, *u) && eq(x, y, eq_type)
            }
            (InstanceHole(a), InstanceHole(b)) => eq_type(*a, *b),
            (Let(a, v, x, m), Let(b, w, y, n)) => {
                a == b && m == n && eq(v, w, eq_type) && eq(x, y, eq_type)
            }
            (
                Rec {
                    name: a,
                    ty: t,
                    value: v,
                    body: x,
                    decreasing_by: d,
                    multiplicity: m,
                    mutual_group_id: i,
                    ..
                },
                Rec {
                    name: b,
                    ty: u,
                    value: w,
                    body: y,
                    decreasing_by: e,
                    multiplicity: n,
                    mutual_group_id: j,
                    ..
                },
            ) => {
                a == b
                    && m == n
                    && i == j
                    && eq_type(*t, *u)
                    && eq(v, w, eq_type)
                    && eq(x, y, eq_type)
                    && d.len() == e.len()
                    && d.iter().zip(e).all(|(a, b)| eq(a, b, eq_type))
            }
            (If(a, v, x), If(b, w, y)) => {
                eq(a, b, eq_type) && eq(v, w, eq_type) && eq(x, y, eq_type)
            }
            (Match(a, as_), Match(b, bs)) => {
                loc && eq(a, b, eq_type)
                    && as_.len() == bs.len()
                    && as_.iter().zip(bs).all(|(a, b)| {
                        a.constructor == b.constructor
                            && a.binders == b.binders
                            && a.qualifier == b.qualifier
                            && a.loc == b.loc
                            && eq(&a.body, &b.body, eq_type)
                    })
            }
            _ => false,
        }
    }
    pub(crate) fn alpha_eq(&self, g: &TypeGraph, other: &Self, map: &Renaming) -> bool {
        use TermNode::*;
        let eq = |a: &Term, b: &Term| a.alpha_eq(g, b, map);
        let renamed = |a: &Name, b: &Name| {
            let mut m = map.clone();
            m.insert(a.clone(), b.clone());
            m
        };
        let ty = |a, b| g.alpha_type_eq(a, b, map);
        match (&*self.node, &*other.node) {
            (Original(a), Original(b)) => term_equality(a, b, map),
            (Annotation(a, t), Annotation(b, u))
            | (TypeApplication(a, t), TypeApplication(b, u)) => eq(a, b) && ty(*t, *u),
            (Application(a, x), Application(b, y))
            | (RefinementApplication(a, x), RefinementApplication(b, y)) => eq(a, b) && eq(x, y),
            (Abstraction(a, x), Abstraction(b, y)) => x.alpha_eq(g, y, &renamed(a, b)),
            (TypeAbstraction(a, k, x), TypeAbstraction(b, l, y)) => {
                k == l && x.alpha_eq(g, y, &renamed(a, b))
            }
            (RefinementAbstraction(a, t, x), RefinementAbstraction(b, u, y)) => {
                ty(*t, *u) && x.alpha_eq(g, y, &renamed(a, b))
            }
            (Let(a, v, x, _), Let(b, w, y, _)) => eq(v, w) && x.alpha_eq(g, y, &renamed(a, b)),
            (
                Rec {
                    name: a,
                    ty: t,
                    value: v,
                    body: x,
                    decreasing_by: d,
                    ..
                },
                Rec {
                    name: b,
                    ty: u,
                    value: w,
                    body: y,
                    decreasing_by: e,
                    ..
                },
            ) => {
                let m = renamed(a, b);
                v.alpha_eq(g, w, &m)
                    && ty(*t, *u)
                    && x.alpha_eq(g, y, &m)
                    && d.len() == e.len()
                    && d.iter().zip(e).all(|(a, b)| a.alpha_eq(g, b, &m))
            }
            (If(a, v, x), If(b, w, y)) => eq(a, b) && eq(v, w) && eq(x, y),
            // The source alpha comparison does not have cases for these.
            _ => false,
        }
    }
    /// Method traversal used by the source's resolve_refinement_methods.
    /// Preserve its deliberately limited recursive cases.
    pub(crate) fn has_method(&self) -> bool {
        use TermNode::*;
        match &*self.node {
            Original(t) => matches!(&*t.node, STermNode::SMethodSelector { .. }),
            Application(f, a) | RefinementApplication(f, a) => f.has_method() || a.has_method(),
            If(c, t, e) => c.has_method() || t.has_method() || e.has_method(),
            Let(_, v, b, _)
            | Rec {
                value: v, body: b, ..
            } => v.has_method() || b.has_method(),
            Annotation(e, _) | TypeApplication(e, _) => e.has_method(),
            _ => false,
        }
    }
}
impl TypeGraph {
    /// Alpha comparison in the reference sugar equality relation returns false
    /// for unification variables (even the same variable), unions and applied
    /// internal constructors; do not conflate this with graph dataclass equality.
    pub(crate) fn alpha_type_eq(&self, a: TypeId, b: TypeId, map: &Renaming) -> bool {
        use Node::*;
        let eq = |a, b| self.alpha_type_eq(a, b, map);
        let rename = |a: &Name, b: &Name| {
            let mut m = map.clone();
            m.insert(a.clone(), b.clone());
            m
        };
        match (&self.node(a).node, &self.node(b).node) {
            (Var(a), Var(b)) => map.get(a).unwrap_or(a) == b,
            (
                Refined {
                    name: a,
                    inner: i,
                    predicate: p,
                },
                Refined {
                    name: b,
                    inner: j,
                    predicate: q,
                },
            ) => {
                let m = rename(a, b);
                self.alpha_type_eq(*i, *j, &m) && p.alpha_eq(self, q, &m)
            }
            (
                Arrow {
                    name: a,
                    arg: i,
                    result: r,
                    ..
                },
                Arrow {
                    name: b,
                    arg: j,
                    result: s,
                    ..
                },
            ) => eq(*i, *j) && self.alpha_type_eq(*r, *s, &rename(a, b)),
            (
                Constructor {
                    name: a,
                    args: aa,
                    refinements: ar,
                },
                Constructor {
                    name: b,
                    args: ba,
                    refinements: br,
                },
            ) => {
                a == b
                    && aa.len() == ba.len()
                    && ar.len() == br.len()
                    && aa.iter().zip(ba).all(|(a, b)| eq(*a, *b))
                    && ar.iter().zip(br).all(|(a, b)| a.alpha_eq(self, b, map))
            }
            (
                Forall {
                    name: a,
                    kind: k,
                    body: i,
                },
                Forall {
                    name: b,
                    kind: l,
                    body: j,
                },
            ) => k == l && self.alpha_type_eq(*i, *j, &rename(a, b)),
            (
                RForall {
                    name: a,
                    sort: i,
                    body: r,
                },
                RForall {
                    name: b,
                    sort: j,
                    body: s,
                },
            ) => eq(*i, *j) && self.alpha_type_eq(*r, *s, &rename(a, b)),
            _ => false,
        }
    }
}
