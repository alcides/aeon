//! Selection of source typeclass dictionaries. The selected term is evidence
//! to check later, not trusted as a proof at this stage.
use crate::{
    ast::default_location,
    elaborate_term::{ElabResult, Elaborator, Error, Scope, Term, TermNode},
    elaboration_types::{InferError, Node, TypeGraph, TypeId},
    location::Location,
    name::Name,
    surface_ast::STerm,
    typeclasses::Registry,
};
use std::collections::HashSet;
type Substitution = Vec<(Name, TypeId)>;
fn class_match(g: &TypeGraph, a: TypeId, b: TypeId, compatible: bool) -> bool {
    use Node::*;
    match (&g.node(a).node, &g.node(b).node) {
        (Refined { inner, .. }, _) => class_match(g, *inner, b, compatible),
        (_, Refined { inner, .. }) => class_match(g, a, *inner, compatible),
        (Var(_), _) | (_, Var(_)) if compatible => true,
        (Var(a), Var(b)) => a == b,
        (
            Constructor {
                name: a, args: aa, ..
            },
            Constructor {
                name: b, args: ba, ..
            },
        ) => {
            a.pretty() == b.pretty()
                && aa.len() == ba.len()
                && aa
                    .iter()
                    .zip(ba)
                    .all(|(a, b)| class_match(g, *a, *b, compatible))
        }
        (
            Arrow {
                arg: a,
                result: r,
                quantity: m,
                ..
            },
            Arrow {
                arg: b,
                result: s,
                quantity: n,
                ..
            },
        ) if !compatible => {
            m == n && class_match(g, *a, *b, false) && class_match(g, *r, *s, false)
        }
        _ => g.equal(a, b),
    }
}
fn match_instance(
    g: &mut TypeGraph,
    pat: TypeId,
    actual: TypeId,
    foralls: &HashSet<Name>,
    subst: &mut Substitution,
) -> bool {
    use Node::*;
    let p = g.node(pat).node.clone();
    let a = g.node(actual).node.clone();
    if let Refined { inner, .. } = p {
        return match_instance(g, inner, actual, foralls, subst);
    }
    if let Refined { inner, .. } = a {
        return match_instance(g, pat, inner, foralls, subst);
    }
    match (p, a) {
        (Var(n), _) if foralls.contains(&n) => {
            if let Some((_, t)) = subst.iter().find(|(k, _)| *k == n) {
                return class_match(g, *t, actual, false);
            }
            subst.push((n, actual));
            true
        }
        (Var(a), Var(b)) => a == b,
        (
            Constructor {
                name: p, args: pa, ..
            },
            Constructor {
                name: a, args: aa, ..
            },
        ) => {
            if foralls.contains(&p) {
                if aa.len() < pa.len() {
                    return false;
                }
                let split = aa.len() - pa.len();
                let head = g.synthetic(Constructor {
                    name: a,
                    args: aa[..split].to_vec(),
                    refinements: vec![],
                });
                let v = g.synthetic(Var(p));
                match_instance(g, v, head, foralls, subst)
                    && pa
                        .into_iter()
                        .zip(aa[split..].iter().copied())
                        .all(|(p, a)| match_instance(g, p, a, foralls, subst))
            } else {
                p.pretty() == a.pretty()
                    && pa.len() == aa.len()
                    && pa
                        .into_iter()
                        .zip(aa)
                        .all(|(p, a)| match_instance(g, p, a, foralls, subst))
            }
        }
        (
            Arrow {
                arg: p, result: r, ..
            },
            Arrow {
                arg: a, result: s, ..
            },
        ) => match_instance(g, p, a, foralls, subst) && match_instance(g, r, s, foralls, subst),
        _ => false,
    }
}
fn size(g: &TypeGraph, t: TypeId) -> usize {
    match &g.node(t).node {
        Node::Refined { inner, .. } => size(g, *inner),
        Node::Constructor { args, .. } => args
            .iter()
            .fold(1usize, |s, t| s.saturating_add(size(g, *t))),
        Node::Arrow { arg, result, .. } => 1usize
            .saturating_add(size(g, *arg))
            .saturating_add(size(g, *result)),
        _ => 1,
    }
}
fn var(n: Name, loc: Location) -> Term {
    Term::original(&STerm::var(n, loc))
}
impl Elaborator<'_> {
    fn given_instances(&mut self, s: &Scope, r: &Registry) -> ElabResult<Vec<(Term, TypeId)>> {
        let direct = s
            .givens
            .iter()
            .rev()
            .map(|(n, t)| (var(n.clone(), default_location()), *t))
            .collect::<Vec<_>>();
        let mut result = direct.clone();
        for (term, ty) in direct {
            self.given_parents(r, &term, ty, &HashSet::new(), &mut result)?;
        }
        Ok(result)
    }
    fn given_parents(
        &mut self,
        r: &Registry,
        term: &Term,
        ty: TypeId,
        seen: &HashSet<String>,
        out: &mut Vec<(Term, TypeId)>,
    ) -> ElabResult<()> {
        if seen.len() >= 512 || out.len() > 100_000 {
            return Err(InferError::ResourceLimit.into());
        }
        let Node::Constructor { name, args, .. } = self.graph.node(ty).node.clone() else {
            return Ok(());
        };
        if seen.contains(name.pretty()) {
            return Ok(());
        }
        let Some(info) = r.classes.get(name.pretty()) else {
            return Ok(());
        };
        let mut seen = seen.clone();
        seen.insert(name.pretty().into());
        for (projection, parent) in &info.supers {
            let mut projected = var(projection.clone(), default_location());
            let mut parent = self.graph.import_surface(parent);
            for ((formal, _), actual) in info.parameters.iter().zip(&args) {
                projected = Term::synthetic(TermNode::TypeApplication(projected, *actual));
                parent = self
                    .graph
                    .substitute(parent, formal, *actual, false, self.fresh)?;
            }
            projected = Term::synthetic(TermNode::Application(projected, term.clone()));
            out.push((projected.clone(), parent));
            self.given_parents(r, &projected, parent, &seen, out)?;
        }
        Ok(())
    }
    pub(crate) fn resolve_instance(
        &mut self,
        s: &Scope,
        r: &Registry,
        ty: TypeId,
        loc: &Location,
    ) -> ElabResult<Term> {
        self.resolve_instance_at(s, r, ty, loc, &[])
    }
    fn resolve_instance_at(
        &mut self,
        s: &Scope,
        r: &Registry,
        ty: TypeId,
        loc: &Location,
        trail: &[(Name, usize)],
    ) -> ElabResult<Term> {
        if trail.len() > 512 {
            return Err(InferError::ResourceLimit.into());
        }
        let given = self.given_instances(s, r)?;
        for (t, g) in &given {
            if class_match(&self.graph, ty, *g, false) {
                return Ok(t.clone());
            }
        }
        let compatible = given
            .iter()
            .filter(|(_, g)| class_match(&self.graph, ty, *g, true))
            .collect::<Vec<_>>();
        if compatible.len() == 1 {
            return Ok(compatible[0].0.clone());
        }
        let Node::Constructor { name, args, .. } = self.graph.node(ty).node.clone() else {
            return Err(Error::Instance {
                class_name: self.graph.export_surface(ty)?.to_string(),
                head: None,
                loc: loc.clone(),
            });
        };
        let mut candidates = vec![];
        if let Some(instances) = r.instances.get(name.pretty()) {
            for info in instances {
                let mut subst = vec![];
                let foralls = info.foralls.iter().cloned().collect();
                if info.type_args.len() == args.len()
                    && info.type_args.iter().zip(&args).all(|(pat, actual)| {
                        let p = self.graph.import_surface(pat);
                        match_instance(&mut self.graph, p, *actual, &foralls, &mut subst)
                    })
                {
                    candidates.push((info, subst))
                }
            }
        }
        if candidates.is_empty() {
            return Err(Error::Instance {
                class_name: name.pretty().into(),
                head: args.first().and_then(|a| self.base_name(*a)),
                loc: loc.clone(),
            });
        }
        if candidates.len() > 1 {
            return Err(Error::Class {
                message: format!(
                    "Ambiguous instance for '{}'",
                    self.graph.export_surface(ty)?
                ),
                loc: loc.clone(),
            });
        }
        let (info, subst) = candidates.pop().unwrap();
        let size = size(&self.graph, ty);
        if trail
            .iter()
            .any(|(n, old)| *n == info.dict_name && size >= *old)
        {
            return Err(Error::Class {
                message: format!(
                    "Non-terminating instance resolution for '{}'",
                    self.graph.export_surface(ty)?
                ),
                loc: loc.clone(),
            });
        }
        let mut term = var(info.dict_name.clone(), loc.clone());
        for fa in &info.foralls {
            let Some((_, t)) = subst.iter().find(|(n, _)| n == fa) else {
                return Err(Error::Class {
                    message: format!(
                        "Unresolved instance parameter '{}' for '{}'",
                        fa,
                        self.graph.export_surface(ty)?
                    ),
                    loc: loc.clone(),
                });
            };
            term = Term::new(TermNode::TypeApplication(term, *t), loc.clone());
        }
        let mut trail = trail.to_vec();
        trail.push((info.dict_name.clone(), size));
        for constraint in &info.constraints {
            let mut constraint = self.graph.import_surface(constraint);
            for (name, t) in &subst {
                constraint = self
                    .graph
                    .substitute(constraint, name, *t, false, self.fresh)?;
            }
            let evidence = self.resolve_instance_at(s, r, constraint, loc, &trail)?;
            term = Term::new(TermNode::Application(term, evidence), loc.clone());
        }
        Ok(term)
    }
}
