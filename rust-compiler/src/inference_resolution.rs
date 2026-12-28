//! Resolve inferred type constraints, preserving the source distinction
//! between compatible base types and unresolved refinement obligations.
use crate::{
    ast::default_location,
    elaboration_types::{InferError, Node, Result, TypeGraph, TypeId},
    name::{FreshCounter, Name},
    surface_ast::{STerm, STermNode, SType},
    surface_equality::term_equality,
    surface_substitute,
};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Debug)]
pub struct Conflict {
    pub requirements: [(TypeId, Option<STerm>); 2],
    pub parameter: Option<String>,
    pub function: Option<STerm>,
}
impl TypeGraph {
    /// Source term substitution resets ordinary type locations but leaves
    /// inference-internal nodes alone. It never mutates bounds.
    pub(crate) fn substitute_value(
        &mut self,
        id: TypeId,
        rep: Option<&STerm>,
        alpha: &Name,
        depth: usize,
    ) -> Result<TypeId> {
        if depth > 512 {
            return Err(InferError::ResourceLimit);
        }
        use Node::*;
        let n = self.node(id).node.clone();
        let go = |g: &mut Self, t| g.substitute_value(t, rep, alpha, depth + 1);
        let n = match n {
            Var(_) => return Ok(id),
            Refined {
                name,
                inner,
                predicate,
            } => Refined {
                name,
                inner: go(self, inner)?,
                predicate: surface_substitute::substitute_optional_term(&predicate, rep, alpha)?,
            },
            Arrow {
                name,
                arg,
                result,
                quantity,
                instance,
            } => Arrow {
                name,
                arg: go(self, arg)?,
                result: go(self, result)?,
                quantity,
                instance,
            },
            Forall { name, kind, body } => Forall {
                name,
                kind,
                body: go(self, body)?,
            },
            RForall { name, sort, body } => RForall {
                sort: go(self, sort)?,
                body: if &name == alpha {
                    body
                } else {
                    go(self, body)?
                },
                name,
            },
            Constructor {
                name,
                args,
                refinements,
            } => Constructor {
                name,
                args: args
                    .into_iter()
                    .map(|t| go(self, t))
                    .collect::<Result<_>>()?,
                refinements: refinements
                    .iter()
                    .map(|p| surface_substitute::substitute_optional_term(p, rep, alpha))
                    .collect::<std::result::Result<_, _>>()?,
            },
            _ => return Ok(id),
        };
        Ok(self.synthetic(n))
    }
    /// Rename an rforall parameter while retaining inference-only graph
    /// nodes. Unlike ordinary value substitution, normalize first and
    /// preserve the entire shadowing rforall (including its sort).
    pub(crate) fn rename_refinement_parameter(
        &mut self,
        id: TypeId,
        old: &Name,
        new: &Name,
        depth: usize,
    ) -> Result<TypeId> {
        if depth > 512 {
            return Err(InferError::ResourceLimit);
        }
        let id = self.normalize(id)?;
        let rec = |g: &mut Self, t| g.rename_refinement_parameter(t, old, new, depth + 1);
        let rep = STerm::var(new.clone(), default_location());
        use Node::*;
        let n = match self.node(id).node.clone() {
            Refined {
                name,
                inner,
                predicate,
            } => Refined {
                name,
                inner: rec(self, inner)?,
                predicate: surface_substitute::substitute_term(&predicate, &rep, old)?,
            },
            Arrow {
                name,
                arg,
                result,
                quantity,
                instance,
            } => Arrow {
                name,
                arg: rec(self, arg)?,
                result: rec(self, result)?,
                quantity,
                instance,
            },
            Forall { name, kind, body } => Forall {
                name,
                kind,
                body: rec(self, body)?,
            },
            RForall { name, .. } if &name == old => return Ok(id),
            RForall { name, sort, body } => RForall {
                name,
                sort: rec(self, sort)?,
                body: rec(self, body)?,
            },
            Constructor {
                name,
                args,
                refinements,
            } => Constructor {
                name,
                args: args
                    .into_iter()
                    .map(|t| rec(self, t))
                    .collect::<Result<_>>()?,
                refinements: refinements
                    .iter()
                    .map(|p| surface_substitute::substitute_term(p, &rep, old))
                    .collect::<std::result::Result<_, _>>()?,
            },
            _ => return Ok(id),
        };
        Ok(self.synthetic(n))
    }
    pub fn resolve_uvars(&mut self, id: TypeId) -> Result<TypeId> {
        self.resolve_at(id, &mut HashSet::new(), 0)
    }
    fn resolve_at(
        &mut self,
        id: TypeId,
        active: &mut HashSet<TypeId>,
        depth: usize,
    ) -> Result<TypeId> {
        if depth > 512 || !active.insert(id) {
            return Err(InferError::ResourceLimit);
        }
        use Node::*;
        let n = self.node(id).clone();
        let mut go = |g: &mut Self, t| g.resolve_at(t, active, depth + 1);
        let node = match n.node {
            UVar(v) => {
                for b in v.lower.iter().chain(&v.upper) {
                    let r = go(self, b.ty)?;
                    if !matches!(self.node(r).node, UVar(_)) {
                        active.remove(&id);
                        return Ok(r);
                    }
                }
                active.remove(&id);
                return Ok(id);
            }
            Applied { head, args } => {
                let head = go(self, head)?;
                let args = args
                    .into_iter()
                    .map(|a| go(self, a))
                    .collect::<Result<_>>()?;
                active.remove(&id);
                return Ok(self.apply_constructor(
                    head,
                    args,
                    n.loc.unwrap_or_else(default_location),
                ));
            }
            Constructor {
                name,
                args,
                refinements,
            } => Constructor {
                name,
                args: args
                    .into_iter()
                    .map(|a| go(self, a))
                    .collect::<Result<_>>()?,
                refinements,
            },
            Refined {
                name,
                inner,
                predicate,
            } => {
                let predicate = match &*predicate.node {
                    STermNode::SApplication { fun, arg }
                        if matches!(&*fun.node, STermNode::SImplicitRefinementHole { .. }) =>
                    {
                        let STermNode::SImplicitRefinementHole { name } = &*fun.node else {
                            unreachable!()
                        };
                        STerm::app(
                            STerm::new(STermNode::SHole { name: name.clone() }, fun.loc.clone()),
                            arg.clone(),
                            predicate.loc.clone(),
                        )
                    }
                    _ => predicate,
                };
                Refined {
                    name,
                    inner: go(self, inner)?,
                    predicate,
                }
            }
            Arrow {
                name,
                arg,
                result,
                quantity,
                instance,
            } => Arrow {
                name,
                arg: go(self, arg)?,
                result: go(self, result)?,
                quantity,
                instance,
            },
            Forall { name, kind, body } => Forall {
                name,
                kind,
                body: go(self, body)?,
            },
            RForall { name, sort, body } => RForall {
                name,
                sort: go(self, sort)?,
                body: go(self, body)?,
            },
            _ => {
                active.remove(&id);
                return Ok(id);
            }
        };
        active.remove(&id);
        Ok(self.allocate(node, n.loc))
    }
    pub fn same_inferred_type(
        &mut self,
        left: TypeId,
        right: TypeId,
        fresh: &mut FreshCounter,
    ) -> Result<bool> {
        self.same_at(left, right, fresh, 0)
    }
    fn same_at(
        &mut self,
        left: TypeId,
        right: TypeId,
        fresh: &mut FreshCounter,
        depth: usize,
    ) -> Result<bool> {
        if depth > 512 {
            return Err(InferError::ResourceLimit);
        }
        use Node::*;
        let l = self.node(left).node.clone();
        let r = self.node(right).node.clone();
        let mut same = |g: &mut Self, a, b| g.same_at(a, b, fresh, depth + 1);
        Ok(match (l, r) {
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
            ) => same(self, i, j)? && term_equality(&p, &q, &HashMap::from([(a, b)])),
            (Refined { inner, .. }, _) => same(self, inner, right)?,
            (_, Refined { inner, .. }) => same(self, left, inner)?,
            (
                Arrow {
                    name: a,
                    arg: i,
                    result: r,
                    quantity: q,
                    instance: ins,
                },
                Arrow {
                    name: b,
                    arg: j,
                    result: s,
                    quantity: p,
                    instance: ins2,
                },
            ) => {
                let common = STerm::var(
                    Name::new("_inferred_binder", fresh.fresh()),
                    default_location(),
                );
                if q != p || ins != ins2 || !self.same_at(i, j, fresh, depth + 1)? {
                    false
                } else {
                    let r = self.substitute_value(r, Some(&common), &a, 0)?;
                    let s = self.substitute_value(s, Some(&common), &b, 0)?;
                    self.same_at(r, s, fresh, depth + 1)?
                }
            }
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
                if a != b
                    || aa.len() != ba.len()
                    || ar.len() != br.len()
                    || !ar
                        .iter()
                        .zip(&br)
                        .all(|(p, q)| term_equality(p, q, &HashMap::new()))
                {
                    false
                } else {
                    for (a, b) in aa.into_iter().zip(ba) {
                        if !same(self, a, b)? {
                            return Ok(false);
                        }
                    }
                    true
                }
            }
            _ => self.equal(left, right),
        })
    }
    fn inferred_hole(&self, id: TypeId) -> bool {
        if let Node::Refined {
            name, predicate, ..
        } = &self.node(id).node
            && let STermNode::SApplication { fun, arg } = &*predicate.node
            && matches!(&*fun.node, STermNode::SHole { .. })
            && matches!(&*arg.node,STermNode::SVar{name:n} if n==name)
        {
            return true;
        }
        false
    }
    pub fn merge_inferred_refinements(
        &mut self,
        l: TypeId,
        r: TypeId,
        fresh: &mut FreshCounter,
    ) -> Result<Option<TypeId>> {
        self.merge_at(l, r, fresh, 0)
    }
    fn merge_at(
        &mut self,
        l: TypeId,
        r: TypeId,
        fresh: &mut FreshCounter,
        depth: usize,
    ) -> Result<Option<TypeId>> {
        if depth > 512 {
            return Err(InferError::ResourceLimit);
        }
        if self.same_inferred_type(l, r, fresh)? {
            return Ok(Some(l));
        }
        use Node::*;
        if self.inferred_hole(l) {
            let Refined {
                name,
                inner,
                predicate,
            } = self.node(l).node.clone()
            else {
                unreachable!()
            };
            let Some(merged) = self.merge_at(inner, self.base(r), fresh, depth + 1)? else {
                return Ok(None);
            };
            let (n, p, loc) = match self.node(r).node.clone() {
                Refined {
                    name, predicate, ..
                } => (name, predicate, self.node(r).loc.clone()),
                _ => (name, predicate, self.node(l).loc.clone()),
            };
            return Ok(Some(self.allocate(
                Refined {
                    name: n,
                    inner: merged,
                    predicate: p,
                },
                loc,
            )));
        }
        if self.inferred_hole(r) {
            return self.merge_at(r, l, fresh, depth + 1);
        }
        match (self.node(l).node.clone(), self.node(r).node.clone()) {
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
            ) if a == b && aa.len() == ba.len() => {
                if ar.len() != br.len()
                    || !ar
                        .iter()
                        .zip(&br)
                        .all(|(p, q)| term_equality(p, q, &HashMap::new()))
                {
                    return Ok(None);
                }
                let mut args = vec![];
                for (a, b) in aa.into_iter().zip(ba) {
                    let Some(t) = self.merge_at(a, b, fresh, depth + 1)? else {
                        return Ok(None);
                    };
                    args.push(t);
                }
                Ok(Some(self.allocate(
                    Constructor {
                        name: a,
                        args,
                        refinements: ar,
                    },
                    self.node(l).loc.clone(),
                )))
            }
            _ => Ok(None),
        }
    }
    pub fn unify_single(&mut self, types: &[TypeId], fresh: &mut FreshCounter) -> Result<TypeId> {
        let top = self.import_surface(&SType::builtin("Top"));
        let types: Vec<_> = types
            .iter()
            .copied()
            .filter(|t| !self.equal(*t, top))
            .collect();
        if types.is_empty() {
            return Ok(self.import_surface(&SType::builtin("Unit")));
        }
        let resolved = types
            .iter()
            .map(|t| self.resolve_uvars(*t))
            .collect::<Result<Vec<_>>>()?;
        let mut result = resolved[0];
        for (original, r) in types[1..].iter().zip(&resolved[1..]) {
            match self.merge_inferred_refinements(result, *r, fresh)? {
                Some(t) => result = t,
                None => {
                    return Err(InferError::Conflict {
                        first: types[0],
                        second: *original,
                        resolved: [result, *r],
                        context: None,
                        source: None,
                    });
                }
            }
        }
        Ok(result)
    }
    /// The reference wraps every inferred variable in a Union of its
    /// reachable leaves. Its auxiliary positive/negative lists are empty.
    pub fn replace_unification_variables(&mut self, id: TypeId) -> Result<TypeId> {
        self.replace_at(id, 0)
    }
    fn replace_at(&mut self, id: TypeId, depth: usize) -> Result<TypeId> {
        if depth > 512 {
            return Err(InferError::ResourceLimit);
        }
        use Node::*;
        let n = self.node(id).clone();
        let go = |g: &mut Self, t| g.replace_at(t, depth + 1);
        let node = match n.node {
            Var(_) => return Ok(id),
            UVar(_) => {
                let v = self.extract_direction(id);
                return Ok(self.allocate(Union(v), None));
            }
            Arrow {
                name,
                arg,
                result,
                quantity,
                ..
            } => Arrow {
                name,
                arg: go(self, arg)?,
                result: go(self, result)?,
                quantity,
                instance: false,
            },
            Refined {
                name,
                inner,
                predicate,
            } => Refined {
                name,
                inner: go(self, inner)?,
                predicate,
            },
            Forall { name, kind, body } => Forall {
                name,
                kind,
                body: go(self, body)?,
            },
            RForall { name, sort, body } => RForall {
                name,
                sort: go(self, sort)?,
                body: go(self, body)?,
            },
            Applied { head, args } => Applied {
                head: go(self, head)?,
                args: args
                    .into_iter()
                    .map(|t| go(self, t))
                    .collect::<Result<_>>()?,
            },
            Constructor {
                name,
                args,
                refinements,
            } => Constructor {
                name,
                args: args
                    .into_iter()
                    .map(|t| go(self, t))
                    .collect::<Result<_>>()?,
                refinements,
            },
            _ => return Err(InferError::Assertion),
        };
        Ok(self.allocate(node, n.loc))
    }
    pub fn remove_unions(&mut self, id: TypeId, fresh: &mut FreshCounter) -> Result<TypeId> {
        self.remove_at(id, fresh, 0)
    }
    fn remove_at(&mut self, id: TypeId, fresh: &mut FreshCounter, depth: usize) -> Result<TypeId> {
        if depth > 512 {
            return Err(InferError::ResourceLimit);
        }
        use Node::*;
        let n = self.node(id).clone();
        let mut go = |g: &mut Self, t| g.remove_at(t, fresh, depth + 1);
        let node = match n.node {
            Union(v) | Intersection(v) => return self.unify_single(&v, fresh),
            Arrow {
                name,
                arg,
                result,
                quantity,
                ..
            } => Arrow {
                name,
                arg: go(self, arg)?,
                result: go(self, result)?,
                quantity,
                instance: false,
            },
            Forall { name, kind, body } => Forall {
                name,
                kind,
                body: go(self, body)?,
            },
            RForall { name, sort, body } => RForall {
                name,
                sort: go(self, sort)?,
                body: go(self, body)?,
            },
            Applied { head, args } => {
                let head = go(self, head)?;
                let args = args
                    .into_iter()
                    .map(|t| go(self, t))
                    .collect::<Result<_>>()?;
                return Ok(self.apply_constructor(
                    head,
                    args,
                    n.loc.unwrap_or_else(default_location),
                ));
            }
            Constructor {
                name,
                args,
                refinements,
            } => Constructor {
                name,
                args: args
                    .into_iter()
                    .map(|t| go(self, t))
                    .collect::<Result<_>>()?,
                refinements,
            },
            Refined {
                name,
                inner,
                predicate,
            } => {
                let inner = go(self, inner)?;
                if has_method(&predicate) {
                    return Err(InferError::PendingMethodResolution);
                }
                Refined {
                    name,
                    inner,
                    predicate,
                }
            }
            _ => return Ok(id),
        };
        Ok(self.allocate(node, n.loc))
    }
    pub fn handle_unification(&mut self, id: TypeId, fresh: &mut FreshCounter) -> Result<TypeId> {
        let t = self.replace_unification_variables(id)?;
        match self.remove_unions(t, fresh) {
            Err(InferError::Conflict {
                first,
                second,
                resolved,
                context: _,
                source: _,
            }) => {
                let c = self.conflict_context(id, [first, second], resolved, None, fresh)?;
                let source = c.requirements[1]
                    .1
                    .clone()
                    .or_else(|| c.requirements[0].1.clone());
                Err(InferError::Conflict {
                    first,
                    second,
                    resolved,
                    context: Some(Box::new(c)),
                    source,
                })
            }
            other => other,
        }
    }
    pub fn base_subtype(&self, sub: TypeId, sup: TypeId) -> bool {
        use Node::*;
        match (&self.node(sub).node, &self.node(sup).node) {
            (Refined { inner, .. }, _) => self.base_subtype(*inner, sup),
            (_, Refined { inner, .. }) => self.base_subtype(sub, *inner),
            (_, Constructor { name, .. }) if name.pretty() == "Top" => true,
            (Var(a), Var(b)) => a == b,
            (
                Constructor {
                    name: a, args: aa, ..
                },
                Constructor {
                    name: b, args: ba, ..
                },
            ) => {
                a == b
                    && aa.len() == ba.len()
                    && aa.iter().zip(ba).all(|(a, b)| self.base_subtype(*a, *b))
            }
            (
                Arrow {
                    arg: a, result: r, ..
                },
                Arrow {
                    arg: b, result: s, ..
                },
            ) => self.base_subtype(*b, *a) && self.base_subtype(*r, *s),
            _ => self.equal(sub, sup),
        }
    }
    fn graph_variables(&self, root: TypeId) -> Vec<TypeId> {
        let mut out = vec![];
        let mut pending = vec![root];
        let mut seen = HashSet::new();
        use Node::*;
        while let Some(t) = pending.pop() {
            if !seen.insert(t) {
                continue;
            }
            match &self.node(t).node {
                UVar(v) => {
                    out.push(t);
                    pending.extend(v.lower.iter().chain(&v.upper).rev().map(|b| b.ty));
                }
                Constructor { args, .. } | Union(args) | Intersection(args) => {
                    pending.extend(args.iter().rev().copied())
                }
                Applied { head, args } => {
                    pending.extend(args.iter().rev().copied());
                    pending.push(*head);
                }
                Arrow { arg, result, .. } => pending.extend([*result, *arg]),
                Refined { inner, .. } | Forall { body: inner, .. } => pending.push(*inner),
                RForall { sort, body, .. } => pending.extend([*body, *sort]),
                Var(_) => {}
            }
        }
        out
    }
    fn matches_requirement(
        &mut self,
        b: TypeId,
        req: TypeId,
        fresh: &mut FreshCounter,
    ) -> Result<bool> {
        if matches!(self.node(b).node, Node::UVar(_)) {
            return Ok(false);
        }
        let t = match self.resolve_uvars(b) {
            Ok(t) => t,
            Err(InferError::ResourceLimit) => return Ok(false),
            Err(e) => return Err(e),
        };
        self.same_inferred_type(t, req, fresh)
    }
    pub(crate) fn attach_polymorphic_context(
        &mut self,
        err: InferError,
        var: TypeId,
        fresh: &mut FreshCounter,
    ) -> Result<InferError> {
        match err {
            InferError::Subtyping {
                sub,
                sup,
                source,
                context: None,
            } => {
                let resolved = [self.resolve_uvars(sub)?, self.resolve_uvars(sup)?];
                let c = self.conflict_context(var, [sub, sup], resolved, source.as_ref(), fresh)?;
                let context = if c.parameter.is_some() {
                    Some(Box::new(c))
                } else {
                    None
                };
                Ok(InferError::Subtyping {
                    sub,
                    sup,
                    source,
                    context,
                })
            }
            other => Ok(other),
        }
    }
    pub fn conflict_context(
        &mut self,
        root: TypeId,
        bounds: [TypeId; 2],
        resolved: [TypeId; 2],
        primary: Option<&STerm>,
        fresh: &mut FreshCounter,
    ) -> Result<Conflict> {
        let vars = self.graph_variables(root);
        let mut sources: [Option<STerm>; 2] = [None, None];
        for i in 0..2 {
            let mut best = None;
            for var in &vars {
                let Node::UVar(v) = self.node(*var).node.clone() else {
                    unreachable!()
                };
                for b in v.lower.iter().chain(&v.upper) {
                    if (b.ty == bounds[i] || self.matches_requirement(b.ty, resolved[i], fresh)?)
                        && let Some(s) = &b.source
                        && let crate::location::Location::File { file, start, end } = &s.loc
                    {
                        let same = matches!(primary.map(|p|&p.loc),Some(crate::location::Location::File{file:f,..}) if f==file);
                        let rank = (
                            same,
                            -(end.line as i64 - start.line as i64),
                            -(end.column as i64 - start.column as i64),
                            start.line,
                            start.column,
                        );
                        if best.is_none_or(|old| rank > old) {
                            best = Some(rank);
                            sources[i] = Some(s.clone());
                        }
                    }
                }
            }
        }
        let primary = primary.or(sources[1].as_ref()).or(sources[0].as_ref());
        let mut owner = None;
        let mut best = None;
        for var in vars {
            let Node::UVar(v) = self.node(var).node.clone() else {
                unreachable!()
            };
            if v.parameter.is_none() {
                continue;
            }
            let dir = self.extract_direction(var);
            let mut compatible = true;
            for r in resolved {
                let mut found = false;
                for b in &dir {
                    if self.matches_requirement(*b, r, fresh)? {
                        found = true;
                        break;
                    }
                }
                if !found {
                    compatible = false;
                    break;
                }
            }
            if !compatible {
                continue;
            }
            let mut direct = true;
            for r in resolved {
                let mut found = false;
                for b in &v.lower {
                    if self.matches_requirement(b.ty, r, fresh)? {
                        found = true;
                        break;
                    }
                }
                if !found {
                    direct = false;
                    break;
                }
            }
            let relevant = if let (Some(t), Some(p)) = (v.function.as_ref(), primary) {
                match (&t.loc, &p.loc) {
                    (
                        crate::location::Location::File { file, start, .. },
                        crate::location::Location::File {
                            file: f, start: s, ..
                        },
                    ) if file == f && (start.line, start.column) <= (s.line, s.column) => {
                        Some((start.line, start.column))
                    }
                    _ => None,
                }
            } else {
                None
            };
            let rank = (direct, relevant.is_some(), relevant.unwrap_or((0, 0)));
            if best.is_none_or(|old| rank > old) {
                best = Some(rank);
                owner = Some(v);
            }
        }
        Ok(Conflict {
            requirements: [
                (resolved[0], sources[0].clone()),
                (resolved[1], sources[1].clone()),
            ],
            parameter: owner.as_ref().and_then(|v| v.parameter.clone()),
            function: owner.and_then(|v| v.function),
        })
    }
}
fn has_method(t: &STerm) -> bool {
    use STermNode::*;
    match &*t.node {
        SMethodSelector { .. } => true,
        SApplication { fun, arg }
        | SRefinementApplication {
            body: fun,
            refinement: arg,
        } => has_method(fun) || has_method(arg),
        SIf {
            cond,
            then,
            otherwise,
        } => has_method(cond) || has_method(then) || has_method(otherwise),
        SLet {
            var_value, body, ..
        } => var_value.as_ref().is_some_and(has_method) || has_method(body),
        SRec {
            var_value, body, ..
        } => has_method(var_value) || has_method(body),
        SAnnotation { expr, .. } | STypeApplication { body: expr, .. } => has_method(expr),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::surface_transform::{parse_expression, parse_type};
    #[test]
    fn incompatible_bounds_retain_original_source_and_parameter() {
        let mut g = TypeGraph::default();
        let mut fresh = FreshCounter::default();
        let f = parse_expression("f", "test.ae", &mut fresh).unwrap();
        let a = parse_expression("1", "test.ae", &mut fresh).unwrap();
        let b = parse_expression("true", "test.ae", &mut fresh).unwrap();
        let u = g.fresh_variable(&mut fresh, None, Some("a".into()), Some(f.clone()));
        let int = g.import_surface(&SType::builtin("Int"));
        let boolean = g.import_surface(&SType::builtin("Bool"));
        g.add_bound(u, false, int, Some(a.clone())).unwrap();
        g.add_bound(u, false, boolean, Some(b.clone())).unwrap();
        let result = g.handle_unification(u, &mut fresh);
        let Err(InferError::Conflict {
            context: Some(c),
            source,
            ..
        }) = result
        else {
            panic!("expected a conflict")
        };
        assert_eq!(c.parameter.as_deref(), Some("a"));
        assert_eq!(c.function, Some(f));
        assert_eq!(
            [c.requirements[0].1.clone(), c.requirements[1].1.clone()],
            [Some(a), Some(b.clone())]
        );
        assert_eq!(source, Some(b));
    }
    #[test]
    fn inferred_arrow_comparison_does_not_ignore_multiplicity() {
        let mut g = TypeGraph::default();
        let mut fresh = FreshCounter::default();
        let a =
            g.import_surface(&parse_type("(x:Int)->{v:Int | v>x}", "test.ae", &mut fresh).unwrap());
        let b =
            g.import_surface(&parse_type("(y:Int)->{v:Int | v>y}", "test.ae", &mut fresh).unwrap());
        let c = g.import_surface(
            &parse_type("(1 y:Int)->{v:Int | v>y}", "test.ae", &mut fresh).unwrap(),
        );
        assert!(g.same_inferred_type(a, b, &mut fresh).unwrap());
        assert!(!g.same_inferred_type(a, c, &mut fresh).unwrap());
    }
}
