//! Compilation-local inference graph. TypeId is object identity, not equality.
//! Mutable bounds refer to arena nodes, so cycles do not leak through Rc links.
//! Inference-only nodes cannot be converted to surface syntax until solved.
use crate::{
    ast::default_location,
    elaborate_term::{Term, TermNode},
    kind::Kind,
    location::Location,
    multiplicity::Multiplicity,
    name::{FreshCounter, Name},
    surface_analysis::get_type_vars,
    surface_ast::{STerm, STermNode, SType, STypeNode},
    surface_substitute::SubstitutionError,
};
use serde::Serialize;
use std::collections::{HashMap, HashSet};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Serialize)]
pub struct TypeId(usize);
#[derive(Clone, Debug)]
pub struct Bound {
    pub ty: TypeId,
    pub source: Option<Term>,
}
#[derive(Clone, Debug)]
pub struct Variable {
    pub name: Name,
    pub kind: Option<Kind>,
    pub lower: Vec<Bound>,
    pub upper: Vec<Bound>,
    pub parameter: Option<String>,
    pub function: Option<STerm>,
}
#[derive(Clone, Debug)]
pub enum Node {
    Var(Name),
    Constructor {
        name: Name,
        args: Vec<TypeId>,
        refinements: Vec<Term>,
    },
    Refined {
        name: Name,
        inner: TypeId,
        predicate: Term,
    },
    Arrow {
        name: Name,
        arg: TypeId,
        result: TypeId,
        quantity: Multiplicity,
        instance: bool,
    },
    Forall {
        name: Name,
        kind: Kind,
        body: TypeId,
    },
    RForall {
        name: Name,
        sort: TypeId,
        body: TypeId,
    },
    Applied {
        head: TypeId,
        args: Vec<TypeId>,
    },
    UVar(Variable),
    Union(Vec<TypeId>),
    Intersection(Vec<TypeId>),
}
#[derive(Clone, Debug)]
pub struct TypeNode {
    pub node: Node,
    pub loc: Option<Location>,
}
#[derive(Debug)]
pub enum InferError {
    InternalType,
    Assertion,
    Substitution(SubstitutionError),
    ResourceLimit,
    PendingMethodResolution,
    Conflict {
        first: TypeId,
        second: TypeId,
        resolved: [TypeId; 2],
        context: Option<Box<crate::inference_resolution::Conflict>>,
        source: Option<Term>,
    },
    Subtyping {
        sub: TypeId,
        sup: TypeId,
        source: Option<Term>,
        context: Option<Box<crate::inference_resolution::Conflict>>,
    },
}
impl From<SubstitutionError> for InferError {
    fn from(e: SubstitutionError) -> Self {
        Self::Substitution(e)
    }
}
pub type Result<T> = std::result::Result<T, InferError>;
#[derive(Default)]
pub struct TypeGraph {
    nodes: Vec<TypeNode>,
    // Source identity is preserved for repeated conversions of the same AST
    // node + location. Keep the source Arc alive for the lifetime of the arena.
    imported: HashMap<(usize, Location), (SType, TypeId)>,
    directions: HashMap<TypeId, Vec<TypeId>>,
    direction_dependencies: HashSet<TypeId>,
}
impl TypeGraph {
    pub fn node(&self, id: TypeId) -> &TypeNode {
        &self.nodes[id.0]
    }
    pub fn variables(&self) -> impl Iterator<Item = (TypeId, &Variable)> {
        self.nodes.iter().enumerate().filter_map(|(i, n)| {
            if let Node::UVar(v) = &n.node {
                Some((TypeId(i), v))
            } else {
                None
            }
        })
    }
    pub fn allocate(&mut self, node: Node, loc: Option<Location>) -> TypeId {
        let id = TypeId(self.nodes.len());
        self.nodes.push(TypeNode { node, loc });
        id
    }
    pub fn synthetic(&mut self, node: Node) -> TypeId {
        self.allocate(node, Some(default_location()))
    }
    pub fn variable(
        &mut self,
        name: Name,
        kind: Option<Kind>,
        parameter: Option<String>,
        function: Option<STerm>,
    ) -> TypeId {
        self.allocate(
            Node::UVar(Variable {
                name,
                kind,
                lower: vec![],
                upper: vec![],
                parameter,
                function,
            }),
            None,
        )
    }
    pub fn fresh_variable(
        &mut self,
        fresh: &mut FreshCounter,
        kind: Option<Kind>,
        parameter: Option<String>,
        function: Option<STerm>,
    ) -> TypeId {
        self.variable(Name::new("tv", fresh.fresh()), kind, parameter, function)
    }
    pub fn import_surface(&mut self, ty: &SType) -> TypeId {
        let key = (std::sync::Arc::as_ptr(&ty.node) as usize, ty.loc.clone());
        if let Some((_, id)) = self.imported.get(&key) {
            return *id;
        }
        use STypeNode::*;
        let node = match &*ty.node {
            STypeVar { name } => Node::Var(name.clone()),
            STypeConstructor {
                name,
                args,
                refinements,
            } => Node::Constructor {
                name: name.clone(),
                args: args.iter().map(|t| self.import_surface(t)).collect(),
                refinements: refinements
                    .iter()
                    .map(|p| Term::from_surface(self, p))
                    .collect(),
            },
            SRefinedType {
                name,
                ty,
                refinement,
            } => Node::Refined {
                name: name.clone(),
                inner: self.import_surface(ty),
                predicate: Term::from_surface(self, refinement),
            },
            SAbstractionType {
                var_name,
                var_type,
                ty,
                multiplicity,
                is_instance,
            } => Node::Arrow {
                name: var_name.clone(),
                arg: self.import_surface(var_type),
                result: self.import_surface(ty),
                quantity: *multiplicity,
                instance: *is_instance,
            },
            STypePolymorphism { name, kind, body } => Node::Forall {
                name: name.clone(),
                kind: kind.clone(),
                body: self.import_surface(body),
            },
            SRefinementPolymorphism { name, sort, body } => Node::RForall {
                name: name.clone(),
                sort: self.import_surface(sort),
                body: self.import_surface(body),
            },
        };
        let id = self.allocate(node, Some(ty.loc.clone()));
        self.imported.insert(key, (ty.clone(), id));
        id
    }
    pub fn export_surface(&self, id: TypeId) -> Result<SType> {
        self.export_at(id, 0)
    }
    pub(crate) fn export_at(&self, id: TypeId, depth: usize) -> Result<SType> {
        if depth > 512 {
            return Err(InferError::ResourceLimit);
        }
        use Node::*;
        let n = self.node(id);
        let go = |t| self.export_at(t, depth + 1);
        let ty = match &n.node {
            Var(name) => STypeNode::STypeVar { name: name.clone() },
            Constructor {
                name,
                args,
                refinements,
            } => STypeNode::STypeConstructor {
                name: name.clone(),
                args: args.iter().map(|t| go(*t)).collect::<Result<_>>()?,
                refinements: refinements
                    .iter()
                    .map(|p| p.export_at(self, depth + 1))
                    .collect::<Result<_>>()?,
            },
            Refined {
                name,
                inner,
                predicate,
            } => STypeNode::SRefinedType {
                name: name.clone(),
                ty: go(*inner)?,
                refinement: predicate.export_at(self, depth + 1)?,
            },
            Arrow {
                name,
                arg,
                result,
                quantity,
                instance,
            } => STypeNode::SAbstractionType {
                var_name: name.clone(),
                var_type: go(*arg)?,
                ty: go(*result)?,
                multiplicity: *quantity,
                is_instance: *instance,
            },
            Forall { name, kind, body } => STypeNode::STypePolymorphism {
                name: name.clone(),
                kind: kind.clone(),
                body: go(*body)?,
            },
            RForall { name, sort, body } => STypeNode::SRefinementPolymorphism {
                name: name.clone(),
                sort: go(*sort)?,
                body: go(*body)?,
            },
            _ => return Err(InferError::InternalType),
        };
        Ok(SType::new(
            ty,
            n.loc.clone().ok_or(InferError::InternalType)?,
        ))
    }
    pub fn base(&self, id: TypeId) -> TypeId {
        match self.node(id).node {
            Node::Refined { inner, .. } => inner,
            _ => id,
        }
    }
    pub fn apply_constructor(&mut self, head: TypeId, args: Vec<TypeId>, loc: Location) -> TypeId {
        let head = self.base(head);
        let n = match self.node(head).node.clone() {
            Node::Var(name) => Node::Constructor {
                name,
                args,
                refinements: vec![],
            },
            Node::Constructor {
                name,
                args: mut previous,
                refinements,
            } => {
                previous.extend(args);
                Node::Constructor {
                    name,
                    args: previous,
                    refinements,
                }
            }
            Node::Applied {
                head,
                args: mut previous,
            } => {
                previous.extend(args);
                Node::Applied {
                    head,
                    args: previous,
                }
            }
            _ => Node::Applied { head, args },
        };
        self.allocate(n, Some(loc))
    }
    pub(crate) fn normalize(&mut self, id: TypeId) -> Result<TypeId> {
        if let Node::Refined {
            name,
            inner,
            predicate,
        } = self.node(id).node.clone()
            && let Node::Refined {
                name: inner_name,
                inner,
                predicate: inner_pred,
            } = self.node(inner).node.clone()
        {
            let v = Term::original(&STerm::var(name.clone(), default_location()));
            let left = inner_pred.substitute_value(self, &v, &inner_name, 0)?;
            let p = Term::synthetic(TermNode::Application(
                Term::synthetic(TermNode::Application(
                    Term::original(&STerm::var(Name::new("&&", 0), default_location())),
                    left,
                )),
                predicate,
            ));
            return Ok(self.synthetic(Node::Refined {
                name,
                inner,
                predicate: p,
            }));
        }
        Ok(id)
    }
    pub fn free_type_vars(&self, id: TypeId, include_bound: bool) -> HashSet<Name> {
        fn go(g: &TypeGraph, id: TypeId, all: bool, path: &mut HashSet<TypeId>) -> HashSet<Name> {
            if !path.insert(id) {
                return HashSet::new();
            }
            let mut out = HashSet::new();
            let children = match &g.node(id).node {
                Node::Var(n) => {
                    out.insert(n.clone());
                    vec![]
                }
                Node::Constructor { name, args, .. } => {
                    if name.pretty().chars().next().is_some_and(char::is_lowercase) {
                        out.insert(name.clone());
                    }
                    args.clone()
                }
                Node::Refined { inner, .. } => vec![*inner],
                Node::Arrow { arg, result, .. } => vec![*arg, *result],
                Node::Forall { name, body, .. } => {
                    out = go(g, *body, all, path);
                    if all {
                        out.insert(name.clone());
                    } else {
                        out.remove(name);
                    }
                    vec![]
                }
                Node::RForall { sort, body, .. } => vec![*sort, *body],
                Node::Applied { head, args } => {
                    std::iter::once(*head).chain(args.iter().copied()).collect()
                }
                Node::UVar(v) => v.lower.iter().chain(&v.upper).map(|b| b.ty).collect(),
                Node::Union(v) | Node::Intersection(v) => v.clone(),
            };
            for c in children {
                out.extend(go(g, c, all, path));
            }
            path.remove(&id);
            out
        }
        go(self, id, include_bound, &mut HashSet::new())
    }
    pub fn substitute(
        &mut self,
        id: TypeId,
        alpha: &Name,
        beta: TypeId,
        instantiation: bool,
        fresh: &mut FreshCounter,
    ) -> Result<TypeId> {
        self.substitute_at(id, alpha, beta, instantiation, fresh, 0)
    }
    fn substitute_at(
        &mut self,
        id: TypeId,
        alpha: &Name,
        beta: TypeId,
        inst: bool,
        fresh: &mut FreshCounter,
        depth: usize,
    ) -> Result<TypeId> {
        if depth > 512 {
            return Err(InferError::ResourceLimit);
        }
        let id = self.normalize(id)?;
        let n = self.node(id).clone();
        let mut rec = |g: &mut Self, t| g.substitute_at(t, alpha, beta, inst, fresh, depth + 1);
        let node = match n.node {
            Node::Var(name) => return Ok(if &name == alpha { beta } else { id }),
            Node::Refined {
                name,
                inner,
                predicate,
            } => {
                let inner = rec(self, inner)?;
                let r = self.allocate(
                    Node::Refined {
                        name,
                        inner,
                        predicate,
                    },
                    n.loc,
                );
                return self.normalize(r);
            }
            Node::Arrow {
                name,
                arg,
                result,
                quantity,
                instance,
            } => Node::Arrow {
                name,
                arg: rec(self, arg)?,
                result: rec(self, result)?,
                quantity,
                instance,
            },
            Node::Forall {
                mut name,
                kind,
                mut body,
            } => {
                if &name == alpha {
                    return Ok(id);
                }
                if self.free_type_vars(beta, false).contains(&name) {
                    let mut forbidden = self.free_type_vars(body, true);
                    forbidden.extend(self.free_type_vars(beta, true));
                    forbidden.insert(name.clone());
                    forbidden.insert(alpha.clone());
                    let mut new = Name::new(name.pretty(), fresh.fresh());
                    while forbidden.contains(&new) {
                        new = Name::new(name.pretty(), fresh.fresh());
                    }
                    let v = self.synthetic(Node::Var(new.clone()));
                    body = self.substitute_at(body, &name, v, inst, fresh, depth + 1)?;
                    name = new;
                }
                Node::Forall {
                    name,
                    kind,
                    body: self.substitute_at(body, alpha, beta, inst, fresh, depth + 1)?,
                }
            }
            Node::RForall { name, sort, body } => Node::RForall {
                name,
                sort: rec(self, sort)?,
                body: rec(self, body)?,
            },
            Node::Constructor {
                name,
                args,
                refinements,
            } => {
                let args = args
                    .into_iter()
                    .map(|a| rec(self, a))
                    .collect::<Result<_>>()?;
                if &name == alpha {
                    return Ok(self.apply_constructor(
                        beta,
                        args,
                        n.loc.unwrap_or_else(default_location),
                    ));
                }
                Node::Constructor {
                    name,
                    args,
                    refinements,
                }
            }
            Node::Applied { head, args } => {
                let head = rec(self, head)?;
                let args = args
                    .into_iter()
                    .map(|a| rec(self, a))
                    .collect::<Result<_>>()?;
                return Ok(self.apply_constructor(
                    head,
                    args,
                    n.loc.unwrap_or_else(default_location),
                ));
            }
            _ if inst => return Err(InferError::Assertion),
            _ => return Ok(id),
        };
        Ok(self.allocate(node, n.loc))
    }
    fn invalidate(&mut self, var: TypeId) {
        if self.direction_dependencies.contains(&var) {
            self.directions.clear();
            self.direction_dependencies.clear();
        }
    }
    pub fn add_bound(
        &mut self,
        var: TypeId,
        upper: bool,
        ty: TypeId,
        source: Option<STerm>,
    ) -> Result<()> {
        let source = source.map(|t| Term::from_surface(self, &t));
        self.add_bound_term(var, upper, ty, source)
    }
    pub(crate) fn add_bound_term(
        &mut self,
        var: TypeId,
        upper: bool,
        ty: TypeId,
        source: Option<Term>,
    ) -> Result<()> {
        let Node::UVar(v) = &mut self.nodes[var.0].node else {
            return Err(InferError::Assertion);
        };
        let bounds = if upper { &mut v.upper } else { &mut v.lower };
        // Explicit bound recording is used by explicit type applications,
        // which append even when already constrained.
        let source = if let Some(source) = source {
            for b in bounds.iter_mut().filter(|b| b.ty == ty) {
                b.source = Some(source.clone());
            }
            Some(source)
        } else {
            bounds
                .iter()
                .find(|b| b.ty == ty)
                .and_then(|b| b.source.clone())
        };
        bounds.push(Bound { ty, source });
        self.invalidate(var);
        Ok(())
    }
    pub fn constrain_upper(&mut self, var: TypeId, ty: TypeId) -> Result<()> {
        self.add_bound(var, true, self.base(ty), None)
    }
    pub(crate) fn polymorphic_variable(
        &mut self,
        name: &Name,
        kind: Option<Kind>,
        mut source: Option<STerm>,
        fresh: &mut FreshCounter,
    ) -> TypeId {
        while let Some(t) = source.take() {
            match &*t.node {
                STermNode::SApplication { fun, .. } => source = Some(fun.clone()),
                STermNode::STypeApplication { body, .. }
                | STermNode::SRefinementApplication { body, .. } => source = Some(body.clone()),
                STermNode::SVar { .. } => {
                    source = Some(t);
                    break;
                }
                _ => break,
            }
        }
        self.fresh_variable(fresh, kind, Some(name.pretty().into()), source)
    }
    /// Structural subtyping constraints, not refinement verification.
    pub fn unify(
        &mut self,
        sub: TypeId,
        sup: TypeId,
        source: Option<STerm>,
        type_vars: &HashSet<Name>,
        fresh: &mut FreshCounter,
    ) -> Result<Vec<TypeId>> {
        let source = source.map(|t| Term::from_surface(self, &t));
        self.unify_term(sub, sup, source, type_vars, fresh)
    }
    pub(crate) fn unify_term(
        &mut self,
        sub: TypeId,
        sup: TypeId,
        source: Option<Term>,
        type_vars: &HashSet<Name>,
        fresh: &mut FreshCounter,
    ) -> Result<Vec<TypeId>> {
        let mut fuel = 100_000;
        self.unify_at(sub, sup, source.as_ref(), type_vars, fresh, 0, &mut fuel)
    }
    #[allow(clippy::too_many_arguments)]
    fn unify_at(
        &mut self,
        sub: TypeId,
        sup: TypeId,
        source: Option<&Term>,
        type_vars: &HashSet<Name>,
        fresh: &mut FreshCounter,
        depth: usize,
        fuel: &mut usize,
    ) -> Result<Vec<TypeId>> {
        if depth > 512 || *fuel == 0 {
            return Err(InferError::ResourceLimit);
        }
        *fuel -= 1;
        use Node::*;
        let s = self.node(sub).node.clone();
        let t = self.node(sup).node.clone();
        let fail = || InferError::Subtyping {
            sub,
            sup,
            source: source.cloned(),
            context: None,
        };
        macro_rules! u {
            ($a:expr,$b:expr,$s:expr) => {
                self.unify_at($a, $b, $s, type_vars, fresh, depth + 1, fuel)
            };
        }
        match (s, t) {
            (Applied { head: sh, args: sa }, Applied { head: th, args: ta })
                if sa.len() == ta.len() =>
            {
                u!(sh, th, source)?;
                for (a, b) in sa.into_iter().zip(ta) {
                    u!(a, b, source)?;
                }
            }
            (
                Applied { head, args },
                Constructor {
                    name, args: actual, ..
                },
            ) if actual.len() >= args.len() => {
                let split = actual.len() - args.len();
                let c = if split == 0 && type_vars.contains(&name) {
                    self.synthetic(Var(name))
                } else {
                    self.synthetic(Constructor {
                        name,
                        args: actual[..split].to_vec(),
                        refinements: vec![],
                    })
                };
                u!(head, c, source)?;
                for (a, b) in args.into_iter().zip(actual[split..].iter().copied()) {
                    u!(a, b, source)?;
                }
            }
            (Constructor { .. }, Applied { .. }) => return u!(sup, sub, source),
            (_, Constructor { name, .. }) if name == Name::new("Top", 0) => {}
            (
                Constructor {
                    name: a, args: aa, ..
                },
                Constructor {
                    name: b, args: ba, ..
                },
            ) => {
                if a != b || aa.len() != ba.len() {
                    return Err(fail());
                }
                let mut out = vec![];
                for (a, b) in aa.into_iter().zip(ba) {
                    out.extend(u!(a, b, source)?);
                }
                return Ok(out);
            }
            (Refined { inner, .. }, _) => return u!(inner, sup, source),
            (_, Refined { inner, .. }) => return u!(sub, inner, source),
            (UVar(v), _) => {
                if v.upper.iter().any(|b| b.ty == sup) {
                    return Ok(vec![]);
                }
                self.add_bound_term(sub, true, sup, source.cloned())?;
                let propagated = (|| -> Result<()> {
                    if matches!(v.kind, Some(Kind::Arrow(..))) {
                        for b in v.lower.iter().chain(&v.upper) {
                            if b.ty != sup && !matches!(self.node(b.ty).node, UVar(_)) {
                                u!(b.ty, sup, source)?;
                                u!(sup, b.ty, source)?;
                            }
                        }
                    }
                    // Read the live list by index; recursive propagation may append.
                    let mut i = 0;
                    loop {
                        let b = match &self.node(sub).node {
                            UVar(v) => v.lower.get(i).cloned(),
                            _ => None,
                        };
                        let Some(b) = b else { break };
                        u!(b.ty, sup, b.source.as_ref().or(source))?;
                        i += 1;
                    }
                    Ok(())
                })();
                if let Err(e) = propagated {
                    return Err(self.attach_polymorphic_context(e, sub, fresh)?);
                }
            }
            (_, UVar(v)) => {
                if v.lower.iter().any(|b| b.ty == sub) {
                    return Ok(vec![]);
                }
                self.add_bound_term(sup, false, sub, source.cloned())?;
                let propagated = (|| -> Result<()> {
                    if matches!(v.kind, Some(Kind::Arrow(..))) {
                        for b in v.lower.iter().chain(&v.upper) {
                            if b.ty != sub && !matches!(self.node(b.ty).node, UVar(_)) {
                                u!(b.ty, sub, source)?;
                                u!(sub, b.ty, source)?;
                            }
                        }
                    }
                    let mut i = 0;
                    loop {
                        let b = match &self.node(sup).node {
                            UVar(v) => v.upper.get(i).cloned(),
                            _ => None,
                        };
                        let Some(b) = b else { break };
                        u!(sub, b.ty, source)?;
                        i += 1;
                    }
                    Ok(())
                })();
                if let Err(e) = propagated {
                    return Err(self.attach_polymorphic_context(e, sup, fresh)?);
                }
            }
            (Forall { name, body, .. }, _) => {
                let v = self.polymorphic_variable(
                    &name,
                    None,
                    source.and_then(Term::head_source),
                    fresh,
                );
                let ty = self.substitute(body, &name, v, false, fresh)?;
                let mut out = vec![ty];
                out.extend(u!(ty, sup, source)?);
                return Ok(out);
            }
            (_, Forall { name, body, .. }) => {
                let v = self.polymorphic_variable(
                    &name,
                    None,
                    source.and_then(Term::head_source),
                    fresh,
                );
                let ty = self.substitute(body, &name, v, false, fresh)?;
                u!(sub, ty, source)?;
            }
            (
                Arrow {
                    arg: a, result: r, ..
                },
                Arrow {
                    arg: b, result: s, ..
                },
            ) => {
                u!(b, a, source)?;
                u!(r, s, source)?;
            }
            (Var(a), Var(b)) if a == b => {}
            _ => return Err(fail()),
        }
        Ok(vec![])
    }
    /// Direction extraction preserves the source's DFS order, deduplication
    /// and memo invalidation. Bounds remain unverified constraints.
    pub fn extract_direction(&mut self, id: TypeId) -> Vec<TypeId> {
        let mut seen = HashSet::new();
        let mut pending = vec![id];
        let mut out = vec![];
        while let Some(n) = pending.pop() {
            if let Node::UVar(v) = &self.node(n).node {
                if !seen.insert(n) {
                    continue;
                }
                if let Some(c) = self.directions.get(&n) {
                    pending.extend(c.iter().rev().copied());
                } else {
                    pending.extend(v.lower.iter().chain(&v.upper).rev().map(|b| b.ty));
                }
            } else if !out.iter().any(|v| self.equal(*v, n)) {
                out.push(n);
            }
        }
        self.directions.insert(id, out.clone());
        self.direction_dependencies.extend(seen);
        out
    }
    /// Source equality rather than identity. Ordinary surface leaves use
    /// source equality; recursive graph nodes use pair visitation.
    pub fn equal(&self, a: TypeId, b: TypeId) -> bool {
        fn eq(g: &TypeGraph, a: TypeId, b: TypeId, seen: &mut HashSet<(TypeId, TypeId)>) -> bool {
            if a == b {
                return true;
            }
            if !seen.insert((a, b)) {
                return true;
            }
            let n = g.node(a);
            let m = g.node(b);
            if n.loc != m.loc {
                return false;
            }
            use Node::*;
            let mut es = |x: TypeId, y: TypeId| eq(g, x, y, seen);

            match (&n.node, &m.node) {
                (Var(a), Var(b)) => a == b,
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
                        && ar.len() == br.len()
                        && ar.iter().zip(br).all(|(a, b)| a.source_eq_by(b, &mut es))
                        && aa.len() == ba.len()
                        && aa.iter().zip(ba).all(|(a, b)| es(*a, *b))
                }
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
                ) => a == b && p.source_eq_by(q, &mut es) && es(*i, *j),
                (
                    Arrow {
                        name: a,
                        arg: aa,
                        result: ar,
                        quantity: aq,
                        instance: ai,
                    },
                    Arrow {
                        name: b,
                        arg: ba,
                        result: br,
                        quantity: bq,
                        instance: bi,
                    },
                ) => a == b && aq == bq && ai == bi && es(*aa, *ba) && es(*ar, *br),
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
                ) => a == b && k == l && es(*i, *j),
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
                ) => a == b && es(*i, *j) && es(*r, *s),
                (Applied { head: a, args: aa }, Applied { head: b, args: ba }) => {
                    es(*a, *b) && aa.len() == ba.len() && aa.iter().zip(ba).all(|(a, b)| es(*a, *b))
                }
                (UVar(a), UVar(b)) => {
                    a.name == b.name
                        && a.kind == b.kind
                        && a.lower.len() == b.lower.len()
                        && a.upper.len() == b.upper.len()
                        && a.lower
                            .iter()
                            .chain(&a.upper)
                            .zip(b.lower.iter().chain(&b.upper))
                            .all(|(a, b)| es(a.ty, b.ty))
                }
                (Union(a), Union(b)) | (Intersection(a), Intersection(b)) => {
                    a.len() == b.len() && a.iter().zip(b).all(|(a, b)| es(*a, *b))
                }
                _ => false,
            }
        }
        eq(self, a, b, &mut HashSet::new())
    }
}
/// Source elaborate_foralls is intentionally shallow, touching only a leading
/// SRec. Quantification order for multiple distinct free variables depends on
/// Python's set order; native traversal is deterministic (tracked separately).
pub fn elaborate_foralls(e: &STerm) -> Result<STerm> {
    match &*e.node {
        STermNode::SRec {
            var_name,
            var_type,
            var_value,
            body,
            decreasing_by,
            mutual_group_id,
            companions,
            ..
        } => {
            let vars = get_type_vars(var_type);
            if vars.is_empty() {
                return Ok(e.clone());
            }
            let mut ty = var_type.clone();
            let mut val = var_value.clone();
            for v in vars {
                let STypeNode::STypeVar { name } = &*v.node else {
                    return Err(InferError::Assertion);
                };
                ty = SType::synthetic(STypeNode::STypePolymorphism {
                    name: name.clone(),
                    kind: Kind::Base,
                    body: ty,
                });
                val = STerm::synthetic(STermNode::STypeAbstraction {
                    name: name.clone(),
                    kind: Kind::Base,
                    body: val,
                });
            }
            Ok(STerm::new(
                STermNode::SRec {
                    var_name: var_name.clone(),
                    var_type: ty,
                    var_value: val,
                    body: body.clone(),
                    decreasing_by: decreasing_by.clone(),
                    multiplicity: Multiplicity::Omega,
                    mutual_group_id: mutual_group_id.clone(),
                    companions: companions.clone(),
                },
                e.loc.clone(),
            ))
        }
        STermNode::SLiteral { .. }
        | STermNode::SHole { .. }
        | STermNode::SVar { .. }
        | STermNode::SAnnotation { .. }
        | STermNode::SAbstraction { .. }
        | STermNode::SApplication { .. }
        | STermNode::SLet { .. }
        | STermNode::SIf { .. }
        | STermNode::STypeApplication { .. }
        | STermNode::STypeAbstraction { .. }
        | STermNode::SRefinementAbstraction { .. }
        | STermNode::SRefinementApplication { .. } => Ok(e.clone()),
        _ => Err(InferError::Assertion),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::surface_transform::parse_type;
    #[test]
    fn bound_edges_use_identity_and_warmed_cycles_invalidate() {
        let mut g = TypeGraph::default();
        let mut fresh = FreshCounter::default();
        let a = g.fresh_variable(&mut fresh, None, None, None);
        let b = g.fresh_variable(&mut fresh, None, None, None);
        let int = g.import_surface(&SType::builtin("Int"));
        let int2 = g.import_surface(&SType::builtin("Int"));
        assert_ne!(int, int2);
        assert!(g.equal(int, int2));
        g.unify(a, b, None, &HashSet::new(), &mut fresh).unwrap();
        g.unify(b, a, None, &HashSet::new(), &mut fresh).unwrap();
        assert!(g.extract_direction(a).is_empty());
        g.unify(b, int, None, &HashSet::new(), &mut fresh).unwrap();
        g.unify(b, int, None, &HashSet::new(), &mut fresh).unwrap();
        g.unify(b, int2, None, &HashSet::new(), &mut fresh).unwrap();
        assert_eq!(g.extract_direction(a), vec![int]);
        let Node::UVar(v) = &g.node(b).node else {
            panic!("not a variable")
        };
        assert_eq!(v.upper.len(), 3);
        assert!(matches!(g.export_surface(a), Err(InferError::InternalType)));
    }
    #[test]
    fn capture_avoiding_instantiation_and_higher_kind_application() {
        let mut fresh = FreshCounter::default();
        let mut g = TypeGraph::default();
        let t = parse_type("forall b:B, (x:a)->b", "T.ae", &mut fresh).unwrap();
        let beta = SType::var(Name::unresolved("b"));
        let id = g.import_surface(&t);
        let rep = g.import_surface(&beta);
        let result = g
            .substitute(id, &Name::unresolved("a"), rep, false, &mut fresh)
            .unwrap();
        let Node::Forall { name, body, .. } = g.node(result).node.clone() else {
            panic!("not forall")
        };
        assert_ne!(name, Name::unresolved("b"));
        let Node::Arrow { arg, result, .. } = g.node(body).node else {
            panic!("not arrow")
        };
        assert_eq!(arg, rep);
        assert!(matches!(&g.node(result).node,Node::Var(n) if n==&name));
        let v = g.fresh_variable(
            &mut fresh,
            Some(Kind::arrow(Kind::Base, Kind::Base)),
            None,
            None,
        );
        let a = g.apply_constructor(v, vec![rep], default_location());
        assert!(matches!(g.node(a).node, Node::Applied { .. }));
    }
}
