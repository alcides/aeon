//! Bidirectional elaboration over a compilation-local inference graph.
//! Inference annotations are typed arena references, not fake surface types.
//! Results of this phase are not verified; implicit dictionaries and unresolved
//! type applications must be removed before lowering.
use crate::{
    ast::{DecimalInt, default_location},
    bindings::BinderData,
    elaboration_types::{InferError, Node, TypeGraph, TypeId},
    import_interfaces::ElaborationScope,
    kind::Kind,
    location::Location,
    multiplicity::Multiplicity,
    name::{FreshCounter, Name},
    name_resolution::UnqualifiedScope,
    surface_ast::{SMatchBranch, STerm, STermNode, SType},
};
use std::{collections::HashSet, sync::Arc};

#[derive(Clone, Debug)]
pub struct Term {
    pub node: Arc<TermNode>,
    pub loc: Location,
}
#[derive(Clone, Debug)]
pub struct MatchBranch {
    pub constructor: Name,
    pub binders: Vec<Name>,
    pub body: Term,
    pub qualifier: Option<String>,
    pub loc: Location,
}
#[derive(Clone, Debug)]
pub enum TermNode {
    Original(STerm),
    Annotation(Term, TypeId),
    Abstraction(Name, Term),
    Application(Term, Term),
    TypeApplication(Term, TypeId),
    RefinementApplication(Term, Term),
    TypeAbstraction(Name, Kind, Term),
    RefinementAbstraction(Name, TypeId, Term),
    InstanceHole(TypeId),
    Let(Name, Term, Term, Multiplicity),
    Match(Term, Vec<MatchBranch>),
    Rec {
        name: Name,
        ty: TypeId,
        value: Term,
        body: Term,
        decreasing_by: Vec<Term>,
        multiplicity: Multiplicity,
        mutual_group_id: Option<DecimalInt>,
        companions: Vec<(Name, TypeId)>,
    },
    If(Term, Term, Term),
}
impl Term {
    pub(crate) fn new(node: TermNode, loc: Location) -> Self {
        Self {
            node: Arc::new(node),
            loc,
        }
    }
    pub(crate) fn synthetic(node: TermNode) -> Self {
        Self::new(node, default_location())
    }
    pub(crate) fn original(t: &STerm) -> Self {
        Self::new(TermNode::Original(t.clone()), t.loc.clone())
    }
    pub(crate) fn head_source(&self) -> Option<STerm> {
        match &*self.node {
            TermNode::Application(f, _)
            | TermNode::TypeApplication(f, _)
            | TermNode::RefinementApplication(f, _) => f.head_source(),
            TermNode::Original(t) => Some(t.clone()),
            _ => None,
        }
    }
    /// Export only when every annotation is an actual surface type. This is
    /// useful for refinement substitution, not final inference removal.
    pub fn to_surface(&self, g: &TypeGraph) -> Result<STerm, InferError> {
        self.export_at(g, 0)
    }
    pub(crate) fn export_at(&self, g: &TypeGraph, depth: usize) -> Result<STerm, InferError> {
        if depth > 512 {
            return Err(InferError::ResourceLimit);
        }
        let term = |t: &Self| t.export_at(g, depth + 1);
        let ty = |id| g.export_at(id, depth + 1);
        use TermNode::*;
        let node = match &*self.node {
            Original(t) => return Ok(t.clone()),
            Annotation(e, t) => STermNode::SAnnotation {
                expr: term(e)?,
                ty: ty(*t)?,
            },
            Abstraction(n, b) => STermNode::SAbstraction {
                var_name: n.clone(),
                body: term(b)?,
            },
            Application(f, a) => STermNode::SApplication {
                fun: term(f)?,
                arg: term(a)?,
            },
            TypeApplication(b, t) => STermNode::STypeApplication {
                body: term(b)?,
                ty: ty(*t)?,
            },
            RefinementApplication(b, p) => STermNode::SRefinementApplication {
                body: term(b)?,
                refinement: term(p)?,
            },
            TypeAbstraction(n, k, b) => STermNode::STypeAbstraction {
                name: n.clone(),
                kind: k.clone(),
                body: term(b)?,
            },
            RefinementAbstraction(n, s, b) => STermNode::SRefinementAbstraction {
                name: n.clone(),
                sort: ty(*s)?,
                body: term(b)?,
            },
            InstanceHole(t) => STermNode::SInstanceHole {
                class_type: ty(*t)?,
            },
            Let(n, v, b, m) => STermNode::SLet {
                var_name: n.clone(),
                var_value: Some(term(v)?),
                body: term(b)?,
                multiplicity: *m,
            },
            Rec {
                name,
                ty,
                value,
                body,
                decreasing_by,
                multiplicity,
                mutual_group_id,
                companions,
            } => STermNode::SRec {
                var_name: name.clone(),
                var_type: g.export_at(*ty, depth + 1)?,
                var_value: term(value)?,
                body: term(body)?,
                decreasing_by: decreasing_by.iter().map(term).collect::<Result<_, _>>()?,
                multiplicity: *multiplicity,
                mutual_group_id: mutual_group_id.clone(),
                companions: companions
                    .iter()
                    .map(|(n, t)| Ok((n.clone(), g.export_at(*t, depth + 1)?)))
                    .collect::<Result<_, InferError>>()?,
            },
            Match(scrutinee, branches) => STermNode::SMatch {
                scrutinee: term(scrutinee)?,
                branches: branches
                    .iter()
                    .map(|b| {
                        Ok(SMatchBranch {
                            constructor: b.constructor.clone(),
                            binders: b.binders.clone(),
                            body: term(&b.body)?,
                            qualifier: b.qualifier.clone(),
                            loc: b.loc.clone(),
                        })
                    })
                    .collect::<Result<_, InferError>>()?,
            },
            If(c, t, e) => STermNode::SIf {
                cond: term(c)?,
                then: term(t)?,
                otherwise: term(e)?,
            },
        };
        Ok(STerm::new(node, self.loc.clone()))
    }
}

#[derive(Clone, Default)]
pub struct Scope {
    bindings: Vec<(Name, TypeId)>,
    type_vars: HashSet<Name>,
    constructors: UnqualifiedScope,
    pub(crate) givens: Vec<(Name, TypeId)>,
}
impl Scope {
    pub fn from_surface(scope: &ElaborationScope, graph: &mut TypeGraph) -> Self {
        let mut s = Self {
            constructors: scope.constructor_defs.clone(),
            ..Self::default()
        };
        for b in scope.entries.entries() {
            let name = b.name().value();
            match b.data() {
                BinderData::Variable(t) | BinderData::Uninterpreted(t) => {
                    s.bindings.push((name, graph.import_surface(&t)))
                }
                BinderData::TypeVariable(_) => {
                    s.type_vars.insert(name);
                }
                _ => {}
            }
        }
        s.givens = scope
            .instances
            .iter()
            .map(|(n, t)| (n.clone(), graph.import_surface(t)))
            .collect();
        s
    }
    pub fn with_var(&self, name: Name, ty: TypeId) -> Self {
        let mut s = self.clone();
        s.bindings.push((name, ty));
        s
    }
    pub(crate) fn with_typevar(&self, name: Name) -> Self {
        let mut s = self.clone();
        s.type_vars.insert(name);
        s
    }
    fn type_of(&self, name: &Name) -> Option<TypeId> {
        self.bindings
            .iter()
            .rev()
            .find(|(n, _)| n.pretty() == name.pretty())
            .map(|(_, t)| *t)
    }
    fn method(&self, name: &Name, base: &str) -> Option<Name> {
        let dotted = format!("{base}.{}", name.pretty());
        let underscored = format!("{base}_{}", name.pretty());
        self.bindings
            .iter()
            .rev()
            .find(|(n, _)| matches!(n.pretty(),s if s==dotted || s==underscored))
            .map(|(n, _)| n.clone())
    }
}
#[derive(Debug)]
pub enum Error {
    Inference(InferError),
    Unknown(Term),
    Instance {
        class_name: String,
        head: Option<String>,
        loc: Location,
    },
    Class {
        message: String,
        loc: Location,
    },
    Ordering {
        operator: String,
        type_name: String,
        loc: Location,
    },
    Method {
        method: String,
        base: Option<String>,
        loc: Location,
    },
}
impl From<InferError> for Error {
    fn from(e: InferError) -> Self {
        Self::Inference(e)
    }
}
pub(crate) type ElabResult<T> = Result<T, Error>;
/// Only Ready may proceed to inference removal. Rejected retains an
/// intermediate diagnostic tree for comparison/inspection, never lowering.
#[derive(Debug)]
pub enum FirstPass {
    Ready(Term),
    Rejected {
        diagnostics: Vec<Error>,
        diagnostic_term: Term,
    },
}
pub struct Elaborator<'a> {
    pub graph: TypeGraph,
    pub fresh: &'a mut FreshCounter,
    bool_type: TypeId,
    fuel: usize,
    depth: usize,
}
impl<'a> Elaborator<'a> {
    pub fn new(fresh: &'a mut FreshCounter) -> Self {
        let mut graph = TypeGraph::default();
        let bool_type = graph.import_surface(&SType::literal_builtin("Bool"));
        Self {
            graph,
            fresh,
            bool_type,
            fuel: 100_000,
            depth: 0,
        }
    }
    fn unknown(&mut self) -> TypeId {
        self.graph.fresh_variable(self.fresh, None, None, None)
    }
    fn unify(&mut self, s: &Scope, sub: TypeId, sup: TypeId, t: &Term) -> ElabResult<()> {
        self.graph
            .unify_term(sub, sup, Some(t.clone()), &s.type_vars, self.fresh)?;
        Ok(())
    }
    pub(crate) fn bounded<T>(
        &mut self,
        f: impl FnOnce(&mut Self) -> ElabResult<T>,
    ) -> ElabResult<T> {
        if self.depth >= 512 || self.fuel == 0 {
            return Err(InferError::ResourceLimit.into());
        }
        self.depth += 1;
        self.fuel -= 1;
        let result = f(self);
        self.depth -= 1;
        result
    }
    pub(crate) fn companions(&self, s: &Scope, c: &[(Name, TypeId)]) -> Scope {
        let mut s = s.clone();
        s.bindings.extend(c.iter().cloned());
        s
    }
    fn substitute_term(&mut self, ty: TypeId, term: &Term, name: &Name) -> ElabResult<TypeId> {
        Ok(self.graph.substitute_value(ty, term, name, 0)?)
    }
    pub(crate) fn base_name(&self, ty: TypeId) -> Option<String> {
        match &self.graph.node(self.graph.base(ty)).node {
            Node::Constructor { name, .. } => Some(name.pretty().into()),
            _ => None,
        }
    }
    fn method_call(&mut self, s: &Scope, t: &Term) -> ElabResult<Option<Term>> {
        let Some((method, receiver, args)) = method_spine(t) else {
            return Ok(None);
        };
        self.build_method(s, &method, receiver, args, &t.loc)
            .map(Some)
    }
    pub(crate) fn build_method(
        &mut self,
        s: &Scope,
        method: &Name,
        receiver: Term,
        mut args: Vec<Term>,
        loc: &Location,
    ) -> ElabResult<Term> {
        let (_, recv) = self.synth_term(s, &receiver)?;
        let recv = self.graph.resolve_uvars(recv)?;
        let base = self.base_name(recv);
        let failure = || Error::Method {
            method: method.pretty().into(),
            base: base.clone(),
            loc: loc.clone(),
        };
        let base = base.as_deref().ok_or_else(failure)?;
        let name = s.method(method, base).ok_or_else(failure)?;
        let mut ty = s.type_of(&name);
        let mut index = 0;
        let mut k: usize = 0;
        while let Some(id) = ty {
            match &self.graph.node(id).node {
                Node::Forall { body, .. } | Node::RForall { body, .. } => ty = Some(*body),
                Node::Arrow {
                    arg,
                    result,
                    instance,
                    ..
                } => {
                    if !instance {
                        if self.base_name(*arg).as_deref() == Some(base) {
                            k = index;
                            break;
                        }
                        index += 1;
                    }
                    ty = Some(*result);
                }
                _ => break,
            }
        }
        let missing = k.saturating_sub(args.len());
        let params = (0..missing)
            .map(|_| Name::unresolved(&format!("_self{}", self.fresh.fresh())))
            .collect::<Vec<_>>();
        args.extend(
            params
                .iter()
                .map(|n| Term::original(&STerm::var(n.clone(), loc.clone()))),
        );
        args.insert(k, receiver);
        let mut app = Term::original(&STerm::var(name, loc.clone()));
        for arg in args {
            app = Term::new(TermNode::Application(app, arg), loc.clone());
        }
        for n in params.into_iter().rev() {
            app = Term::new(TermNode::Abstraction(n, app), loc.clone());
        }
        Ok(app)
    }
    fn instantiate(
        &mut self,
        mut term: Term,
        mut ty: TypeId,
        expected: Option<TypeId>,
        function: Option<&Term>,
    ) -> ElabResult<(Term, TypeId)> {
        while let Node::Forall { name, kind, body } = self.graph.node(ty).node.clone() {
            if expected.is_some_and(|id| matches!(self.graph.node(id).node, Node::Forall { .. })) {
                break;
            }
            let source = function
                .and_then(Term::head_source)
                .or_else(|| term.head_source());
            let u = self
                .graph
                .polymorphic_variable(&name, Some(kind), source, self.fresh);
            term = Term::synthetic(TermNode::TypeApplication(term, u));
            ty = self.graph.substitute(body, &name, u, false, self.fresh)?;
        }
        while let Node::RForall { name, body, .. } = self.graph.node(ty).node.clone() {
            if expected.is_some_and(|id| matches!(self.graph.node(id).node, Node::RForall { .. })) {
                break;
            }
            let h = Term::original(&STerm::synthetic(STermNode::SImplicitRefinementHole {
                name: Name::new("_pred", self.fresh.fresh()),
            }));
            ty = self.substitute_term(body, &h, &name)?;
            term = Term::synthetic(TermNode::RefinementApplication(term, h));
        }
        while let Node::Arrow {
            name,
            arg,
            result,
            instance: true,
            ..
        } = self.graph.node(ty).node.clone()
        {
            if expected.is_some_and(|id| {
                matches!(self.graph.node(id).node, Node::Arrow { instance: true, .. })
            }) {
                break;
            }
            let h = Term::synthetic(TermNode::InstanceHole(arg));
            ty = self.substitute_term(result, &h, &name)?;
            term = Term::synthetic(TermNode::Application(term, h));
        }
        Ok((term, ty))
    }
    pub fn synth(&mut self, s: &Scope, t: &STerm) -> ElabResult<(Term, TypeId)> {
        let t = Term::from_surface(&mut self.graph, t);
        self.synth_term(s, &t)
    }
    /// Re-synthesis uses the same algorithm with the actual graph annotations
    /// allocated on an earlier pass; no premature conversion to surface syntax.
    pub fn synth_term(&mut self, s: &Scope, t: &Term) -> ElabResult<(Term, TypeId)> {
        self.bounded(|e| e.synth_inner(s, t))
    }
    fn synth_inner(&mut self, s: &Scope, t: &Term) -> ElabResult<(Term, TypeId)> {
        use TermNode as T;
        let loc = &t.loc;
        let (node, ty, location) = match &*t.node {
            T::Original(leaf) => match &*leaf.node {
                STermNode::SLiteral { ty, .. } => {
                    return Ok((t.clone(), self.graph.import_surface(ty)));
                }
                STermNode::SVar { name } => {
                    return Ok((
                        t.clone(),
                        s.type_of(name).ok_or_else(|| Error::Unknown(t.clone()))?,
                    ));
                }
                STermNode::SHole { .. } => return Ok((t.clone(), self.unknown())),
                STermNode::SMethodSelector { method } => {
                    return Err(Error::Method {
                        method: method.pretty().into(),
                        base: None,
                        loc: loc.clone(),
                    });
                }
                STermNode::SLet {
                    var_value: None, ..
                } => {
                    let _ = self.unknown();
                    return Err(InferError::Assertion.into());
                }
                _ => return Err(Error::Unknown(t.clone())),
            },
            T::Annotation(expr, ty) => (
                T::Annotation(self.check_term(s, expr, *ty)?, *ty),
                *ty,
                default_location(),
            ),
            T::Abstraction(var_name, body) => {
                let arg = self.unknown();
                let (b, result) = self.synth_term(&s.with_var(var_name.clone(), arg), body)?;
                let ty = self.graph.synthetic(Node::Arrow {
                    name: var_name.clone(),
                    arg,
                    result,
                    quantity: Multiplicity::Omega,
                    instance: false,
                });
                (T::Abstraction(var_name.clone(), b), ty, default_location())
            }
            T::TypeApplication(body, explicit) => {
                let (inner, innert) = self.synth_term(s, body)?;
                let Node::Forall {
                    name,
                    kind,
                    body: result,
                } = self.graph.node(innert).node.clone()
                else {
                    return Err(InferError::Assertion.into());
                };
                let u = self.graph.polymorphic_variable(
                    &name,
                    Some(kind),
                    body.head_source(),
                    self.fresh,
                );
                self.graph
                    .add_bound_term(u, true, *explicit, Some(t.clone()))?;
                self.graph
                    .add_bound_term(u, false, *explicit, Some(t.clone()))?;
                let result = self.graph.substitute(result, &name, u, false, self.fresh)?;
                (
                    T::TypeApplication(inner, *explicit),
                    result,
                    default_location(),
                )
            }
            T::RefinementApplication(body, refinement) => {
                let (inner, innert) = self.synth_term(s, body)?;
                let Node::RForall { name, sort, body } = self.graph.node(innert).node.clone()
                else {
                    return Err(InferError::Assertion.into());
                };
                let p = self.check_term(s, refinement, sort)?;
                let result = self.substitute_term(body, &p, &name)?;
                (
                    T::RefinementApplication(inner, p),
                    result,
                    default_location(),
                )
            }
            T::Let(var_name, var_value, body, multiplicity) => {
                let u = self.unknown();
                let v = self.check_term(s, var_value, u)?;
                let (b, ty) = self.synth_term(&s.with_var(var_name.clone(), u), body)?;
                (
                    T::Let(var_name.clone(), v, b, *multiplicity),
                    ty,
                    default_location(),
                )
            }
            T::Rec {
                name,
                ty,
                value,
                body,
                companions,
                ..
            } => {
                let scope = s.with_var(name.clone(), *ty);
                let val_scope = self.companions(&scope, companions);
                let val = self.check_term(&val_scope, value, *ty)?;
                let (b, result) = self.synth_term(&scope, body)?;
                (rec_node(t, val, b), result, loc.clone())
            }
            T::If(cond, then, otherwise) => {
                let c = self.check_term(s, cond, self.bool_type)?;
                let (a, at) = self.synth_term(s, then)?;
                let (b, bt) = self.synth_term(s, otherwise)?;
                let u = self.unknown();
                self.unify(s, at, u, then)?;
                self.unify(s, bt, u, otherwise)?;
                (T::If(c, a, b), u, default_location())
            }
            T::Application(fun, arg) => {
                if let Some(rewritten) = self.method_call(s, t)? {
                    return self.synth_term(s, &rewritten);
                }
                let (f, fty) = self.synth_term(s, fun)?;
                let (f, fty) = self.instantiate(f, fty, None, Some(fun))?;
                let Node::Arrow {
                    arg: aty, result, ..
                } = self.graph.node(fty).node.clone()
                else {
                    return Err(InferError::Assertion.into());
                };
                (
                    T::Application(f, self.check_term(s, arg, aty)?),
                    result,
                    loc.clone(),
                )
            }
            _ => return Err(Error::Unknown(t.clone())),
        };
        Ok((Term::new(node, location), ty))
    }
    pub fn check(&mut self, s: &Scope, t: &STerm, ty: TypeId) -> ElabResult<Term> {
        let t = Term::from_surface(&mut self.graph, t);
        self.check_term(s, &t, ty)
    }
    pub fn check_term(&mut self, s: &Scope, t: &Term, ty: TypeId) -> ElabResult<Term> {
        self.check_from(s, t, ty, None)
    }
    fn check_from(
        &mut self,
        s: &Scope,
        t: &Term,
        ty: TypeId,
        source: Option<&Term>,
    ) -> ElabResult<Term> {
        self.bounded(|e| e.check_inner(s, t, ty, source))
    }
    fn check_inner(
        &mut self,
        s: &Scope,
        t: &Term,
        ty: TypeId,
        source: Option<&Term>,
    ) -> ElabResult<Term> {
        use TermNode as T;
        if matches!(&*t.node, T::TypeAbstraction(..))
            && matches!(self.graph.node(ty).node, Node::UVar(_))
        {
            let resolved = self.graph.resolve_uvars(ty)?;
            if matches!(self.graph.node(resolved).node, Node::Forall { .. }) {
                return self.check_term(s, t, resolved);
            }
        }
        let loc = &t.loc;
        let node = match (&*t.node, self.graph.node(ty).node.clone()) {
            (
                T::Abstraction(var_name, body),
                Node::Arrow {
                    name, arg, result, ..
                },
            ) => {
                let v = Term::original(&STerm::var(var_name.clone(), default_location()));
                let result = self.graph.substitute_value(result, &v, &name, 0)?;
                T::Abstraction(
                    var_name.clone(),
                    self.check_term(&s.with_var(var_name.clone(), arg), body, result)?,
                )
            }
            (T::Let(var_name, var_value, body, multiplicity), _) => {
                let u = self.unknown();
                let v = self.check_term(s, var_value, u)?;
                let b = self.check_term(&s.with_var(var_name.clone(), u), body, ty)?;
                T::Let(var_name.clone(), v, b, *multiplicity)
            }
            (
                T::Rec {
                    name,
                    ty: vty,
                    value,
                    body,
                    companions,
                    ..
                },
                _,
            ) => {
                let scope = s.with_var(name.clone(), *vty);
                let val_scope = self.companions(&scope, companions);
                let val = self.check_term(&val_scope, value, *vty)?;
                let b = self.check_term(&scope, body, ty)?;
                rec_node(t, val, b)
            }
            (T::If(cond, then, otherwise), _) => T::If(
                self.check_term(s, cond, self.bool_type)?,
                self.check_term(s, then, ty)?,
                self.check_term(s, otherwise, ty)?,
            ),
            (
                T::TypeAbstraction(name, kind, body),
                Node::Forall {
                    name: tname,
                    body: tbody,
                    ..
                },
            ) => {
                // Source kind mismatch assertion is truthy; retain this seam.
                let v = self.graph.synthetic(Node::Var(name.clone()));
                let nty = self.graph.substitute(tbody, &tname, v, false, self.fresh)?;
                T::TypeAbstraction(
                    name.clone(),
                    kind.clone(),
                    self.check_term(&s.with_typevar(name.clone()), body, nty)?,
                )
            }
            (
                T::RefinementAbstraction(name, sort, body),
                Node::RForall {
                    name: rname,
                    sort: rsort,
                    body: tbody,
                },
            ) => {
                self.unify(s, *sort, rsort, t)?;
                let nty = self
                    .graph
                    .rename_refinement_parameter(tbody, &rname, name, 0)?;
                T::RefinementAbstraction(
                    name.clone(),
                    *sort,
                    self.check_term(&s.with_var(name.clone(), *sort), body, nty)?,
                )
            }
            (T::Abstraction(..), Node::RForall { name, sort, body }) => T::RefinementAbstraction(
                name.clone(),
                sort,
                self.check_term(&s.with_var(name, sort), t, body)?,
            ),
            (T::Original(leaf), _) if matches!(&*leaf.node, STermNode::SAnonConstructor { .. }) => {
                let STermNode::SAnonConstructor { name } = &*leaf.node else {
                    unreachable!()
                };
                let n = s
                    .constructors
                    .get(name)
                    .ok_or_else(|| Error::Unknown(t.clone()))?;
                return self.check_term(
                    s,
                    &Term::original(&STerm::var(n.clone(), loc.clone())),
                    ty,
                );
            }
            (T::Application(fun, arg), _) => {
                if let Some(rewritten) = self.method_call(s, t)? {
                    return self.check_term(s, &rewritten, ty);
                }
                let u = self.unknown();
                let name = Name::new("_", self.fresh.fresh());
                let fty = self.graph.synthetic(Node::Arrow {
                    name,
                    arg: u,
                    result: ty,
                    quantity: Multiplicity::Omega,
                    instance: false,
                });
                let f = self.check_from(s, fun, fty, Some(source.unwrap_or(t)))?;
                T::Application(f, self.check_term(s, arg, u)?)
            }
            _ => {
                let (term, inferred) = self.synth_term(s, t)?;
                let (term, inferred) = self.instantiate(term, inferred, Some(ty), None)?;
                self.unify(s, inferred, ty, source.unwrap_or(t))?;
                return Ok(term);
            }
        };
        Ok(Term::new(node, loc.clone()))
    }
    /// Collect source-level errors per top-level definition. Inference
    /// removal must not run when this result is Rejected.
    pub fn check_program_spine(
        &mut self,
        s: &Scope,
        t: &STerm,
        ty: TypeId,
    ) -> ElabResult<FirstPass> {
        let mut errors = vec![];
        let t = Term::from_surface(&mut self.graph, t);
        let term = self.check_spine(s, &t, ty, &mut errors)?;
        Ok(if errors.is_empty() {
            FirstPass::Ready(term)
        } else {
            FirstPass::Rejected {
                diagnostics: errors,
                diagnostic_term: term,
            }
        })
    }
    fn check_spine(
        &mut self,
        s: &Scope,
        t: &Term,
        ty: TypeId,
        errors: &mut Vec<Error>,
    ) -> ElabResult<Term> {
        self.bounded(|e| e.check_spine_inner(s, t, ty, errors))
    }
    fn check_spine_inner(
        &mut self,
        s: &Scope,
        t: &Term,
        ty: TypeId,
        errors: &mut Vec<Error>,
    ) -> ElabResult<Term> {
        if let TermNode::Rec {
            name: var_name,
            ty: vty,
            value: var_value,
            body,
            companions,
            ..
        } = &*t.node
        {
            let vty = *vty;
            let scope = s.with_var(var_name.clone(), vty);
            let val_scope = self.companions(&scope, companions);
            let val = match self.check_term(&val_scope, var_value, vty) {
                Ok(v) => v,
                Err(err) if recoverable(&err) => {
                    errors.push(err);
                    var_value.clone()
                }
                Err(err) => return Err(err),
            };
            let b = self.check_spine(&scope, body, ty, errors)?;
            Ok(Term::new(rec_node(t, val, b), t.loc.clone()))
        } else {
            match self.check_term(s, t, ty) {
                Err(err) if recoverable(&err) => {
                    errors.push(err);
                    Ok(t.clone())
                }
                other => other,
            }
        }
    }
}
pub(crate) fn method_spine(t: &Term) -> Option<(Name, Term, Vec<Term>)> {
    let mut args = vec![];
    let mut head = t;
    while let TermNode::Application(f, a) = &*head.node {
        args.push(a.clone());
        head = f;
    }
    let TermNode::Original(leaf) = &*head.node else {
        return None;
    };
    let STermNode::SMethodSelector { method } = &*leaf.node else {
        return None;
    };
    let receiver = args.pop()?;
    args.reverse();
    Some((method.clone(), receiver, args))
}
pub(crate) fn recoverable(e: &Error) -> bool {
    matches!(
        e,
        Error::Unknown(_)
            | Error::Instance { .. }
            | Error::Class { .. }
            | Error::Ordering { .. }
            | Error::Method { .. }
            | Error::Inference(InferError::Conflict { .. } | InferError::Subtyping { .. })
    )
}
pub(crate) fn rec_node(t: &Term, value: Term, body: Term) -> TermNode {
    let TermNode::Rec {
        name,
        ty,
        decreasing_by,
        multiplicity,
        mutual_group_id,
        companions,
        ..
    } = &*t.node
    else {
        unreachable!()
    };
    TermNode::Rec {
        name: name.clone(),
        ty: *ty,
        value,
        body,
        decreasing_by: decreasing_by.clone(),
        multiplicity: *multiplicity,
        mutual_group_id: mutual_group_id.clone(),
        companions: companions.clone(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::surface_transform::{parse_expression, parse_type};
    fn expr(s: &str, f: &mut FreshCounter) -> STerm {
        parse_expression(s, "test.ae", f).unwrap()
    }
    fn ty(s: &str, f: &mut FreshCounter) -> SType {
        parse_type(s, "test.ae", f).unwrap()
    }
    #[test]
    fn inferred_type_applications_are_not_exported_as_resolved_types() {
        let mut f = FreshCounter::default();
        let poly = ty("forall a:B, (x:a) -> a", &mut f);
        let t = expr("id 1", &mut f);
        let mut e = Elaborator::new(&mut f);
        let poly = e.graph.import_surface(&poly);
        let scope = Scope::default().with_var(Name::unresolved("id"), poly);
        let (term, result) = e.synth(&scope, &t).unwrap();
        assert!(matches!(
            term.to_surface(&e.graph),
            Err(InferError::InternalType)
        ));
        let Node::UVar(v) = &e.graph.node(result).node else {
            panic!("inferred result")
        };
        assert_eq!(v.parameter.as_deref(), Some("a"));
        assert_eq!(v.lower.len(), 1);
        assert!(e.graph.export_surface(v.lower[0].ty).is_ok());
    }
    #[test]
    fn primitive_literals_share_type_identity_before_binding() {
        let mut f = FreshCounter::default();
        let t = expr("if true then 1 else 2", &mut f);
        let mut e = Elaborator::new(&mut f);
        let (_, result) = e.synth(&Scope::default(), &t).unwrap();
        let Node::UVar(v) = &e.graph.node(result).node else {
            panic!("inferred result")
        };
        assert_eq!(v.lower.len(), 1);
    }
    #[test]
    fn spine_collects_multiple_errors_and_retains_declared_scope() {
        let mut f = FreshCounter::default();
        let t = expr("let a:Int:=true in let b:Bool:=1 in a", &mut f);
        let mut e = Elaborator::new(&mut f);
        let int = e.graph.import_surface(&SType::builtin("Int"));
        let FirstPass::Rejected {
            diagnostics: errors,
            ..
        } = e.check_program_spine(&Scope::default(), &t, int).unwrap()
        else {
            panic!("invalid source must never reach inference removal")
        };
        assert_eq!(errors.len(), 2);
        assert!(
            errors
                .iter()
                .all(|err| matches!(err, Error::Inference(InferError::Subtyping { .. })))
        );
    }
    #[test]
    fn inserts_typed_instance_hole_without_manufacturing_evidence() {
        let mut f = FreshCounter::default();
        let t = expr("method 1", &mut f);
        let mut e = Elaborator::new(&mut f);
        let a = Name::unresolved("a");
        let v = e.graph.synthetic(Node::Var(a.clone()));
        let dict = e.graph.synthetic(Node::Constructor {
            name: Name::unresolved("Eq"),
            args: vec![v],
            refinements: vec![],
        });
        let body = e.graph.synthetic(Node::Arrow {
            name: Name::unresolved("x"),
            arg: v,
            result: e.bool_type,
            quantity: Multiplicity::Omega,
            instance: false,
        });
        let arrow = e.graph.synthetic(Node::Arrow {
            name: Name::unresolved("d"),
            arg: dict,
            result: body,
            quantity: Multiplicity::Omega,
            instance: true,
        });
        let poly = e.graph.synthetic(Node::Forall {
            name: a,
            kind: Kind::Base,
            body: arrow,
        });
        let scope = Scope::default().with_var(Name::unresolved("method"), poly);
        let (term, _) = e.synth(&scope, &t).unwrap();
        let TermNode::Application(f, _) = &*term.node else {
            panic!("explicit argument")
        };
        let TermNode::Application(_, h) = &*f.node else {
            panic!("instance argument")
        };
        assert!(matches!(&*h.node, TermNode::InstanceHole(_)));
        assert!(matches!(
            h.to_surface(&e.graph),
            Err(InferError::InternalType)
        ));
        // A dependent predicate retains the exact same inferred dictionary
        // reference, not a guessed resolved surface annotation.
        let d = Name::unresolved("d");
        let dependent = e.graph.synthetic(Node::Refined {
            name: Name::unresolved("r"),
            inner: e.bool_type,
            predicate: Term::original(&STerm::var(d.clone(), default_location())),
        });
        let replaced = e.substitute_term(dependent, h, &d).unwrap();
        let Node::Refined { predicate, .. } = &e.graph.node(replaced).node else {
            panic!("refined")
        };
        assert!(Arc::ptr_eq(&predicate.node, &h.node));
        assert!(matches!(
            e.graph.export_surface(replaced),
            Err(InferError::InternalType)
        ));
    }
    #[test]
    fn method_receiver_goes_in_matching_argument_position() {
        let mut f = FreshCounter::default();
        let t = expr("1.apply (fun x => x)", &mut f);
        let sig = ty("(f:(y:Int) -> Int) -> (x:Int) -> Int", &mut f);
        let mut e = Elaborator::new(&mut f);
        let sig = e.graph.import_surface(&sig);
        let scope = Scope::default().with_var(Name::new("Int.apply", 42), sig);
        let (result, _) = e.synth(&scope, &t).unwrap();
        let TermNode::Application(fun, arg) = &*result.node else {
            panic!("application")
        };
        assert!(
            matches!(&*arg.node,TermNode::Original(t) if matches!(&*t.node,STermNode::SLiteral{..}))
        );
        assert!(
            matches!(&*fun.node,TermNode::Application(_,a) if matches!(&*a.node,TermNode::Abstraction(..)))
        );
    }
}
