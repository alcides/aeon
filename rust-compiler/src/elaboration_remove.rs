//! Actual second elaboration pass. Resolves inferred types and dictionary
//! evidence; no core verification or default compiler cutover.
use crate::{
    ast::default_location,
    elaborate_term::{
        ElabResult, Elaborator, Error, FirstPass, Scope, Term, TermNode, method_spine, rec_node,
        recoverable,
    },
    elaboration_types::{InferError, Node, TypeId},
    kind::Kind,
    name::Name,
    surface_ast::{STerm, STermNode, SType},
    typeclasses::Registry,
};
#[derive(Debug)]
pub enum Elaborated {
    Ready(Term),
    Rejected(Vec<Error>),
}
impl Elaborator<'_> {
    /// Compose the existing first pass with the source's removal spine. No
    /// second-pass evaluation occurs after a first-pass rejection.
    pub fn complete(
        &mut self,
        s: &Scope,
        r: &Registry,
        first: FirstPass,
    ) -> ElabResult<Elaborated> {
        match first {
            FirstPass::Rejected { diagnostics, .. } => Ok(Elaborated::Rejected(diagnostics)),
            FirstPass::Ready(t) => {
                let mut errors = vec![];
                let t = self.remove_spine(s, r, &t, &mut errors)?;
                Ok(if errors.is_empty() {
                    Elaborated::Ready(t)
                } else {
                    Elaborated::Rejected(errors)
                })
            }
        }
    }
    fn remove_spine(
        &mut self,
        s: &Scope,
        r: &Registry,
        t: &Term,
        errors: &mut Vec<Error>,
    ) -> ElabResult<Term> {
        self.bounded(|e| {
            if let TermNode::Rec {
                name,
                ty,
                value,
                body,
                companions,
                ..
            } = &*t.node
            {
                let scope = s.with_var(name.clone(), *ty);
                let result = (|| {
                    let nt = e.handle_type(s, *ty)?;
                    let mut vs = e.companions(&scope, companions);
                    e.collect_givens(&mut vs, *ty, value);
                    let val = e.remove_term(&vs, r, value)?;
                    Ok((nt, val))
                })();
                let (nt, val) = match result {
                    Ok(v) => v,
                    Err(err) if recoverable(&err) => {
                        errors.push(err);
                        (*ty, value.clone())
                    }
                    Err(err) => return Err(err),
                };
                let b = e.remove_spine(&scope, r, body, errors)?;
                Ok(with_rec_type(t, nt, val, b))
            } else {
                match e.remove_term(s, r, t) {
                    Err(err) if recoverable(&err) => {
                        errors.push(err);
                        Ok(t.clone())
                    }
                    other => other,
                }
            }
        })
    }
    fn collect_givens(&self, s: &mut Scope, mut ty: TypeId, mut val: &Term) {
        loop {
            match (&self.graph.node(ty).node, &*val.node) {
                (Node::Forall { body, .. }, TermNode::TypeAbstraction(_, _, v))
                | (Node::RForall { body, .. }, TermNode::RefinementAbstraction(_, _, v)) => {
                    ty = *body;
                    val = v;
                }
                (
                    Node::Arrow {
                        arg,
                        result,
                        instance,
                        ..
                    },
                    TermNode::Abstraction(n, v),
                ) => {
                    if *instance {
                        s.givens.push((n.clone(), *arg))
                    }
                    ty = *result;
                    val = v;
                }
                _ => break,
            }
        }
    }
    fn handle_type(&mut self, s: &Scope, id: TypeId) -> ElabResult<TypeId> {
        let replaced = self.graph.replace_unification_variables(id)?;
        match self.remove_type(s, replaced) {
            Err(Error::Inference(InferError::Conflict {
                first,
                second,
                resolved,
                ..
            })) => {
                let c =
                    self.graph
                        .conflict_context(id, [first, second], resolved, None, self.fresh)?;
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
                }
                .into())
            }
            other => other,
        }
    }
    // Context-bearing version of removal: source arrow codomains and
    // refinement selectors use the newly bound variable/type.
    fn remove_type(&mut self, s: &Scope, id: TypeId) -> ElabResult<TypeId> {
        self.bounded(|e| e.remove_type_inner(s, id))
    }
    fn remove_type_inner(&mut self, s: &Scope, id: TypeId) -> ElabResult<TypeId> {
        use Node::*;
        let n = self.graph.node(id).clone();
        let node = match n.node {
            Union(v) | Intersection(v) => return Ok(self.graph.unify_single(&v, self.fresh)?),
            Arrow {
                name,
                arg,
                result,
                quantity,
                ..
            } => {
                let arg = self.remove_type(s, arg)?;
                Arrow {
                    result: self.remove_type(&s.with_var(name.clone(), arg), result)?,
                    name,
                    arg,
                    quantity,
                    instance: false,
                }
            }
            Forall { name, kind, body } => Forall {
                body: self.remove_type(&s.with_typevar(name.clone()), body)?,
                name,
                kind,
            },
            RForall { name, sort, body } => RForall {
                name,
                sort: self.remove_type(s, sort)?,
                body: self.remove_type(s, body)?,
            },
            Applied { head, args } => {
                let head = self.remove_type(s, head)?;
                let args = args
                    .into_iter()
                    .map(|a| self.remove_type(s, a))
                    .collect::<ElabResult<_>>()?;
                return Ok(self.graph.apply_constructor(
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
                    .map(|a| self.remove_type(s, a))
                    .collect::<ElabResult<_>>()?,
                refinements,
            },
            Refined {
                name,
                inner,
                predicate,
            } => {
                let inner = self.remove_type(s, inner)?;
                let predicate = if predicate.has_method() {
                    self.resolve_predicate(&s.with_var(name.clone(), inner), &predicate)?
                } else {
                    predicate
                };
                Refined {
                    name,
                    inner,
                    predicate,
                }
            }
            _ => return Ok(id),
        };
        Ok(self.graph.allocate(node, n.loc))
    }
    fn resolve_predicate(&mut self, s: &Scope, t: &Term) -> ElabResult<Term> {
        self.bounded(|e| e.resolve_predicate_inner(s, t))
    }
    fn resolve_predicate_inner(&mut self, s: &Scope, t: &Term) -> ElabResult<Term> {
        if let Some((method, receiver, args)) = method_spine(t) {
            let receiver = self.resolve_predicate(s, &receiver)?;
            let args = args
                .iter()
                .map(|a| self.resolve_predicate(s, a))
                .collect::<ElabResult<_>>()?;
            return self.build_method(s, &method, receiver, args, &t.loc);
        }
        use TermNode as T;
        let node = match &*t.node {
            T::Application(f, a) => {
                T::Application(self.resolve_predicate(s, f)?, self.resolve_predicate(s, a)?)
            }
            T::If(c, x, y) => T::If(
                self.resolve_predicate(s, c)?,
                self.resolve_predicate(s, x)?,
                self.resolve_predicate(s, y)?,
            ),
            T::Let(n, v, b, m) => {
                let v = self.resolve_predicate(s, v)?;
                let (_, ty) = self.synth_term(s, &v)?;
                let ty = self.graph.resolve_uvars(ty)?;
                T::Let(
                    n.clone(),
                    v,
                    self.resolve_predicate(&s.with_var(n.clone(), ty), b)?,
                    *m,
                )
            }
            T::Rec {
                name,
                ty,
                value,
                body,
                ..
            } => {
                let ty = self.remove_type(s, *ty)?;
                let ns = s.with_var(name.clone(), ty);
                let val = self.resolve_predicate(&ns, value)?;
                let b = self.resolve_predicate(&ns, body)?;
                return Ok(with_rec_type(t, ty, val, b));
            }
            T::Annotation(e, t) => {
                T::Annotation(self.resolve_predicate(s, e)?, self.remove_type(s, *t)?)
            }
            T::TypeApplication(b, t) => T::TypeApplication(self.resolve_predicate(s, b)?, *t),
            T::RefinementApplication(b, p) => T::RefinementApplication(
                self.resolve_predicate(s, b)?,
                self.resolve_predicate(s, p)?,
            ),
            _ => return Ok(t.clone()),
        };
        Ok(Term::new(node, t.loc.clone()))
    }
    pub(crate) fn remove_term(&mut self, s: &Scope, r: &Registry, t: &Term) -> ElabResult<Term> {
        self.bounded(|e| e.remove_term_inner(s, r, t))
    }
    fn remove_term_inner(&mut self, s: &Scope, r: &Registry, t: &Term) -> ElabResult<Term> {
        use TermNode as T;
        let loc = &t.loc;
        let node = match &*t.node {
            T::Original(leaf) => match &*leaf.node {
                STermNode::SLiteral { .. }
                | STermNode::SVar { .. }
                | STermNode::SHole { .. }
                | STermNode::SImplicitRefinementHole { .. }
                | STermNode::SAnonConstructor { .. } => return Ok(t.clone()),
                _ => return Err(InferError::Assertion.into()),
            },
            T::Annotation(e, ty) => {
                let ty = self.handle_type(s, *ty)?;
                T::Annotation(self.remove_term(s, r, e)?, ty)
            }
            T::Abstraction(n, b) => T::Abstraction(n.clone(), self.remove_term(s, r, b)?),
            T::Let(n, v, b, m) => {
                let nv = self.remove_term(s, r, v)?;
                let ty = match self
                    .synth_term(s, v)
                    .and_then(|(_, ty)| self.handle_type(s, ty))
                {
                    Ok(ty) => ty,
                    Err(e)
                        if recoverable(&e)
                            || matches!(e, Error::Inference(InferError::Assertion)) =>
                    {
                        self.graph.import_surface(&SType::builtin("Top"))
                    }
                    Err(e) => return Err(e),
                };
                T::Let(
                    n.clone(),
                    nv,
                    self.remove_term(&s.with_var(n.clone(), ty), r, b)?,
                    *m,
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
                let nt = self.handle_type(s, *ty)?;
                // Source also removes the original signature here even though
                // the result is unused; this can have observable diagnostics.
                let _ = self.remove_type(s, *ty)?;
                let ns = s.with_var(name.clone(), *ty);
                let mut vs = self.companions(&ns, companions);
                self.collect_givens(&mut vs, *ty, value);
                let val = self.remove_term(&vs, r, value)?;
                let body = self.remove_term(&ns, r, body)?;
                return Ok(with_rec_type(t, nt, val, body));
            }
            T::If(c, x, y) => T::If(
                self.remove_term(s, r, c)?,
                self.remove_term(s, r, x)?,
                self.remove_term(s, r, y)?,
            ),
            T::Application(f, a) => {
                T::Application(self.remove_term(s, r, f)?, self.remove_term(s, r, a)?)
            }
            T::TypeAbstraction(n, k, b) => T::TypeAbstraction(
                n.clone(),
                k.clone(),
                self.remove_term(&s.with_typevar(n.clone()), r, b)?,
            ),
            T::RefinementAbstraction(n, sort, b) => T::RefinementAbstraction(
                n.clone(),
                self.remove_type(s, *sort)?,
                self.remove_term(s, r, b)?,
            ),
            T::TypeApplication(b, ty) => {
                let b = self.remove_term(s, r, b)?;
                let nt = self.handle_type(s, *ty)?;
                if let T::Original(leaf) = &*b.node
                    && let STermNode::SVar { name } = &*leaf.node
                    && ["<", "<=", ">", ">="].contains(&name.pretty())
                    && let Some(base) = self.base_name(nt)
                    && !["Int", "Float", "String"].contains(&base.as_str())
                {
                    return Err(Error::Ordering {
                        operator: name.pretty().into(),
                        type_name: base,
                        loc: loc.clone(),
                    });
                }
                if matches!(&self.graph.node(nt).node,Node::Constructor{name,..} if name.pretty()=="Top")
                {
                    return Ok(Term::new(T::TypeApplication(b, nt), loc.clone()));
                }
                let (_, body_type) = self.synth_term(s, &b)?;
                let refine = !matches!(
                    &self.graph.node(body_type).node,
                    Node::Forall {
                        kind: Kind::Base | Kind::Arrow(..),
                        ..
                    }
                );
                let nt = match &self.graph.node(nt).node {
                    Node::Constructor { .. } | Node::Var(_) if refine => {
                        let n = Name::new("self", self.fresh.fresh());
                        let h = Name::new("k", self.fresh.fresh());
                        let p = Term::new(
                            T::Application(
                                Term::original(&STerm::synthetic(STermNode::SHole { name: h })),
                                Term::original(&STerm::var(n.clone(), default_location())),
                            ),
                            loc.clone(),
                        );
                        self.graph.synthetic(Node::Refined {
                            name: n,
                            inner: nt,
                            predicate: p,
                        })
                    }
                    Node::Constructor { .. }
                    | Node::Var(_)
                    | Node::Refined { .. }
                    | Node::Arrow { .. } => nt,
                    _ => return Err(InferError::Assertion.into()),
                };
                T::TypeApplication(b, nt)
            }
            T::RefinementApplication(b, p) => {
                T::RefinementApplication(self.remove_term(s, r, b)?, self.remove_term(s, r, p)?)
            }
            T::InstanceHole(ty) => {
                let ty = self.handle_type(s, *ty)?;
                return self.resolve_instance(s, r, ty, loc);
            }
            T::Match(..) => return Err(InferError::Assertion.into()),
        };
        Ok(Term::new(node, loc.clone()))
    }
}
fn with_rec_type(t: &Term, nt: TypeId, v: Term, b: Term) -> Term {
    let mut node = rec_node(t, v, b);
    let TermNode::Rec { ty, .. } = &mut node else {
        unreachable!()
    };
    *ty = nt;
    Term::new(node, t.loc.clone())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        name::FreshCounter,
        surface_transform::{parse_expression, parse_type},
        typeclasses::{ClassInfo, InstanceInfo},
    };
    #[test]
    fn re_synth_uses_original_graph_annotation_and_bound_provenance() {
        let mut f = FreshCounter::default();
        let sig = parse_type("forall a:B, (x:a)->a", "test.ae", &mut f).unwrap();
        let expr = parse_expression("id 1", "test.ae", &mut f).unwrap();
        let mut e = Elaborator::new(&mut f);
        let sig = e.graph.import_surface(&sig);
        let s = Scope::default().with_var(Name::unresolved("id"), sig);
        let (first, _) = e.synth(&s, &expr).unwrap();
        let TermNode::Application(inner, _) = &*first.node else {
            panic!("call")
        };
        let TermNode::TypeApplication(_, original) = &*inner.node else {
            panic!("implicit type application")
        };
        let (again, _) = e.synth_term(&s, &first).unwrap();
        let TermNode::Application(f, _) = &*again.node else {
            panic!("call")
        };
        let TermNode::TypeApplication(_, explicit) = &*f.node else {
            panic!("explicit type application")
        };
        assert_eq!(*explicit, *original);
        assert!(
            e.graph
                .variables()
                .any(|(_, v)| v.lower.iter().any(|b| b.ty == *original
                    && b.source.as_ref().is_some_and(
                        |s| matches!(&*s.node,TermNode::TypeApplication(_,t) if t==original)
                    )))
        );
    }
    #[test]
    fn first_pass_rejection_prevents_second_pass_even_with_ordering_error() {
        let mut f = FreshCounter::default();
        let sig = parse_type("forall a:B, (x:a)->(y:a)->Bool", "test.ae", &mut f).unwrap();
        let expr = parse_expression(
            "let a:Int:=missing in let b:Bool:=true < false in a",
            "test.ae",
            &mut f,
        )
        .unwrap();
        let mut e = Elaborator::new(&mut f);
        let sig = e.graph.import_surface(&sig);
        let expected = e.graph.import_surface(&SType::builtin("Int"));
        let s = Scope::default().with_var(Name::new("<", 0), sig);
        let first = e.check_program_spine(&s, &expr, expected).unwrap();
        let old = e.fresh.count().clone();
        let Elaborated::Rejected(errors) = e.complete(&s, &Registry::default(), first).unwrap()
        else {
            panic!("first pass failure")
        };
        assert_eq!(errors.len(), 1);
        assert!(matches!(errors[0], Error::Unknown(_)));
        assert_eq!(*e.fresh.count(), old);
    }
    #[test]
    fn second_pass_collects_ordering_errors_and_never_returns_a_term() {
        let mut f = FreshCounter::default();
        let sig = parse_type("forall a:B, (x:a)->(y:a)->Bool", "test.ae", &mut f).unwrap();
        let expr = parse_expression(
            "let a:Bool:=true < false in let b:Bool:=false < true in a",
            "test.ae",
            &mut f,
        )
        .unwrap();
        let mut e = Elaborator::new(&mut f);
        let sig = e.graph.import_surface(&sig);
        let expected = e.graph.import_surface(&SType::builtin("Bool"));
        let s = Scope::default().with_var(Name::new("<", 0), sig);
        let first = e.check_program_spine(&s, &expr, expected).unwrap();
        assert!(matches!(first, FirstPass::Ready(_)));
        let Elaborated::Rejected(errors) = e.complete(&s, &Registry::default(), first).unwrap()
        else {
            panic!("second pass failure")
        };
        assert_eq!(errors.len(), 2);
        assert!(
            errors
                .iter()
                .all(|err| matches!(err,Error::Ordering{type_name,..} if type_name=="Bool"))
        );
    }
    #[test]
    fn dictionary_selection_prefers_lexical_superclass_over_global_provider() {
        let mut f = FreshCounter::default();
        let mut e = Elaborator::new(&mut f);
        let a = Name::unresolved("a");
        let parent = SType::constructor(Name::unresolved("Eq"), vec![SType::var(a.clone())]);
        let mut r = Registry::default();
        r.classes.insert(
            "Ord".into(),
            ClassInfo {
                parameters: vec![(a, Kind::Base)],
                supers: vec![(Name::unresolved("ord_to_eq"), parent)],
            },
        );
        r.instances.insert(
            "Eq".into(),
            vec![InstanceInfo {
                dict_name: Name::unresolved("eq_int"),
                foralls: vec![],
                num_constraints: 0,
                type_args: vec![SType::builtin("Int")],
                constraints: vec![],
            }],
        );
        let eq = e.graph.import_surface(&SType::constructor(
            Name::unresolved("Eq"),
            vec![SType::builtin("Int")],
        ));
        let ord = e.graph.import_surface(&SType::constructor(
            Name::unresolved("Ord"),
            vec![SType::builtin("Int")],
        ));
        let mut s = Scope::default();
        s.givens.push((Name::new("given", 10), ord));
        let got = e.resolve_instance(&s, &r, eq, &default_location()).unwrap();
        let TermNode::Application(f, a) = &*got.node else {
            panic!("projected superclass")
        };
        assert!(
            matches!(&*f.node,TermNode::TypeApplication(b,_) if matches!(&*b.node,TermNode::Original(t) if matches!(&*t.node,STermNode::SVar{name} if name.pretty()=="ord_to_eq")))
        );
        assert!(
            matches!(&*a.node,TermNode::Original(t) if matches!(&*t.node,STermNode::SVar{name} if name.pretty()=="given"))
        );
    }
}
