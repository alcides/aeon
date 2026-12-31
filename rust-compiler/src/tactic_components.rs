//! Native ordered component-library construction for the constructor tactic.
//! Shape matching selects a search production; the final verifier, not the
//! erased shape or approximation, establishes a proof.
use super::*;
use crate::{
    ast::Predicate,
    bindings::{Binder, Scope},
    branch_evidence::{stored_match_predicate, unconstrained_predicate},
    elaborate_term::{Elaborator, FirstPass, Scope as ElabScope},
    elaboration_remove::Elaborated,
    elaboration_types::elaborate_foralls,
    import_interfaces::ElaborationScope,
    lifting::{lift_predicate, lift_type},
    lowering::Lowerer,
    refinement_instantiation::{Instantiation, Replacement},
    typeclasses::Registry,
};

pub(super) fn base(t: &Type) -> Option<&Type> {
    let t = if let TypeNode::Refined { base, .. } = &*t.node {
        base
    } else {
        t
    };
    matches!(*t.node, TypeNode::Constructor { .. }).then_some(t)
}
fn base_key(t: &Type) -> Option<&Name> {
    if let Some(t) = base(t)
        && let TypeNode::Constructor { name, .. } = &*t.node
    {
        Some(name)
    } else {
        None
    }
}
fn return_type(mut ty: &Type) -> &Type {
    while let TypeNode::Abstraction { result, .. } = &*ty.node {
        ty = result;
    }
    ty
}
fn peel(mut t: &Type) -> &Type {
    loop {
        match &*t.node {
            TypeNode::Abstraction { result, .. }
            | TypeNode::Polymorphism { body: result, .. }
            | TypeNode::RefinementPolymorphism { body: result, .. } => t = result,
            _ => return t,
        }
    }
}
fn scalar(t: &Type, depth: usize) -> bool {
    if depth > 512 {
        return false;
    }
    match &*t.node {
        TypeNode::Refined { base, .. } => scalar(base, depth + 1),
        TypeNode::Constructor { args, .. } => args.iter().all(|t| scalar(t, depth + 1)),
        TypeNode::Var { .. } => true,
        _ => false,
    }
}
fn logical_signature(mut ty: &Type) -> bool {
    while let TypeNode::Polymorphism { body, .. } | TypeNode::RefinementPolymorphism { body, .. } =
        &*ty.node
    {
        ty = body;
    }
    while let TypeNode::Abstraction {
        var_type, result, ..
    } = &*ty.node
    {
        if !scalar(var_type, 0) {
            return false;
        }
        ty = result;
    }
    scalar(ty, 0)
}
/// Actual GrammarScope differs from concrete_vars: any logical declaration
/// shadows an outer runtime name, and reversing after selection preserves
/// the order of the nearest binding, not first insertion.
pub(super) fn grammar_bindings(ctx: &TypingContext, logical: bool) -> Vec<(Name, Type)> {
    let mut seen = HashSet::new();
    let mut result = vec![];
    for binder in ctx.scope.entries().iter().rev() {
        let n = binder.name().value();
        let data = binder.data();
        let (ty, runtime) = match &data {
            BinderData::Variable(t) | BinderData::Reflected { ty: t, .. } => (t, true),
            BinderData::Uninterpreted(t) | BinderData::Refinement(t) => (t, false),
            _ => continue,
        };
        if !seen.insert(n.pretty().to_owned()) {
            continue;
        }
        if (logical && logical_signature(ty)) || (!logical && runtime) {
            result.push((n, ty.clone()));
        }
    }
    result.reverse();
    result
}
fn unshape(mut t: &Type) -> &Type {
    loop {
        match &*t.node {
            TypeNode::Refined { base, .. }
            | TypeNode::Existential { body: base, .. }
            | TypeNode::RefinementPolymorphism { body: base, .. } => t = base,
            _ => return t,
        }
    }
}
/// Source core_type_equality on erased type_shape, or on exact type arguments
/// for retained predicate matching. Application-head names and zipped liquid
/// arity follow the source comparator; never use this as a proof/cache key.
fn liquid_eq(a: &Liquid, b: &Liquid, map: &HashMap<Name, Name>, depth: usize) -> bool {
    if depth > 512 {
        return false;
    }
    match (&*a.node, &*b.node) {
        (LiquidNode::Var { name: a }, LiquidNode::Var { name: b }) => map.get(a).unwrap_or(a) == b,
        (LiquidNode::App { fun: a, args: xs }, LiquidNode::App { fun: b, args: ys }) => {
            a == b
                && xs
                    .iter()
                    .zip(ys)
                    .all(|(x, y)| liquid_eq(x, y, map, depth + 1))
        }
        (LiquidNode::Horn { name: a, .. }, LiquidNode::Horn { name: b, .. }) => a == b,
        (LiquidNode::Literal { .. }, LiquidNode::Literal { .. }) => a.source_eq(b),
        _ => false,
    }
}
fn type_eq(a: &Type, b: &Type, map: &HashMap<Name, Name>, shape: bool, depth: usize) -> bool {
    if depth > 512 {
        return false;
    }
    let (a, b) = if shape {
        (unshape(a), unshape(b))
    } else {
        (a, b)
    };
    let d = depth + 1;
    let rec = |x: &Type, y: &Type| type_eq(x, y, map, shape, d);
    let bind = |x: &Name, y: &Name| {
        let mut m = map.clone();
        m.insert(x.clone(), y.clone());
        m
    };
    match (&*a.node, &*b.node) {
        (TypeNode::Var { name: a }, TypeNode::Var { name: b }) => map.get(a).unwrap_or(a) == b,
        (TypeNode::Top, TypeNode::Top) => true,
        (
            TypeNode::Refined {
                name: a,
                base: at,
                refinement: ar,
            },
            TypeNode::Refined {
                name: b,
                base: bt,
                refinement: br,
            },
        ) => rec(at, bt) && liquid_eq(ar, br, &bind(a, b), d),
        (
            TypeNode::Abstraction {
                var_name: a,
                var_type: at,
                result: ar,
                ..
            },
            TypeNode::Abstraction {
                var_name: b,
                var_type: bt,
                result: br,
                ..
            },
        ) => rec(at, bt) && type_eq(ar, br, &bind(a, b), shape, d),
        (
            TypeNode::Polymorphism {
                name: a,
                kind: ak,
                body: ab,
            },
            TypeNode::Polymorphism {
                name: b,
                kind: bk,
                body: bb,
            },
        ) => ak == bk && type_eq(ab, bb, &bind(a, b), shape, d),
        (
            TypeNode::RefinementPolymorphism {
                name: a,
                sort: at,
                body: ab,
            },
            TypeNode::RefinementPolymorphism {
                name: b,
                sort: bt,
                body: bb,
            },
        ) => rec(at, bt) && type_eq(ab, bb, &bind(a, b), shape, d),
        (
            TypeNode::Constructor {
                name: a,
                args: aa,
                refinements: ap,
            },
            TypeNode::Constructor {
                name: b,
                args: ba,
                refinements: bp,
            },
        ) => {
            a == b
                && aa.len() == ba.len()
                && aa.iter().zip(ba).all(|(x, y)| rec(x, y))
                && (shape
                    || (ap.len() == bp.len()
                        && ap.iter().zip(bp).all(|(p, q)| {
                            let mut m = map.clone();
                            m.extend(
                                p.parameters
                                    .iter()
                                    .cloned()
                                    .zip(q.parameters.iter().cloned()),
                            );
                            p.parameters.len() == q.parameters.len()
                                && p.implicit == q.implicit
                                && liquid_eq(&p.body, &q.body, &m, d)
                        })))
        }
        _ => false,
    }
}
pub(crate) fn core_types_equal(a: &Type, b: &Type) -> bool {
    type_eq(a, b, &HashMap::new(), false, 0)
}
pub(super) fn shapes_match(a: &Type, b: &Type) -> bool {
    type_eq(a, b, &HashMap::new(), true, 0)
}
fn goal_instantiations(
    ty: &Type,
    var: &Name,
    goal: Option<&Type>,
    work: &mut usize,
) -> Result<Vec<Type>> {
    fn gather(
        pattern: &Type,
        target: &Type,
        var: &Name,
        out: &mut Vec<Type>,
        work: &mut usize,
        depth: usize,
    ) -> Result<()> {
        tick(work)?;
        if depth > 512 {
            return Err(ProofError::ResourceLimit);
        }
        if matches!(&*pattern.node,TypeNode::Var{name} if name==var) {
            if !out.iter().any(|t| t.source_eq(target)) {
                out.push(target.clone());
            }
        } else if let TypeNode::Refined { base, .. } = &*pattern.node {
            gather(base, target, var, out, work, depth + 1)?;
        } else if let TypeNode::Refined { base, .. } = &*target.node {
            gather(pattern, base, var, out, work, depth + 1)?;
        } else if let (
            TypeNode::Constructor {
                name: a, args: aa, ..
            },
            TypeNode::Constructor {
                name: b, args: ba, ..
            },
        ) = (&*pattern.node, &*target.node)
            && a == b
            && aa.len() == ba.len()
        {
            for (p, t) in aa.iter().zip(ba) {
                gather(p, t, var, out, work, depth + 1)?;
            }
        }
        Ok(())
    }
    let mut out = vec![];
    if let Some(goal) = goal {
        gather(peel(ty), goal, var, &mut out, work, 0)?;
    }
    Ok(out)
}

/// A weak lexical-context key prevents reuse when a child context goes out
/// of scope. The cached values are search components, not checked proofs.
pub(in crate::theorem_completion) struct ComponentCache {
    context: std::rc::Weak<()>,
    goal: Option<Type>,
    functions: Vec<(Term, Type)>,
}
pub(super) fn canonical_goal(t: &Type, work: &mut usize) -> Result<Type> {
    fn fresh(counter: &mut usize) -> Name {
        let n = Name::new(&format!("__c{}__", *counter), 0);
        *counter += 1;
        n
    }
    fn rename(
        l: &Liquid,
        map: &HashMap<Name, Name>,
        work: &mut usize,
        depth: usize,
    ) -> Result<Liquid> {
        tick(work)?;
        if depth > 512 {
            return Err(ProofError::ResourceLimit);
        }
        let node = match &*l.node {
            LiquidNode::Var { name } => {
                return Ok(Liquid::variable(map.get(name).unwrap_or(name).clone()));
            }
            LiquidNode::App { fun, args } => {
                return Ok(Liquid::new(
                    LiquidNode::App {
                        fun: map.get(fun).unwrap_or(fun).clone(),
                        args: args
                            .iter()
                            .map(|a| rename(a, map, work, depth + 1))
                            .collect::<Result<_>>()?,
                    },
                    Some(default_location()),
                ));
            }
            LiquidNode::Horn { name, argtypes } => LiquidNode::Horn {
                name: map.get(name).unwrap_or(name).clone(),
                argtypes: argtypes
                    .iter()
                    .map(|(a, t)| Ok((rename(a, map, work, depth + 1)?, t.clone())))
                    .collect::<Result<_>>()?,
            },
            _ => return Ok(Liquid::new((*l.node).clone(), Some(default_location()))),
        };
        Ok(Liquid::new(node, Some(default_location())))
    }
    fn visit(
        t: &Type,
        map: &HashMap<Name, Name>,
        counter: &mut usize,
        work: &mut usize,
        depth: usize,
    ) -> Result<Type> {
        tick(work)?;
        if depth > 512 {
            return Err(ProofError::ResourceLimit);
        }
        let d = depth + 1;
        let bind = |old: &Name, new: &Name| {
            let mut m = map.clone();
            m.insert(old.clone(), new.clone());
            m
        };
        let node = match &*t.node {
            TypeNode::Var { name } => TypeNode::Var {
                name: map.get(name).unwrap_or(name).clone(),
            },
            TypeNode::Top => TypeNode::Top,
            TypeNode::Constructor {
                name,
                args,
                refinements,
            } => {
                let mut ps = vec![];
                for p in refinements {
                    let parameters: Vec<_> = p.parameters.iter().map(|_| fresh(counter)).collect();
                    let mut m = map.clone();
                    m.extend(p.parameters.iter().cloned().zip(parameters.iter().cloned()));
                    ps.push(Predicate {
                        parameters,
                        body: rename(&p.body, &m, work, d)?,
                        implicit: p.implicit,
                    });
                }
                TypeNode::Constructor {
                    name: name.clone(),
                    args: args
                        .iter()
                        .map(|a| visit(a, map, counter, work, d))
                        .collect::<Result<_>>()?,
                    refinements: ps,
                }
            }
            TypeNode::Refined {
                name,
                base,
                refinement,
            } => {
                let base = visit(base, map, counter, work, d)?;
                let new = fresh(counter);
                let refinement = rename(refinement, &bind(name, &new), work, d)?;
                TypeNode::Refined {
                    name: new,
                    base,
                    refinement,
                }
            }
            TypeNode::Abstraction {
                var_name,
                var_type,
                result,
                multiplicity,
            } => {
                let var_type = visit(var_type, map, counter, work, d)?;
                let name = fresh(counter);
                let result = visit(result, &bind(var_name, &name), counter, work, d)?;
                TypeNode::Abstraction {
                    var_name: name,
                    var_type,
                    result,
                    multiplicity: *multiplicity,
                }
            }
            TypeNode::Polymorphism { name, kind, body } => {
                let new = fresh(counter);
                let body = visit(body, &bind(name, &new), counter, work, d)?;
                TypeNode::Polymorphism {
                    name: new,
                    kind: kind.clone(),
                    body,
                }
            }
            TypeNode::RefinementPolymorphism { name, sort, body } => {
                let sort = visit(sort, map, counter, work, d)?;
                let new = fresh(counter);
                let body = visit(body, &bind(name, &new), counter, work, d)?;
                TypeNode::RefinementPolymorphism {
                    name: new,
                    sort,
                    body,
                }
            }
            TypeNode::Existential { .. } => {
                return Err(unsupported(
                    "source canonicalize_type does not support existential",
                ));
            }
        };
        Ok(Type::new(node, default_location()))
    }
    let mut counter = 0;
    visit(t, &HashMap::new(), &mut counter, work, 0)
}

fn component_loc() -> Location {
    Location::Synthesized {
        reason: "tdsyn".into(),
    }
}
fn component(node: TermNode) -> Term {
    Term::new(node, component_loc())
}
impl Proofs<'_> {
    fn result_predicate(
        &mut self,
        body: &Type,
        name: &Name,
        sort: &Type,
        goal: Option<&Type>,
    ) -> Result<Option<Predicate>> {
        let (Some(result), Some(target)) = (base(peel(body)), goal.and_then(base)) else {
            return Ok(None);
        };
        let (
            TypeNode::Constructor {
                name: rn,
                args: ra,
                refinements: rp,
            },
            TypeNode::Constructor {
                name: tn,
                args: ta,
                refinements: tp,
            },
        ) = (&*result.node, &*target.node)
        else {
            return Ok(None);
        };
        if rn != tn
            || ra.len() != ta.len()
            || !ra
                .iter()
                .zip(ta)
                .all(|(a, b)| type_eq(a, b, &HashMap::new(), false, 0))
        {
            return Ok(None);
        }
        for (i, p) in rp.iter().enumerate() {
            let direct = p.parameters.is_empty()
                && matches!(&*p.body.node,LiquidNode::Var{name:n} if n==name);
            // Source LiquidApp equality has its own legacy prefix comparator.
            let eta = p.body.source_eq(&Liquid::new(
                LiquidNode::App {
                    fun: name.clone(),
                    args: p.parameters.iter().cloned().map(Liquid::variable).collect(),
                },
                Some(default_location()),
            ));
            if (direct || eta) && i < tp.len() {
                return stored_match_predicate(target, i, sort, self.fresh, self.registry)
                    .map(Some)
                    .map_err(unsupported);
            }
        }
        Ok(None)
    }
    fn predicate_argument(
        &mut self,
        ctx: &TypingContext,
        p: &Predicate,
        sort: &Type,
    ) -> Result<Term> {
        // Genuine lift -> surface elaboration -> lower, with the original
        // logical grammar scope, so operator type applications are retained.
        let mut entries = vec![];
        for (n, t) in grammar_bindings(ctx, true) {
            tick(&mut self.work)?;
            entries.push(Binder::new(
                SharedName::new(n),
                BinderData::Variable(lift_type(&t).map_err(unsupported)?),
            ));
        }
        for (n, k) in ctx.typevars() {
            entries.push(Binder::new(SharedName::new(n), BinderData::TypeVariable(k)));
        }
        let scope = ElaborationScope {
            entries: Scope::new(entries),
            constructor_defs: Default::default(),
            constructor_to_type: Default::default(),
            instances: vec![],
        };
        let lifted =
            elaborate_foralls(&lift_predicate(p).map_err(unsupported)?).map_err(unsupported)?;
        let expected = lift_type(sort).map_err(unsupported)?;
        let mut elab = Elaborator::new(self.fresh);
        let scope = ElabScope::from_surface(&scope, &mut elab.graph);
        let expected = elab.graph.import_surface(&expected);
        let first = elab.check(&scope, &lifted, expected).map_err(unsupported)?;
        let result = elab
            .complete(&scope, &Registry::default(), FirstPass::Ready(first))
            .map_err(unsupported)?;
        let Elaborated::Ready(result) = result else {
            return Err(unsupported("retained predicate elaboration rejected"));
        };
        let term = result.to_surface(&elab.graph).map_err(unsupported)?;
        Lowerer::new(elab.fresh, self.registry)
            .lower_to_core(&term)
            .map_err(unsupported)
    }
    // All candidates are constructed before choosing the first eligible
    // production, matching the source library order. No hidden Python.
    #[allow(clippy::too_many_arguments)]
    fn monomorphize(
        &mut self,
        term: &Term,
        ty: &Type,
        ctx: &TypingContext,
        types: &[Type],
        goal: Option<&Type>,
        out: &mut Vec<(Term, Type)>,
        depth: usize,
    ) -> Result<()> {
        tick(&mut self.work)?;
        if depth > 128 || out.len() > 10_000 {
            return Err(ProofError::ResourceLimit);
        }
        match &*ty.node {
            TypeNode::Polymorphism { name, body, .. } => {
                let preferred = goal_instantiations(body, name, goal, &mut self.work)?;
                let choices = if preferred.is_empty() {
                    types
                } else {
                    &preferred
                };
                for tau in choices {
                    let substituted = type_substitution(body, name, tau).map_err(unsupported)?;
                    let applied = component(TermNode::TypeApplication {
                        body: term.clone(),
                        ty: tau.clone(),
                    });
                    self.monomorphize(&applied, &substituted, ctx, types, goal, out, depth + 1)?;
                }
            }
            TypeNode::RefinementPolymorphism { name, sort, body } => {
                let retained = self.result_predicate(body, name, sort, goal)?;
                let argument;
                let substituted;
                if let Some(p) = retained {
                    argument = self.predicate_argument(ctx, &p, sort)?;
                    substituted = Instantiation {
                        target: name,
                        replacement: Replacement::Predicate(&p),
                        fresh: self.fresh,
                        registry: self.registry,
                    }
                    .ty(body)
                    .map_err(unsupported)?;
                } else {
                    argument = component(TermNode::ImplicitRefinementHole {
                        name: Name::new("_pred", self.fresh.fresh()),
                    });
                    let lambda = unconstrained_predicate(sort).map_err(unsupported)?;
                    substituted = Instantiation {
                        target: name,
                        replacement: Replacement::Lambda(&lambda),
                        fresh: self.fresh,
                        registry: self.registry,
                    }
                    .ty(body)
                    .map_err(unsupported)?;
                }
                let applied = component(TermNode::RefinementApplication {
                    body: term.clone(),
                    refinement: argument,
                });
                self.monomorphize(&applied, &substituted, ctx, types, goal, out, depth + 1)?;
            }
            _ => out.push((term.clone(), ty.clone())),
        }
        Ok(())
    }
    fn components_for(
        &mut self,
        hole_ctx: &TypingContext,
        goal: &Type,
    ) -> Result<Vec<(Term, Type)>> {
        let mono_goal=base(goal).filter(|t| matches!(&*t.node,TypeNode::Constructor{args,refinements,..} if !args.is_empty()||!refinements.is_empty()));

        let key = mono_goal
            .map(|t| canonical_goal(t, &mut self.work))
            .transpose()?;
        let identity = hole_ctx.identity();
        self.component_cache
            .retain(|entry| entry.context.strong_count() > 0);
        if let Some(entry) = self
            .component_cache
            .iter()
            .find(|e| e.context.ptr_eq(&identity) && e.goal == key)
        {
            return Ok(entry.functions.clone());
        }
        if self.component_cache.len() >= 256 {
            return Err(ProofError::ResourceLimit);
        }
        let mut components =
            self.build_components(hole_ctx, mono_goal, false, &|n| excluded(n.pretty()))?;
        // Authored constructor tactic searches only functions. General
        // synthesis also needs monomorphic and instantiated nullary values.
        components.retain(|(_, t)| matches!(*t.node, TypeNode::Abstraction { .. }));
        self.component_cache.push(ComponentCache {
            context: identity,
            goal: key,
            functions: components.clone(),
        });
        Ok(components)
    }
    pub(super) fn declaration_instances(
        &mut self,
        n: &Name,
        ty: &Type,
        ctx: &TypingContext,
        goal: Option<&Type>,
    ) -> Result<Vec<(Term, Type)>> {
        let parameter_types = ctx
            .typevars()
            .into_iter()
            .map(|(name, _)| Type::new(TypeNode::Var { name }, default_location()))
            .chain(concrete_types(ctx))
            .collect::<Vec<_>>();
        let mut out = vec![];
        self.monomorphize_declaration(n, ty, ctx, goal, &parameter_types, &mut out)?;
        Ok(out)
    }

    fn monomorphize_declaration(
        &mut self,
        n: &Name,
        ty: &Type,
        ctx: &TypingContext,
        goal: Option<&Type>,
        parameter_types: &[Type],
        out: &mut Vec<(Term, Type)>,
    ) -> Result<()> {
        let numeric = matches!(
            n.pretty(),
            "+" | "-" | "*" | "/" | "%" | "<" | ">" | "<=" | ">="
        );
        let equality = matches!(n.pretty(), "==" | "!=");
        let sets = matches!(
            n.pretty(),
            "Set_empty" | "Set_sng" | "Set_cup" | "Set_cap" | "Set_dif" | "Set_mem" | "Set_sub"
        );
        let choices = if numeric {
            Some(vec![Type::builtin("Int"), Type::builtin("Float")])
        } else if equality {
            Some(vec![
                Type::builtin("Int"),
                Type::builtin("Float"),
                Type::builtin("Bool"),
                Type::builtin("String"),
            ])
        } else if sets {
            Some(vec![Type::builtin("Int"), Type::builtin("Bool")])
        } else {
            None
        };
        let term = component(TermNode::Var { name: n.clone() });
        self.monomorphize(
            &term,
            ty,
            ctx,
            choices.as_deref().unwrap_or(parameter_types),
            if numeric || equality { None } else { goal },
            out,
            0,
        )?;
        Ok(())
    }

    pub(super) fn build_components(
        &mut self,
        hole_ctx: &TypingContext,
        mono_goal: Option<&Type>,
        logical: bool,
        skip: &dyn Fn(&Name) -> bool,
    ) -> Result<Vec<(Term, Type)>> {
        let classes: HashSet<_> = hole_ctx
            .scope
            .entries()
            .iter()
            .filter_map(|b| {
                if matches!(
                    b.data(),
                    BinderData::TypeConstructor {
                        is_typeclass: true,
                        ..
                    }
                ) {
                    Some(b.name().value())
                } else {
                    None
                }
            })
            .collect();
        let parameter_types = hole_ctx
            .typevars()
            .into_iter()
            .map(|(name, _)| Type::new(TypeNode::Var { name }, default_location()))
            .chain(concrete_types(hole_ctx))
            .collect::<Vec<_>>();
        let mut components = vec![];
        for (n, ty) in grammar_bindings(hole_ctx, logical) {
            tick(&mut self.work)?;
            if skip(&n) {
                continue;
            }
            let mut sig = &ty;
            while let TypeNode::Polymorphism { body, .. }
            | TypeNode::RefinementPolymorphism { body, .. } = &*sig.node
            {
                sig = body;
            }
            if let TypeNode::Abstraction { var_type, .. } = &*sig.node
                && base_key(var_type).is_some_and(|n| classes.contains(n))
            {
                continue;
            }
            self.monomorphize_declaration(
                &n,
                &ty,
                hole_ctx,
                mono_goal,
                &parameter_types,
                &mut components,
            )?;
        }

        Ok(components)
    }
    pub(super) fn constructor_application(
        &mut self,
        ctx: &TypingContext,
        sketch: &TacticSketch,
        target: &Name,
        hole_ctx: &TypingContext,
        goal: &Type,
    ) -> Result<Option<TacticSketch>> {
        let components = self.components_for(hole_ctx, goal)?;
        // Bucket ordering is source primary return-base bucket, then non-base
        // return bucket. If the goal is non-base, use unpartitioned order.
        let key = base_key(goal).map(Name::pretty);
        let mut candidates = vec![];
        if let Some(key) = key {
            candidates.extend(
                components
                    .iter()
                    .filter(|(_, t)| base_key(return_type(t)).is_some_and(|n| n.pretty() == key)),
            );
            candidates.extend(
                components
                    .iter()
                    .filter(|(_, t)| base_key(return_type(t)).is_none()),
            );
        } else {
            candidates.extend(components.iter());
        }
        for (fun, ty) in candidates {
            tick(&mut self.work)?;
            if !shapes_match(return_type(ty), goal) {
                continue;
            }
            let mut app = fun.clone();
            let mut remaining = ty.clone();
            let mut bindings = vec![];
            while let TypeNode::Abstraction {
                var_name,
                var_type,
                result,
                multiplicity,
            } = &*remaining.node
            {
                tick(&mut self.work)?;
                let h = Name::new("_h", self.fresh.fresh());
                let mut argument = annotated_hole(h, var_type.clone(), default_location());
                let mut later = result;
                let mut dependent = false;
                while let TypeNode::Abstraction {
                    var_type: later_type,
                    result: rest,
                    ..
                } = &*later.node
                {
                    tick(&mut self.work)?;
                    if later_type.free_term_vars().contains(var_name) {
                        dependent = true;
                        break;
                    }
                    later = rest;
                }
                let next = if dependent {
                    let name = Name::new("_arg", self.fresh.fresh());
                    bindings.push((name.clone(), var_type.clone(), argument, *multiplicity));
                    argument = tactic_var(name);
                    substitution_in_type(result, &argument, var_name, self.fresh, self.registry)
                        .map_err(unsupported)?
                } else {
                    result.clone()
                };
                app = tactic_term(TermNode::Application {
                    fun: app,
                    arg: argument,
                });
                remaining = next;
            }
            for (name, ty, value, multiplicity) in bindings.into_iter().rev() {
                app = tactic_term(TermNode::Rec {
                    var_name: name,
                    var_type: ty,
                    var_value: value,
                    body: app,
                    decreasing_by: vec![],
                    multiplicity,
                    mutual_group_id: None,
                    companions: vec![],
                });
            }
            if let Some(next) = self.replace_transition(ctx, sketch, target, app)? {
                return Ok(Some(next));
            }
        }
        Ok(None)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn repeated_root_components_share_hole_identity_only_under_same_scope() {
        let p = Name::new("p", 99);
        let x = Name::new("x", 100);
        let int = Type::builtin("Int");
        let bool_type = Type::builtin("Bool");
        let sort = crate::core_typing::abstraction(x.clone(), int.clone(), bool_type.clone());
        let sig = Type::new(
            TypeNode::RefinementPolymorphism {
                name: p,
                sort,
                body: crate::core_typing::abstraction(x.clone(), int.clone(), bool_type.clone()),
            },
            default_location(),
        );
        let ctx = TypingContext::new(vec![]).with_var(Name::new("f", 101), sig);
        let mut fresh = FreshCounter::default();
        let registry = ConstructorRegistry::default();
        let mut p = fresh_proofs(&mut fresh, &registry, 1000);
        let one = p.components_for(&ctx, &int).unwrap();
        let two = p.components_for(&ctx.snapshot(), &bool_type).unwrap();
        assert_eq!(one, two);
        let child = ctx.with_var(x, int.clone());
        let three = p.components_for(&child, &int).unwrap();
        assert_ne!(one, three);
    }
    #[test]
    fn goal_key_alpha_renames_retained_binders_and_preserves_contracts() {
        let box_name = Name::new("Box", 55);
        let var = |name: Name, bound: i64| {
            Type::new(
                TypeNode::Constructor {
                    name: box_name.clone(),
                    args: vec![Type::builtin("Int")],
                    refinements: vec![Predicate {
                        parameters: vec![name.clone()],
                        body: Liquid::new(
                            LiquidNode::App {
                                fun: Name::new(">", 0),
                                args: vec![
                                    Liquid::variable(name),
                                    Liquid::literal(crate::ast::Literal::Int(
                                        crate::ast::DecimalInt(bound.into()),
                                    )),
                                ],
                            },
                            Some(default_location()),
                        ),
                        implicit: false,
                    }],
                },
                default_location(),
            )
        };
        let mut work = WORK;
        let a = canonical_goal(&var(Name::new("u", 1), 0), &mut work).unwrap();
        let b = canonical_goal(&var(Name::new("v", 2), 0), &mut work).unwrap();
        let c = canonical_goal(&var(Name::new("u", 1), 5), &mut work).unwrap();
        assert_eq!(a, b);
        assert_ne!(a, c);
    }
}
