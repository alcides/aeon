//! Native bidirectional construction of core typing obligations. The
//! supported rules return VCs, not proof results. Solver-dependent auxiliary
//! recursor reachability uses native entailment in the connected verifier;
//! construction-only probes retain an explicit deferred boundary.
use crate::{
    ast::{
        CoreValue, DecimalInt, Liquid, LiquidNode, Literal, Term, TermNode, Type, TypeNode,
        default_location,
    },
    bindings::BinderData,
    core_liquid::{self, substitute_vartype},
    core_reflection::{self, Reflected},
    core_typing::{self as ct, TypingContext, TypingError, app, var},
    core_value_substitute::{
        substitution_in_type, substitution_liquid_in_term, substitution_liquid_in_type,
    },
    horn,
    inductives::ConstructorRegistry,
    kind::Kind,
    name::{FreshCounter, Name},
    refinement_instantiation::{Instantiation, Replacement},
    subtyping::{self as sub, Subtyping, ensure_refined},
    vcs::{Constraint, ConstraintNode, conjoin},
    well_formed::wellformed,
};

#[derive(Debug)]
pub enum CheckError {
    Typing(TypingError),
    VariableNotInContext,
    InvalidApplication,
    Wellformedness,
    WrongKind,
    RequiresBareTypes,
    Subtyping,
    UnreachablePattern(crate::location::Location),
    Deferred(&'static str),
}
impl From<TypingError> for CheckError {
    fn from(e: TypingError) -> Self {
        Self::Typing(e)
    }
}
impl From<crate::ast::AstError> for CheckError {
    fn from(e: crate::ast::AstError) -> Self {
        TypingError::from(e).into()
    }
}
impl From<core_liquid::CoreLiquidError> for CheckError {
    fn from(e: core_liquid::CoreLiquidError) -> Self {
        TypingError::from(e).into()
    }
}
pub type Result<T> = std::result::Result<T, CheckError>;
type Inferred = (Constraint, Type);
type OpenedValue = (Constraint, Vec<(Name, Type)>, Type);
pub(crate) type AuxiliaryEntailment = fn(
    &TypingContext,
    Constraint,
    &mut FreshCounter,
    &ConstructorRegistry,
    u32,
) -> crate::smt_solver::Verdict;
pub struct Checker<'a> {
    pub fresh: &'a mut FreshCounter,
    pub registry: &'a ConstructorRegistry,
    /// These two source modes are controlled explicitly by the eventual
    /// compiler/termination/synthesis driver, never inferred as trust.
    pub exact_application_identities: bool,
    pub reflection_call_identities: bool,
    pub(crate) auxiliary_entailment: Option<(AuxiliaryEntailment, u32)>,
    auxiliary_results: Vec<crate::smt_solver::Verdict>,
    failure_location: Option<crate::location::Location>,
}
struct Guard {
    c: Constraint,
    sub: Constraint,
    liq: Liquid,
    binders: Vec<(Name, Type)>,
    refinement: Option<Liquid>,
}
fn negate(l: &Liquid) -> Liquid {
    app(Name::new("!", 0), vec![l.clone()])
}
fn raw_and(l: Liquid, r: Option<&Liquid>) -> Liquid {
    if let Some(r) = r {
        app(Name::new("&&", 0), vec![l, r.clone()])
    } else {
        l
    }
}
fn refined(name: Name, base: Type, refinement: Liquid) -> Type {
    Type::new(
        TypeNode::Refined {
            name,
            base,
            refinement,
        },
        default_location(),
    )
}
pub(crate) fn op(s: &str) -> bool {
    matches!(
        s,
        "==" | "!="
            | "<"
            | "<="
            | ">"
            | ">="
            | "-->"
            | "&&"
            | "||"
            | "+"
            | "-"
            | "*"
            | "/"
            | "%"
            | "!"
            | "Set_sng"
            | "Set_cup"
            | "Set_cap"
            | "Set_dif"
            | "Set_mem"
            | "Set_sub"
    )
}
fn primitive(n: &Name) -> bool {
    n == &Name::new(n.pretty(), 0) && op(n.pretty())
}
fn array_op(s: &str) -> bool {
    matches!(
        s,
        "Array_mk_1"
            | "Array_mk_2"
            | "Array_mk_4"
            | "Array_mk_8"
            | "Array_mk_16"
            | "Array_mk_32"
            | "Array_mk_concat"
            | "Array_get"
            | "Array_take"
            | "Array_size"
    )
}
fn head(t: &Term) -> &Term {
    let mut t = t;
    loop {
        t = match &*t.node {
            TermNode::Application { fun, .. } => fun,
            TermNode::TypeApplication { body, .. }
            | TermNode::RefinementApplication { body, .. } => body,
            _ => return t,
        };
    }
}
fn peel_type(t: &Type) -> &Type {
    let mut t = t;
    while let TypeNode::Polymorphism { body, .. } | TypeNode::RefinementPolymorphism { body, .. } =
        &*t.node
    {
        t = body;
    }
    t
}
fn open(t: Type) -> (Vec<(Name, Type)>, Type) {
    if let TypeNode::Existential { binders, body } = &*t.node {
        (binders.clone(), body.clone())
    } else {
        (vec![], t)
    }
}
fn extend(ctx: &TypingContext, binders: &[(Name, Type)]) -> Option<TypingContext> {
    let mut ext = None;
    for (n, t) in binders {
        ext = Some(ext.as_ref().unwrap_or(ctx).with_var(n.clone(), t.clone()));
    }
    ext
}
fn rename(l: &Liquid, old: &Name, new: &Name, depth: usize) -> Result<Liquid> {
    if depth > 512 {
        return Err(TypingError::ResourceLimit.into());
    }
    match &*l.node {
        LiquidNode::Var { name } => Ok(if name == old {
            Liquid::variable(new.clone())
        } else {
            l.clone()
        }),
        LiquidNode::Literal {
            literal: Literal::Bool(_) | Literal::Int(_) | Literal::Float(_),
        } => Ok(l.clone()),
        LiquidNode::App { fun, args } => Ok(Liquid::new(
            LiquidNode::App {
                fun: fun.clone(),
                args: args
                    .iter()
                    .map(|a| rename(a, old, new, depth + 1))
                    .collect::<Result<_>>()?,
            },
            Some(default_location()),
        )),
        LiquidNode::Horn { name, argtypes } => Ok(Liquid::new(
            LiquidNode::Horn {
                name: if name == old {
                    new.clone()
                } else {
                    name.clone()
                },
                argtypes: argtypes
                    .iter()
                    .map(|(a, t)| Ok((rename(a, old, new, depth + 1)?, t.clone())))
                    .collect::<Result<_>>()?,
            },
            Some(default_location()),
        )),
        _ => Err(TypingError::Assertion.into()),
    }
}
impl Checker<'_> {
    pub fn new<'a>(fresh: &'a mut FreshCounter, registry: &'a ConstructorRegistry) -> Checker<'a> {
        Checker {
            fresh,
            registry,
            exact_application_identities: false,
            reflection_call_identities: false,
            auxiliary_entailment: None,
            auxiliary_results: vec![],
            failure_location: None,
        }
    }
    pub fn with_native_entailment(mut self, timeout_ms: u32) -> Self {
        self.auxiliary_entailment = Some((crate::entailment::entailment, timeout_ms));
        self
    }
    pub fn failure_location(&self) -> Option<&crate::location::Location> {
        self.failure_location.as_ref()
    }
    pub fn auxiliary_results(&self) -> &[crate::smt_solver::Verdict] {
        &self.auxiliary_results
    }
    pub(crate) fn prove_auxiliary(
        &mut self,
        ctx: &TypingContext,
        goal: Constraint,
    ) -> Result<bool> {
        let (prove, timeout) = self.auxiliary_entailment.ok_or(CheckError::Deferred(
            "recursor branch reachability entailment",
        ))?;
        let verdict = prove(ctx, goal, self.fresh, self.registry, timeout);
        let proved = verdict.proved();
        self.auxiliary_results.push(verdict);
        Ok(proved)
    }
    fn constructor(&self, n: &Name) -> bool {
        self.registry
            .groups
            .values()
            .any(|g| g.iter().any(|c| c == n.pretty()))
    }
    fn selfification_liquid(
        &self,
        ctx: &TypingContext,
        t: &Term,
        skip_primitives: bool,
    ) -> Result<Option<Liquid>> {
        if skip_primitives && matches!(&*head(t).node,TermNode::Var{name} if op(name.pretty())) {
            return Ok(None);
        }
        let mut pending = vec![t];
        let mut visited = 0;
        while let Some(t) = pending.pop() {
            visited += 1;
            if visited > 64 && !self.exact_application_identities {
                return Ok(None);
            }
            if visited > 100_000 {
                return Err(TypingError::ResourceLimit.into());
            }
            match &*t.node {
                TermNode::Application { fun, arg } => pending.extend([fun, arg]),
                TermNode::TypeApplication { body, .. }
                | TermNode::RefinementApplication { body, .. } => pending.push(body),
                TermNode::Annotation { expr, .. } => pending.push(expr),
                _ => {}
            }
        }
        let Some(liq) = core_liquid::liquefy(t, self.registry)? else {
            return Ok(None);
        };
        if liq.free_vars().iter().any(|v| {
            matches!(v.pretty(), "native" | "native_import" | "uninterpreted")
                && v == &Name::new(v.pretty(), 0)
        }) {
            return Ok(None);
        }
        let mut pending = vec![&liq];
        while let Some(l) = pending.pop() {
            match &*l.node {
                LiquidNode::Horn { .. } => return Ok(None),
                LiquidNode::App { fun, args } => {
                    if !op(fun.pretty()) && fun.pretty() != "ite" {
                        let Some(ty) = ctx.scope.type_of(fun) else {
                            return Ok(None);
                        };
                        let unwrapped = peel_type(&ty);
                        if !std::ptr::eq(unwrapped, &ty)
                            && !(self.reflection_call_identities
                                && sub::has_concrete_base_result(&ty))
                            && !array_op(fun.pretty())
                            && !self.constructor(fun)
                        {
                            return Ok(None);
                        }
                        if !matches!(*unwrapped.node, TypeNode::Abstraction { .. })
                            || !sub::is_first_order_function(unwrapped)?
                        {
                            return Ok(None);
                        }
                    }
                    pending.extend(args);
                }
                LiquidNode::Var { name }
                    if ctx.scope.type_of(name).is_some_and(|t| {
                        matches!(
                            *t.node,
                            TypeNode::Polymorphism { .. } | TypeNode::RefinementPolymorphism { .. }
                        )
                    }) && !self.constructor(name) =>
                {
                    return Ok(None);
                }

                _ => {}
            }
        }
        Ok(Some(liq))
    }
    pub fn selfify(&mut self, ctx: &TypingContext, t: &Term, ty: Type) -> Result<Type> {
        let base = ty.base();
        if !matches!(&*base.node,TypeNode::Constructor{name,..} if name.pretty()!="Unit") {
            return Ok(ty);
        }
        let is_refined = matches!(*ty.node, TypeNode::Refined { .. });
        let Some(liq) = self.selfification_liquid(ctx, t, is_refined)? else {
            return Ok(ty);
        };
        match &*ty.node {
            TypeNode::Constructor { .. } => {
                let name = Name::new("_self", self.fresh.fresh());
                Ok(refined(
                    name.clone(),
                    ty,
                    app(Name::new("==", 0), vec![Liquid::variable(name), liq]),
                ))
            }
            TypeNode::Refined {
                name,
                base,
                refinement,
            } => {
                if matches!(&*liq.node,LiquidNode::App{fun,..} if op(fun.pretty())) {
                    return Ok(ty);
                }
                Ok(refined(
                    name.clone(),
                    base.clone(),
                    app(
                        Name::new("&&", 0),
                        vec![
                            refinement.clone(),
                            app(
                                Name::new("==", 0),
                                vec![Liquid::variable(name.clone()), liq],
                            ),
                        ],
                    ),
                ))
            }
            _ => Ok(ty),
        }
    }
    fn sub(&mut self, ctx: &TypingContext, a: &Type, b: &Type, t: &Term) -> Result<Constraint> {
        Ok(Subtyping::new(self.fresh, self.registry).sub(ctx, a, b, Some(t.loc.clone()))?)
    }
    fn implication(&self, n: Name, ty: &Type, c: Constraint, t: &Term) -> Result<Constraint> {
        Ok(sub::implication_constraint(
            n,
            ty,
            c,
            Some(t.loc.clone()),
            None,
            false,
            self.registry,
        )?)
    }
    /// Guard preconditions are kept outside the hypotheses obtained from
    /// the guard's returned value. A nonliquefiable guard gets an opaque
    /// Boolean witness, not invented facts about its implementation.
    fn declare(
        &self,
        n: Name,
        ty: &Type,
        c: Constraint,
        t: &Term,
        reflected: Option<&Reflected>,
        keep: bool,
    ) -> Result<Constraint> {
        Ok(sub::implication_constraint(
            n,
            ty,
            c,
            Some(t.loc.clone()),
            reflected.map(|(p, b)| (p.as_slice(), b)),
            keep,
            self.registry,
        )?)
    }
    fn guard(&mut self, ctx: &TypingContext, cond: &Term, depth: usize) -> Result<Guard> {
        let mut liq = core_liquid::liquefy(cond, self.registry)?;
        let (c, ty) = if matches!(*cond.node, TermNode::Hole { .. }) {
            (Constraint::truth(true), Type::builtin("Bool"))
        } else {
            self.synth_at(ctx, cond, depth + 1)?
        };
        let (mut binders, ty) = open(ty);
        let sub = self.sub(ctx, &ty, &Type::builtin("Bool"), cond)?;
        if liq.is_none() {
            let name = Name::new("opaque_cond", self.fresh.fresh());
            liq = Some(Liquid::variable(name.clone()));
            binders.push((name, Type::builtin("Bool")));
        }
        let liq = liq.expect("guard witness or liquid");
        let ty = ensure_refined(&ty, self.fresh);
        let refinement = if let TypeNode::Refined {
            name, refinement, ..
        } = &*ty.node
        {
            if matches!(
                *refinement.node,
                LiquidNode::Literal {
                    literal: Literal::Bool(true)
                }
            ) {
                None
            } else {
                Some(refinement.substitute(&liq, name)?)
            }
        } else {
            None
        };
        Ok(Guard {
            c,
            sub,
            liq,
            binders,
            refinement,
        })
    }
    fn join_branches(
        &mut self,
        t1: Type,
        t2: Type,
        guard: &Liquid,
    ) -> Result<(Vec<(Name, Type)>, Type)> {
        let mut binders = vec![];
        let mut peel = |t: &Type, g: &Liquid, fresh: &mut FreshCounter| -> Result<Type> {
            if let TypeNode::Existential { binders: bs, body } = &*t.node {
                for (n, t) in bs {
                    let r = ensure_refined(t, fresh);
                    let TypeNode::Refined {
                        name,
                        base,
                        refinement,
                    } = &*r.node
                    else {
                        return Err(CheckError::Subtyping);
                    };
                    binders.push((
                        n.clone(),
                        Type::new(
                            TypeNode::Refined {
                                name: name.clone(),
                                base: base.clone(),
                                refinement: app(
                                    Name::new("-->", 0),
                                    vec![g.clone(), refinement.clone()],
                                ),
                            },
                            r.loc.clone(),
                        ),
                    ));
                }
                Ok(body.clone())
            } else {
                Ok(t.clone())
            }
        };
        let l = peel(&t1, guard, self.fresh)?;
        let l = ensure_refined(&l, self.fresh);
        let r = peel(&t2, &negate(guard), self.fresh)?;
        let r = ensure_refined(&r, self.fresh);
        let joined = match (&*l.node, &*r.node) {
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
            ) if at.source_eq(bt) => {
                let v = Name::new("v_if", self.fresh.fresh());
                let lv = Liquid::variable(v.clone());
                let ar = ar.substitute(&lv, a)?;
                let br = br.substitute(&lv, b)?;
                refined(
                    v,
                    at.clone(),
                    app(
                        Name::new("&&", 0),
                        vec![
                            app(Name::new("-->", 0), vec![guard.clone(), ar]),
                            app(Name::new("-->", 0), vec![negate(guard), br]),
                        ],
                    ),
                )
            }
            _ if t1.source_eq(&t2) => t1,
            _ => return Err(CheckError::Subtyping),
        };
        Ok((binders, joined))
    }
    fn let_value(&mut self, ctx: &TypingContext, t: &Term, depth: usize) -> Result<OpenedValue> {
        let (c, ty) = self.synth_at(ctx, t, depth + 1)?;
        let (binders, ty) = open(ty);
        Ok((c, binders, ty))
    }
    /// Body, continuation and termination are separate obligations. In
    /// particular the termination obligation has no self-reflected premise.
    fn recursive(
        &mut self,
        ctx: &TypingContext,
        t: &Term,
        expected: Option<&Type>,
        depth: usize,
    ) -> Result<Inferred> {
        let TermNode::Rec {
            var_name,
            var_type,
            var_value,
            body,
            decreasing_by,
            companions,
            ..
        } = &*t.node
        else {
            return Err(TypingError::Assertion.into());
        };
        let checking = expected.is_some();
        let declared = if checking {
            horn::fresh(ctx, var_type, self.fresh)?
        } else {
            var_type.clone()
        };
        if let Some(expected) = expected
            && ctx.is_trusted(var_name)
        {
            let trusted = ctx.with_var(var_name.clone(), declared.clone());
            let c = self.check_at(&trusted, body, expected, depth + 1)?.0;
            return Ok((
                self.declare(var_name.clone(), &declared, c, body, None, true)?,
                expected.clone(),
            ));
        }
        let group_has_metric =
            !decreasing_by.is_empty() && companions.iter().all(|c| !c.decreasing_by.is_empty());
        let hyp = if group_has_metric {
            declared.clone()
        } else {
            core_reflection::erase_return_refinement(&declared)?
        };
        let mut rec_ctx = ctx.with_var(var_name.clone(), hyp);
        let mut comp_types = vec![];
        for comp in companions {
            let ty = if checking {
                horn::fresh(ctx, &comp.ty, self.fresh)?
            } else {
                comp.ty.clone()
            };
            let hyp = if group_has_metric {
                ty.clone()
            } else {
                core_reflection::erase_return_refinement(&ty)?
            };
            rec_ctx = rec_ctx.with_var(comp.name.clone(), hyp);
            comp_types.push(ty);
        }
        let old = self.reflection_call_identities;
        self.reflection_call_identities =
            core_reflection::checking_reflected_result(var_name, var_type);
        let c1 = self.check_at(&rec_ctx, var_value, var_type, depth + 1);
        self.reflection_call_identities = old;
        let mut c1 = c1?.0;
        let next = ctx.with_var(var_name.clone(), declared.clone());
        let mut term_ctx = None;
        for (comp, ty) in companions.iter().zip(&comp_types) {
            term_ctx = Some(
                term_ctx
                    .as_ref()
                    .unwrap_or(&next)
                    .with_var(comp.name.clone(), ty.clone()),
            );
        }
        let (c2, mut t2) = if let Some(expected) = expected {
            (
                self.check_at(&next, body, expected, depth + 1)?.0,
                expected.clone(),
            )
        } else {
            self.synth_at(&next, body, depth + 1)?
        };
        let reflected = core_reflection::reflected_impl_for(
            var_name,
            &declared,
            var_value,
            group_has_metric,
            Some(ctx),
            self.registry,
        )?;
        let keep = core_reflection::is_trusted_native_value(var_value);
        c1 = self.declare(
            var_name.clone(),
            &declared,
            c1,
            var_value,
            reflected.as_ref(),
            keep,
        )?;
        let c2 = self.declare(
            var_name.clone(),
            &declared,
            c2,
            body,
            reflected.as_ref(),
            true,
        )?;
        let metric = crate::termination::termination_metric_constraints(
            t,
            Some(term_ctx.as_ref().unwrap_or(&next)),
            self,
            depth + 1,
        )?;
        let metric = self.declare(var_name.clone(), &declared, metric, var_value, None, keep)?;
        for (comp, ty) in companions.iter().zip(comp_types) {
            let reflected = if group_has_metric {
                comp.value
                    .as_ref()
                    .map(|value| {
                        core_reflection::reflected_impl_for(
                            &comp.name,
                            &ty,
                            value,
                            true,
                            Some(&rec_ctx),
                            self.registry,
                        )
                    })
                    .transpose()?
                    .flatten()
            } else {
                None
            };
            let keep = comp
                .value
                .as_ref()
                .is_some_and(core_reflection::is_trusted_native_value);
            c1 = self.declare(
                comp.name.clone(),
                &ty,
                c1,
                var_value,
                reflected.as_ref(),
                keep,
            )?;
        }
        if !checking && t2.free_term_vars().contains(var_name) {
            t2 = t2.with_binders(vec![(var_name.clone(), var_type.clone())]);
        }
        Ok((conjoin(conjoin(c1, c2), metric), t2))
    }
    /// Native solver values are observations, not casts: check every
    /// element, and assert only an actual length via the matching declaration.
    fn synth_array_literal(
        &mut self,
        ctx: &TypingContext,
        term: &Term,
        value: &CoreValue,
        ty: &Type,
        depth: usize,
    ) -> Result<Inferred> {
        if depth > 512 {
            return Err(TypingError::ResourceLimit.into());
        }
        let (CoreValue::Array(values), TypeNode::Constructor { name, args, .. }) =
            (value, &*ty.node)
        else {
            return Err(CheckError::Subtyping);
        };
        let [element] = args.as_slice() else {
            return Err(CheckError::Subtyping);
        };
        if !wellformed(ctx, ty, &Kind::Star, self.fresh)? {
            return Err(CheckError::Subtyping);
        }
        let base = element.base();
        let mut c = Constraint::truth(true);
        for value in values {
            let actual = match value {
                CoreValue::Bool(_) => Type::builtin("Bool"),
                CoreValue::Int(_) => Type::builtin("Int"),
                CoreValue::Float(_) => Type::builtin("Float"),
                CoreValue::String(_) => Type::builtin("String"),
                CoreValue::Array(_) if matches!(&*base.node, TypeNode::Constructor {name,..} if name.pretty() == "Array") => {
                    base.clone()
                }
                _ => return Err(CheckError::Subtyping),
            };
            let element_term = Term::new(
                TermNode::Literal {
                    literal: value.clone(),
                    ty: actual,
                },
                term.loc.clone(),
            );
            c = conjoin(c, self.check_at(ctx, &element_term, element, depth + 1)?.0);
        }
        let binder = Name::new("array_literal", self.fresh.fresh());
        for declaration in ctx.scope.entries().into_iter().rev() {
            let decl_name = declaration.name().value();
            if decl_name.pretty() != "Array_size" {
                continue;
            }
            let BinderData::Uninterpreted(signature) = declaration.data() else {
                continue;
            };
            let mut signature = &signature;
            while let TypeNode::Polymorphism { body, .. } = &*signature.node {
                signature = body;
            }
            if let TypeNode::Abstraction {
                var_type, result, ..
            } = &*signature.node
                && matches!(&*var_type.node, TypeNode::Constructor {name: domain,..} if domain == name)
                && result.source_eq(&Type::builtin("Int"))
            {
                let length = app(decl_name, vec![Liquid::variable(binder.clone())]);
                let pred = app(
                    Name::new("==", 0),
                    vec![
                        length,
                        Liquid::literal(Literal::Int(DecimalInt(values.len().into()))),
                    ],
                );
                return Ok((c, refined(binder, ty.clone(), pred)));
            }
        }
        Ok((c, ty.clone()))
    }
    pub fn synth(&mut self, ctx: &TypingContext, t: &Term) -> Result<Inferred> {
        self.failure_location = None;
        self.synth_at(ctx, t, 0)
    }
    pub(crate) fn synth_at(
        &mut self,
        ctx: &TypingContext,
        t: &Term,
        depth: usize,
    ) -> Result<Inferred> {
        let result = self.synth_at_inner(ctx, t, depth);
        if result.is_err() && self.failure_location.is_none() {
            self.failure_location = Some(t.loc.clone());
        }
        result
    }
    fn synth_at_inner(&mut self, ctx: &TypingContext, t: &Term, depth: usize) -> Result<Inferred> {
        if depth > 512 {
            return Err(TypingError::ResourceLimit.into());
        }
        let yes = || Constraint::truth(true);
        match &*t.node {
            TermNode::Literal { literal, ty } => {
                let TypeNode::Constructor { name, .. } = &*ty.node else {
                    return Err(TypingError::Assertion.into());
                };
                let l = match (name.pretty(), literal) {
                    ("Unit", _) => Literal::Unit,
                    ("Bool", CoreValue::Bool(_))
                    | ("Int", CoreValue::Int(_))
                    | ("Float", CoreValue::Float(_))
                    | ("String", CoreValue::String(_)) => {
                        literal.scalar().ok_or(TypingError::Assertion)?
                    }
                    ("Array", _) => {
                        return self.synth_array_literal(ctx, t, literal, ty, depth + 1);
                    }
                    _ => return Err(TypingError::Assertion.into()),
                };
                Ok((yes(), ct::prim_literal(l, self.fresh)))
            }
            TermNode::Var { name } => {
                if primitive(name) {
                    return Ok((yes(), ct::prim_op(name.clone(), self.fresh)?));
                }
                let ty = ctx
                    .scope
                    .type_of(name)
                    .ok_or(CheckError::VariableNotInContext)?;
                let ty = ensure_refined(&ty, self.fresh);
                if let TypeNode::Refined {
                    name: binder,
                    base,
                    refinement,
                } = &*ty.node
                {
                    let (binder, refinement) = if binder == name {
                        let new =
                            Name::new(&format!("_inner_{}", binder.pretty()), self.fresh.fresh());
                        let p = rename(refinement, binder, &new, 0)?;
                        (new, p)
                    } else {
                        (binder.clone(), refinement.clone())
                    };
                    Ok((
                        yes(),
                        refined(
                            binder.clone(),
                            base.clone(),
                            app(
                                Name::new("&&", 0),
                                vec![
                                    refinement,
                                    app(
                                        Name::new("==", 0),
                                        vec![
                                            Liquid::variable(binder),
                                            Liquid::variable(name.clone()),
                                        ],
                                    ),
                                ],
                            ),
                        ),
                    ))
                } else {
                    Ok((yes(), ty))
                }
            }
            TermNode::Hole { name } => {
                let n = Name::new(name.pretty(), self.fresh.fresh());
                Ok((
                    yes(),
                    Type::new(
                        TypeNode::Polymorphism {
                            name: n.clone(),
                            kind: Kind::Star,
                            body: var(n),
                        },
                        default_location(),
                    ),
                ))
            }
            TermNode::Annotation { expr, ty } => {
                let ty = horn::fresh(ctx, ty, self.fresh)?;
                let c = self.check_at(ctx, expr, &ty, depth + 1)?.0;
                Ok((c, ty))
            }
            TermNode::TypeApplication { body, ty } => {
                if !ty.is_bare()? && !wellformed(ctx, ty, &Kind::Star, self.fresh)? {
                    return Err(CheckError::RequiresBareTypes);
                }
                let (c, tabs) = self.synth_at(ctx, body, depth + 1)?;
                let mut nty = horn::fresh(ctx, ty, self.fresh)?;
                let mut k = ctx.kind_of(&nty).map_err(|e| {
                    if matches!(e, TypingError::Value(_)) {
                        CheckError::Wellformedness
                    } else {
                        e.into()
                    }
                })?;
                if matches!(&*nty.node,TypeNode::Refined{refinement,..} if matches!(*refinement.node,LiquidNode::Horn{..}))
                {
                    nty = nty.base();
                    k = ctx.kind_of(&nty)?;
                }
                match &*tabs.node {
                    TypeNode::Polymorphism { name, kind, body } => {
                        let s = ct::type_substitution(body, name, &nty)?;
                        if !k.compatible_with(kind) {
                            return Err(CheckError::WrongKind);
                        }
                        Ok((c, self.selfify(ctx, t, s)?))
                    }
                    TypeNode::Abstraction { .. } => Ok((c, tabs)),
                    _ => Err(CheckError::InvalidApplication),
                }
            }
            TermNode::RefinementApplication { body, refinement } => {
                let (c, rp) = self.synth_at(ctx, body, depth + 1)?;
                let implicit = matches!(*refinement.node, TermNode::ImplicitRefinementHole { .. });
                let TypeNode::RefinementPolymorphism { name, sort, body } = &*rp.node else {
                    return if implicit {
                        Ok((c, self.selfify(ctx, t, rp)?))
                    } else {
                        Err(CheckError::InvalidApplication)
                    };
                };
                if implicit {
                    let h = Name::new("kappa", self.fresh.fresh());
                    let nty = Instantiation {
                        target: name,
                        replacement: Replacement::Horn { sort, name: &h },
                        fresh: self.fresh,
                        registry: self.registry,
                    }
                    .ty(body)?;
                    Ok((c, self.selfify(ctx, t, nty)?))
                } else {
                    if !matches!(
                        *refinement.node,
                        TermNode::Abstraction { .. } | TermNode::Var { .. }
                    ) {
                        return Err(TypingError::Assertion.into());
                    }
                    let c_ref = self
                        .check_at(&ctx.predicate_context(), refinement, sort, depth + 1)?
                        .0;
                    let p = core_liquid::predicate_from_term(refinement, self.registry)?;
                    let nty = Instantiation {
                        target: name,
                        replacement: Replacement::Predicate(&p),
                        fresh: self.fresh,
                        registry: self.registry,
                    }
                    .ty(body)?;
                    Ok((conjoin(c, c_ref), self.selfify(ctx, t, nty)?))
                }
            }
            TermNode::RefinementAbstraction { name, sort, body } => {
                let fk = sub::as_predicate_type(sort, self.fresh);
                let ext = ctx.with_binding(name.clone(), BinderData::Refinement(fk.clone()));
                let (c, r) = self.synth_at(&ext, body, depth + 1)?;
                Ok((
                    Constraint::new(ConstraintNode::Uninterpreted {
                        name: name.clone(),
                        ty: fk,
                        seq: c,
                        is_refinement: true,
                    }),
                    Type::new(
                        TypeNode::RefinementPolymorphism {
                            name: name.clone(),
                            sort: sort.clone(),
                            body: r,
                        },
                        default_location(),
                    ),
                ))
            }
            TermNode::Application { fun, arg } => {
                let (c, ty) = self.synth_at(ctx, fun, depth + 1)?;
                let (binders, ty) = open(ty);
                let ext = extend(ctx, &binders);
                let inner = ext.as_ref().unwrap_or(ctx);
                let TypeNode::Abstraction {
                    var_name,
                    var_type,
                    result,
                    ..
                } = &*ty.node
                else {
                    return Err(CheckError::InvalidApplication);
                };
                let (cp, inferred) = self.check_at(inner, arg, var_type, depth + 1)?;
                let mut outer = binders.clone();
                let t_subs = if matches!(
                    *arg.node,
                    TermNode::Var { .. } | TermNode::Literal { .. } | TermNode::Abstraction { .. }
                ) {
                    substitution_in_type(result, arg, var_name, self.fresh, self.registry)?
                } else {
                    let ty_arg = if matches!(
                        *arg.node,
                        TermNode::Hole { .. }
                            | TermNode::TypeAbstraction { .. }
                            | TermNode::RefinementAbstraction { .. }
                    ) {
                        var_type.clone()
                    } else if let Some(ty) = inferred {
                        ty
                    } else {
                        self.synth_at(inner, arg, depth + 1)?.1
                    };
                    let (extra, ty_arg) = open(ty_arg);
                    outer.extend(extra);
                    let y = Name::new("_y", self.fresh.fresh());
                    let bt = ensure_refined(&ty_arg, self.fresh);
                    let bt = if let TypeNode::Refined {
                        name,
                        base,
                        refinement,
                    } = &*bt.node
                    {
                        refined(
                            y.clone(),
                            base.clone(),
                            refinement.substitute(&Liquid::variable(y.clone()), name)?,
                        )
                    } else {
                        bt
                    };
                    outer.push((y.clone(), bt));
                    substitution_in_type(
                        result,
                        &Term::new(TermNode::Var { name: y }, default_location()),
                        var_name,
                        self.fresh,
                        self.registry,
                    )?
                };
                let mut c0 = cp;
                for (n, ty) in binders.into_iter().rev() {
                    c0 = self.implication(n, &ty, c0, t)?;
                }
                let result = self.selfify(inner, t, t_subs)?.with_binders(outer);
                Ok((conjoin(c, c0), result))
            }
            TermNode::Let {
                var_name,
                var_value,
                body,
                ..
            } => {
                let (c1, opened, t1) = self.let_value(ctx, var_value, depth)?;
                let ext = extend(ctx, &opened);
                let local = ext
                    .as_ref()
                    .unwrap_or(ctx)
                    .with_var(var_name.clone(), t1.clone());
                let (c2, t2) = self.synth_at(&local, body, depth + 1)?;
                if t1.free_term_vars().contains(var_name) {
                    return Err(TypingError::Assertion.into());
                }
                let refl = core_reflection::reflected_impl_for(
                    var_name,
                    &t1,
                    var_value,
                    false,
                    Some(ctx),
                    self.registry,
                )?;
                let mut inner =
                    self.declare(var_name.clone(), &t1, c2, body, refl.as_ref(), false)?;
                for (n, ty) in opened.iter().rev() {
                    inner = self.implication(n.clone(), ty, inner, body)?;
                }
                let free = t2.free_term_vars();
                let mut leaking: Vec<_> = opened
                    .into_iter()
                    .filter(|(n, _)| free.contains(n))
                    .collect();
                if free.contains(var_name) {
                    leaking.push((var_name.clone(), t1));
                }
                Ok((conjoin(c1, inner), t2.with_binders(leaking)))
            }
            TermNode::If {
                cond,
                then,
                otherwise,
            } => {
                let guard = self.guard(ctx, cond, depth)?;
                let ext = extend(ctx, &guard.binders);
                let local = ext.as_ref().unwrap_or(ctx);
                let y = Name::new("_cond", self.fresh.fresh());
                let (c1, t1) = self.synth_at(local, then, depth + 1)?;
                let pos = refined(
                    Name::new("branch_pos", self.fresh.fresh()),
                    Type::builtin("Int"),
                    raw_and(guard.liq.clone(), guard.refinement.as_ref()),
                );
                let c1 = self.implication(y.clone(), &pos, c1, then)?;
                let (c2, t2) = self.synth_at(local, otherwise, depth + 1)?;
                let neg = refined(
                    Name::new("branch_neg", self.fresh.fresh()),
                    Type::builtin("Int"),
                    raw_and(negate(&guard.liq), guard.refinement.as_ref()),
                );
                let c2 = self.implication(y, &neg, c2, otherwise)?;
                let (extra, joined) = self.join_branches(t1, t2, &guard.liq)?;
                let mut inner = conjoin(guard.sub, conjoin(c1, c2));
                for (n, ty) in guard.binders.iter().rev() {
                    inner = self.implication(n.clone(), ty, inner, t)?;
                }
                let mut bs = guard.binders;
                bs.extend(extra);
                Ok((conjoin(guard.c, inner), joined.with_binders(bs)))
            }
            TermNode::Rec { .. } => self.recursive(ctx, t, None, depth + 1),
            _ => Err(TypingError::Assertion.into()),
        }
    }
    pub fn check(&mut self, ctx: &TypingContext, t: &Term, ty: &Type) -> Result<Constraint> {
        self.failure_location = None;
        Ok(self.check_at(ctx, t, ty, 0)?.0)
    }
    /// The optional inferred type belongs to this exact term in this exact
    /// context. The caller reuses it for existential introduction rather than
    /// running an argument's inference a second time.
    pub(crate) fn check_at(
        &mut self,
        ctx: &TypingContext,
        t: &Term,
        ty: &Type,
        depth: usize,
    ) -> Result<(Constraint, Option<Type>)> {
        let result = self.check_at_inner(ctx, t, ty, depth);
        if let Err(ref err) = result
            && self.failure_location.is_none()
        {
            self.failure_location = Some(if matches!(err, CheckError::Wellformedness) {
                ty.loc.clone()
            } else {
                t.loc.clone()
            });
        }
        result
    }
    fn check_at_inner(
        &mut self,
        ctx: &TypingContext,
        t: &Term,
        ty: &Type,
        depth: usize,
    ) -> Result<(Constraint, Option<Type>)> {
        if depth > 512 {
            return Err(TypingError::ResourceLimit.into());
        }
        match wellformed(ctx, ty, &Kind::Star, self.fresh) {
            Ok(true) => {}
            Ok(false) | Err(TypingError::Assertion) => return Err(CheckError::Wellformedness),
            Err(e) => return Err(e.into()),
        }
        let c = match (&*t.node, &*ty.node) {
            (TermNode::Hole { .. }, _) => Constraint::truth(true),
            (
                TermNode::Abstraction {
                    var_name: name,
                    body,
                },
                TypeNode::Abstraction {
                    var_name,
                    var_type,
                    result,
                    ..
                },
            ) => {
                let ret = substitution_in_type(
                    result,
                    &Term::new(TermNode::Var { name: name.clone() }, default_location()),
                    var_name,
                    self.fresh,
                    self.registry,
                )?;
                let c = self
                    .check_at(
                        &ctx.with_var(name.clone(), var_type.clone()),
                        body,
                        &ret,
                        depth + 1,
                    )?
                    .0;
                self.implication(name.clone(), var_type, c, body)?
            }
            (
                TermNode::TypeAbstraction { name, kind, body },
                TypeNode::Polymorphism {
                    name: alpha,
                    kind: k,
                    body: expected,
                },
            ) => {
                if kind != k {
                    return Err(CheckError::WrongKind);
                }
                let ty = substitute_vartype(expected, &var(name.clone()), alpha)?;
                self.check_at(
                    &ctx.with_binding(name.clone(), BinderData::TypeVariable(k.clone())),
                    body,
                    &ty,
                    depth + 1,
                )?
                .0
            }
            (
                TermNode::RefinementAbstraction { name, sort, body },
                TypeNode::RefinementPolymorphism {
                    name: rho,
                    sort: expected,
                    body: ret,
                },
            ) => {
                let c_sort = self.sub(ctx, sort, expected, t)?;
                let fk = sub::as_predicate_type(expected, self.fresh);
                let ext = ctx.with_binding(name.clone(), BinderData::Refinement(fk.clone()));
                let r = Liquid::variable(name.clone());
                let ret = substitution_liquid_in_type(ret, &r, rho, self.fresh)?;
                let body = substitution_liquid_in_term(body, &r, rho, self.fresh)?;
                let c = self.check_at(&ext, &body, &ret, depth + 1)?.0;
                conjoin(
                    c_sort,
                    Constraint::new(ConstraintNode::Uninterpreted {
                        name: name.clone(),
                        ty: fk,
                        seq: c,
                        is_refinement: true,
                    }),
                )
            }
            (
                TermNode::Let {
                    var_name,
                    var_value,
                    body,
                    ..
                },
                _,
            ) => {
                let (c1, opened, t1) = self.let_value(ctx, var_value, depth)?;
                let ext = extend(ctx, &opened);
                let local = ext
                    .as_ref()
                    .unwrap_or(ctx)
                    .with_var(var_name.clone(), t1.clone());
                let c2 = self.check_at(&local, body, ty, depth + 1)?.0;
                let refl = core_reflection::reflected_impl_for(
                    var_name,
                    &t1,
                    var_value,
                    false,
                    Some(ctx),
                    self.registry,
                )?;
                let mut inner =
                    self.declare(var_name.clone(), &t1, c2, body, refl.as_ref(), false)?;
                for (n, ty) in opened.into_iter().rev() {
                    inner = self.implication(n, &ty, inner, body)?;
                }
                conjoin(c1, inner)
            }
            (
                TermNode::If {
                    cond,
                    then,
                    otherwise,
                },
                _,
            ) => {
                let y = Name::new("_cond", self.fresh.fresh());
                let guard = self.guard(ctx, cond, depth)?;
                let ext = extend(ctx, &guard.binders);
                let local = ext.as_ref().unwrap_or(ctx);
                let pos = refined(
                    Name::new("branch_pos", self.fresh.fresh()),
                    Type::builtin("Int"),
                    raw_and(guard.liq.clone(), guard.refinement.as_ref()),
                );
                let c1 = self.check_at(local, then, ty, depth + 1)?.0;
                let c1 = self.implication(y.clone(), &pos, c1, then)?;
                let neg = refined(
                    Name::new("branch_neg", self.fresh.fresh()),
                    Type::builtin("Int"),
                    raw_and(negate(&guard.liq), guard.refinement.as_ref()),
                );
                let c2 = self.check_at(local, otherwise, ty, depth + 1)?.0;
                let c2 = self.implication(y, &neg, c2, otherwise)?;
                let mut inner = conjoin(guard.sub, conjoin(c1, c2));
                for (n, ty) in guard.binders.into_iter().rev() {
                    inner = self.implication(n, &ty, inner, t)?;
                }
                conjoin(guard.c, inner)
            }
            (TermNode::Rec { .. }, _) => self.recursive(ctx, t, Some(ty), depth + 1)?.0,
            (_, TypeNode::RefinementPolymorphism { name, sort, body }) => {
                let mut captured = None;
                if matches!(
                    *t.node,
                    TermNode::Var { .. }
                        | TermNode::Application { .. }
                        | TermNode::Annotation { .. }
                        | TermNode::TypeApplication { .. }
                        | TermNode::RefinementApplication { .. }
                ) {
                    let (c, s) = self.synth_at(ctx, t, depth + 1)?;
                    if matches!(*s.node, TypeNode::RefinementPolymorphism { .. }) {
                        let cp = self.sub(ctx, &s, ty, t)?;
                        return Ok((conjoin(c, cp), Some(s)));
                    }
                    captured = Some(s);
                }
                let fk_name = Name::new(&format!("_f{}", name.pretty()), self.fresh.fresh());
                let fk = sub::as_predicate_type(sort, self.fresh);
                let ext = ctx.with_binding(fk_name.clone(), BinderData::Refinement(fk.clone()));
                let body = substitution_liquid_in_type(
                    body,
                    &Liquid::variable(fk_name.clone()),
                    name,
                    self.fresh,
                )?;
                let term = substitution_liquid_in_term(
                    t,
                    &Liquid::variable(fk_name.clone()),
                    name,
                    self.fresh,
                )?;
                let c = self.check_at(&ext, &term, &body, depth + 1)?.0;
                return Ok((
                    Constraint::new(ConstraintNode::Uninterpreted {
                        name: fk_name,
                        ty: fk,
                        seq: c,
                        is_refinement: true,
                    }),
                    captured,
                ));
            }
            _ => {
                if let Some(c) =
                    crate::core_recursor::try_check_recursor(self, ctx, t, ty, depth + 1)?
                {
                    return Ok((c, None));
                }
                let (c, s) = self.synth_at(ctx, t, depth + 1)?;
                let cp = self.sub(ctx, &s, ty, t)?;
                if cp.source_eq(&Constraint::truth(false)) {
                    return Err(CheckError::Subtyping);
                }
                return Ok((conjoin(c, cp), Some(s)));
            }
        };
        Ok((c, None))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{ast::DecimalInt, core_typing::abstraction};
    fn term(node: TermNode) -> Term {
        Term::new(node, default_location())
    }
    fn tv(n: Name) -> Term {
        term(TermNode::Var { name: n })
    }
    fn val(n: i64) -> Term {
        term(TermNode::Literal {
            literal: crate::ast::CoreValue::Int(DecimalInt(n.into())),
            ty: Type::builtin("Int"),
        })
    }
    fn call(fun: Term, arg: Term) -> Term {
        term(TermNode::Application { fun, arg })
    }
    #[test]
    fn primitive_shadow_and_expected_hole_are_distinct() {
        let ctx = TypingContext::new(vec![]).with_var(Name::new("+", 47), Type::builtin("Int"));
        let registry = ConstructorRegistry::default();
        let mut fresh = FreshCounter::default();
        let mut checker = Checker::new(&mut fresh, &registry);
        let (_, shadow) = checker.synth(&ctx, &tv(Name::new("+", 47))).unwrap();
        assert!(matches!(*shadow.node, TypeNode::Refined { .. }));
        let (_, op) = checker.synth(&ctx, &tv(Name::new("+", 0))).unwrap();
        assert!(matches!(*op.node, TypeNode::Polymorphism { .. }));
        let hole = term(TermNode::Hole {
            name: Name::new("h", 4),
        });
        assert!(
            checker
                .check(&ctx, &hole, &Type::builtin("Int"))
                .unwrap()
                .is_literal_true()
        );
        assert!(matches!(
            checker.synth(&ctx, &tv(Name::new("missing", 2))),
            Err(CheckError::VariableNotInContext)
        ));
    }
    #[test]
    fn earlier_precondition_is_outside_result_witness_assumption() {
        let x = Name::new("x", 77);
        let b = Name::new("b", 78);
        let f = Name::new("f", 79);
        let g = Name::new("g", 80);
        let i = Type::builtin("Int");
        let bool_ty = Type::builtin("Bool");
        let positive = refined(
            x.clone(),
            i.clone(),
            app(
                Name::new(">", 0),
                vec![
                    Liquid::variable(x.clone()),
                    Liquid::literal(Literal::Int(DecimalInt(0.into()))),
                ],
            ),
        );
        let impossible = refined(
            b.clone(),
            bool_ty.clone(),
            Liquid::literal(Literal::Bool(false)),
        );
        let ctx = TypingContext::new(vec![])
            .with_var(
                Name::new(">", 0),
                abstraction(
                    Name::new("lhs", 200),
                    i.clone(),
                    abstraction(Name::new("rhs", 201), i.clone(), bool_ty.clone()),
                ),
            )
            .with_var(
                f.clone(),
                abstraction(x.clone(), positive.clone(), impossible),
            )
            .with_var(
                g.clone(),
                abstraction(b, bool_ty, abstraction(x, positive, i.clone())),
            );
        let expr = call(call(tv(g), call(tv(f), val(0))), val(1));
        let registry = ConstructorRegistry::default();
        let mut fresh = FreshCounter::default();
        let mut checker = Checker::new(&mut fresh, &registry);
        let (c, _) = checker.synth(&ctx, &expr).unwrap();
        let ConstraintNode::Conjunction { left, right, .. } = &*c.0 else {
            panic!("earlier obligation must remain separate")
        };
        assert!(matches!(*left.0, ConstraintNode::Implication { .. }));
        assert!(matches!(*right.0, ConstraintNode::Implication { .. }));
        // The first conjunction side is the literal precondition; not a
        // witness for the impossible returned Bool of that same call.
        if let ConstraintNode::Implication { base, .. } = &*left.0 {
            assert!(base.source_eq(&i));
        }
    }
    #[test]
    fn recursive_declaration_constructs_obligations() {
        let x = Name::new("x", 1);
        let i = Type::builtin("Int");
        let rec = term(TermNode::Rec {
            var_name: x.clone(),
            var_type: i.clone(),
            var_value: val(1),
            body: tv(x),
            decreasing_by: vec![],
            multiplicity: crate::multiplicity::Multiplicity::Omega,
            mutual_group_id: None,
            companions: vec![],
        });
        let ctx = TypingContext::new(vec![]);
        let registry = ConstructorRegistry::default();
        let mut fresh = FreshCounter::default();
        assert!(
            Checker::new(&mut fresh, &registry)
                .check(&ctx, &rec, &i)
                .is_ok()
        );
    }
}

#[cfg(test)]
mod array_tests {
    use super::*;
    use crate::{
        bindings::{Binder, SharedName},
        core_typing::abstraction,
    };
    fn array(name: &Name, element: Type) -> Type {
        Type::new(
            TypeNode::Constructor {
                name: name.clone(),
                args: vec![element],
                refinements: vec![],
            },
            default_location(),
        )
    }
    fn setup() -> (TypingContext, Name, Name) {
        let name = Name::new("Array", 80);
        let a = Name::new("a", 40);
        let size = Name::new("Array_size", 88);
        let ctx = TypingContext::new(vec![Binder::new(
            SharedName::new(name.clone()),
            BinderData::TypeConstructor {
                args: vec![SharedName::new(a)],
                rforalls: vec![],
                linear: true,
                arg_kinds: vec![Kind::Star],
                is_typeclass: false,
            },
        )])
        .with_binding(
            size.clone(),
            BinderData::Uninterpreted(abstraction(
                Name::new("x", 41),
                array(&name, Type::builtin("Int")),
                Type::builtin("Int"),
            )),
        );
        (ctx, name, size)
    }
    fn lit(values: Vec<CoreValue>, ty: Type) -> Term {
        Term::new(
            TermNode::Literal {
                literal: CoreValue::Array(values),
                ty,
            },
            default_location(),
        )
    }
    #[test]
    fn native_array_lengths_are_scoped_and_elements_checked() {
        let (ctx, arr, size) = setup();
        let ty = array(&arr, Type::builtin("Int"));
        let registry = ConstructorRegistry::default();
        let mut fresh = FreshCounter::default();
        let mut checker = Checker::new(&mut fresh, &registry);
        let one = CoreValue::Int(DecimalInt(1.into()));
        let term = lit(vec![one.clone(), one], ty.clone());
        let (_, inferred) = checker.synth(&ctx, &term).unwrap();
        assert!(
            matches!(&*inferred.node,TypeNode::Refined{refinement,..} if refinement.free_vars().contains(&size))
        );
        assert!(core_liquid::liquefy(&term, &registry).unwrap().is_none());
        let wrong = lit(vec![CoreValue::Bool(true)], ty.clone());
        assert!(matches!(
            checker.synth(&ctx, &wrong),
            Err(CheckError::Subtyping)
        ));
        let nested = array(&arr, ty);
        let invalid = lit(vec![CoreValue::Array(vec![CoreValue::Bool(true)])], nested);
        assert!(matches!(
            checker.synth(&ctx, &invalid),
            Err(CheckError::Subtyping)
        ));
    }
    #[test]
    fn native_list_numeric_equality_is_not_structural_identity() {
        let (_, arr, _) = setup();
        let ty = array(&arr, Type::builtin("Int"));
        let a = lit(vec![CoreValue::Int(DecimalInt(1.into()))], ty.clone());
        let b = lit(vec![CoreValue::Bool(true)], ty);
        assert!(a.source_eq(&b));
        assert_ne!(a, b);
    }
}
