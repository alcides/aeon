//! Source driver precondition check, before refinement execution can erase a
//! call. An unproved call is rejected; this pass does not assume the
//! refinement currently under construction or execute surface expressions.
use crate::{
    ast::{AstError, Liquid, LiquidNode, Literal, Type, TypeNode},
    bindings::{Binder, BinderData, SharedName},
    core_bind,
    core_check::{CheckError, Checker},
    core_typing::{TypingContext, TypingError, app},
    entailment::entailment,
    inductives::ConstructorRegistry,
    lifting,
    location::Location,
    lowering::{LowerError, Lowerer},
    name::{FreshCounter, Name},
    smt_solver::Verdict,
    subtyping::lower_constraint_type,
    surface_ast::{STerm, STermNode, SType, STypeNode},
    surface_substitute::{self as subst, SubstitutionError, TypeParameter},
    vcs::Constraint,
    well_formed::predicate_domains,
};
use std::collections::{HashMap, HashSet};
use std::path::{Component, PathBuf};
use std::sync::Arc;

#[derive(Debug)]
pub enum PreconditionError {
    Call {
        function: Name,
        predicate: Box<Liquid>,
        loc: Option<Location>,
        verdict: Verdict,
    },
    Lower(LowerError),
    Typing(TypingError),
    Check(CheckError),
    Substitution(SubstitutionError),
    Unsupported,
    ResourceLimit,
}
impl From<LowerError> for PreconditionError {
    fn from(e: LowerError) -> Self {
        Self::Lower(e)
    }
}
impl From<TypingError> for PreconditionError {
    fn from(e: TypingError) -> Self {
        Self::Typing(e)
    }
}
impl From<CheckError> for PreconditionError {
    fn from(e: CheckError) -> Self {
        Self::Check(e)
    }
}
impl From<SubstitutionError> for PreconditionError {
    fn from(e: SubstitutionError) -> Self {
        Self::Substitution(e)
    }
}
impl From<AstError> for PreconditionError {
    fn from(e: AstError) -> Self {
        Self::Typing(e.into())
    }
}
type Result<T> = std::result::Result<T, PreconditionError>;

fn truth(l: &Liquid) -> bool {
    matches!(
        *l.node,
        LiquidNode::Literal {
            literal: Literal::Bool(true)
        }
    )
}
fn strip_quantifiers<'a>(mut t: &'a Type, abstracts: &mut HashSet<Name>) -> &'a Type {
    loop {
        match &*t.node {
            TypeNode::Polymorphism { body, .. } => t = body,
            TypeNode::RefinementPolymorphism { name, body, .. } => {
                abstracts.insert(name.clone());
                t = body;
            }
            _ => return t,
        }
    }
}
fn instantiate(p: &Liquid, abstracts: &HashSet<Name>, depth: usize) -> Result<Liquid> {
    if depth > 512 {
        return Err(PreconditionError::ResourceLimit);
    }
    if let LiquidNode::App { fun, args } = &*p.node {
        if abstracts.contains(fun) {
            return Ok(Liquid::literal(Literal::Bool(true)));
        }
        return Ok(Liquid::new(
            LiquidNode::App {
                fun: fun.clone(),
                args: args
                    .iter()
                    .map(|a| instantiate(a, abstracts, depth + 1))
                    .collect::<Result<_>>()?,
            },
            p.loc.clone(),
        ));
    }
    Ok(p.clone())
}
fn instantiated_type(t: &Type, abstracts: &HashSet<Name>, depth: usize) -> Result<Type> {
    if depth > 512 {
        return Err(PreconditionError::ResourceLimit);
    }
    Ok(Type::new(
        match &*t.node {
            TypeNode::Refined {
                name,
                base,
                refinement,
            } => TypeNode::Refined {
                name: name.clone(),
                base: base.clone(),
                refinement: instantiate(refinement, abstracts, 0)?,
            },
            TypeNode::Abstraction {
                var_name,
                var_type,
                result,
                multiplicity,
            } => TypeNode::Abstraction {
                var_name: var_name.clone(),
                var_type: instantiated_type(var_type, abstracts, depth + 1)?,
                result: instantiated_type(result, abstracts, depth + 1)?,
                multiplicity: *multiplicity,
            },
            _ => return Ok(t.clone()),
        },
        t.loc.clone(),
    ))
}
fn dependencies(
    t: &Type,
    bound: &mut HashSet<Name>,
    pending: &mut Vec<Name>,
    depth: usize,
) -> Result<()> {
    if depth > 512 {
        return Err(PreconditionError::ResourceLimit);
    }
    match &*t.node {
        TypeNode::Refined {
            name, refinement, ..
        } => pending.extend(
            refinement
                .free_vars()
                .into_iter()
                .filter(|v| v != name && !bound.contains(v)),
        ),
        TypeNode::Abstraction {
            var_name,
            var_type,
            result,
            ..
        } => {
            dependencies(var_type, bound, pending, depth + 1)?;
            let inserted = bound.insert(var_name.clone());
            dependencies(result, bound, pending, depth + 1)?;
            if inserted {
                bound.remove(var_name);
            }
        }
        _ => {}
    }
    Ok(())
}
/// Source _goal_context: only declaration/type dependencies of the actual
/// precondition are projected. Do not retain the result refinement of
/// unrelated surrounding binders as evidence.
pub fn goal_context(ctx: &TypingContext, goal: &Liquid) -> Result<TypingContext> {
    let mut entries: Vec<_> = ctx
        .scope
        .entries()
        .into_iter()
        .filter(|e| {
            matches!(
                e.data(),
                BinderData::TypeVariable(_) | BinderData::TypeConstructor { .. }
            )
        })
        .collect();
    let mut pending = goal.free_vars();
    let mut seen = HashSet::new();
    let mut steps = 0;
    while let Some(n) = pending.pop() {
        steps += 1;
        if steps > 1_000_000 {
            return Err(PreconditionError::ResourceLimit);
        }
        if !seen.insert(n.clone()) {
            continue;
        }
        let Some(mut t) = ctx.scope.type_of(&n) else {
            continue;
        };
        if let TypeNode::Refined {
            name, refinement, ..
        } = &*t.node
        {
            pending.extend(refinement.free_vars().into_iter().filter(|v| v != name));
        } else if matches!(
            *t.node,
            TypeNode::Abstraction { .. }
                | TypeNode::Polymorphism { .. }
                | TypeNode::RefinementPolymorphism { .. }
        ) {
            let mut abstracts = HashSet::new();
            let body = strip_quantifiers(&t, &mut abstracts);
            t = instantiated_type(&lower_constraint_type(body, true)?, &abstracts, 0)?;
        }
        dependencies(&t, &mut HashSet::new(), &mut pending, 0)?;
        entries.push(Binder::new(SharedName::new(n), BinderData::Variable(t)));
    }
    Ok(TypingContext::new(entries))
}

// Python Path.resolve is non-strict: authored files may not yet exist
// (editor buffers). Resolve existing symlink prefixes and normalize the
// remaining missing components, not just paths canonicalize can open.
pub(crate) fn resolve_source_path(file: &str) -> Option<PathBuf> {
    let absolute = std::path::absolute(file).ok()?;
    let mut resolved = PathBuf::new();
    for component in absolute.components() {
        match component {
            Component::CurDir => {}
            Component::ParentDir => {
                resolved.pop();
            }
            c => {
                resolved.push(c.as_os_str());
                if let Ok(canonical) = std::fs::canonicalize(&resolved) {
                    resolved = canonical;
                }
            }
        }
    }
    Some(resolved)
}
pub struct Precheck<'a> {
    lower: Lowerer<'a>,
    timeout_ms: u32,
    source_path: Option<&'a str>,
    term_needed: HashMap<usize, (Arc<STermNode>, bool)>,
    type_needed: HashMap<usize, (Arc<STypeNode>, bool)>,
    remaining: usize,
}
impl<'a> Precheck<'a> {
    pub fn new(
        fresh: &'a mut FreshCounter,
        registry: &'a ConstructorRegistry,
        timeout_ms: u32,
        source_path: Option<&'a str>,
    ) -> Self {
        Self {
            lower: Lowerer::new(fresh, registry),
            timeout_ms,
            source_path,
            term_needed: HashMap::new(),
            type_needed: HashMap::new(),
            remaining: 1_000_000,
        }
    }
    fn tick(&mut self, depth: usize) -> Result<()> {
        if depth > 2048 {
            return Err(PreconditionError::ResourceLimit);
        }
        self.remaining = self
            .remaining
            .checked_sub(1)
            .ok_or(PreconditionError::ResourceLimit)?;
        Ok(())
    }
    // Source contains only real STerm/SType/list/tuple children in this memo.
    fn needs_type(&mut self, t: &SType, d: usize) -> Result<bool> {
        self.tick(d)?;
        let key = Arc::as_ptr(&t.node) as usize;
        if let Some((_, b)) = self.type_needed.get(&key) {
            return Ok(*b);
        }
        let b = match &*t.node {
            STypeNode::SRefinedType { .. } => true,
            STypeNode::SAbstractionType { var_type, ty, .. } => {
                self.needs_type(var_type, d + 1)? || self.needs_type(ty, d + 1)?
            }
            STypeNode::STypePolymorphism { body, .. } => self.needs_type(body, d + 1)?,
            STypeNode::SRefinementPolymorphism { sort, body, .. } => {
                self.needs_type(sort, d + 1)? || self.needs_type(body, d + 1)?
            }
            STypeNode::STypeConstructor {
                args, refinements, ..
            } => {
                let mut b = !refinements.is_empty();
                for a in args {
                    if b {
                        break;
                    }
                    b = self.needs_type(a, d + 1)?;
                }
                b
            }
            _ => false,
        };
        self.type_needed.insert(key, (t.node.clone(), b));
        Ok(b)
    }
    fn needs_term(&mut self, t: &STerm, d: usize) -> Result<bool> {
        self.tick(d)?;
        let key = Arc::as_ptr(&t.node) as usize;
        if let Some((_, b)) = self.term_needed.get(&key) {
            return Ok(*b);
        }
        let mut b = false;
        for ty in term_types(t) {
            if self.needs_type(ty, d + 1)? {
                b = true;
                break;
            }
        }
        if !b {
            for child in term_children(t) {
                if self.needs_term(child, d + 1)? {
                    b = true;
                    break;
                }
            }
        }
        if !b
            && let STermNode::SRec {
                decreasing_by,
                companions,
                ..
            } = &*t.node
        {
            for t in decreasing_by {
                if self.needs_term(t, d + 1)? {
                    b = true;
                    break;
                }
            }
            if !b {
                for (_, ty) in companions {
                    if self.needs_type(ty, d + 1)? {
                        b = true;
                        break;
                    }
                }
            }
        }
        self.term_needed.insert(key, (t.node.clone(), b));
        Ok(b)
    }
    fn liquefy(&mut self, t: &STerm) -> Result<Option<Liquid>> {
        match self.lower.liquefy(t, &[]) {
            Err(LowerError::Liquefaction(_)) => Ok(None),
            r => Ok(r?),
        }
    }
    fn representable(&mut self, t: &SType, d: usize) -> Result<SType> {
        self.tick(d)?;
        Ok(SType::new(
            match &*t.node {
                STypeNode::SRefinedType {
                    name,
                    ty,
                    refinement,
                } => {
                    let p = self.liquefy(refinement)?;
                    let base = self.representable(ty, d + 1)?;
                    if p.is_none() {
                        return Ok(base);
                    }
                    STypeNode::SRefinedType {
                        name: name.clone(),
                        ty: base,
                        refinement: refinement.clone(),
                    }
                }
                STypeNode::SAbstractionType {
                    var_name,
                    var_type,
                    ty,
                    multiplicity,
                    is_instance,
                } => STypeNode::SAbstractionType {
                    var_name: var_name.clone(),
                    var_type: self.representable(var_type, d + 1)?,
                    ty: self.representable(ty, d + 1)?,
                    multiplicity: *multiplicity,
                    is_instance: *is_instance,
                },
                STypeNode::STypePolymorphism { name, kind, body } => STypeNode::STypePolymorphism {
                    name: name.clone(),
                    kind: kind.clone(),
                    body: self.representable(body, d + 1)?,
                },
                STypeNode::SRefinementPolymorphism { name, sort, body } => {
                    STypeNode::SRefinementPolymorphism {
                        name: name.clone(),
                        sort: sort.clone(),
                        body: self.representable(body, d + 1)?,
                    }
                }
                _ => return Ok(t.clone()),
            },
            t.loc.clone(),
        ))
    }
    fn rep_core(&mut self, t: &SType, d: usize) -> Result<Type> {
        let t = self.representable(t, d)?;
        Ok(self.lower.type_to_core(&t, &[])?)
    }
    /// Independently checked preconditions of nested first-order calls, with
    /// short-circuit/refinement branch assumptions. This is not execution.
    pub fn calls(&mut self, l: &Liquid, ctx: &TypingContext) -> Result<()> {
        self.calls_at(l, ctx, &mut vec![], 0)
    }
    fn calls_at(
        &mut self,
        l: &Liquid,
        ctx: &TypingContext,
        assumptions: &mut Vec<Liquid>,
        d: usize,
    ) -> Result<()> {
        self.tick(d)?;
        let LiquidNode::App { fun, args } = &*l.node else {
            return Ok(());
        };
        if fun.pretty() == "ite" && args.len() == 3 {
            self.calls_at(&args[0], ctx, assumptions, d + 1)?;
            assumptions.push(args[0].clone());
            self.calls_at(&args[1], ctx, assumptions, d + 1)?;
            assumptions.pop();
            assumptions.push(app(Name::new("!", 0), vec![args[0].clone()]));
            self.calls_at(&args[2], ctx, assumptions, d + 1)?;
            assumptions.pop();
            return Ok(());
        }
        if matches!(fun.pretty(), "-->" | "&&") && args.len() == 2 {
            self.calls_at(&args[0], ctx, assumptions, d + 1)?;
            assumptions.push(args[0].clone());
            self.calls_at(&args[1], ctx, assumptions, d + 1)?;
            assumptions.pop();
            return Ok(());
        }
        for a in args {
            self.calls_at(a, ctx, assumptions, d + 1)?;
        }
        let Some(ty) = ctx.scope.type_of(fun) else {
            return Ok(());
        };
        let mut abstracts = HashSet::new();
        let mut ty = strip_quantifiers(&ty, &mut abstracts);
        let mut substitutions: Vec<(&Name, &Liquid)> = vec![];
        for a in args {
            let TypeNode::Abstraction {
                var_name,
                var_type,
                result,
                ..
            } = &*ty.node
            else {
                break;
            };
            if let TypeNode::Refined {
                name, refinement, ..
            } = &*var_type.node
            {
                let mut pre = instantiate(refinement, &abstracts, 0)?.substitute(a, name)?;
                for (n, v) in &substitutions {
                    pre = pre.substitute(v, n)?;
                }
                if !truth(&pre) {
                    let mut goal = pre.clone();
                    for p in assumptions.iter().rev() {
                        goal = app(Name::new("-->", 0), vec![p.clone(), goal]);
                    }
                    let verdict = if goal
                        .free_vars()
                        .iter()
                        .any(|v| ctx.scope.type_of(v).is_none())
                    {
                        Verdict::Unsupported {
                            reason: "unbound precondition name".into(),
                        }
                    } else {
                        entailment(
                            &goal_context(ctx, &goal)?,
                            Constraint::liquid(goal, None),
                            self.lower.fresh,
                            self.lower.registry,
                            self.timeout_ms,
                        )
                    };
                    if !verdict.proved() {
                        return Err(PreconditionError::Call {
                            function: fun.clone(),
                            predicate: Box::new(pre),
                            loc: l.loc.clone(),
                            verdict,
                        });
                    }
                }
            }
            substitutions.push((var_name, a));
            ty = result;
        }
        Ok(())
    }
    fn surface_calls(&mut self, t: &STerm, ctx: &TypingContext, d: usize) -> Result<()> {
        self.tick(d)?;
        if let Some(l) = self.liquefy(t)? {
            return self.calls(&l, ctx);
        }
        // A nonliquid outer higher-order expression can contain a first-order
        // call inside a lambda. Source descends immediate term fields only.
        for child in term_children(t) {
            self.surface_calls(child, ctx, d + 1)?;
        }
        Ok(())
    }
    fn check_type(&mut self, t: &SType, ctx: &TypingContext, d: usize) -> Result<()> {
        self.tick(d)?;
        match &*t.node {
            STypeNode::SAbstractionType {
                var_name,
                var_type,
                ty,
                ..
            } => {
                self.check_type(var_type, ctx, d + 1)?;
                let binder = self.rep_core(var_type, d + 1)?;
                self.check_type(ty, &ctx.with_var(var_name.clone(), binder), d + 1)
            }
            STypeNode::STypePolymorphism { name, kind, body } => self.check_type(
                body,
                &ctx.with_binding(name.clone(), BinderData::TypeVariable(kind.clone())),
                d + 1,
            ),
            STypeNode::SRefinementPolymorphism { name, sort, body } => {
                let ty = self.lower.type_to_core(sort, &[])?;
                self.check_type(body, &ctx.with_var(name.clone(), ty), d + 1)
            }
            STypeNode::SRefinedType {
                name,
                ty,
                refinement,
            } => {
                self.check_type(ty, ctx, d + 1)?;
                let base = self.lower.type_to_core(ty, &[])?;
                self.surface_calls(refinement, &ctx.with_var(name.clone(), base), d + 1)
            }
            STypeNode::STypeConstructor { args, .. } => {
                for a in args {
                    self.check_type(a, ctx, d + 1)?;
                }
                let core = self.lower.type_to_core(t, &[])?;
                if let TypeNode::Constructor { refinements, .. } = &*core.node {
                    let sorts = ctx.datatype_predicate_sorts(&core)?;
                    for (pred, sort) in refinements.iter().zip(sorts) {
                        let mut local = None;
                        let mut parameters = vec![];
                        for domain in predicate_domains(&sort) {
                            let parameter = Name::new("relation_arg", self.lower.fresh.fresh());
                            local = Some(
                                local
                                    .as_ref()
                                    .unwrap_or(ctx)
                                    .with_var(parameter.clone(), domain),
                            );
                            parameters.push(Liquid::variable(parameter));
                        }
                        match pred.apply(&parameters, self.lower.fresh) {
                            Ok(body) => self.calls(&body, local.as_ref().unwrap_or(ctx))?,
                            Err(AstError::ValueError) => continue,
                            Err(e) => return Err(e.into()),
                        }
                    }
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }
    fn infer(&mut self, t: &STerm, ctx: &TypingContext) -> Result<Type> {
        let term = self.lower.lower_to_core(t)?;
        let (scope, term) = core_bind::bind_ids(&ctx.scope, &term, self.lower.fresh)
            .map_err(|_| LowerError::Binding)?;
        let ctx = TypingContext::from_initialized_scope(scope);
        let (_, t) = Checker::new(self.lower.fresh, self.lower.registry)
            .with_native_entailment(self.timeout_ms)
            .synth(&ctx, &term)?;
        Ok(t)
    }
    fn authored(&self, loc: &Location) -> bool {
        match (loc, self.source_path) {
            (Location::File { file, .. }, Some(path)) => {
                file == path
                    || (!file.is_empty()
                        && resolve_source_path(file)
                            .zip(resolve_source_path(path))
                            .is_some_and(|(a, b)| a == b))
            }
            (Location::File { .. }, None) => true,
            (Location::Synthesized { .. }, Some("<stdin>")) => true,
            _ => false,
        }
    }
    pub fn check(&mut self, t: &STerm, ctx: &TypingContext) -> Result<()> {
        self.visit(t, ctx, None, 0)
    }
    fn visit(
        &mut self,
        t: &STerm,
        ctx: &TypingContext,
        expected: Option<&SType>,
        d: usize,
    ) -> Result<()> {
        self.tick(d)?;
        if !self.needs_term(t, d)? {
            return Ok(());
        }
        match (&*t.node, expected.map(|t| &*t.node)) {
            (STermNode::SAnnotation { expr, ty }, _) => {
                self.check_type(ty, ctx, d + 1)?;
                self.visit(expr, ctx, Some(ty), d + 1)
            }
            (
                STermNode::SLet {
                    var_name,
                    var_value,
                    body,
                    ..
                },
                _,
            ) => {
                let value = var_value.as_ref().ok_or(PreconditionError::Unsupported)?;
                self.visit(value, ctx, None, d + 1)?;
                let ty = self.infer(value, ctx)?;
                let (ty, local) = open_type(&ty, ctx);
                self.visit(
                    body,
                    &local
                        .as_ref()
                        .unwrap_or(ctx)
                        .with_var(var_name.clone(), ty.clone()),
                    expected,
                    d + 1,
                )
            }
            (STermNode::SApplication { fun, arg }, _) => {
                self.visit(fun, ctx, None, d + 1)?;
                if matches!(*arg.node, STermNode::SAbstraction { .. }) {
                    let ty = self.infer(fun, ctx)?;
                    let (ty, local) = open_type(&ty, ctx);
                    let domain = match &*ty.node {
                        TypeNode::Abstraction { var_type, .. } => Some(
                            lifting::lift_type(var_type)
                                .map_err(|_| PreconditionError::Unsupported)?,
                        ),
                        _ => None,
                    };
                    self.visit(arg, local.as_ref().unwrap_or(ctx), domain.as_ref(), d + 1)
                } else {
                    self.visit(arg, ctx, None, d + 1)
                }
            }
            (
                STermNode::SIf {
                    cond,
                    then,
                    otherwise,
                },
                _,
            ) => {
                self.visit(cond, ctx, None, d + 1)?;
                match self.lower.liquefy(cond, &[])? {
                    Some(c) => {
                        for (body, fact) in [
                            (then, c.clone()),
                            (otherwise, app(Name::new("!", 0), vec![c])),
                        ] {
                            let n = Name::new("_guard", self.lower.fresh.fresh());
                            let ty = Type::new(
                                TypeNode::Refined {
                                    name: n.clone(),
                                    base: Type::builtin("Unit"),
                                    refinement: fact,
                                },
                                crate::ast::default_location(),
                            );
                            self.visit(body, &ctx.with_var(n, ty), expected, d + 1)?;
                        }
                    }
                    None => {
                        self.visit(then, ctx, expected, d + 1)?;
                        self.visit(otherwise, ctx, expected, d + 1)?;
                    }
                }
                Ok(())
            }
            (
                STermNode::SAbstraction { var_name, body },
                Some(STypeNode::SAbstractionType {
                    var_name: formal,
                    var_type,
                    ty,
                    ..
                }),
            ) => {
                let inner = subst::substitute_value_in_type(
                    ty,
                    &STerm::var(var_name.clone(), crate::ast::default_location()),
                    formal,
                )?;
                let ty = self.rep_core(var_type, d + 1)?;
                self.visit(
                    body,
                    &ctx.with_var(var_name.clone(), ty),
                    Some(&inner),
                    d + 1,
                )
            }
            (
                STermNode::STypeAbstraction { name, kind, body },
                Some(STypeNode::STypePolymorphism {
                    name: formal,
                    body: ty,
                    ..
                }),
            ) => {
                let inner = subst::substitute_type(
                    ty,
                    &SType::var(name.clone()),
                    TypeParameter::Exact(formal),
                )?;
                self.visit(
                    body,
                    &ctx.with_binding(name.clone(), BinderData::TypeVariable(kind.clone())),
                    Some(&inner),
                    d + 1,
                )
            }
            (
                STermNode::SRefinementAbstraction { name, sort, body },
                Some(STypeNode::SRefinementPolymorphism {
                    name: formal,
                    body: ty,
                    ..
                }),
            ) => {
                let inner = subst::substitute_refinement_parameter(ty, formal, name)?;
                let sort = self.lower.type_to_core(sort, &[])?;
                self.visit(body, &ctx.with_var(name.clone(), sort), Some(&inner), d + 1)
            }
            (
                STermNode::SRec {
                    var_name,
                    var_type,
                    var_value,
                    body,
                    ..
                },
                _,
            ) => {
                let nested = match self.rep_core(var_type, d + 1) {
                    Ok(ty) => Some(ctx.with_var(var_name.clone(), ty)),
                    Err(PreconditionError::Lower(LowerError::Liquefaction(_))) => None,
                    Err(e) => return Err(e),
                };
                let local = nested.as_ref().unwrap_or(ctx);
                if self.authored(&t.loc) {
                    self.check_type(var_type, local, d + 1)?;
                    self.visit(var_value, local, Some(var_type), d + 1)?;
                }
                self.visit(body, local, None, d + 1)
            }
            (STermNode::SRefinementAbstraction { sort, body, .. }, _) => {
                // Source dataclass order is sort, then body.
                if self.needs_type(sort, d + 1)? {
                    self.check_type(sort, ctx, d + 1)?;
                }
                self.visit(body, ctx, None, d + 1)
            }
            _ => {
                for child in term_children(t) {
                    self.visit(child, ctx, None, d + 1)?;
                }
                for ty in term_types(t) {
                    if self.needs_type(ty, d + 1)? {
                        self.check_type(ty, ctx, d + 1)?;
                    }
                }
                Ok(())
            }
        }
    }
}
fn open_type<'a>(ty: &'a Type, ctx: &TypingContext) -> (&'a Type, Option<TypingContext>) {
    let TypeNode::Existential { binders, body } = &*ty.node else {
        return (ty, None);
    };
    let mut local = None;
    for (n, t) in binders {
        local = Some(local.as_ref().unwrap_or(ctx).with_var(n.clone(), t.clone()));
    }
    (body, local)
}
fn term_children(t: &STerm) -> Vec<&STerm> {
    match &*t.node {
        STermNode::SAnnotation { expr, .. } => vec![expr],
        STermNode::SApplication { fun, arg } => vec![fun, arg],
        STermNode::SAbstraction { body, .. }
        | STermNode::STypeAbstraction { body, .. }
        | STermNode::SRefinementAbstraction { body, .. }
        | STermNode::STypeApplication { body, .. } => vec![body],
        STermNode::SLet {
            var_value, body, ..
        } => var_value.iter().chain([body]).collect(),
        STermNode::SRec {
            var_value, body, ..
        } => vec![var_value, body],
        STermNode::SIf {
            cond,
            then,
            otherwise,
        } => vec![cond, then, otherwise],
        STermNode::SMatch { scrutinee, .. } => vec![scrutinee],
        STermNode::SRefinementApplication { body, refinement } => vec![body, refinement],
        _ => vec![],
    }
}
fn term_types(t: &STerm) -> Vec<&SType> {
    match &*t.node {
        STermNode::SLiteral { ty, .. }
        | STermNode::SAnnotation { ty, .. }
        | STermNode::STypeApplication { ty, .. } => vec![ty],
        STermNode::SRec { var_type, .. } => vec![var_type],
        STermNode::SRefinementAbstraction { sort, .. } => vec![sort],
        STermNode::SInstanceHole { class_type } => vec![class_type],
        _ => vec![],
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ast::{DecimalInt, default_location},
        core_typing::{abstraction, prim_op},
    };
    fn int(v: i64) -> Liquid {
        Liquid::literal(Literal::Int(DecimalInt(v.into())))
    }
    #[test]
    fn unrelated_impossible_result_cannot_justify_a_call_and_guard_restricts_it() {
        let mut fresh = FreshCounter::default();
        let reg = ConstructorRegistry::default();
        let n = Name::new("x", 77);
        let z = Name::new("unrelated", 78);
        let f = Name::new("positive", 79);
        let gt = Name::new(">", 0);
        let imp = Name::new("-->", 0);
        let i = Type::builtin("Int");
        let p = Type::new(
            TypeNode::Refined {
                name: n.clone(),
                base: i.clone(),
                refinement: app(gt.clone(), vec![Liquid::variable(n.clone()), int(0)]),
            },
            default_location(),
        );
        let false_type = Type::new(
            TypeNode::Refined {
                name: z.clone(),
                base: i.clone(),
                refinement: Liquid::literal(Literal::Bool(false)),
            },
            default_location(),
        );
        let ctx = TypingContext::new(vec![])
            .with_var(gt.clone(), prim_op(gt.clone(), &mut fresh).unwrap())
            .with_var(imp.clone(), prim_op(imp.clone(), &mut fresh).unwrap())
            .with_var(f.clone(), abstraction(n.clone(), p, false_type.clone()))
            .with_var(z.clone(), false_type)
            .with_var(n.clone(), i);
        let mut pre = Precheck::new(&mut fresh, &reg, 1000, None);
        assert!(pre.calls(&app(f.clone(), vec![int(1)]), &ctx).is_ok());
        let err = pre.calls(&app(f.clone(), vec![int(0)]), &ctx).unwrap_err();
        assert!(
            matches!(err,PreconditionError::Call{function,verdict:Verdict::Invalid{..},..} if function==f)
        );
        let p = app(gt.clone(), vec![Liquid::variable(n.clone()), int(0)]);
        let call = app(f.clone(), vec![Liquid::variable(n.clone())]);
        assert!(pre.calls(&app(imp, vec![p, call.clone()]), &ctx).is_ok());
        assert!(matches!(
            pre.calls(&call, &ctx),
            Err(PreconditionError::Call {
                verdict: Verdict::Invalid { .. },
                ..
            })
        ));
        let unknown = app(f, vec![Liquid::variable(Name::new("unbound", 81))]);
        assert!(matches!(
            pre.calls(&unknown, &ctx),
            Err(PreconditionError::Call {
                verdict: Verdict::Unsupported { .. },
                ..
            })
        ));
        let g = app(gt, vec![Liquid::variable(n), int(0)]);
        let local = goal_context(&ctx, &g).unwrap();
        assert!(local.scope.type_of(&z).is_none());
    }
    #[test]
    fn checks_authored_recursion_spine_not_imported_refinements() {
        use crate::location::{Location, Position};
        use crate::multiplicity::Multiplicity;
        let mut fresh = FreshCounter::default();
        let reg = ConstructorRegistry::default();
        let x = Name::new("x", 130);
        let f = Name::new("positive", 131);
        let gt = Name::new(">", 0);
        let i = Type::builtin("Int");
        let p = Type::new(
            TypeNode::Refined {
                name: x.clone(),
                base: i.clone(),
                refinement: app(gt.clone(), vec![Liquid::variable(x.clone()), int(0)]),
            },
            default_location(),
        );
        let ctx = TypingContext::new(vec![])
            .with_var(gt.clone(), prim_op(gt, &mut fresh).unwrap())
            .with_var(f.clone(), abstraction(x, p, i));
        let build = |file: &str| {
            let loc = Location::File {
                file: file.into(),
                start: Position { line: 1, column: 1 },
                end: Position {
                    line: 1,
                    column: 20,
                },
            };
            let zero = STerm::literal(Literal::Int(DecimalInt(0.into())), "Int", loc.clone());
            let call = STerm::app(
                STerm::var(f.clone(), loc.clone()),
                zero.clone(),
                loc.clone(),
            );
            let p = STerm::app(
                STerm::app(
                    STerm::var(Name::new(">", 0), loc.clone()),
                    call,
                    loc.clone(),
                ),
                zero.clone(),
                loc.clone(),
            );
            let ty = SType::new(
                STypeNode::SRefinedType {
                    name: Name::new("r", 132),
                    ty: SType::builtin("Int"),
                    refinement: p,
                },
                loc.clone(),
            );
            STerm::new(
                STermNode::SRec {
                    var_name: Name::new("bad", 133),
                    var_type: ty,
                    var_value: zero.clone(),
                    body: zero,
                    decreasing_by: vec![],
                    multiplicity: Multiplicity::Omega,
                    mutual_group_id: None,
                    companions: vec![],
                },
                loc,
            )
        };
        let imported = build("library.ae");
        let authored = build("./Main.ae");
        let mut pre = Precheck::new(&mut fresh, &reg, 1000, Some("Main.ae"));
        assert!(pre.check(&imported, &ctx).is_ok());
        assert!(
            matches!(pre.check(&authored,&ctx),Err(PreconditionError::Call{function,..}) if function==f)
        );
    }
}
