//! Complete authored proofs before accepting a checked core program.
//! The existing Python implementation remains the independent oracle.
use crate::{
    ast::{Liquid, LiquidNode, Term, TermNode, Type, TypeNode, default_location},
    bindings::{BinderData, SharedName},
    core_check::Checker,
    core_liquid::{substitute_term, substitute_vartype},
    core_reflection::reflected_impl_for,
    core_typing::TypingContext,
    core_value_substitute::{
        substitution_in_type, substitution_liquid_in_term, substitution_liquid_in_type,
    },
    decorators::Metadata,
    entailment::entailment,
    inductives::ConstructorRegistry,
    kind::Kind,
    linearity::check_linearity,
    location::Location,
    name::{FreshCounter, Name},
    subtyping::{Subtyping, as_predicate_type},
    vcs::Constraint,
    verification_driver::{Diagnostic, check_type_errors},
    well_formed::wellformed,
};
use std::collections::{HashMap, HashSet};

#[derive(Debug)]
pub enum ProofError {
    Incomplete {
        name: String,
        loc: Location,
        detail: String,
    },
    Diagnostic(Box<Diagnostic>),
    Unsupported(String),
    ResourceLimit,
}
type Result<T> = std::result::Result<T, ProofError>;
const WORK: usize = 1_000_000;
fn unsupported(e: impl std::fmt::Debug) -> ProofError {
    ProofError::Unsupported(format!("{e:?}"))
}
fn tick(work: &mut usize) -> Result<()> {
    *work = work.checked_sub(1).ok_or(ProofError::ResourceLimit)?;
    Ok(())
}
/// Source get_holes: explicit holes only; do not treat a user's ?main as
/// synthetic, nor walk annotations/types or implicit refinement holes.
pub fn get_holes(term: &Term) -> Result<Vec<Name>> {
    let mut work = WORK;
    holes_with_budget(term, &mut work)
}
fn holes_with_budget(term: &Term, work: &mut usize) -> Result<Vec<Name>> {
    let mut pending = vec![term];
    let mut holes = vec![];
    while let Some(t) = pending.pop() {
        tick(work)?;
        match &*t.node {
            TermNode::Hole { name } => holes.push(name.clone()),
            TermNode::Annotation { expr, .. } => pending.push(expr),
            TermNode::Application { fun, arg } => pending.extend([arg, fun]),
            TermNode::If {
                cond,
                then,
                otherwise,
            } => pending.extend([otherwise, then, cond]),
            TermNode::Let {
                var_value, body, ..
            } => pending.extend([body, var_value]),
            TermNode::Rec {
                var_value,
                body,
                decreasing_by,
                ..
            } => {
                pending.extend(decreasing_by.iter().rev());
                pending.extend([body, var_value]);
            }
            TermNode::Abstraction { body, .. }
            | TermNode::TypeAbstraction { body, .. }
            | TermNode::TypeApplication { body, .. }
            | TermNode::RefinementAbstraction { body, .. } => pending.push(body),
            TermNode::RefinementApplication { body, refinement } => {
                pending.extend([refinement, body])
            }
            _ => {}
        }
    }
    Ok(holes)
}

enum RefNode<'a> {
    Term(&'a Term),
    Type(&'a Type),
    Liquid(&'a Liquid),
}
/// Source references() walks direct dataclass fields and immediate sequence
/// elements. Nested tuple fields (e.g. existential binder pairs, Horn pairs)
/// and LiquidPredicate wrappers are not themselves Term/Type/LiquidTerm.
fn references(value: &Term, ty: &Type, work: &mut usize) -> Result<HashSet<Name>> {
    use RefNode::{Liquid as L, Term as T, Type as Y};
    let mut pending = vec![T(value), Y(ty)];
    let mut names = HashSet::new();
    while let Some(n) = pending.pop() {
        tick(work)?;
        match n {
            T(t) => match &*t.node {
                TermNode::Var { name } => {
                    names.insert(name.clone());
                }
                TermNode::Literal { ty, .. } => pending.push(Y(ty)),
                TermNode::Annotation { expr, ty } => pending.extend([T(expr), Y(ty)]),
                TermNode::Application { fun, arg } => pending.extend([T(fun), T(arg)]),
                TermNode::If {
                    cond,
                    then,
                    otherwise,
                } => pending.extend([T(cond), T(then), T(otherwise)]),
                TermNode::Let {
                    var_value, body, ..
                } => pending.extend([T(var_value), T(body)]),
                TermNode::Rec {
                    var_type,
                    var_value,
                    body,
                    decreasing_by,
                    ..
                } => {
                    pending.extend([Y(var_type), T(var_value), T(body)]);
                    pending.extend(decreasing_by.iter().map(T));
                }
                TermNode::Abstraction { body, .. } | TermNode::TypeAbstraction { body, .. } => {
                    pending.push(T(body))
                }
                TermNode::TypeApplication { body, ty } => pending.extend([T(body), Y(ty)]),
                TermNode::RefinementAbstraction { body, sort, .. } => {
                    pending.extend([T(body), Y(sort)])
                }
                TermNode::RefinementApplication { body, refinement } => {
                    pending.extend([T(body), T(refinement)])
                }
                _ => {}
            },
            Y(t) => match &*t.node {
                TypeNode::Abstraction {
                    var_type, result, ..
                } => pending.extend([Y(var_type), Y(result)]),
                TypeNode::Refined {
                    base, refinement, ..
                } => pending.extend([Y(base), L(refinement)]),
                TypeNode::Polymorphism { body, .. } | TypeNode::Existential { body, .. } => {
                    pending.push(Y(body))
                }
                TypeNode::RefinementPolymorphism { sort, body, .. } => {
                    pending.extend([Y(sort), Y(body)])
                }
                TypeNode::Constructor { args, .. } => pending.extend(args.iter().map(Y)),
                _ => {}
            },
            L(l) => match &*l.node {
                LiquidNode::Var { name } => {
                    names.insert(name.clone());
                }
                LiquidNode::App { fun, args } => {
                    names.insert(fun.clone());
                    pending.extend(args.iter().map(L));
                }
                _ => {}
            },
        }
    }
    Ok(names)
}
fn variable(name: &Name) -> Term {
    Term::new(TermNode::Var { name: name.clone() }, default_location())
}
fn functional(ty: &Type) -> bool {
    matches!(
        *ty.node,
        TypeNode::Abstraction { .. } | TypeNode::Polymorphism { .. }
    )
}
fn constant(ty: &Type) -> bool {
    !functional(ty) && !matches!(*ty.node, TypeNode::RefinementPolymorphism { .. })
}

/// A lexical hole judgment (no type or proof fabricated from syntax).
pub struct HoleJudgment {
    pub expected: Type,
    pub context: TypingContext,
}

struct Proofs<'a> {
    fresh: &'a mut FreshCounter,
    registry: &'a ConstructorRegistry,
    timeout_ms: u32,
    work: usize,
}
impl Proofs<'_> {
    fn synth(&mut self, ctx: &TypingContext, term: &Term) -> Result<Type> {
        Checker::new(self.fresh, self.registry)
            .with_native_entailment(self.timeout_ms)
            .synth(ctx, term)
            .map(|(_, ty)| ty)
            .map_err(unsupported)
    }
    fn with_definition(
        &mut self,
        ctx: &TypingContext,
        name: &Name,
        ty: &Type,
        value: &Term,
        metric: bool,
    ) -> Result<TypingContext> {
        if holes_with_budget(value, &mut self.work)?.is_empty()
            && let Some((params, body)) =
                reflected_impl_for(name, ty, value, metric, Some(ctx), self.registry)
                    .map_err(unsupported)?
        {
            return Ok(ctx.with_binding(
                name.clone(),
                BinderData::Reflected {
                    ty: ty.clone(),
                    params: params.into_iter().map(SharedName::new).collect(),
                    body,
                },
            ));
        }
        Ok(ctx.with_var(name.clone(), ty.clone()))
    }
    /// Source identification.get_holes_info, refined_types=True. The source
    /// skips hole-free subtrees, and later occurrences override earlier ones.
    fn judgments(
        &mut self,
        ctx: &TypingContext,
        t: &Term,
        ty: &Type,
        out: &mut HashMap<Name, HoleJudgment>,
        depth: usize,
    ) -> Result<()> {
        tick(&mut self.work)?;
        if depth > 512 {
            return Err(ProofError::ResourceLimit);
        }
        if holes_with_budget(t, &mut self.work)?.is_empty() {
            return Ok(());
        }
        let d = depth + 1;
        match &*t.node {
            TermNode::Hole { name } => {
                // with_var is used elsewhere to extend this persistent context.
                out.insert(
                    name.clone(),
                    HoleJudgment {
                        expected: ty.clone(),
                        context: ctx.snapshot(),
                    },
                );
            }
            TermNode::Annotation { expr, ty } => self.judgments(ctx, expr, ty, out, d)?,
            TermNode::Application { fun, arg } => {
                self.judgments(ctx, fun, ty, out, d)?;
                let a = match self.synth(ctx, fun) {
                    Ok(t) => match &*t.node {
                        TypeNode::Abstraction { var_type, .. } => var_type.clone(),
                        _ => ty.clone(),
                    },
                    Err(_) => ty.clone(),
                };
                self.judgments(ctx, arg, &a, out, d)?;
            }
            TermNode::If {
                cond,
                then,
                otherwise,
            } => {
                self.judgments(ctx, cond, &Type::builtin("Bool"), out, d)?;
                self.judgments(ctx, then, ty, out, d)?;
                self.judgments(ctx, otherwise, ty, out, d)?;
            }
            TermNode::Abstraction { var_name, body } => {
                let TypeNode::Abstraction {
                    var_name: formal,
                    var_type,
                    result,
                    ..
                } = &*ty.node
                else {
                    return Err(unsupported("non-arrow abstraction"));
                };
                let ret = substitution_in_type(
                    result,
                    &variable(var_name),
                    formal,
                    self.fresh,
                    self.registry,
                )
                .map_err(unsupported)?;
                self.judgments(
                    &ctx.with_var(var_name.clone(), var_type.clone()),
                    body,
                    &ret,
                    out,
                    d,
                )?;
            }
            TermNode::Let {
                var_name,
                var_value,
                body,
                ..
            } => {
                let vty = self.synth(ctx, var_value)?;
                let bare_hole = matches!(*var_value.node, TermNode::Hole { .. })
                    || matches!(&*var_value.node, TermNode::Annotation { expr, .. } if matches!(*expr.node, TermNode::Hole { .. }));
                if bare_hole {
                    self.judgments(ctx, var_value, ty, out, d)?;
                    self.judgments(&ctx.with_var(var_name.clone(), vty), body, ty, out, d)?;
                } else {
                    let inner = self.with_definition(ctx, var_name, &vty, var_value, false)?;
                    self.judgments(&inner, var_value, ty, out, d)?;
                    self.judgments(&inner, body, ty, out, d)?;
                }
            }
            TermNode::Rec {
                var_name,
                var_type,
                var_value,
                body,
                companions,
                decreasing_by,
                ..
            } => {
                let mut vctx = ctx.with_var(var_name.clone(), var_type.clone());
                for c in companions {
                    vctx = vctx.with_var(c.name.clone(), c.ty.clone());
                }
                self.judgments(
                    if functional(var_type) { &vctx } else { ctx },
                    var_value,
                    var_type,
                    out,
                    d,
                )?;
                let inner = self.with_definition(
                    ctx,
                    var_name,
                    var_type,
                    var_value,
                    !decreasing_by.is_empty(),
                )?;
                self.judgments(&inner, body, ty, out, d)?;
            }
            TermNode::TypeApplication { body, ty: arg } => {
                let bt = self.synth(ctx, body)?;
                let TypeNode::Polymorphism {
                    name, body: result, ..
                } = &*bt.node
                else {
                    return Err(unsupported("non-polymorphic application"));
                };
                let inner = substitute_vartype(result, arg, name).map_err(unsupported)?;
                self.judgments(ctx, body, &inner, out, d)?;
            }
            TermNode::TypeAbstraction { name, kind, body } => {
                let TypeNode::Polymorphism {
                    name: formal,
                    kind: k,
                    body: result,
                } = &*ty.node
                else {
                    return Err(unsupported("non-polymorphic abstraction"));
                };
                if k != kind {
                    return Err(unsupported("kind mismatch"));
                }
                let inner = substitute_vartype(
                    result,
                    &Type::new(TypeNode::Var { name: name.clone() }, default_location()),
                    formal,
                )
                .map_err(unsupported)?;
                self.judgments(
                    &ctx.with_binding(name.clone(), BinderData::TypeVariable(kind.clone())),
                    body,
                    &inner,
                    out,
                    d,
                )?;
            }
            TermNode::RefinementAbstraction { name, sort, body } => {
                let (sort, inner_ty, inner_body) = if let TypeNode::RefinementPolymorphism {
                    name: formal,
                    sort,
                    body: result,
                } = &*ty.node
                {
                    let r = Liquid::variable(name.clone());
                    (
                        sort,
                        substitution_liquid_in_type(result, &r, formal, self.fresh)
                            .map_err(unsupported)?,
                        substitution_liquid_in_term(body, &r, formal, self.fresh)
                            .map_err(unsupported)?,
                    )
                } else {
                    (sort, ty.clone(), body.clone())
                };
                let pty = as_predicate_type(sort, self.fresh);
                self.judgments(
                    &ctx.with_binding(name.clone(), BinderData::Refinement(pty)),
                    &inner_body,
                    &inner_ty,
                    out,
                    d,
                )?;
            }
            TermNode::RefinementApplication { body, .. } => {
                self.judgments(ctx, body, ty, out, d)?
            }
            _ => {}
        }
        Ok(())
    }
    fn fits(&mut self, ctx: &TypingContext, actual: &Type, goal: &Type) -> bool {
        // Source tries sub + entailment even if wellformed throws on a
        // narrow context, but an explicit false wellformed verdict rejects.
        if matches!(wellformed(ctx, actual, &Kind::Star, self.fresh), Ok(false))
            || matches!(wellformed(ctx, goal, &Kind::Star, self.fresh), Ok(false))
        {
            return false;
        }
        let Ok(c) = Subtyping::new(self.fresh, self.registry).sub(ctx, actual, goal, None) else {
            return false;
        };
        if c.source_eq(&Constraint::truth(false)) {
            return false;
        }
        entailment(ctx, c, self.fresh, self.registry, self.timeout_ms).proved()
    }
    fn qtt(&self, ctx: &TypingContext, candidate: &Term, goal: &Type) -> bool {
        let ann = Term::new(
            TermNode::Annotation {
                expr: candidate.clone(),
                ty: goal.clone(),
            },
            default_location(),
        );
        matches!(check_linearity(&ann, Some(ctx)), Ok(ds) if ds.is_empty())
    }
    fn validate(&mut self, ctx: &TypingContext, candidate: &Term, goal: &Type) -> bool {
        if !matches!(wellformed(ctx, goal, &Kind::Star, self.fresh), Ok(true)) {
            return false;
        }
        let Ok(c) = Checker::new(self.fresh, self.registry)
            .with_native_entailment(self.timeout_ms)
            .check(ctx, candidate, goal)
        else {
            return false;
        };
        entailment(ctx, c, self.fresh, self.registry, self.timeout_ms).proved()
    }
    /// The initial supported tactics close the root hole by bidirectional
    /// (assumption) or forward-only (apply?) subtyping, in source concrete-variable order. Known other tactics
    /// explicitly fail as unsupported; unknown names are source rejection.
    fn explicit(
        &mut self,
        ctx: &TypingContext,
        goal: &Type,
        steps: &[String],
    ) -> Result<Option<Term>> {
        if steps.iter().any(|s| {
            !matches!(
                s.as_str(),
                "assumption"
                    | "apply?"
                    | "constructor"
                    | "inst"
                    | "choose_literal"
                    | "by_cases"
                    | "split"
            )
        }) {
            return Ok(None);
        }
        let _root = Name::new("_root", self.fresh.fresh());
        let Some(step) = steps.first() else {
            return Ok(None);
        };
        if !matches!(step.as_str(), "assumption" | "apply?") {
            return Err(ProofError::Unsupported(format!(
                "explicit tactic {step} not yet ported"
            )));
        }
        for (x, xty) in ctx.concrete_vars() {
            tick(&mut self.work)?;
            if excluded(x.pretty()) {
                continue;
            }
            if self.fits(ctx, &xty, goal) && (step == "apply?" || self.fits(ctx, goal, &xty)) {
                let candidate = Term::new(
                    TermNode::Var { name: x },
                    Location::Synthesized {
                        reason: "tactics".into(),
                    },
                );
                if self.qtt(ctx, &candidate, goal) {
                    // Subsequent script steps are not run once no goals remain.
                    return Ok(self.validate(ctx, &candidate, goal).then_some(candidate));
                }
            }
        }
        Ok(None)
    }
}
fn excluded(s: &str) -> bool {
    matches!(
        s,
        "native"
            | "native_import"
            | "unit"
            | "print"
            | "$"
            | "__index__"
            | "toFloat"
            | "Set_empty"
            | "Set_sng"
            | "Set_cup"
            | "Set_cap"
            | "Set_dif"
            | "Set_mem"
            | "Set_sub"
            | "+"
            | "-"
            | "*"
            | "/"
            | "%"
            | "=="
            | "!="
            | "<"
            | ">"
            | "<="
            | ">="
            | "&&"
            | "||"
            | "-->"
            | "!"
            | "+."
            | "-."
            | "*."
            | "/."
            | "%."
            | "mod"
            | "div"
            | "mul"
            | "sub"
            | "add"
            | "modf"
            | "divf"
            | "mulf"
            | "subf"
            | "addf"
            | "gte"
            | "gt"
            | "lte"
            | "lt"
            | "ne"
            | "eq"
            | "and"
            | "or"
            | "not"
    )
}

/// Refined hole identification for the synthesis caller.
pub fn identify_holes(
    ctx: &TypingContext,
    term: &Term,
    expected: &Type,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> Result<HashMap<Name, HoleJudgment>> {
    let mut result = HashMap::new();
    Proofs {
        fresh,
        registry,
        timeout_ms,
        work: WORK,
    }
    .judgments(ctx, term, expected, &mut result, 0)?;
    Ok(result)
}

/// Run the supported part of the actual explicit tactic engine. A candidate
/// must pass native QTT and independent native term checking.
pub fn run_explicit_tactics(
    ctx: &TypingContext,
    expected: &Type,
    steps: &[String],
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> Result<Option<Term>> {
    Proofs {
        fresh,
        registry,
        timeout_ms,
        work: WORK,
    }
    .explicit(ctx, expected, steps)
}

/// Complete theorem scripts and reject incomplete dependencies. Reverse
/// reconstruction validates constant theorems after their suffix, as the
/// source recursive walk does. No theorem may use its own proposition.
#[allow(clippy::too_many_arguments)] // Mirrors compiler boundary, before checked-core linking.
pub fn complete_theorems(
    core: &Term,
    ctx: &TypingContext,
    theorem_names: &[String],
    metadata: &Metadata,
    export_prefix: Option<&str>,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> Result<Term> {
    if theorem_names.is_empty() {
        return Ok(core.clone());
    }
    let names: HashSet<_> = theorem_names
        .iter()
        .map(|n| match export_prefix {
            Some(p) => format!("{p}_{n}"),
            None => n.clone(),
        })
        .collect();
    let mut scripts = HashMap::new();
    for (_, m) in &metadata.functions {
        if let Some(s) = &m.tactic_scripts {
            for (name, steps) in s {
                scripts.insert(name.pretty(), steps);
            }
        }
    }
    let mut p = Proofs {
        fresh,
        registry,
        timeout_ms,
        work: WORK,
    };
    let mut unfinished = HashSet::new();
    let mut current = core;
    let mut local = ctx.snapshot();
    let mut spine = vec![];
    while let TermNode::Rec {
        var_name,
        var_type,
        var_value,
        body,
        ..
    } = &*current.node
    {
        tick(&mut p.work)?;
        let theorem = names.contains(var_name.pretty());
        let mut value = var_value.clone();
        let deps = if unfinished.is_empty() {
            vec![]
        } else {
            let refs = references(&value, var_type, &mut p.work)?;
            let mut ds: Vec<_> = refs
                .intersection(&unfinished)
                .map(|n| n.pretty().to_owned())
                .collect();
            ds.sort();
            ds
        };
        let incomplete = |detail: String| ProofError::Incomplete {
            name: var_name.pretty().to_owned(),
            loc: current.loc.clone(),
            detail,
        };
        if theorem {
            if !deps.is_empty() {
                return Err(incomplete(format!(
                    "depends on unfinished definition(s): {}",
                    deps.join(", ")
                )));
            }
            for h in holes_with_budget(&value, &mut p.work)? {
                let Some(steps) = scripts.get(h.pretty()) else {
                    return Err(incomplete(format!("unresolved goal ?{}", h.pretty())));
                };
                let mut judgments = HashMap::new();
                p.judgments(&local, &value, var_type, &mut judgments, 0)?;
                let Some(j) = judgments.get(&h) else {
                    return Err(unsupported("missing hole judgment"));
                };
                let Some(candidate) = p.explicit(&j.context, &j.expected, steps)? else {
                    return Err(incomplete("tactic script left an unsolved goal".into()));
                };
                value = substitute_term(&value, &candidate, &h).map_err(unsupported)?;
            }
            if !holes_with_budget(&value, &mut p.work)?.is_empty() {
                return Err(incomplete("unresolved proof goals".into()));
            }
        }
        if !holes_with_budget(&value, &mut p.work)?.is_empty() || !deps.is_empty() {
            unfinished.insert(var_name.clone());
        }
        let prior = local;
        local = prior.with_var(var_name.clone(), var_type.clone());
        spine.push((current, value, theorem.then_some(prior)));
        current = body;
    }
    let mut body = current.clone();
    for (original, value, prior) in spine.into_iter().rev() {
        let TermNode::Rec {
            var_name,
            var_type,
            decreasing_by,
            multiplicity,
            mutual_group_id,
            companions,
            ..
        } = &*original.node
        else {
            unreachable!()
        };
        if let Some(prior) = prior
            && constant(var_type)
            && let Some(d) =
                check_type_errors(&prior, &value, var_type, p.fresh, registry, timeout_ms)
                    .into_iter()
                    .next()
        {
            return Err(ProofError::Diagnostic(Box::new(d)));
        }
        body = Term::new(
            TermNode::Rec {
                var_name: var_name.clone(),
                var_type: var_type.clone(),
                var_value: value,
                body,
                decreasing_by: decreasing_by.clone(),
                multiplicity: *multiplicity,
                mutual_group_id: mutual_group_id.clone(),
                companions: companions.clone(),
            },
            original.loc.clone(),
        );
    }
    Ok(body)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ast::{Liquid, Literal},
        multiplicity::Multiplicity,
    };
    fn hole(name: &Name) -> Term {
        Term::new(TermNode::Hole { name: name.clone() }, default_location())
    }
    #[test]
    fn holes_preserve_identity_order_and_metrics_but_not_implicit_refinement() {
        let a = Name::new("main", 10);
        let b = Name::new("main", 11);
        let hidden = Name::new("hidden", 12);
        let v = Term::new(
            TermNode::RefinementApplication {
                body: hole(&a),
                refinement: Term::new(
                    TermNode::ImplicitRefinementHole { name: hidden },
                    default_location(),
                ),
            },
            default_location(),
        );
        let t = Term::new(
            TermNode::Rec {
                var_name: Name::new("f", 13),
                var_type: Type::builtin("Int"),
                var_value: v,
                body: hole(&b),
                decreasing_by: vec![hole(&a)],
                multiplicity: Multiplicity::Omega,
                mutual_group_id: None,
                companions: vec![],
            },
            default_location(),
        );
        assert_eq!(get_holes(&t).unwrap(), vec![a.clone(), b, a]);
    }
    #[test]
    fn explicit_candidates_use_latest_shadow_and_fail_closed() {
        let old = Name::new("candidate", 10);
        let new = Name::new("candidate", 11);
        let int = Type::builtin("Int");
        let ctx = TypingContext::new(vec![])
            .with_var(old, int.clone())
            .with_var(new.clone(), int.clone());
        let mut fresh = FreshCounter::default();
        let registry = ConstructorRegistry::default();
        for tactic in ["assumption", "apply?"] {
            let t = run_explicit_tactics(
                &ctx,
                &int,
                &[tactic.into(), "constructor".into()],
                &mut fresh,
                &registry,
                1000,
            )
            .unwrap()
            .unwrap();
            assert!(matches!(&*t.node,TermNode::Var{name} if name==&new));
        }
        assert!(
            run_explicit_tactics(
                &ctx,
                &int,
                &["assumption".into(), "not_a_tactic".into()],
                &mut fresh,
                &registry,
                1000
            )
            .unwrap()
            .is_none()
        );
        assert!(matches!(
            run_explicit_tactics(
                &ctx,
                &int,
                &["constructor".into()],
                &mut fresh,
                &registry,
                1000
            ),
            Err(ProofError::Unsupported(_))
        ));
    }
    #[test]
    fn constant_cannot_assume_own_false_proposition() {
        let name = Name::new("bad", 10);
        let ty = Type::new(
            TypeNode::Refined {
                name: Name::new("p", 11),
                base: Type::builtin("Unit"),
                refinement: Liquid::literal(Literal::Bool(false)),
            },
            default_location(),
        );
        let t = Term::new(
            TermNode::Rec {
                var_name: name.clone(),
                var_type: ty,
                var_value: variable(&name),
                body: Term::new(
                    TermNode::Literal {
                        literal: crate::ast::CoreValue::Unit,
                        ty: Type::builtin("Unit"),
                    },
                    default_location(),
                ),
                decreasing_by: vec![],
                multiplicity: Multiplicity::Omega,
                mutual_group_id: None,
                companions: vec![],
            },
            default_location(),
        );
        let r = complete_theorems(
            &t,
            &TypingContext::new(vec![]),
            &["bad".into()],
            &Metadata::default(),
            None,
            &mut FreshCounter::default(),
            &ConstructorRegistry::default(),
            1000,
        );
        assert!(matches!(r,Err(ProofError::Diagnostic(d)) if matches!(*d,Diagnostic::Core{..})));
    }
}
