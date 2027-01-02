//! Branch-first IFAB for one actual checked branch and the finite
//! weakest-assignment solver. A proposed guard is not an accepted proof
//! until its actual semantic implication and eventual whole-program
//! validation have been checked.
use crate::{
    ast::{
        CoreValue, Liquid, LiquidNode, Literal, Term, TermNode, Type, TypeNode, default_location,
    },
    core_check::Checker,
    core_liquid::liquefy,
    core_typing::{TypingContext, app},
    entailment::entailment_context,
    horn_solver::{Assignment, apply_assignment, search_qualifier_candidates},
    inductives::ConstructorRegistry,
    liquid_typing::liquid_admissible,
    name::{FreshCounter, Name},
    qualifiers::{candidate_key, extract_qualifier_atoms},
    search_guards::{bool_terms, realize, vocabulary},
    search_walk::WalkError,
    search_weakest::{Predicate, Status, search_validity, weakest_assignments},
    vcs::{Constraint, ConstraintNode},
};
use serde::Serialize;
use std::time::{Duration, Instant};
type Result<T> = std::result::Result<T, WalkError>;

// The test executable can compare finite branch-attempt semantics with a
// separate safety ceiling, without extending real compiler/search budgets.
// The override is thread-local and opt-in per probe request; the ordinary
// entry points (including all-features builds) retain the one-second cap.
#[cfg(feature = "parity-probe")]
pub mod parity_probe {
    use std::{cell::RefCell, time::Duration};

    #[derive(Default)]
    struct State {
        semantic: bool,
        report: bool,
        events: Vec<serde_json::Value>,
    }
    thread_local! {
        static STATE: RefCell<State> = RefCell::new(State::default());
    }

    pub fn begin(semantic: bool) {
        STATE.with(|s| {
            *s.borrow_mut() = State {
                semantic,
                report: true,
                events: Vec::new(),
            };
        });
    }

    pub fn finish() -> Vec<serde_json::Value> {
        STATE.with(|s| std::mem::take(&mut *s.borrow_mut()).events)
    }

    pub(super) fn reporting() -> bool {
        STATE.with(|s| s.borrow().report)
    }

    pub fn cap() -> Duration {
        STATE.with(|s| Duration::from_secs(if s.borrow().semantic { 20 } else { 1 }))
    }

    pub(super) fn record(event: &str, status: &str, elapsed: Duration, budget_ms: Option<u32>) {
        STATE.with(|s| {
            let mut s = s.borrow_mut();
            if s.report {
                s.events.push(serde_json::json!({
                    "event": event, "status": status, "elapsed_ms": elapsed.as_secs_f64()*1000.0, "budget_ms": budget_ms
                }));
            }
        });
    }
    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn scoped_probe_does_not_change_default_cap() {
            assert_eq!(cap(), Duration::from_secs(1));
            assert!(!reporting());
            begin(true);
            assert_eq!(cap(), Duration::from_secs(20));
            record("fixture", "valid", Duration::from_millis(5), Some(1000));
            assert_eq!(finish().len(), 1);
            assert_eq!(cap(), Duration::from_secs(1));
            assert!(!reporting());
            begin(false);
            assert_eq!(cap(), Duration::from_secs(1));
            assert!(finish().is_empty());
        }
    }
}

fn remaining(deadline: Instant) -> Result<u32> {
    if Instant::now() >= deadline {
        return Err(WalkError::Timeout);
    }
    Ok(deadline
        .saturating_duration_since(Instant::now())
        .as_millis()
        .clamp(1, u32::MAX as u128) as u32)
}
fn term(node: TermNode) -> Term {
    Term::new(node, default_location())
}
fn negate(l: Liquid) -> Liquid {
    app(Name::new("!", 0), vec![l])
}
fn assume(ctx: &TypingContext, guard: Liquid, fresh: &mut FreshCounter) -> TypingContext {
    let name = Name::new("_sq_path", fresh.fresh());
    ctx.with_var(
        name.clone(),
        Type::new(
            TypeNode::Refined {
                name,
                base: Type::builtin("Bool"),
                refinement: guard,
            },
            default_location(),
        ),
    )
}
fn lift(
    ctx: &TypingContext,
    c: Constraint,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
) -> Result<Constraint> {
    Ok(entailment_context(ctx, c, fresh, registry).map_err(|e| format!("{e:?}"))?)
}
fn applied(a: &Assignment, c: &Constraint) -> Result<Constraint> {
    Ok(apply_assignment(a, c).map_err(|e| format!("{e:?}"))?)
}
fn value(a: &Assignment, l: &Liquid) -> Result<Liquid> {
    let c = applied(a, &Constraint::liquid(l.clone(), None))?;
    if let ConstraintNode::Liquid { expr, .. } = &*c.0 {
        Ok(expr.clone())
    } else {
        Err("expected a liquid Horn assignment".to_string().into())
    }
}
fn fresh_predicate(
    ctx: &TypingContext,
    qualifiers: &[Liquid],
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
) -> Result<Predicate> {
    let args = ctx
        .vars()
        .into_iter()
        .filter_map(|(n, ty)| liquid_admissible(&ty.base()).map(|t| (Liquid::variable(n), t)))
        .collect();
    let occurrence = Liquid::new(
        LiquidNode::Horn {
            name: Name::new("_sq_k", fresh.fresh()),
            argtypes: args,
        },
        Some(default_location()),
    );
    let mut candidates =
        search_qualifier_candidates(ctx, &occurrence, qualifiers).map_err(|e| format!("{e:?}"))?;
    candidates.sort_by_cached_key(|a| a.to_string());
    let nonempty = lift(
        ctx,
        Constraint::liquid(negate(occurrence.clone()), None),
        fresh,
        registry,
    )?;
    Ok(Predicate {
        occurrence,
        qualifiers: candidates,
        nonempty,
    })
}
fn predicate_name(p: &Predicate) -> Name {
    match &*p.occurrence.node {
        LiquidNode::Horn { name, .. } => name.clone(),
        _ => unreachable!(),
    }
}
fn inhabited(
    ctx: &TypingContext,
    assignment: &Assignment,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    deadline: Instant,
) -> Result<Status> {
    let false_vc = lift(ctx, Constraint::truth(false), fresh, registry)?;
    let vc = applied(assignment, &false_vc)?;
    let s = search_validity(ctx, &vc, fresh, registry, remaining(deadline)?)?;
    Ok(if matches!(s, Status::Valid | Status::Invalid) {
        s
    } else {
        Status::Unknown
    })
}
/// Original source branch_environment: construct a real scoped unknown,
/// then query its inhabitation under the initial True assignment.
pub fn branch_environment_status(
    ctx: &TypingContext,
    goal: &Type,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> Result<Status> {
    let deadline = Instant::now() + Duration::from_millis(timeout_ms.into());
    let q = vocabulary(ctx, goal, registry, true)?;
    let p = fresh_predicate(ctx, &q, fresh, registry)?;
    let a = vec![(predicate_name(&p), vec![])];
    let child = assume(ctx, p.occurrence, fresh);
    inhabited(&child, &a, fresh, registry, deadline)
}

#[derive(Clone, Debug, Serialize)]
pub struct AbductionResult {
    pub guards: Vec<(Liquid, Term)>,
    pub status: Status,
    pub conditions: Vec<Liquid>,
}
impl AbductionResult {
    fn empty(status: Status) -> Self {
        Self {
            guards: vec![],
            status,
            conditions: vec![],
        }
    }
}
fn implies(
    ctx: &TypingContext,
    left: &Liquid,
    right: &Liquid,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    deadline: Instant,
) -> Result<bool> {
    let child = assume(ctx, left.clone(), fresh);
    let vc = lift(
        &child,
        Constraint::liquid(right.clone(), None),
        fresh,
        registry,
    )?;
    Ok(search_validity(&child, &vc, fresh, registry, remaining(deadline)?)? == Status::Valid)
}
fn direct(
    ctx: &TypingContext,
    guard: &Liquid,
    realizations: &[(Liquid, Term)],
    registry: &ConstructorRegistry,
    depth: usize,
) -> Result<Option<Term>> {
    if depth > 512 {
        return Err(WalkError::ResourceLimit);
    }
    if let Some(t) = realize(ctx, guard, registry)? {
        return Ok(Some(t));
    }
    if let Some((_, t)) = realizations.iter().find(|(g, _)| g.source_eq(guard)) {
        return Ok(Some(if let TermNode::Annotation { expr, .. } = &*t.node {
            expr.clone()
        } else {
            t.clone()
        }));
    }
    if let LiquidNode::Literal {
        literal: Literal::Bool(b),
    } = &*guard.node
    {
        return Ok(Some(term(TermNode::Literal {
            literal: CoreValue::Bool(*b),
            ty: Type::builtin("Bool"),
        })));
    }
    if let LiquidNode::App { fun, args } = &*guard.node
        && *fun == Name::new("&&", 0)
        && args.len() == 2
    {
        let (Some(a), Some(b)) = (
            direct(ctx, &args[0], realizations, registry, depth + 1)?,
            direct(ctx, &args[1], realizations, registry, depth + 1)?,
        ) else {
            return Ok(None);
        };
        let f = term(TermNode::Var { name: fun.clone() });
        return Ok(Some(term(TermNode::Application {
            fun: term(TermNode::Application { fun: f, arg: a }),
            arg: b,
        })));
    }
    Ok(None)
}
/// The source abduce operation scoped to a concrete branch/goal. Use
/// actual core-checking VCs and the native weakest predicate solver,
/// rather than selecting a syntactic guard from the goal.
#[allow(clippy::too_many_arguments)]
pub fn abduce(
    ctx: &TypingContext,
    branch: &Term,
    goal: &Type,
    qualifiers: Option<&[Liquid]>,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
    max_checks: Option<usize>,
) -> Result<AbductionResult> {
    let deadline = Instant::now() + Duration::from_millis(timeout_ms.into());
    if inhabited(ctx, &vec![], fresh, registry, deadline)? == Status::Valid {
        return Ok(AbductionResult::empty(Status::Inconsistent));
    }
    let atoms =
        extract_qualifier_atoms(ctx, Some(goal), None, None).map_err(|e| format!("{e:?}"))?;
    let inferred;
    let qualifiers = match qualifiers {
        Some(q) => q,
        None => {
            inferred = vocabulary(ctx, goal, registry, true)?;
            &inferred
        }
    };
    let mut combined = vec![];
    let mut keys = std::collections::HashSet::new();
    for q in atoms.iter().chain(qualifiers) {
        if keys.insert(candidate_key(q).map_err(|e| format!("{e:?}"))?) {
            combined.push(q.clone());
        }
    }
    let mut realizations: Vec<(Liquid, Term)> = vec![];
    for t in bool_terms(ctx, &combined, None)? {
        if let Some(l) = liquefy(&t, registry).map_err(|e| format!("{e:?}"))? {
            if let Some((_, prior)) = realizations.iter_mut().find(|(q, _)| q.source_eq(&l)) {
                *prior = t;
            } else {
                realizations.push((l, t));
            }
        }
    }
    let p = fresh_predicate(ctx, qualifiers, fresh, registry)?;
    let child = assume(ctx, p.occurrence.clone(), fresh);
    let vc = match Checker::new(fresh, registry).check(&child, branch, goal) {
        Ok(c) => c,
        Err(_) => return Ok(AbductionResult::empty(Status::Unsupported)),
    };
    let constraint = lift(&child, vc, fresh, registry)?;
    let initial = vec![vec![(predicate_name(&p), vec![])]];
    let (solutions, _stats) = weakest_assignments(
        Some(&child),
        &[constraint],
        std::slice::from_ref(&p),
        &initial,
        fresh,
        registry,
        remaining(deadline)?,
        max_checks,
    )?;
    if solutions.status != Status::Valid {
        return Ok(AbductionResult::empty(solutions.status));
    }
    let mut conditions: Vec<Liquid> = vec![];
    for a in &solutions.assignments {
        let guard = value(a, &p.occurrence)?;
        let mut dominated = false;
        for g in &conditions {
            if implies(ctx, &guard, g, fresh, registry, deadline)? {
                dominated = true;
                break;
            }
        }
        if dominated {
            continue;
        }
        let mut remaining_conditions = vec![];
        for g in conditions {
            if !implies(ctx, &g, &guard, fresh, registry, deadline)? {
                remaining_conditions.push(g);
            }
        }
        remaining_conditions.push(guard);
        conditions = remaining_conditions;
    }
    let mut guards = vec![];
    for g in &conditions {
        if let Some(t) = direct(ctx, g, &realizations, registry, 0)? {
            guards.push((g.clone(), t));
        }
    }
    let status = if guards.len() == conditions.len() {
        Status::Valid
    } else {
        Status::Unsupported
    };
    Ok(AbductionResult {
        guards,
        status,
        conditions,
    })
}

// TDSyn branch-first production uses the very same source leaf/variable/
// forward candidates, trying complete then-arms before introducing the
// else hole. It must not randomly substitute a different guard.
use crate::{
    literal_models::{LiteralHole, has_refinement},
    search_components::{
        ComponentLibrary, Production, SkipPolicy, close_candidate, concrete_vars, forward_candidate,
    },
    search_guards::compile_guard,
    search_worklist::{TypedHole, candidate_feasible, obligations, scalar_descriptions},
};
use std::collections::{HashSet, VecDeque};
struct ThenArms<'a> {
    ctx: &'a TypingContext,
    lib: &'a ComponentLibrary,
    hole: &'a TypedHole,
    registry: &'a ConstructorRegistry,
    variables: Vec<(Name, Type)>,
    stage: u8,
    ready: VecDeque<Term>,
    variable: usize,
    function: usize,
    eager: bool,
    deadline: Instant,
}
impl ThenArms<'_> {
    fn next(&mut self, fresh: &mut FreshCounter) -> Result<Option<Term>> {
        loop {
            if let Some(t) = self.ready.pop_front() {
                return Ok(Some(t));
            }
            match self.stage {
                0 => {
                    // Source backward_close_candidates materializes this
                    // entire slice before yielding its first member.
                    for entry in self.lib.matching(&self.hole.hole.expected) {
                        if let Some(p) = close_candidate(
                            self.ctx,
                            entry,
                            self.hole,
                            false,
                            self.eager,
                            fresh,
                            self.registry,
                            remaining(self.deadline)?,
                        )? {
                            self.ready.push_back(p.replacement);
                        }
                    }
                    self.stage = 1;
                }
                1 => {
                    for t in scalar_descriptions(self.hole) {
                        let o =
                            obligations(self.ctx, self.hole, &t, &[], None, fresh, self.registry)?;
                        if candidate_feasible(
                            self.ctx,
                            &o,
                            self.eager,
                            fresh,
                            self.registry,
                            remaining(self.deadline)?,
                        )? {
                            self.ready.push_back(t);
                        }
                    }
                    self.stage = 2;
                }
                _ => {
                    while let Some(variable) = self.variables.get(self.variable) {
                        let entries = self.lib.accepting(&variable.1);
                        if let Some(entry) = entries.get(self.function) {
                            self.function += 1;
                            if let Some(p) = forward_candidate(
                                self.ctx,
                                entry,
                                variable,
                                self.hole,
                                self.eager,
                                fresh,
                                self.registry,
                                remaining(self.deadline)?,
                            )? && p.children.is_empty()
                            {
                                return Ok(Some(p.replacement));
                            }
                        } else {
                            self.variable += 1;
                            self.function = 0;
                        }
                    }
                    return Ok(None);
                }
            }
        }
    }
}
/// Source abduced_if_candidates. The one-second subdeadline and eight
/// distinct actual then-arm attempts are preserved. Returning no candidate
/// after exhausted/inconclusive actual inference enables the ordinary
/// three-hole conditional; no synthetic guard is inserted.
#[allow(clippy::too_many_arguments)]
pub fn abduced_if_candidates(
    ctx: &TypingContext,
    lib: &ComponentLibrary,
    hole: &TypedHole,
    policy: &SkipPolicy,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    eager: bool,
    timeout_ms: u32,
) -> Result<Vec<Production>> {
    if hole.hole.refinement_domain || !has_refinement(&hole.hole.expected) {
        return Ok(vec![]);
    }
    let deadline = Instant::now() + Duration::from_millis(timeout_ms.into());
    let mut arms = ThenArms {
        ctx,
        lib,
        hole,
        registry,
        variables: concrete_vars(ctx, false, policy),
        stage: 0,
        ready: VecDeque::new(),
        variable: 0,
        function: 0,
        eager,
        deadline,
    };
    let Some(first) = arms.next(fresh)? else {
        return Ok(vec![]);
    };
    #[cfg(feature = "parity-probe")]
    let branch_cap = parity_probe::cap();
    #[cfg(not(feature = "parity-probe"))]
    let branch_cap = Duration::from_secs(1);
    let subdeadline = deadline.min(Instant::now() + branch_cap);
    let Ok(branch_budget) = remaining(subdeadline) else {
        #[cfg(feature = "parity-probe")]
        parity_probe::record("branch_deadline", "timeout", Duration::ZERO, None);
        return Ok(vec![]);
    };
    #[cfg(feature = "parity-probe")]
    let setup_started = Instant::now();
    let setup = branch_environment_status(ctx, &hole.hole.expected, fresh, registry, branch_budget);
    #[cfg(feature = "parity-probe")]
    if parity_probe::reporting() {
        let status = match &setup {
            Ok(s) => format!("{s:?}").to_lowercase(),
            Err(e) => format!("{e:?}").to_lowercase(),
        };
        parity_probe::record(
            "branch_environment",
            &status,
            setup_started.elapsed(),
            Some(branch_budget),
        );
        if Instant::now() >= subdeadline {
            parity_probe::record("branch_deadline", "timeout", setup_started.elapsed(), None);
        }
    }
    match setup {
        Ok(Status::Valid) => return Ok(vec![]),
        Err(WalkError::ResourceLimit) => return Err(WalkError::ResourceLimit),
        Err(_) => return Ok(vec![]),
        _ => {}
    }
    let mut seen = HashSet::new();
    let mut attempts = 0;
    let mut next = Some(first);
    while let Some(arm) = next {
        if attempts >= 8 || Instant::now() >= subdeadline {
            #[cfg(feature = "parity-probe")]
            if Instant::now() >= subdeadline {
                parity_probe::record("branch_deadline", "timeout", Duration::ZERO, None);
            }
            break;
        }
        if seen.insert(arm.to_string()) {
            attempts += 1;
            let Ok(ms) = remaining(subdeadline) else {
                #[cfg(feature = "parity-probe")]
                parity_probe::record("branch_deadline", "timeout", Duration::ZERO, None);
                break;
            };
            #[cfg(feature = "parity-probe")]
            let attempt_started = Instant::now();
            let result = abduce(
                ctx,
                &arm,
                &hole.hole.expected,
                None,
                fresh,
                registry,
                ms,
                None,
            );
            #[cfg(feature = "parity-probe")]
            if parity_probe::reporting() {
                let elapsed = attempt_started.elapsed();
                let status = match &result {
                    Ok(r) => format!("{:?}", r.status).to_lowercase(),
                    Err(e) => format!("{e:?}").to_lowercase(),
                };
                parity_probe::record("abduction_attempt", &status, elapsed, Some(ms));
                if Instant::now() >= subdeadline {
                    parity_probe::record("branch_deadline", "timeout", elapsed, None);
                }
            }
            match result {
                Ok(result) => {
                    let mut guard = result.guards.first().map(|(_, t)| t.clone());
                    if guard.is_none() {
                        for condition in result.conditions {
                            if let Some(t) = compile_guard(ctx, &condition, registry)? {
                                guard = Some(t);
                                break;
                            }
                        }
                    }
                    if let Some(cond) = guard {
                        let name = Name::new("tdsyn_hole", fresh.fresh());
                        let child = LiteralHole::new(name.clone(), hole.hole.expected.clone());
                        return Ok(vec![Production {
                            replacement: term(TermNode::If {
                                cond,
                                then: arm,
                                otherwise: term(TermNode::Hole { name }),
                            }),
                            children: vec![TypedHole {
                                hole: child,
                                path: vec![],
                            }],
                        }]);
                    }
                }
                Err(WalkError::ResourceLimit) => return Err(WalkError::ResourceLimit),
                Err(_) => {}
            }
        }
        next = arms.next(fresh)?;
    }
    Ok(vec![])
}
