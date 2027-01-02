//! Native resumable, seeded, demand-driven grammar walk. This implements
//! the source lazy path with lexical scopes and actual branch-first guards.
use crate::{
    ast::{Term, TermNode, Type, TypeNode},
    bindings::BinderData,
    core_typing::TypingContext,
    core_value_substitute::substitution_in_type,
    inductives::ConstructorRegistry,
    kind::Kind,
    literal_models::{self, LiteralHole, base_name, has_refinement},
    location::Location,
    multiplicity::Multiplicity,
    name::{FreshCounter, Name},
    property_sampling::{PreparationError, PythonRandom},
    search_abduction::abduced_if_candidates,
    search_components::{
        ComponentLibrary, LibraryCache, Production, SkipPolicy, application_candidate,
        close_candidate, concrete_vars, forward_candidate, is_constructor,
    },
    search_recursive::{is_eliminator, recursive_fold_candidates},
    search_worklist::{
        Child, Partial, TypedHole, candidate_feasible, expand, obligations, scalar_descriptions,
        substitute_holes_map, term_at,
    },
    theorem_completion::{
        get_holes, search_bindings, search_declaration_instances, search_shapes_match,
    },
};
use num_bigint::BigInt;
use serde::Serialize;
use std::{
    collections::{BinaryHeap, HashMap, HashSet, VecDeque},
    rc::Rc,
    time::{Duration, Instant},
};

#[derive(Clone, Debug, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum WalkError {
    Unsupported { reason: String },
    ResourceLimit,
    Timeout,
}
type Result<T> = std::result::Result<T, WalkError>;
impl From<PreparationError> for WalkError {
    fn from(value: PreparationError) -> Self {
        match value {
            PreparationError::ResourceLimit => Self::ResourceLimit,
            PreparationError::Timeout => Self::Timeout,
            PreparationError::Unsupported { reason } => Self::Unsupported { reason },
        }
    }
}
impl From<String> for WalkError {
    fn from(reason: String) -> Self {
        if reason.contains("resource limit") || reason.contains("ResourceLimit") {
            Self::ResourceLimit
        } else {
            Self::Unsupported { reason }
        }
    }
}
fn unsupported(reason: &str) -> WalkError {
    WalkError::Unsupported {
        reason: reason.into(),
    }
}
fn remaining_ms(deadline: Instant) -> Result<u32> {
    let now = Instant::now();
    if now >= deadline {
        return Err(WalkError::Timeout);
    }
    Ok(deadline
        .duration_since(now)
        .as_millis()
        .clamp(1, u32::MAX as u128) as u32)
}
fn term(node: TermNode) -> Term {
    Term::new(
        node,
        Location::Synthesized {
            reason: "tdsyn".into(),
        },
    )
}
fn scalar(ty: &Type) -> bool {
    matches!(
        base_name(ty).as_deref(),
        Some("Int" | "Bool" | "Float" | "String")
    )
}

/// Equivalent to native_search.literal_completions on the single-context
/// worklist. SMT proposals are checked for whole-partial ownership before
/// the random choice; no model is proof of runtime/type validity.
pub fn literal_completions(
    ctx: &TypingContext,
    partial: &Partial,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> Result<Vec<Term>> {
    scoped_literal_completions(ctx, ctx, partial, fresh, registry, timeout_ms, None)
}

/// A linked ownership gate supersedes the fragment annotation, as in
/// PartialAST.qtt_feasible. Implementations and other uses in the
/// enclosing program can change ownership facts in either direction.
pub type SketchCheck<'a> = dyn Fn(&Term) -> Result<bool> + 'a;

fn feasible(
    partial: &Partial,
    ctx: &TypingContext,
    check: Option<&SketchCheck<'_>>,
) -> Result<bool> {
    match check {
        Some(check) => check(&partial.term),
        None => Ok(partial.qtt_feasible(ctx)?),
    }
}

/// Check the actual enclosing program, not a reconstruction of its
/// signature-level context. The exact site identity may occur more
/// than once; substitution must replace all occurrences.
pub fn linked_feasible(
    program: &Term,
    context: &TypingContext,
    replacements: &HashMap<Name, Term>,
) -> Result<bool> {
    let program = substitute_holes_map(program, replacements)?;
    Ok(crate::linearity::check_linearity(&program, Some(context))
        .map_err(|e| format!("{e:?}"))?
        .is_empty())
}

fn scoped_literal_completions(
    model_ctx: &TypingContext,
    root_ctx: &TypingContext,
    partial: &Partial,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
    check: Option<&SketchCheck<'_>>,
) -> Result<Vec<Term>> {
    if timeout_ms == 0 {
        return Err(WalkError::Timeout);
    }
    if partial.holes.is_empty()
        || partial
            .holes
            .iter()
            .any(|h| h.hole.refinement_domain || !scalar(&h.hole.expected))
    {
        return Ok(vec![]);
    }
    let deadline = Instant::now() + Duration::from_millis(timeout_ms.into());
    let holes: Vec<_> = partial.holes.iter().map(|h| h.hole.clone()).collect();
    let rows =
        match literal_models::solve_literals(model_ctx, &holes, 5, fresh, registry, timeout_ms) {
            Ok(rows) => rows,
            Err(e) if e.contains("resource limit") || e.contains("ResourceLimit") => {
                return Err(WalkError::ResourceLimit);
            }
            // Source leaves unsupported model encodings open for the real grammar.
            Err(_) => vec![],
        };
    remaining_ms(deadline)?;
    let mut completed = vec![];
    for row in rows {
        let next = Partial {
            term: substitute_holes_map(&partial.term, &row.into_iter().collect())?,
            holes: vec![],
            ..partial.clone()
        };
        if feasible(&next, root_ctx, check)? {
            completed.push(next.term);
        }
        remaining_ms(deadline)?;
    }
    Ok(completed)
}

#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Family {
    ConstructorClose,
    ConstructorApplication,
    Abstraction,
    RecursiveFold,
    ScrutineeEliminator,
    Literal,
    Close,
    Application,
    Conditional,
    AbducedConditional,
    Forward,
}
#[derive(Clone, Debug, Serialize)]
pub struct Selection {
    pub family: Family,
    pub partial: Partial,
}
#[derive(Clone, Debug, Serialize)]
pub struct Step {
    pub index: usize,
    pub selection: Selection,
}
#[derive(Clone, Debug, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum WalkOutcome {
    Complete { term: Term },
    Stuck,
}
#[derive(Clone, Debug, Serialize)]
pub struct WalkReport {
    pub outcome: WalkOutcome,
    pub steps: Vec<Step>,
}
#[derive(Clone, Debug, Serialize)]
pub struct WalkSite {
    pub name: Name,
    pub function: Name,
    pub goal: Type,
    pub report: WalkReport,
    pub random_witness: u64,
}

#[derive(Clone, Copy)]
pub struct WalkOptions {
    pub max_depth: usize,
    pub eager: bool,
    pub both: bool,
    pub timeout_ms: u32,
}
impl Default for WalkOptions {
    fn default() -> Self {
        Self {
            max_depth: 5,
            eager: true,
            both: true,
            timeout_ms: 1000,
        }
    }
}

fn bind_grammar(
    ctx: &TypingContext,
    hint: &str,
    ty: &Type,
    fresh: &mut FreshCounter,
) -> (Name, TypingContext) {
    // Same grammar binder-level scope and printed-name collision
    // rule as bindings.GrammarScope.bind/open_abstraction.
    let bindings: Vec<_> = ctx
        .scope
        .entries()
        .into_iter()
        .filter(|b| {
            matches!(
                b.data(),
                BinderData::Variable(_)
                    | BinderData::Uninterpreted(_)
                    | BinderData::Reflected { .. }
                    | BinderData::Refinement(_)
            )
        })
        .map(|b| b.name().value())
        .collect();
    let mut name = Name::new(hint, fresh.fresh());
    while bindings.iter().any(|b| b.pretty() == name.pretty()) {
        let collision = format!("{}_{}_{}", hint, bindings.len(), fresh.fresh());
        name = Name::new(&collision, fresh.fresh());
    }
    let context = ctx.with_var(name.clone(), ty.clone());
    (name, context)
}

fn open_abstraction(
    ctx: &TypingContext,
    var_name: &Name,
    var_type: &Type,
    result: &Type,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
) -> Result<(Name, Type, TypingContext)> {
    let (name, context) = bind_grammar(ctx, var_name.pretty(), var_type, fresh);
    let body = substitution_in_type(
        result,
        &term(TermNode::Var { name: name.clone() }),
        var_name,
        fresh,
        registry,
    )
    .map_err(|e| format!("{e:?}"))?;
    Ok((name, body, context))
}

/// The original source initial_partial peels the full leading arrow
/// spine at depth zero. Retain the lexical scope and exact initial hole
/// across all retries, rather than charging the preopened binders depth.
pub struct WalkInitial {
    pub partial: Partial,
    scopes: HashMap<Name, TypingContext>,
}

impl WalkInitial {
    pub fn from_partial(partial: Partial) -> Self {
        Self {
            partial,
            scopes: HashMap::new(),
        }
    }

    pub fn snapshot(&self) -> Self {
        Self {
            partial: self.partial.clone(),
            scopes: self
                .scopes
                .iter()
                .map(|(name, context)| (name.clone(), context.snapshot()))
                .collect(),
        }
    }

    fn context_for<'a>(&'a self, root: &'a TypingContext, index: usize) -> &'a TypingContext {
        self.scopes
            .get(&self.partial.holes[index].hole.name)
            .unwrap_or(root)
    }

    fn accept_scoped(
        &mut self,
        index: usize,
        next: Partial,
        child_scope: Option<(Name, TypingContext)>,
        root: &TypingContext,
    ) {
        self.accept_scopes(index, next, child_scope.into_iter().collect(), root);
    }

    fn accept_scopes(
        &mut self,
        index: usize,
        next: Partial,
        child_scopes: Vec<(Name, TypingContext)>,
        root: &TypingContext,
    ) {
        let inherited = self.context_for(root, index).snapshot();
        self.scopes.remove(&self.partial.holes[index].hole.name);
        for child in &next.holes {
            if !self
                .partial
                .holes
                .iter()
                .any(|old| old.hole.name == child.hole.name)
            {
                let scope = child_scopes
                    .iter()
                    .find(|(name, _)| name == &child.hole.name)
                    .map(|(_, c)| c.snapshot())
                    .unwrap_or_else(|| inherited.snapshot());
                self.scopes.insert(child.hole.name.clone(), scope);
            }
        }
        self.partial = next;
    }
}

pub fn initial_partial(
    ctx: &TypingContext,
    target: &Type,
    logical: bool,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
) -> Result<WalkInitial> {
    let mut names = vec![];
    let mut context = ctx.snapshot();
    let mut goal = target.clone();
    while let TypeNode::Abstraction {
        var_name,
        var_type,
        result,
        ..
    } = &*goal.node
    {
        if names.len() >= 128 {
            return Err(WalkError::ResourceLimit);
        }
        let (name, next, opened) =
            open_abstraction(&context, var_name, var_type, result, fresh, registry)?;
        names.push(name);
        goal = next;
        context = opened;
    }
    let child_name = Name::new("tdsyn_hole", fresh.fresh());
    let mut hole = LiteralHole::new(child_name.clone(), goal);
    hole.refinement_domain = logical;
    let mut partial = Partial::leaf(hole);
    partial.expected_type = Some(target.clone());
    partial.holes[0].path = vec![Child::Body; names.len()];
    for var_name in names.into_iter().rev() {
        partial.term = term(TermNode::Abstraction {
            var_name,
            body: partial.term,
        });
    }
    let scopes = HashMap::from([(child_name, context)]);
    Ok(WalkInitial { partial, scopes })
}

/// Selection retains the changed lexical context until a random option is chosen.
type ScopedProduction = (Production, Family, Option<(Name, TypingContext)>);
struct ScopedSelection {
    selection: Selection,
    child_scope: Option<(Name, TypingContext)>,
}

pub struct LazyWalker {
    random: PythonRandom,
    cache: LibraryCache,
}
impl LazyWalker {
    pub fn new(seed: &BigInt) -> Result<Self> {
        Ok(Self {
            random: PythonRandom::new(seed)?,
            cache: LibraryCache::default(),
        })
    }

    /// Each source TDSyn synthesis clears its problem-local library cache,
    /// but the synthesizer's expansion RNG persists across independent sites.
    pub(crate) fn reset_problem_cache(&mut self) {
        self.cache = LibraryCache::default();
    }

    /// One actual source lazy expansion for a focal context. Its trace
    /// is not a resumable state when a lexical context changes; use
    /// sample for a walk which carries those scopes. Not a proof.
    #[allow(clippy::too_many_arguments)]
    pub fn first_expansion(
        &mut self,
        ctx: &TypingContext,
        partial: &Partial,
        index: usize,
        policy: &SkipPolicy,
        fresh: &mut FreshCounter,
        registry: &ConstructorRegistry,
        options: WalkOptions,
    ) -> Result<Option<Selection>> {
        let hole = partial
            .holes
            .get(index)
            .ok_or_else(|| unsupported("invalid hole index"))?;
        let deadline = Instant::now() + Duration::from_millis(options.timeout_ms.into());
        let mut walk = WalkStep {
            engine: self,
            ctx,
            root_ctx: ctx,
            child_scope: None,
            check: None,
            policy,
            fresh,
            registry,
            options,
            deadline,
        };
        walk.first(partial, hole)
    }

    /// Test seam for the actual resumable deterministic cursor. A prefix
    /// does not force any remaining sibling or consume a random draw.
    #[allow(clippy::too_many_arguments)]
    pub fn deterministic_prefix(
        &mut self,
        ctx: &TypingContext,
        state: &WalkInitial,
        index: usize,
        policy: &SkipPolicy,
        fresh: &mut FreshCounter,
        registry: &ConstructorRegistry,
        options: WalkOptions,
        limit: usize,
    ) -> Result<Vec<DemandObservation>> {
        if limit > 4096 {
            return Err(WalkError::ResourceLimit);
        }
        let hole = state
            .partial
            .holes
            .get(index)
            .ok_or_else(|| unsupported("invalid hole index"))?;
        let deadline = Instant::now() + Duration::from_millis(options.timeout_ms.into());
        let start = fresh.count().clone();
        let mut step = WalkStep {
            engine: self,
            ctx: state.context_for(ctx, index),
            root_ctx: ctx,
            child_scope: None,
            policy,
            fresh,
            registry,
            check: None,
            options,
            deadline,
        };
        let mut cursor = DeterministicCursor::default();
        let mut result = vec![];
        for _ in 0..limit {
            let Some(selected) = cursor.next(&mut step, &state.partial, hole)? else {
                break;
            };
            let partial = selected.selection.partial;
            result.push(DemandObservation {
                term: partial.term,
                depth: partial.depth,
                holes: partial.holes.len(),
                fresh_delta: (step.fresh.count() - &start).to_string(),
            });
        }
        Ok(result)
    }

    /// Non-consuming RNG checkpoint for deterministic process-boundary tests.
    pub fn random_witness(&self) -> u64 {
        self.random.clone().random().to_bits()
    }

    #[allow(clippy::too_many_arguments)]
    pub fn sample(
        &mut self,
        ctx: &TypingContext,
        initial: &Partial,
        policy: &SkipPolicy,
        fresh: &mut FreshCounter,
        registry: &ConstructorRegistry,
        options: WalkOptions,
    ) -> Result<WalkReport> {
        self.sample_mode(
            ctx, initial, policy, fresh, registry, options, None, None, None,
        )
    }

    /// The source eager random walk enumerates all backward and forward
    /// possibilities with pruning disabled, then makes one seeded choice.
    #[allow(clippy::too_many_arguments)]
    pub fn sample_eager(
        &mut self,
        ctx: &TypingContext,
        initial: &Partial,
        policy: &SkipPolicy,
        fresh: &mut FreshCounter,
        registry: &ConstructorRegistry,
        options: WalkOptions,
        prefer_closed: bool,
    ) -> Result<WalkReport> {
        self.sample_mode(
            ctx,
            initial,
            policy,
            fresh,
            registry,
            options,
            Some(prefer_closed),
            None,
            None,
        )
    }

    /// Resume a source-style preopened initial partial with either lazy
    /// exploration or ordered eager terminal preference.
    #[allow(clippy::too_many_arguments)]
    pub fn sample_initial(
        &mut self,
        ctx: &TypingContext,
        initial: &WalkInitial,
        policy: &SkipPolicy,
        fresh: &mut FreshCounter,
        registry: &ConstructorRegistry,
        options: WalkOptions,
        prefer_closed: Option<bool>,
    ) -> Result<WalkReport> {
        self.sample_mode(
            ctx,
            &initial.partial,
            policy,
            fresh,
            registry,
            options,
            prefer_closed,
            Some(&initial.scopes),
            None,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn sample_checked(
        &mut self,
        ctx: &TypingContext,
        initial: &WalkInitial,
        policy: &SkipPolicy,
        fresh: &mut FreshCounter,
        registry: &ConstructorRegistry,
        options: WalkOptions,
        prefer_closed: Option<bool>,
        check: &SketchCheck<'_>,
    ) -> Result<WalkReport> {
        self.sample_mode(
            ctx,
            &initial.partial,
            policy,
            fresh,
            registry,
            options,
            prefer_closed,
            Some(&initial.scopes),
            Some(check),
        )
    }

    /// Ordered, depth/ownership-filtered eager expansion list. No RNG draw.
    #[allow(clippy::too_many_arguments)]
    pub fn eager_expansions(
        &mut self,
        ctx: &TypingContext,
        partial: &Partial,
        index: usize,
        policy: &SkipPolicy,
        fresh: &mut FreshCounter,
        registry: &ConstructorRegistry,
        options: WalkOptions,
    ) -> Result<Vec<Selection>> {
        let hole = partial
            .holes
            .get(index)
            .ok_or_else(|| unsupported("invalid hole index"))?;
        let deadline = Instant::now() + Duration::from_millis(options.timeout_ms.into());
        let mut walk = WalkStep {
            engine: self,
            ctx,
            root_ctx: ctx,
            child_scope: None,
            check: None,
            policy,
            fresh,
            registry,
            options,
            deadline,
        };
        Ok(walk
            .all(partial, hole)?
            .into_iter()
            .map(|s| s.selection)
            .collect())
    }

    #[allow(clippy::too_many_arguments)]
    fn sample_mode(
        &mut self,
        ctx: &TypingContext,
        initial: &Partial,
        policy: &SkipPolicy,
        fresh: &mut FreshCounter,
        registry: &ConstructorRegistry,
        mut options: WalkOptions,
        prefer_closed: Option<bool>,
        initial_scopes: Option<&HashMap<Name, TypingContext>>,
        check: Option<&SketchCheck<'_>>,
    ) -> Result<WalkReport> {
        if prefer_closed.is_some() {
            options.eager = false;
        }
        if options.max_depth > 128 {
            return Err(WalkError::ResourceLimit);
        }
        let deadline = Instant::now() + Duration::from_millis(options.timeout_ms.into());
        let mut steps = vec![];
        let scopes = initial_scopes
            .into_iter()
            .flat_map(|m| m.iter())
            .map(|(name, ctx)| (name.clone(), ctx.snapshot()))
            .collect();
        let mut state = WalkInitial {
            partial: initial.clone(),
            scopes,
        };
        remaining_ms(deadline)?;
        if feasible(&state.partial, ctx, check)? {
            for _ in 0..options.max_depth * 2 {
                remaining_ms(deadline)?;
                if state.partial.holes.is_empty() {
                    return Ok(WalkReport {
                        outcome: WalkOutcome::Complete {
                            term: state.partial.term,
                        },
                        steps,
                    });
                }
                let model_ctx = state.context_for(ctx, 0);
                let solved = scoped_literal_completions(
                    model_ctx,
                    ctx,
                    &state.partial,
                    fresh,
                    registry,
                    remaining_ms(deadline)?,
                    check,
                )?;
                if !solved.is_empty() {
                    let i = self.random.randbelow(
                        u32::try_from(solved.len()).map_err(|_| WalkError::ResourceLimit)?,
                    )?;
                    return Ok(WalkReport {
                        outcome: WalkOutcome::Complete {
                            term: solved[i].clone(),
                        },
                        steps,
                    });
                }
                let index = self.random.randbelow(
                    u32::try_from(state.partial.holes.len())
                        .map_err(|_| WalkError::ResourceLimit)?,
                )?;
                let hole = &state.partial.holes[index];
                let selected_ctx = state.context_for(ctx, index);
                let mut walk = WalkStep {
                    engine: self,
                    ctx: selected_ctx,
                    root_ctx: ctx,
                    child_scope: None,
                    check,
                    policy,
                    fresh,
                    registry,
                    options,
                    deadline,
                };
                let chosen = if let Some(prefer_closed) = prefer_closed {
                    let mut choices = walk.all(&state.partial, hole)?;
                    if prefer_closed
                        && choices
                            .iter()
                            .any(|c| c.selection.partial.holes.len() < state.partial.holes.len())
                    {
                        choices.retain(|c| {
                            c.selection.partial.holes.len() < state.partial.holes.len()
                        });
                    }
                    if choices.is_empty() {
                        None
                    } else {
                        let i = walk.engine.random.randbelow(
                            u32::try_from(choices.len()).map_err(|_| WalkError::ResourceLimit)?,
                        )?;
                        let chosen = choices.swap_remove(i);
                        walk.child_scope = chosen.child_scope;
                        Some(chosen.selection)
                    }
                } else {
                    walk.first(&state.partial, hole)?
                };
                let Some(selection) = chosen else {
                    return Ok(WalkReport {
                        outcome: WalkOutcome::Stuck,
                        steps,
                    });
                };
                let new_scope = walk.child_scope.take();
                state.accept_scoped(index, selection.partial.clone(), new_scope, ctx);
                steps.push(Step { index, selection });
            }
            if state.partial.holes.is_empty() && feasible(&state.partial, ctx, check)? {
                return Ok(WalkReport {
                    outcome: WalkOutcome::Complete {
                        term: state.partial.term,
                    },
                    steps,
                });
            }
        }
        Ok(WalkReport {
            outcome: WalkOutcome::Stuck,
            steps,
        })
    }
}

/// Bounded source FIFO enumeration. A yield pauses at the actual
/// source yield point: literal models are emitted before expansion,
/// but never suppress the later expansion of that same partial.
#[derive(Clone, Copy, Debug, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum SearchEnd {
    Exhausted,
    ExpansionLimit,
    WorklistLimit,
    AttemptLimit,
    Budget,
}

#[derive(Clone, Copy)]
pub struct EnumerationOptions {
    pub max_depth: usize,
    pub max_expansions: Option<usize>,
    pub max_worklist: Option<usize>,
    pub budget: Option<Duration>,
    /// Native cancellation/resource guard, independent of source budget.
    pub timeout_ms: u32,
}

pub struct EnumerativeStream {
    worklist: VecDeque<WalkInitial>,
    pending: VecDeque<Term>,
    deferred: Option<WalkInitial>,
    yielded: Vec<Term>,
    expanded: usize,
    leaf_queries: usize,
    model_rows: usize,
    options: EnumerationOptions,
    deadline: Instant,
    budget_deadline: Option<Instant>,
    pub end: Option<SearchEnd>,
}

impl EnumerativeStream {
    pub fn new(
        ctx: &TypingContext,
        initial: WalkInitial,
        options: EnumerationOptions,
        check: Option<&SketchCheck<'_>>,
    ) -> Result<Self> {
        if options.max_depth > 128 {
            return Err(WalkError::ResourceLimit);
        }
        let allowed = feasible(&initial.partial, ctx, check)?;
        let now = Instant::now();
        let budget_deadline = options.budget.and_then(|budget| now.checked_add(budget));
        Ok(Self {
            worklist: if allowed {
                VecDeque::from([initial])
            } else {
                VecDeque::new()
            },
            pending: VecDeque::new(),
            deferred: None,
            yielded: vec![],
            expanded: 0,
            leaf_queries: 0,
            model_rows: 0,
            options,
            deadline: now + Duration::from_millis(options.timeout_ms.into()),
            budget_deadline,
            end: (!allowed).then_some(SearchEnd::Exhausted),
        })
    }

    pub fn expanded(&self) -> usize {
        self.expanded
    }
    pub fn leaf_queries(&self) -> usize {
        self.leaf_queries
    }
    pub fn model_rows(&self) -> usize {
        self.model_rows
    }

    #[allow(clippy::too_many_arguments)]
    pub fn next_candidate(
        &mut self,
        engine: &mut LazyWalker,
        ctx: &TypingContext,
        policy: &SkipPolicy,
        fresh: &mut FreshCounter,
        registry: &ConstructorRegistry,
        check: Option<&SketchCheck<'_>>,
    ) -> Result<Option<Term>> {
        while self.end.is_none() {
            remaining_ms(self.deadline)?;
            // A well-formed grammar term's source equality ignores source
            // locations (and annotation types). Never use Rust structural Eq.
            // Malformed constructor arities are not valid typed grammar goals.
            if let Some(term) = self.pending.pop_front() {
                if !self
                    .yielded
                    .iter()
                    .any(|previous| previous.source_eq(&term))
                {
                    self.yielded.push(term.clone());
                    return Ok(Some(term));
                }
                continue;
            }
            if let Some(state) = self.deferred.take() {
                if self
                    .options
                    .max_expansions
                    .is_some_and(|max| self.expanded >= max)
                {
                    self.end = Some(SearchEnd::ExpansionLimit);
                    break;
                }
                self.expanded += 1;
                let local = state.context_for(ctx, 0);
                let mut step = WalkStep {
                    engine,
                    ctx: local,
                    root_ctx: ctx,
                    child_scope: None,
                    policy,
                    fresh,
                    registry,
                    options: WalkOptions {
                        max_depth: self.options.max_depth,
                        eager: true,
                        both: true,
                        timeout_ms: remaining_ms(self.deadline)?,
                    },
                    deadline: self.deadline,
                    check,
                };
                let choices = step.all(&state.partial, &state.partial.holes[0])?;
                let mut incomplete = vec![];
                for choice in choices {
                    let mut next = state.snapshot();
                    next.accept_scoped(0, choice.selection.partial, choice.child_scope, ctx);
                    if next.partial.holes.is_empty() {
                        self.worklist.push_back(next);
                    } else {
                        incomplete.push(next);
                    }
                }
                self.worklist.extend(incomplete);
                if self
                    .options
                    .max_worklist
                    .is_some_and(|max| self.worklist.len() > max)
                {
                    self.end = Some(SearchEnd::WorklistLimit);
                }
                continue;
            }
            // Source checks the budget before popping, and intentionally
            // permits the first candidate when budget is exactly zero.
            if self
                .budget_deadline
                .is_some_and(|deadline| Instant::now() >= deadline)
                && (!self.yielded.is_empty() || self.options.budget.is_some_and(|b| !b.is_zero()))
            {
                self.end = Some(SearchEnd::Budget);
                break;
            }
            let Some(state) = self.worklist.pop_front() else {
                self.end = Some(SearchEnd::Exhausted);
                break;
            };
            if state.partial.holes.is_empty() {
                self.pending.push_back(state.partial.term);
                continue;
            }
            let local = state.context_for(ctx, 0);
            let solved = scoped_literal_completions(
                local,
                ctx,
                &state.partial,
                fresh,
                registry,
                remaining_ms(self.deadline)?,
                check,
            )?;
            self.leaf_queries += 1;
            self.model_rows += solved.len();
            self.pending.extend(solved);
            self.deferred = Some(state);
        }
        Ok(None)
    }
}

/// Bounded, resumable TDSyn input backend. Unlike ordinary enumeration,
/// children are completed immediately, and random failures are yielded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TdInputMode {
    Both,
    Backward,
    Random,
}

pub enum InputPull {
    Candidate(Option<Term>),
    End,
}

pub struct TdInputStream {
    mode: TdInputMode,
    options: EnumerationOptions,
    deadline: Instant,
    worklist: VecDeque<WalkInitial>,
    initial: Option<WalkInitial>,
    pending: VecDeque<Term>,
    deferred: Option<WalkInitial>,
    children: VecDeque<WalkInitial>,
    yielded: Vec<Term>,
    pops: usize,
    pub end: Option<SearchEnd>,
}

impl TdInputStream {
    pub fn new(
        ctx: &TypingContext,
        initial: WalkInitial,
        mode: TdInputMode,
        options: EnumerationOptions,
        check: Option<&SketchCheck<'_>>,
    ) -> Result<Self> {
        if options.max_depth > 128 {
            return Err(WalkError::ResourceLimit);
        }
        if options.budget.is_some() {
            return Err(unsupported(
                "TDSyn input streams take count bounds, not a synthesis budget",
            ));
        }
        let allowed = feasible(&initial.partial, ctx, check)?;
        let mut worklist = VecDeque::new();
        let initial = if !allowed {
            None
        } else if mode == TdInputMode::Random {
            Some(initial)
        } else {
            worklist.push_back(initial);
            None
        };
        Ok(Self {
            mode,
            options,
            deadline: Instant::now() + Duration::from_millis(options.timeout_ms.into()),
            worklist,
            initial,
            pending: VecDeque::new(),
            deferred: None,
            children: VecDeque::new(),
            yielded: vec![],
            pops: 0,
            end: (!allowed).then_some(SearchEnd::Exhausted),
        })
    }

    fn complete(
        &self,
        state: &WalkInitial,
        ctx: &TypingContext,
        fresh: &mut FreshCounter,
        registry: &ConstructorRegistry,
        check: Option<&SketchCheck<'_>>,
    ) -> Result<Vec<Term>> {
        if state.partial.holes.is_empty() {
            return Ok(vec![state.partial.term.clone()]);
        }
        scoped_literal_completions(
            state.context_for(ctx, 0),
            ctx,
            &state.partial,
            fresh,
            registry,
            remaining_ms(self.deadline)?,
            check,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn expand_children(
        &self,
        state: &WalkInitial,
        index: usize,
        engine: &mut LazyWalker,
        ctx: &TypingContext,
        policy: &SkipPolicy,
        fresh: &mut FreshCounter,
        registry: &ConstructorRegistry,
        check: Option<&SketchCheck<'_>>,
    ) -> Result<Vec<WalkInitial>> {
        let hole = &state.partial.holes[index];
        let mut step = WalkStep {
            engine,
            ctx: state.context_for(ctx, index),
            root_ctx: ctx,
            child_scope: None,
            policy,
            fresh,
            registry,
            check,
            options: WalkOptions {
                max_depth: self.options.max_depth,
                eager: true,
                both: self.mode != TdInputMode::Backward,
                timeout_ms: remaining_ms(self.deadline)?,
            },
            deadline: self.deadline,
        };
        let choices = step.all(&state.partial, hole)?;
        // _iteration==0 and _recursive_guidance==false for a newly
        // constructed input backend. A root bound eliminator still
        // triggers the five source ordering lanes.
        let mut ordered = Vec::with_capacity(choices.len());
        let mut guided = false;
        if state.partial.depth == 0 {
            for choice in &choices {
                let placed = term_at(&choice.selection.partial.term, &hole.path)?;
                if bound_eliminator(placed, &hole.hole.expected) {
                    guided = true;
                    break;
                }
            }
        }
        if guided {
            let mut lanes: [Vec<ScopedSelection>; 5] = std::array::from_fn(|_| vec![]);
            for choice in choices {
                let placed = term_at(&choice.selection.partial.term, &hole.path)?;
                let lane = if bound_eliminator(placed, &hole.hole.expected) {
                    0
                } else if is_eliminator(placed) {
                    4
                } else if get_holes(placed)
                    .map_err(|_| WalkError::ResourceLimit)?
                    .is_empty()
                {
                    if is_constructor(placed, registry) {
                        1
                    } else {
                        2
                    }
                } else {
                    3
                };
                lanes[lane].push(choice);
            }
            ordered.extend(lanes.into_iter().flatten());
        } else {
            ordered = choices;
        }
        Ok(ordered
            .into_iter()
            .map(|choice| {
                let mut next = state.snapshot();
                next.accept_scoped(index, choice.selection.partial, choice.child_scope, ctx);
                next
            })
            .collect())
    }

    #[allow(clippy::too_many_arguments)]
    pub fn next_candidate(
        &mut self,
        engine: &mut LazyWalker,
        ctx: &TypingContext,
        policy: &SkipPolicy,
        fresh: &mut FreshCounter,
        registry: &ConstructorRegistry,
        check: Option<&SketchCheck<'_>>,
    ) -> Result<InputPull> {
        if self.mode == TdInputMode::Random {
            if self.end.is_some() {
                return Ok(InputPull::End);
            }
            remaining_ms(self.deadline)?;
            if self
                .options
                .max_expansions
                .is_some_and(|max| self.pops >= max)
            {
                self.end = Some(SearchEnd::AttemptLimit);
                return Ok(InputPull::End);
            }
            self.pops += 1;
            let mut state = self
                .initial
                .as_ref()
                .expect("allowed random initial")
                .snapshot();
            state.partial.depth = 0;
            for _ in 0..self.options.max_depth * 2 {
                remaining_ms(self.deadline)?;
                if state.partial.holes.is_empty() {
                    break;
                }
                let solved = self.complete(&state, ctx, fresh, registry, check)?;
                if !solved.is_empty() {
                    let i = engine.random.randbelow(
                        u32::try_from(solved.len()).map_err(|_| WalkError::ResourceLimit)?,
                    )?;
                    return Ok(InputPull::Candidate(Some(solved[i].clone())));
                }
                let index = engine.random.randbelow(
                    u32::try_from(state.partial.holes.len())
                        .map_err(|_| WalkError::ResourceLimit)?,
                )?;
                let mut options = self
                    .expand_children(&state, index, engine, ctx, policy, fresh, registry, check)?;
                if options.is_empty() {
                    break;
                }
                let selected = engine.random.randbelow(
                    u32::try_from(options.len()).map_err(|_| WalkError::ResourceLimit)?,
                )?;
                state = options.swap_remove(selected);
            }
            let candidate =
                if state.partial.holes.is_empty() && feasible(&state.partial, ctx, check)? {
                    Some(state.partial.term)
                } else {
                    None
                };
            return Ok(InputPull::Candidate(candidate));
        }
        while self.end.is_none() {
            remaining_ms(self.deadline)?;
            if let Some(term) = self.pending.pop_front() {
                if !self.yielded.iter().any(|prev| prev.source_eq(&term)) {
                    self.yielded.push(term.clone());
                    return Ok(InputPull::Candidate(Some(term)));
                }
                continue;
            }
            if let Some(state) = self.children.pop_front() {
                let complete = self.complete(&state, ctx, fresh, registry, check)?;
                if !state.partial.holes.is_empty() && complete.is_empty() {
                    self.worklist.push_back(state);
                    if self
                        .options
                        .max_worklist
                        .is_some_and(|max| self.worklist.len() > max)
                    {
                        self.end = Some(SearchEnd::WorklistLimit);
                    }
                } else {
                    self.pending.extend(complete);
                }
                continue;
            }
            if let Some(state) = self.deferred.take() {
                let children =
                    self.expand_children(&state, 0, engine, ctx, policy, fresh, registry, check)?;
                self.children.extend(children);
                continue;
            }
            if self
                .options
                .max_expansions
                .is_some_and(|max| self.pops >= max)
            {
                self.end = Some(SearchEnd::ExpansionLimit);
                break;
            }
            let Some(state) = self.worklist.pop_front() else {
                self.end = Some(SearchEnd::Exhausted);
                break;
            };
            self.pops += 1;
            self.pending
                .extend(self.complete(&state, ctx, fresh, registry, check)?);
            if !state.partial.holes.is_empty() {
                self.deferred = Some(state);
            }
        }
        Ok(InputPull::End)
    }
}

/// Source ONE_STEP_ACTIONS. The public demonstrative action and the PBT
/// continuation use the same eager production list but different consumers.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum OneStepAction {
    Backward,
    BackwardAbs,
    BackwardLit,
    BackwardClose,
    BackwardApp,
    BackwardIf,
    ForwardClose,
    ForwardLetApp,
    ForwardLetIf,
    ForwardLetTapp,
    ForwardLetAbs,
    ForwardLetTabs,
}
impl OneStepAction {
    pub fn from_name(name: &str) -> Option<Self> {
        Some(match name {
            "backward" => Self::Backward,
            "backward_abs" => Self::BackwardAbs,
            "backward_lit" => Self::BackwardLit,
            "backward_close" => Self::BackwardClose,
            "backward_app" => Self::BackwardApp,
            "backward_if" => Self::BackwardIf,
            "forward_close" => Self::ForwardClose,
            "forward_let_app" => Self::ForwardLetApp,
            "forward_let_if" => Self::ForwardLetIf,
            "forward_let_tapp" => Self::ForwardLetTapp,
            "forward_let_abs" => Self::ForwardLetAbs,
            "forward_let_tabs" => Self::ForwardLetTabs,
            _ => return None,
        })
    }
}
type NamedProduction = (Production, Vec<(Name, TypingContext)>);
fn printable_binding(name: &str) -> bool {
    crate::vcs::source_identifier(name)
        || matches!(
            name,
            "*" | "/"
                | "%"
                | "*."
                | "/."
                | "%."
                | "+"
                | "-"
                | "+."
                | "-."
                | "<"
                | "<="
                | ">"
                | ">="
                | "=="
                | "!="
                | "&&"
                | "||"
        )
}

#[allow(clippy::too_many_arguments)]
fn prepare_named(
    engine: &mut LazyWalker,
    ctx: &TypingContext,
    target: &Type,
    policy: &SkipPolicy,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    action: OneStepAction,
    deadline: Instant,
) -> Result<(WalkInitial, Vec<NamedProduction>)> {
    let initial = if action == OneStepAction::BackwardAbs {
        WalkInitial::from_partial(Partial::leaf(LiteralHole::new(
            Name::new("tdsyn_hole", fresh.fresh()),
            target.clone(),
        )))
    } else {
        initial_partial(ctx, target, false, fresh, registry)?
    };
    let hole = &initial.partial.holes[0];
    let mut step = WalkStep {
        engine,
        ctx: initial.context_for(ctx, 0),
        root_ctx: ctx,
        child_scope: None,
        policy,
        fresh,
        registry,
        check: None,
        options: WalkOptions {
            eager: true,
            both: true,
            max_depth: 128,
            timeout_ms: remaining_ms(deadline)?,
        },
        deadline,
    };
    let productions = step.named_productions(hole, action)?;
    Ok((initial, productions))
}

/// The demonstrative source one-step backend returns a complete validated
/// term, the first feasible partial with readable named goals, or no
/// candidate. It never searches the newly introduced subgoals.
#[derive(Debug, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum OneStepOutcome {
    Complete { term: Term },
    Partial { term: Term },
    NoCandidate,
}
#[derive(Debug, Serialize)]
pub struct OneStepSite {
    pub name: Name,
    pub function: Name,
    pub goal: Type,
    pub outcome: OneStepOutcome,
}
pub type CandidateCheck<'a> =
    dyn FnMut(&Term, &mut FreshCounter, &ConstructorRegistry, u32) -> Result<bool> + 'a;

#[allow(clippy::too_many_arguments)]
pub fn one_step_action(
    engine: &mut LazyWalker,
    ctx: &TypingContext,
    target: &Type,
    policy: &SkipPolicy,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    action: OneStepAction,
    timeout_ms: u32,
    check: Option<&SketchCheck<'_>>,
    validate: &mut CandidateCheck<'_>,
) -> Result<OneStepOutcome> {
    let deadline = Instant::now() + Duration::from_millis(timeout_ms.into());
    let (initial, productions) = prepare_named(
        engine, ctx, target, policy, fresh, registry, action, deadline,
    )?;
    let hole = &initial.partial.holes[0].hole.name;
    let mut first_partial = None;
    for (production, _) in productions {
        remaining_ms(deadline)?;
        let result = substitute_holes_map(
            &initial.partial.term,
            &HashMap::from([(hole.clone(), production.replacement)]),
        )?;
        let partial = Partial {
            term: result.clone(),
            holes: production.children,
            depth: 0,
            constraints: vec![],
            expected_type: Some(target.clone()),
        };
        if !feasible(&partial, ctx, check)? {
            continue;
        }
        if partial.holes.is_empty() {
            match validate(&result, fresh, registry, remaining_ms(deadline)?) {
                Ok(true) => return Ok(OneStepOutcome::Complete { term: result }),
                Ok(false) | Err(WalkError::Unsupported { .. }) => {}
                Err(error) => return Err(error),
            }
        } else if first_partial.is_none() {
            first_partial = Some(result);
        }
    }
    if let Some(mut term) = first_partial {
        for (i, name) in get_holes(&term)
            .map_err(|_| WalkError::ResourceLimit)?
            .into_iter()
            .enumerate()
        {
            let replacement = Term::new(
                TermNode::Hole {
                    name: Name::new(&format!("{}_goal_{}", policy.target.pretty(), i + 1), 0),
                },
                Location::Synthesized {
                    reason: "tdsyn".into(),
                },
            );
            term = substitute_holes_map(&term, &HashMap::from([(name, replacement)]))?;
        }
        Ok(OneStepOutcome::Partial { term })
    } else {
        Ok(OneStepOutcome::NoCandidate)
    }
}

pub struct OneStepInputStream {
    initial: WalkInitial,
    productions: VecDeque<NamedProduction>,
    continuation: Option<TdInputStream>,
    options: EnumerationOptions,
    deadline: Instant,
    pub end: Option<SearchEnd>,
}
impl OneStepInputStream {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        engine: &mut LazyWalker,
        ctx: &TypingContext,
        target: &Type,
        policy: &SkipPolicy,
        fresh: &mut FreshCounter,
        registry: &ConstructorRegistry,
        action: OneStepAction,
        options: EnumerationOptions,
    ) -> Result<Self> {
        if options.max_depth > 128 {
            return Err(WalkError::ResourceLimit);
        }
        if options.budget.is_some() {
            return Err(unsupported("one-step input streams use count bounds"));
        }
        let deadline = Instant::now() + Duration::from_millis(options.timeout_ms.into());
        let (initial, productions) = prepare_named(
            engine, ctx, target, policy, fresh, registry, action, deadline,
        )?;
        Ok(Self {
            initial,
            productions: productions.into(),
            continuation: None,
            options,
            deadline,
            end: None,
        })
    }

    #[allow(clippy::too_many_arguments)]
    pub fn next_candidate(
        &mut self,
        engine: &mut LazyWalker,
        ctx: &TypingContext,
        policy: &SkipPolicy,
        fresh: &mut FreshCounter,
        registry: &ConstructorRegistry,
        check: Option<&SketchCheck<'_>>,
    ) -> Result<InputPull> {
        while self.end.is_none() {
            remaining_ms(self.deadline)?;
            if let Some(stream) = &mut self.continuation {
                match stream.next_candidate(engine, ctx, policy, fresh, registry, check)? {
                    InputPull::End => self.continuation = None,
                    pull => return Ok(pull),
                }
                continue;
            }
            let Some((p, scopes)) = self.productions.pop_front() else {
                self.end = Some(SearchEnd::Exhausted);
                break;
            };
            // Source expands a sibling only after the previous continuation
            // ends; the initial production list itself was eager.
            let hole = &self.initial.partial.holes[0];
            let next = expand(
                self.initial.context_for(ctx, 0),
                &self.initial.partial,
                hole,
                &p.replacement,
                &p.children,
                usize::from(!p.children.is_empty()),
                fresh,
                registry,
            )?;
            let mut state = self.initial.snapshot();
            state.accept_scopes(0, next, scopes, ctx);
            self.continuation = Some(TdInputStream::new(
                ctx,
                state,
                TdInputMode::Both,
                EnumerationOptions {
                    timeout_ms: remaining_ms(self.deadline)?,
                    ..self.options
                },
                check,
            )?);
        }
        Ok(InputPull::End)
    }
}

/// Full eager TDSyn synthesis is independent from the count-bounded
/// input stream. Fair scheduling uses shared ticket identity across
/// ordinary FIFO and deepest-constructor-first lanes.
use crate::synthesis_assessment::{
    AssessmentOutcome, AssessmentReport, AssessmentState, Fitness, Validator,
};

#[derive(Clone, Copy)]
pub struct FullSearchOptions {
    /// Source wall-budget; not a candidate or depth cap.
    pub budget: Duration,
    /// Separate native hard cancellation/resource guard.
    pub timeout_ms: u32,
    pub both: bool,
    pub recursive_guidance: bool,
}

#[derive(Default, Debug, Serialize)]
pub struct FairStats {
    pub iterations: usize,
    pub random_attempts: usize,
    pub pops: usize,
    pub guided_pops: usize,
    pub duplicate_tickets: usize,
    pub suspended: usize,
    pub smt_attempts: usize,
}
#[derive(Debug, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum FullSearchEnd {
    Accepted,
    Budget,
}

#[derive(Debug, Serialize)]
pub struct FullSearchReport {
    pub report: AssessmentReport,
    pub end: FullSearchEnd,
    pub stats: FairStats,
    pub random_witness: u64,
    pub walk_random_witness: Option<u64>,
}
struct GuidedTicket {
    depth: usize,
    ticket: usize,
    state: Rc<WalkInitial>,
}
impl PartialEq for GuidedTicket {
    fn eq(&self, rhs: &Self) -> bool {
        self.depth == rhs.depth && self.ticket == rhs.ticket
    }
}
impl Eq for GuidedTicket {}
impl PartialOrd for GuidedTicket {
    fn partial_cmp(&self, rhs: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(rhs))
    }
}
impl Ord for GuidedTicket {
    fn cmp(&self, rhs: &Self) -> std::cmp::Ordering {
        self.depth
            .cmp(&rhs.depth)
            .then_with(|| rhs.ticket.cmp(&self.ticket))
    }
}
enum FairChildren {
    Eager(VecDeque<WalkInitial>),
    Lazy(Box<DeterministicCursor>),
}
impl FairChildren {
    fn empty() -> Self {
        Self::Eager(VecDeque::new())
    }
    fn push_front(&mut self, child: WalkInitial) {
        match self {
            Self::Eager(children) => children.push_front(child),
            Self::Lazy(_) => unreachable!("only eager siblings are suspended"),
        }
    }
}
struct PendingChildren {
    state: Rc<WalkInitial>,
    index: usize,
    children: FairChildren,
}
enum FairWork {
    Partial(Rc<WalkInitial>),
    Pending(PendingChildren),
}
fn is_leaf(hole: &TypedHole) -> bool {
    !hole.hole.refinement_domain && scalar(&hole.hole.expected)
}
fn is_arrow(mut ty: &Type) -> bool {
    while let TypeNode::Refined { base, .. } = &*ty.node {
        ty = base;
    }
    matches!(&*ty.node, TypeNode::Abstraction { .. })
}
fn full_selected_hole(partial: &Partial) -> usize {
    let mut last = None;
    for (index, hole) in partial.holes.iter().enumerate() {
        if !is_leaf(hole) {
            if is_arrow(&hole.hole.expected) {
                return index;
            }
            last = Some(index);
        }
    }
    last.unwrap_or(0)
}

struct FullSearchRun<'a> {
    engine: &'a mut LazyWalker,
    ctx: &'a TypingContext,
    policy: &'a SkipPolicy,
    fresh: &'a mut FreshCounter,
    registry: &'a ConstructorRegistry,
    check: Option<&'a SketchCheck<'a>>,
    validate: &'a mut Validator<'a>,
    evaluate: &'a mut Fitness<'a>,
    assessments: AssessmentState,
    events: Vec<AssessmentOutcome>,
    stats: FairStats,
    options: FullSearchOptions,
    source_deadline: Instant,
    hard_deadline: Instant,
}
impl FullSearchRun<'_> {
    fn deadline(&self) -> Instant {
        self.source_deadline.min(self.hard_deadline)
    }
    fn budget_ended(&self) -> Result<bool> {
        let now = Instant::now();
        if now >= self.hard_deadline {
            return Err(WalkError::Timeout);
        }
        Ok(now >= self.source_deadline)
    }
    fn assess(&mut self, partial: &Partial) -> Result<bool> {
        if self.events.len() >= 100_000 {
            return Err(WalkError::ResourceLimit);
        }
        let event = self.assessments.assess(
            partial,
            self.ctx,
            self.fresh,
            self.registry,
            self.check,
            self.validate,
            self.evaluate,
        )?;
        let accepted = matches!(event, AssessmentOutcome::Accepted { .. });
        self.events.push(event);
        Ok(accepted)
    }
    fn assess_models(&mut self, state: &WalkInitial) -> Result<bool> {
        if state.partial.holes.is_empty() || state.partial.holes.iter().any(|h| !is_leaf(h)) {
            return Ok(false);
        }
        self.stats.smt_attempts += 1;
        let holes = state
            .partial
            .holes
            .iter()
            .map(|h| h.hole.clone())
            .collect::<Vec<_>>();
        let rows = match literal_models::solve_literals(
            state.context_for(self.ctx, 0),
            &holes,
            5,
            self.fresh,
            self.registry,
            remaining_ms(self.deadline())?,
        ) {
            Ok(rows) => rows,
            Err(e) if e.contains("resource limit") || e.contains("ResourceLimit") => {
                return Err(WalkError::ResourceLimit);
            }
            Err(_) => vec![],
        };
        for row in rows {
            if self.budget_ended()? {
                return Ok(false);
            }
            let next = Partial {
                term: substitute_holes_map(&state.partial.term, &row.into_iter().collect())?,
                holes: vec![],
                ..state.partial.clone()
            };
            // Source _try_complete owns QTT and typed dedup for every
            // model row, including a rejected model. Do not prefilter.
            if self.assess(&next)? {
                return Ok(true);
            }
        }
        Ok(false)
    }
    fn expand(
        &mut self,
        state: &WalkInitial,
        index: usize,
        shuffle: bool,
    ) -> Result<VecDeque<WalkInitial>> {
        let deadline = self.deadline();
        let hole = &state.partial.holes[index];
        let mut step = WalkStep {
            engine: self.engine,
            ctx: state.context_for(self.ctx, index),
            root_ctx: self.ctx,
            child_scope: None,
            policy: self.policy,
            fresh: self.fresh,
            registry: self.registry,
            check: self.check,
            options: WalkOptions {
                max_depth: usize::MAX,
                eager: true,
                both: self.options.both,
                timeout_ms: remaining_ms(deadline)?,
            },
            deadline,
        };
        let mut choices = step.all(&state.partial, hole)?;
        let mut guided = self.options.recursive_guidance;
        if state.partial.depth == 0 && !guided {
            for choice in &choices {
                if bound_eliminator(
                    term_at(&choice.selection.partial.term, &hole.path)?,
                    &hole.hole.expected,
                ) {
                    guided = true;
                    break;
                }
            }
        }
        if guided {
            let mut lanes: [Vec<ScopedSelection>; 5] = std::array::from_fn(|_| vec![]);
            for choice in choices {
                let placed = term_at(&choice.selection.partial.term, &hole.path)?;
                let lane =
                    if state.partial.depth == 0 && bound_eliminator(placed, &hole.hole.expected) {
                        0
                    } else if is_eliminator(placed) {
                        4
                    } else if get_holes(placed)
                        .map_err(|_| WalkError::ResourceLimit)?
                        .is_empty()
                    {
                        if is_constructor(placed, self.registry) {
                            1
                        } else {
                            2
                        }
                    } else {
                        3
                    };
                lanes[lane].push(choice);
            }
            // Source iteration is incremented before the first full pass;
            // guided, fold and value lanes retain source order.
            if shuffle {
                step.engine.random.shuffle(&mut lanes[3])?;
                step.engine.random.shuffle(&mut lanes[4])?;
            }
            choices = lanes.into_iter().flatten().collect();
        } else if shuffle {
            step.engine.random.shuffle(&mut choices)?;
        }
        Ok(choices
            .into_iter()
            .map(|choice| {
                let mut next = state.snapshot();
                next.accept_scoped(
                    index,
                    choice.selection.partial,
                    choice.child_scope,
                    self.ctx,
                );
                next
            })
            .collect())
    }

    fn demand(
        &mut self,
        children: &mut FairChildren,
        state: &WalkInitial,
        index: usize,
    ) -> Result<Option<WalkInitial>> {
        match children {
            FairChildren::Eager(children) => Ok(children.pop_front()),
            FairChildren::Lazy(cursor) => {
                let deadline = self.deadline();
                let mut step = WalkStep {
                    engine: self.engine,
                    ctx: state.context_for(self.ctx, index),
                    root_ctx: self.ctx,
                    child_scope: None,
                    policy: self.policy,
                    fresh: self.fresh,
                    registry: self.registry,
                    check: self.check,
                    options: WalkOptions {
                        max_depth: usize::MAX,
                        eager: true,
                        both: self.options.both,
                        timeout_ms: remaining_ms(deadline)?,
                    },
                    deadline,
                };
                let selected =
                    cursor.next(&mut step, &state.partial, &state.partial.holes[index])?;
                Ok(selected.map(|choice| {
                    let mut next = state.snapshot();
                    next.accept_scoped(
                        index,
                        choice.selection.partial,
                        choice.child_scope,
                        self.ctx,
                    );
                    next
                }))
            }
        }
    }

    fn pass(&mut self, initial: &WalkInitial, lazy: bool) -> Result<SearchEnd> {
        self.stats.iterations += 1;
        let mut next_ticket = 1usize;
        let mut ticket = || -> Result<usize> {
            // Hard resource guard, not a source search/solution bound.
            if next_ticket >= 100_000 {
                return Err(WalkError::ResourceLimit);
            }
            let id = next_ticket;
            next_ticket += 1;
            Ok(id)
        };
        let mut worklist =
            VecDeque::from([(0, FairWork::Partial(Rc::new(initial.snapshot())), true)]);
        let mut constructors = BinaryHeap::<GuidedTicket>::new();
        let mut suspended = VecDeque::<(usize, PendingChildren)>::new();
        let mut visited = HashSet::new();
        let mut guided_turn = false;
        while !worklist.is_empty() || !constructors.is_empty() || !suspended.is_empty() {
            if self.budget_ended()? {
                return Ok(SearchEnd::Budget);
            }
            if worklist.is_empty() && constructors.is_empty() {
                let (t, pending) = suspended.pop_front().expect("pending sibling");
                worklist.push_back((t, FairWork::Pending(pending), false));
                continue;
            }
            let (id, work, constructive) =
                if !constructors.is_empty() && (guided_turn || worklist.is_empty()) {
                    let next = constructors.pop().expect("guided ticket");
                    self.stats.guided_pops += 1;
                    (next.ticket, FairWork::Partial(next.state), true)
                } else {
                    worklist.pop_front().expect("ordinary ticket")
                };
            guided_turn = !guided_turn;
            self.stats.pops += 1;
            if !visited.insert(id) {
                self.stats.duplicate_tickets += 1;
                continue;
            }
            let (state, index, mut children) = match work {
                FairWork::Pending(p) => (p.state, p.index, p.children),
                FairWork::Partial(state) => {
                    if state.partial.holes.is_empty() {
                        if self.assess(&state.partial)? {
                            return Ok(SearchEnd::Exhausted);
                        }
                        continue;
                    }
                    if self.assess_models(&state)? {
                        return Ok(SearchEnd::Exhausted);
                    }
                    if self.budget_ended()? {
                        return Ok(SearchEnd::Budget);
                    }
                    let index = full_selected_hole(&state.partial);
                    let children = if lazy {
                        FairChildren::Lazy(Box::default())
                    } else {
                        FairChildren::Eager(self.expand(&state, index, true)?)
                    };
                    (state, index, children)
                }
            };
            let hole = &state.partial.holes[index];
            let mut saw_value = false;
            while let Some(child) = self.demand(&mut children, &state, index)? {
                if self.budget_ended()? {
                    return Ok(SearchEnd::Budget);
                }
                if lazy {
                    // The pending ordinary turn is enqueued before any assessment
                    // or guided child, exactly at the source generator yield.
                    worklist.push_back((
                        ticket()?,
                        FairWork::Pending(PendingChildren {
                            state: state.clone(),
                            index,
                            children: std::mem::replace(&mut children, FairChildren::empty()),
                        }),
                        constructive,
                    ));
                }
                if child.partial.holes.is_empty() {
                    saw_value = true;
                    if self.assess(&child.partial)? {
                        return Ok(SearchEnd::Exhausted);
                    }
                    if lazy {
                        break;
                    }
                    continue;
                }
                if self.assess_models(&child)? {
                    return Ok(SearchEnd::Exhausted);
                }
                let placed = term_at(&child.partial.term, &hole.path)?;
                let opens = !get_holes(placed)
                    .map_err(|_| WalkError::ResourceLimit)?
                    .is_empty();
                let guide = state.partial.depth == 0
                    && has_refinement(&hole.hole.expected)
                    && bound_eliminator(placed, &hole.hole.expected);
                if self.options.recursive_guidance
                    && !lazy
                    && !guide
                    && state.partial.depth > 0
                    && saw_value
                    && opens
                {
                    children.push_front(child);
                    suspended.push_back((
                        ticket()?,
                        PendingChildren {
                            state: state.clone(),
                            index,
                            children,
                        },
                    ));
                    self.stats.suspended += 1;
                    break;
                }
                if !opens {
                    saw_value = true;
                }
                let follows = constructive && (is_constructor(placed, self.registry) || guide);
                if guide && !lazy {
                    suspended.push_back((
                        ticket()?,
                        PendingChildren {
                            state: state.clone(),
                            index,
                            children: std::mem::replace(&mut children, FairChildren::empty()),
                        },
                    ));
                    self.stats.suspended += 1;
                }
                let id = ticket()?;
                let child = Rc::new(child);
                worklist.push_back((id, FairWork::Partial(child.clone()), follows));
                if follows {
                    constructors.push(GuidedTicket {
                        depth: child.partial.depth,
                        ticket: id,
                        state: child,
                    });
                }
                if lazy || guide {
                    break;
                }
            }
        }
        Ok(SearchEnd::Exhausted)
    }

    fn select_lazy(
        &mut self,
        state: &WalkInitial,
        index: usize,
        rng: &mut PythonRandom,
    ) -> Result<Option<WalkInitial>> {
        let deadline = self.deadline();
        let hole = &state.partial.holes[index];
        // Source _walk_expansions consumes the local walk RNG, not the
        // synthesizer's separate expansion-order random state.
        std::mem::swap(&mut self.engine.random, rng);
        let result = (|| -> Result<_> {
            let mut step = WalkStep {
                engine: self.engine,
                ctx: state.context_for(self.ctx, index),
                root_ctx: self.ctx,
                child_scope: None,
                policy: self.policy,
                fresh: self.fresh,
                registry: self.registry,
                check: self.check,
                options: WalkOptions {
                    max_depth: usize::MAX,
                    eager: true,
                    both: self.options.both,
                    timeout_ms: remaining_ms(deadline)?,
                },
                deadline,
            };
            let selected = step.first(&state.partial, hole)?;
            Ok(selected.map(|choice| {
                let mut next = state.snapshot();
                next.accept_scoped(index, choice.partial, step.child_scope, self.ctx);
                next
            }))
        })();
        std::mem::swap(&mut self.engine.random, rng);
        result
    }

    fn random_pass(
        &mut self,
        initial: &WalkInitial,
        rng: &mut PythonRandom,
        lazy: bool,
    ) -> Result<bool> {
        while !self.budget_ended()? {
            self.stats.random_attempts += 1;
            if self.stats.random_attempts > 100_000 {
                return Err(WalkError::ResourceLimit);
            }
            let mut partial = initial.snapshot();
            let mut steps = 0usize;
            while !partial.partial.holes.is_empty() {
                if self.budget_ended()? {
                    break;
                }
                if self.assess_models(&partial)? {
                    return Ok(true);
                }
                let structural = partial
                    .partial
                    .holes
                    .iter()
                    .enumerate()
                    .filter_map(|(i, h)| (!is_leaf(h)).then_some(i))
                    .collect::<Vec<_>>();
                let choices = if structural.is_empty() {
                    (0..partial.partial.holes.len()).collect::<Vec<_>>()
                } else {
                    structural
                };
                let index = choices[rng.randbelow(
                    u32::try_from(choices.len()).map_err(|_| WalkError::ResourceLimit)?,
                )?];
                if lazy {
                    let selected = self.select_lazy(&partial, index, rng)?;
                    let Some(selected) = selected else {
                        break;
                    };
                    if !self.budget_ended()?
                        && (self.assess(&selected.partial)? || self.assess_models(&selected)?)
                    {
                        return Ok(true);
                    }
                    if selected.partial.holes.is_empty()
                        || (steps > 0 && rng.random() < 1.0 / (steps as f64 + 2.0))
                    {
                        break;
                    }
                    partial = selected;
                    steps += 1;
                    continue;
                }
                // The full random backend never increments _iteration;
                // it enumerates all eager choices before choosing a walk.
                let candidates = self.expand(&partial, index, false)?;
                if candidates.is_empty() {
                    break;
                }
                for candidate in &candidates {
                    if self.budget_ended()? {
                        break;
                    }
                    if self.assess(&candidate.partial)? || self.assess_models(candidate)? {
                        return Ok(true);
                    }
                }
                if steps > 0 && rng.random() < 1.0 / (steps as f64 + 2.0) {
                    break;
                }
                let hole = &partial.partial.holes[index];
                let mut constructors = vec![];
                for (i, candidate) in candidates.iter().enumerate() {
                    if is_constructor(term_at(&candidate.partial.term, &hole.path)?, self.registry)
                    {
                        constructors.push(i);
                    }
                }
                let choices = if !constructors.is_empty() && rng.random() < 0.9 {
                    constructors
                } else {
                    (0..candidates.len()).collect()
                };
                let selected = choices[rng.randbelow(
                    u32::try_from(choices.len()).map_err(|_| WalkError::ResourceLimit)?,
                )?];
                partial = candidates
                    .into_iter()
                    .nth(selected)
                    .expect("selected candidate");
                steps += 1;
            }
            if partial.partial.holes.is_empty() && self.assess(&partial.partial)? {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

/// Actual source full enumerative loop (eager or lazy): restart an exhausted fair pass with
/// original partial and retained typed assessments/RNG until source budget
/// expires, or first validated no-objective candidate succeeds.
#[allow(clippy::too_many_arguments)]
pub fn full_enumerative_search<'a>(
    engine: &'a mut LazyWalker,
    ctx: &'a TypingContext,
    initial: &WalkInitial,
    policy: &'a SkipPolicy,
    fresh: &'a mut FreshCounter,
    registry: &'a ConstructorRegistry,
    options: FullSearchOptions,
    seed: &BigInt,
    lazy: bool,
    has_goals: bool,
    minimize: Vec<bool>,
    capacity: Option<usize>,
    check: Option<&'a SketchCheck<'a>>,
    validate: &'a mut Validator<'a>,
    evaluate: &'a mut Fitness<'a>,
) -> Result<FullSearchReport> {
    let now = Instant::now();
    let mut run = FullSearchRun {
        engine,
        ctx,
        policy,
        fresh,
        registry,
        check,
        validate,
        evaluate,
        assessments: AssessmentState::new(has_goals, minimize, capacity, options.timeout_ms)?,
        events: vec![],
        stats: FairStats::default(),
        options,
        source_deadline: now
            .checked_add(options.budget)
            .ok_or(WalkError::ResourceLimit)?,
        hard_deadline: now + Duration::from_millis(options.timeout_ms.into()),
    };
    let mut end = FullSearchEnd::Budget;
    while !run.budget_ended()? {
        if run.stats.iterations >= 100_000 {
            return Err(WalkError::ResourceLimit);
        }
        match run.pass(initial, lazy) {
            Ok(SearchEnd::Budget) => break,
            Ok(_) => {}
            Err(WalkError::Timeout) if run.budget_ended()? => break,
            Err(error) => return Err(error),
        }
        if matches!(run.events.last(), Some(AssessmentOutcome::Accepted { .. })) {
            end = FullSearchEnd::Accepted;
            break;
        }
    }
    let report = run.assessments.finish(run.events, seed)?;
    Ok(FullSearchReport {
        report,
        end,
        stats: run.stats,
        random_witness: run.engine.random_witness(),
        walk_random_witness: None,
    })
}

/// Full source random walk (eager or lazy) has no input-search depth or
/// attempt cutoff and keeps the separate CPython walk random stream.
#[allow(clippy::too_many_arguments)]
pub fn full_random_search<'a>(
    engine: &'a mut LazyWalker,
    ctx: &'a TypingContext,
    initial: &WalkInitial,
    policy: &'a SkipPolicy,
    fresh: &'a mut FreshCounter,
    registry: &'a ConstructorRegistry,
    options: FullSearchOptions,
    seed: &BigInt,
    lazy: bool,
    has_goals: bool,
    minimize: Vec<bool>,
    capacity: Option<usize>,
    check: Option<&'a SketchCheck<'a>>,
    validate: &'a mut Validator<'a>,
    evaluate: &'a mut Fitness<'a>,
) -> Result<FullSearchReport> {
    let now = Instant::now();
    let mut run = FullSearchRun {
        engine,
        ctx,
        policy,
        fresh,
        registry,
        check,
        validate,
        evaluate,
        assessments: AssessmentState::new(has_goals, minimize, capacity, options.timeout_ms)?,
        events: vec![],
        stats: FairStats::default(),
        options,
        source_deadline: now
            .checked_add(options.budget)
            .ok_or(WalkError::ResourceLimit)?,
        hard_deadline: now + Duration::from_millis(options.timeout_ms.into()),
    };
    let mut rng = PythonRandom::new(seed)?;
    let accepted = match run.random_pass(initial, &mut rng, lazy) {
        Ok(accepted) => accepted,
        Err(WalkError::Timeout) if run.budget_ended()? => false,
        Err(error) => return Err(error),
    };
    let report = run.assessments.finish(run.events, seed)?;
    Ok(FullSearchReport {
        report,
        end: if accepted {
            FullSearchEnd::Accepted
        } else {
            FullSearchEnd::Budget
        },
        stats: run.stats,
        random_witness: run.engine.random_witness(),
        walk_random_witness: Some(rng.clone().random().to_bits()),
    })
}

fn bound_eliminator(mut term: &Term, goal: &Type) -> bool {
    let mut first = None;
    while let TermNode::Application { fun, arg } = &*term.node {
        first = Some(arg);
        term = fun;
    }
    first.is_some_and(
        |arg| matches!(&*arg.node, TermNode::Var { name } if goal.free_term_vars().contains(name)),
    ) && is_eliminator(term)
}

/// Source random_search.iter_random_candidates: each attempt reuses the
/// unchanged initialized state and advances the same Python RNG stream.
pub struct RandomStream {
    initial: WalkInitial,
    options: WalkOptions,
    max_attempts: Option<usize>,
    attempted: usize,
    deadline: Instant,
    budget_deadline: Option<Instant>,
    pub end: Option<SearchEnd>,
}
impl RandomStream {
    pub fn new(initial: WalkInitial, options: WalkOptions, max_attempts: Option<usize>) -> Self {
        Self::with_budget(initial, options, max_attempts, None)
    }

    pub fn with_budget(
        initial: WalkInitial,
        options: WalkOptions,
        max_attempts: Option<usize>,
        budget: Option<Duration>,
    ) -> Self {
        let now = Instant::now();
        Self {
            initial,
            options,
            max_attempts,
            attempted: 0,
            deadline: now + Duration::from_millis(options.timeout_ms.into()),
            budget_deadline: budget.and_then(|b| now.checked_add(b)),
            end: None,
        }
    }

    pub fn attempted(&self) -> usize {
        self.attempted
    }

    #[allow(clippy::too_many_arguments)]
    pub fn next_candidate(
        &mut self,
        engine: &mut LazyWalker,
        ctx: &TypingContext,
        policy: &SkipPolicy,
        fresh: &mut FreshCounter,
        registry: &ConstructorRegistry,
        check: Option<&SketchCheck<'_>>,
    ) -> Result<Option<Term>> {
        if self.attempted == 0 && !feasible(&self.initial.partial, ctx, check)? {
            self.end = Some(SearchEnd::Exhausted);
        }
        while self.end.is_none() {
            if self.budget_deadline.is_some_and(|d| Instant::now() >= d) {
                self.end = Some(SearchEnd::Budget);
                break;
            }
            if self.max_attempts.is_some_and(|max| self.attempted >= max) {
                self.end = Some(SearchEnd::AttemptLimit);
                break;
            }
            let options = WalkOptions {
                timeout_ms: remaining_ms(self.deadline)?,
                ..self.options
            };
            self.attempted += 1;
            let report = engine.sample_mode(
                ctx,
                &self.initial.partial,
                policy,
                fresh,
                registry,
                options,
                Some(true),
                Some(&self.initial.scopes),
                check,
            )?;
            if let WalkOutcome::Complete { term } = report.outcome {
                return Ok(Some(term));
            }
        }
        Ok(None)
    }
}

/// A fully linked product uses exact site identities and one RNG for
/// all sites. A failed walk discards all previously chosen siblings;
/// the next attempt starts from the original sketch, not the failed
/// ownership allocation.
#[derive(Debug, Serialize)]
pub struct JointWalkReport {
    /// QTT-feasible proposals in their original hole scopes, not final checked solutions.
    pub products: Vec<Vec<Term>>,
    /// Raw grammar trace, separately retained for source schedule comparison.
    pub raw_products: Vec<Vec<Term>>,
    pub attempts: usize,
}

pub struct JointSite {
    pub name: Name,
    pub goal: Type,
    pub context: TypingContext,
    pub policy: SkipPolicy,
    pub components: crate::synthesis_typeclasses::TypeclassComponents,
}

pub struct JointRandomStream<'a> {
    sites: &'a [JointSite],
    program: &'a Term,
    root_context: &'a TypingContext,
    original: Vec<Term>,
    options: WalkOptions,
    max_attempts: usize,
    attempted: usize,
    deadline: Instant,
    source_deadline: Option<Instant>,
    pub end: Option<SearchEnd>,
}
impl<'a> JointRandomStream<'a> {
    pub fn new(
        sites: &'a [JointSite],
        program: &'a Term,
        root_context: &'a TypingContext,
        fresh: &mut FreshCounter,
        registry: &ConstructorRegistry,
        options: WalkOptions,
        max_attempts: usize,
    ) -> Result<Self> {
        Self::with_budget(
            sites,
            program,
            root_context,
            fresh,
            registry,
            options,
            max_attempts,
            None,
        )
    }

    /// The source product iterator creates all initial partials even at zero
    /// budget, then enters its first attempt. Each individual walk checks its
    /// source deadline before sampling; a walk already started may finish.
    #[allow(clippy::too_many_arguments)]
    pub fn with_budget(
        sites: &'a [JointSite],
        program: &'a Term,
        root_context: &'a TypingContext,
        fresh: &mut FreshCounter,
        registry: &ConstructorRegistry,
        options: WalkOptions,
        max_attempts: usize,
        budget: Option<Duration>,
    ) -> Result<Self> {
        if sites.is_empty() || sites.len() > 64 {
            return Err(unsupported("joint product requires 1–64 ordinary sites"));
        }
        let started = Instant::now();
        let deadline = started + Duration::from_millis(options.timeout_ms.into());
        let source_deadline = budget
            .map(|b| started.checked_add(b).ok_or(WalkError::ResourceLimit))
            .transpose()?;
        let original = sites
            .iter()
            .map(|site| {
                initial_partial(&site.context, &site.goal, false, fresh, registry)
                    .map(|p| p.partial.term)
            })
            .collect::<Result<Vec<_>>>()?;
        Ok(Self {
            sites,
            program,
            root_context,
            original,
            options,
            max_attempts,
            attempted: 0,
            deadline,
            source_deadline,
            end: None,
        })
    }

    pub fn attempted(&self) -> usize {
        self.attempted
    }

    pub fn expanded_product(&self, terms: &[Term]) -> Result<Vec<Term>> {
        if terms.len() != self.sites.len() {
            return Err(unsupported("joint product arity does not match sites"));
        }
        self.sites
            .iter()
            .zip(terms)
            .map(|(site, term)| site.components.expand(term).map_err(Into::into))
            .collect()
    }

    /// Keep a distinct component environment for each hole. Replacing the
    /// entire original program in site order matches the source joint gate.
    fn feasible(&self, terms: &[Term]) -> Result<bool> {
        let expanded = self.expanded_product(terms)?;
        let mut program = self.program.clone();
        for (site, term) in self.sites.iter().zip(&expanded) {
            program = crate::core_liquid::substitute_term(&program, term, &site.name)
                .map_err(|e| format!("joint product substitution: {e:?}"))?;
        }
        Ok(
            crate::linearity::check_linearity(&program, Some(self.root_context))
                .map_err(|e| format!("{e:?}"))?
                .is_empty(),
        )
    }

    pub fn next_candidate(
        &mut self,
        walker: &mut LazyWalker,
        fresh: &mut FreshCounter,
        registry: &ConstructorRegistry,
    ) -> Result<Option<Vec<Term>>> {
        while self.end.is_none() {
            if self.attempted > 0 && self.source_deadline.is_some_and(|d| Instant::now() >= d) {
                self.end = Some(SearchEnd::Budget);
                return Ok(None);
            }
            if self.attempted >= self.max_attempts {
                self.end = Some(SearchEnd::AttemptLimit);
                return Ok(None);
            }
            self.attempted += 1;
            let mut terms = self.original.clone();
            let mut failed = false;
            for (i, site) in self.sites.iter().enumerate() {
                let initial = initial_partial(&site.context, &site.goal, false, fresh, registry)?;
                if self.source_deadline.is_some_and(|d| Instant::now() >= d) {
                    self.end = Some(SearchEnd::Budget);
                    return Ok(None);
                }
                let check = |term: &Term| {
                    let mut partial = terms.clone();
                    partial[i] = term.clone();
                    self.feasible(&partial)
                };
                let report = walker.sample_checked(
                    &site.context,
                    &initial,
                    &site.policy,
                    fresh,
                    registry,
                    WalkOptions {
                        timeout_ms: remaining_ms(self.deadline)?,
                        ..self.options
                    },
                    Some(true),
                    &check,
                )?;
                let WalkOutcome::Complete { term } = report.outcome else {
                    failed = true;
                    break;
                };
                terms[i] = term;
            }
            if !failed && self.feasible(&terms)? {
                return Ok(Some(terms));
            }
        }
        Ok(None)
    }
}

/// A selected partial is only a proposal. Generator descriptions are
/// consumed one at a time: later siblings do not allocate holes, ask the
/// solver, or consume random numbers.
struct WalkStep<'a> {
    engine: &'a mut LazyWalker,
    ctx: &'a TypingContext,
    root_ctx: &'a TypingContext,
    check: Option<&'a SketchCheck<'a>>,
    child_scope: Option<(Name, TypingContext)>,
    policy: &'a SkipPolicy,
    fresh: &'a mut FreshCounter,
    registry: &'a ConstructorRegistry,
    options: WalkOptions,
    deadline: Instant,
}
#[derive(Clone, Copy)]
enum Action {
    Close,
    Apply,
    Literal,
    Conditional,
}
#[derive(Debug, Serialize)]
pub struct DemandObservation {
    pub term: Term,
    pub depth: usize,
    pub holes: usize,
    pub fresh_delta: String,
}

/// A suspended deterministic generator owns descriptions, never a borrow
/// of the mutable engine. Feasibility and fresh allocations occur only on
/// demand, except for the source's explicitly eager fold/branch lists.
#[derive(Default)]
enum DemandStage {
    #[default]
    Start,
    Folds,
    Literals(VecDeque<Term>),
    Close(VecDeque<crate::search_components::Entry>),
    Apply(VecDeque<crate::search_components::Entry>),
    Branches,
    ForwardStart,
    Forward {
        variables: VecDeque<(Name, Type)>,
        variable: Option<(Name, Type)>,
        entries: VecDeque<crate::search_components::Entry>,
        library: Rc<ComponentLibrary>,
    },
    End,
}
#[derive(Default)]
struct DeterministicCursor {
    stage: DemandStage,
    pending: VecDeque<ScopedProduction>,
    forward_started: bool,
}
impl DeterministicCursor {
    fn next(
        &mut self,
        step: &mut WalkStep<'_>,
        partial: &Partial,
        hole: &TypedHole,
    ) -> Result<Option<ScopedSelection>> {
        loop {
            remaining_ms(step.deadline)?;
            let next = match self.production(step, hole) {
                Ok(next) => next,
                // Source isolates exceptions in each direction generator.
                Err(WalkError::Unsupported { .. }) => {
                    self.pending.clear();
                    self.stage = if self.forward_started {
                        DemandStage::End
                    } else {
                        DemandStage::ForwardStart
                    };
                    continue;
                }
                Err(error) => return Err(error),
            };
            let Some((p, family, child_scope)) = next else {
                return Ok(None);
            };
            match step.accept(partial, hole, p, family) {
                Ok(Some(selection)) => {
                    return Ok(Some(ScopedSelection {
                        selection,
                        child_scope,
                    }));
                }
                Ok(None) => {}
                Err(WalkError::Unsupported { .. }) => {
                    self.pending.clear();
                    self.stage = if self.forward_started {
                        DemandStage::End
                    } else {
                        DemandStage::ForwardStart
                    };
                }
                Err(error) => return Err(error),
            }
        }
    }

    fn production(
        &mut self,
        step: &mut WalkStep<'_>,
        hole: &TypedHole,
    ) -> Result<Option<ScopedProduction>> {
        loop {
            remaining_ms(step.deadline)?;
            if let Some(p) = self.pending.pop_front() {
                return Ok(Some(p));
            }
            // Replacing the variant lets each stage move its owned iterator
            // state back into the cursor, even when it yields a candidate.
            match std::mem::replace(&mut self.stage, DemandStage::End) {
                DemandStage::Start => {
                    if let Some((p, scope)) = step.abstraction_production(hole)? {
                        self.stage = DemandStage::ForwardStart;
                        return Ok(Some((p, Family::Abstraction, Some(scope))));
                    }
                    self.stage = DemandStage::Folds;
                }
                DemandStage::Folds => {
                    if base_name(&hole.hole.expected).is_some()
                        && !scalar(&hole.hole.expected)
                        && !hole.hole.refinement_domain
                    {
                        let library = step.library(hole)?;
                        self.pending.extend(
                            recursive_fold_candidates(
                                step.ctx,
                                &library,
                                hole,
                                step.policy,
                                step.fresh,
                                step.registry,
                                step.options.eager,
                                remaining_ms(step.deadline)?,
                            )?
                            .into_iter()
                            .map(|p| (p, Family::RecursiveFold, None)),
                        );
                    }
                    self.stage = DemandStage::Literals(scalar_descriptions(hole).into());
                }
                DemandStage::Literals(mut literals) => {
                    if let Some(replacement) = literals.pop_front() {
                        self.stage = DemandStage::Literals(literals);
                        let o = obligations(
                            step.ctx,
                            hole,
                            &replacement,
                            &[],
                            None,
                            step.fresh,
                            step.registry,
                        )?;
                        if candidate_feasible(
                            step.ctx,
                            &o,
                            step.options.eager,
                            step.fresh,
                            step.registry,
                            remaining_ms(step.deadline)?,
                        )? {
                            return Ok(Some((
                                Production {
                                    replacement,
                                    children: vec![],
                                },
                                Family::Literal,
                                None,
                            )));
                        }
                    } else {
                        let lib = step.library(hole)?;
                        self.stage = DemandStage::Close(
                            lib.matching(&hole.hole.expected)
                                .into_iter()
                                .cloned()
                                .collect(),
                        );
                    }
                }
                DemandStage::Close(mut entries) => {
                    if let Some(entry) = entries.pop_front() {
                        self.stage = DemandStage::Close(entries);
                        if let Some(p) = close_candidate(
                            step.ctx,
                            &entry,
                            hole,
                            false,
                            step.options.eager,
                            step.fresh,
                            step.registry,
                            remaining_ms(step.deadline)?,
                        )? {
                            return Ok(Some((p, Family::Close, None)));
                        }
                    } else {
                        let lib = step.library(hole)?;
                        self.stage = DemandStage::Apply(
                            lib.returning(&hole.hole.expected)
                                .into_iter()
                                .cloned()
                                .collect(),
                        );
                    }
                }
                DemandStage::Apply(mut entries) => {
                    if let Some(entry) = entries.pop_front() {
                        self.stage = DemandStage::Apply(entries);
                        if let Some(p) = application_candidate(
                            step.ctx,
                            &entry,
                            hole,
                            false,
                            step.options.eager,
                            step.fresh,
                            step.registry,
                            remaining_ms(step.deadline)?,
                        )? {
                            return Ok(Some((p, Family::Application, None)));
                        }
                    } else {
                        self.stage = DemandStage::Branches;
                    }
                }
                DemandStage::Branches => {
                    let mut branches = vec![];
                    if !hole.hole.refinement_domain && has_refinement(&hole.hole.expected) {
                        let lib = step.library(hole)?;
                        branches = abduced_if_candidates(
                            step.ctx,
                            &lib,
                            hole,
                            step.policy,
                            step.fresh,
                            step.registry,
                            step.options.eager,
                            remaining_ms(step.deadline)?,
                        )?;
                    }
                    self.stage = DemandStage::ForwardStart;
                    if branches.is_empty() {
                        return Ok(Some((
                            step.ordinary_conditional(hole),
                            Family::Conditional,
                            None,
                        )));
                    }
                    self.pending.extend(
                        branches
                            .into_iter()
                            .map(|p| (p, Family::AbducedConditional, None)),
                    );
                }
                DemandStage::ForwardStart => {
                    self.forward_started = true;
                    if !step.options.both {
                        self.stage = DemandStage::End;
                        continue;
                    }
                    let library = step.library(hole)?;
                    self.stage = DemandStage::Forward {
                        variables: concrete_vars(
                            step.ctx,
                            hole.hole.refinement_domain,
                            step.policy,
                        )
                        .into(),
                        variable: None,
                        entries: VecDeque::new(),
                        library,
                    };
                }
                DemandStage::Forward {
                    mut variables,
                    mut variable,
                    mut entries,
                    library,
                } => {
                    if let Some(entry) = entries.pop_front() {
                        let result = forward_candidate(
                            step.ctx,
                            &entry,
                            variable.as_ref().expect("forward variable"),
                            hole,
                            step.options.eager,
                            step.fresh,
                            step.registry,
                            remaining_ms(step.deadline)?,
                        );
                        self.stage = DemandStage::Forward {
                            variables,
                            variable,
                            entries,
                            library,
                        };
                        if let Some(p) = result? {
                            return Ok(Some((p, Family::Forward, None)));
                        }
                    } else if let Some(v) = variables.pop_front() {
                        entries = library.accepting(&v.1).into_iter().cloned().collect();
                        variable = Some(v);
                        self.stage = DemandStage::Forward {
                            variables,
                            variable,
                            entries,
                            library,
                        };
                    } else {
                        self.stage = DemandStage::End;
                    }
                }
                DemandStage::End => return Ok(None),
            }
        }
    }
}
impl WalkStep<'_> {
    fn first(&mut self, partial: &Partial, hole: &TypedHole) -> Result<Option<Selection>> {
        remaining_ms(self.deadline)?;
        if self.engine.random.random() < 0.9 {
            let mut actions = [Action::Close, Action::Apply];
            self.engine.random.shuffle(&mut actions)?;
            for action in actions {
                if let Some(selected) = self.action(partial, hole, action, true)? {
                    return Ok(Some(selected));
                }
            }
        }
        // Source general backward productions first open function goals, and
        // then try recursive fold closures prior to the randomized slice.
        if matches!(*hole.hole.expected.node, TypeNode::Abstraction { .. }) {
            if let Some(selected) = self.abstraction(partial, hole)? {
                return Ok(Some(selected));
            }
            // Source backward generator returns after abstraction even
            // when depth/QTT rejects it; forward is a separate generator.
            return if self.options.both {
                self.forward(partial, hole)
            } else {
                Ok(None)
            };
        }
        if base_name(&hole.hole.expected).is_some()
            && !scalar(&hole.hole.expected)
            && !hole.hole.refinement_domain
        {
            let lib = self.library(hole)?;
            let folds = recursive_fold_candidates(
                self.ctx,
                &lib,
                hole,
                self.policy,
                self.fresh,
                self.registry,
                self.options.eager,
                remaining_ms(self.deadline)?,
            )?;
            for p in folds {
                if let Some(selected) = self.accept(partial, hole, p, Family::RecursiveFold)? {
                    return Ok(Some(selected));
                }
            }
        }
        let mut actions = [
            Action::Literal,
            Action::Close,
            Action::Apply,
            Action::Conditional,
        ];
        self.engine.random.shuffle(&mut actions)?;
        for action in actions {
            if let Some(selected) = self.action(partial, hole, action, false)? {
                return Ok(Some(selected));
            }
        }
        if self.options.both {
            self.forward(partial, hole)
        } else {
            Ok(None)
        }
    }

    fn library(&mut self, hole: &TypedHole) -> Result<std::rc::Rc<ComponentLibrary>> {
        remaining_ms(self.deadline)?;
        Ok(self.engine.cache.get(
            self.ctx,
            &hole.hole.expected,
            hole.hole.refinement_domain,
            self.policy,
            self.fresh,
            self.registry,
        )?)
    }

    fn accept(
        &mut self,
        partial: &Partial,
        hole: &TypedHole,
        p: Production,
        family: Family,
    ) -> Result<Option<Selection>> {
        remaining_ms(self.deadline)?;
        let depth = partial.depth + usize::from(!p.children.is_empty());
        if depth > self.options.max_depth {
            return Ok(None);
        }
        let next = expand(
            self.ctx,
            partial,
            hole,
            &p.replacement,
            &p.children,
            depth,
            self.fresh,
            self.registry,
        )?;
        let valid = feasible(&next, self.root_ctx, self.check)?;
        remaining_ms(self.deadline)?;
        Ok(valid.then_some(Selection {
            family,
            partial: next,
        }))
    }

    fn abstraction(&mut self, partial: &Partial, hole: &TypedHole) -> Result<Option<Selection>> {
        let Some((p, scope)) = self.abstraction_production(hole)? else {
            return Ok(None);
        };
        let selected = self.accept(partial, hole, p, Family::Abstraction)?;
        if selected.is_some() {
            self.child_scope = Some(scope);
        }
        Ok(selected)
    }

    fn abstraction_production(
        &mut self,
        hole: &TypedHole,
    ) -> Result<Option<(Production, (Name, TypingContext))>> {
        let TypeNode::Abstraction {
            var_name,
            var_type,
            result,
            ..
        } = &*hole.hole.expected.node
        else {
            return Ok(None);
        };
        let (name, body, context) = open_abstraction(
            self.ctx,
            var_name,
            var_type,
            result,
            self.fresh,
            self.registry,
        )?;
        let child_name = Name::new("tdsyn_hole", self.fresh.fresh());
        let mut child = LiteralHole::new(child_name.clone(), body);
        child.refinement_domain = hole.hole.refinement_domain;
        let replacement = term(TermNode::Abstraction {
            var_name: name,
            body: term(TermNode::Hole {
                name: child_name.clone(),
            }),
        });
        Ok(Some((
            Production {
                replacement,
                children: vec![TypedHole {
                    hole: child,
                    path: vec![],
                }],
            },
            (child_name, context),
        )))
    }

    fn ordinary_conditional(&mut self, hole: &TypedHole) -> Production {
        let mut children = vec![];
        let mut new_hole = |ty: Type| {
            let name = Name::new("tdsyn_hole", self.fresh.fresh());
            let mut h = LiteralHole::new(name.clone(), ty);
            h.refinement_domain = hole.hole.refinement_domain;
            children.push(TypedHole {
                hole: h,
                path: vec![],
            });
            term(TermNode::Hole { name })
        };
        let cond = new_hole(Type::builtin("Bool"));
        let then = new_hole(hole.hole.expected.clone());
        let otherwise = new_hole(hole.hole.expected.clone());
        Production {
            replacement: term(TermNode::If {
                cond,
                then,
                otherwise,
            }),
            children,
        }
    }

    fn ordered_components(&mut self, hole: &TypedHole, close: bool) -> Result<Vec<Production>> {
        let lib = self.library(hole)?;
        let entries = if close {
            lib.matching(&hole.hole.expected)
        } else {
            lib.returning(&hole.hole.expected)
        };
        let mut found = vec![];
        for entry in entries {
            let timeout = remaining_ms(self.deadline)?;
            let candidate = if close {
                close_candidate(
                    self.ctx,
                    entry,
                    hole,
                    false,
                    self.options.eager,
                    self.fresh,
                    self.registry,
                    timeout,
                )?
            } else {
                application_candidate(
                    self.ctx,
                    entry,
                    hole,
                    false,
                    self.options.eager,
                    self.fresh,
                    self.registry,
                    timeout,
                )?
            };
            if let Some(candidate) = candidate {
                found.push(candidate);
            }
        }
        Ok(found)
    }

    fn ordered_forward(&mut self, hole: &TypedHole) -> Result<Vec<Production>> {
        let lib = self.library(hole)?;
        let mut found = vec![];
        for (name, ty) in concrete_vars(self.ctx, hole.hole.refinement_domain, self.policy) {
            for entry in lib.accepting(&ty) {
                let ms = remaining_ms(self.deadline)?;
                if let Some(candidate) = forward_candidate(
                    self.ctx,
                    entry,
                    &(name.clone(), ty.clone()),
                    hole,
                    self.options.eager,
                    self.fresh,
                    self.registry,
                    ms,
                )? {
                    found.push(candidate);
                }
            }
        }
        Ok(found)
    }

    fn scrutinee_eliminator(
        &mut self,
        hole: &TypedHole,
        applications: &[Production],
    ) -> Result<Option<Production>> {
        let variables = concrete_vars(self.ctx, hole.hole.refinement_domain, self.policy);
        for p in applications {
            let Some(scrutinee) = p.children.first() else {
                continue;
            };
            if !is_eliminator(&p.replacement) {
                continue;
            }
            for (name, ty) in &variables {
                if !search_shapes_match(ty, &scrutinee.hole.expected) {
                    continue;
                }
                let replacement = substitute_holes_map(
                    &p.replacement,
                    &HashMap::from([(
                        scrutinee.hole.name.clone(),
                        term(TermNode::Var { name: name.clone() }),
                    )]),
                )?;
                let children = p.children[1..].to_vec();
                let o = obligations(
                    self.ctx,
                    hole,
                    &replacement,
                    &children,
                    None,
                    self.fresh,
                    self.registry,
                )?;
                if candidate_feasible(
                    self.ctx,
                    &o,
                    self.options.eager,
                    self.fresh,
                    self.registry,
                    remaining_ms(self.deadline)?,
                )? {
                    return Ok(Some(Production {
                        replacement,
                        children,
                    }));
                }
            }
        }
        Ok(None)
    }

    fn let_production(
        &mut self,
        hole: &TypedHole,
        value: Production,
        value_type: Type,
        mut scopes: Vec<(Name, TypingContext)>,
    ) -> NamedProduction {
        let (var_name, ctx) = bind_grammar(self.ctx, "v", &value_type, self.fresh);
        let name = Name::new("tdsyn_hole", self.fresh.fresh());
        let mut goal = LiteralHole::new(name.clone(), hole.hole.expected.clone());
        goal.constraints = hole.hole.constraints.clone();
        goal.refinement_domain = hole.hole.refinement_domain;
        let mut children = value.children;
        children.push(TypedHole {
            hole: goal,
            path: vec![],
        });
        scopes.push((name.clone(), ctx));
        (
            Production {
                replacement: term(TermNode::Rec {
                    var_name,
                    var_type: value_type,
                    var_value: value.replacement,
                    body: term(TermNode::Hole { name }),
                    decreasing_by: vec![],
                    multiplicity: Multiplicity::Omega,
                    mutual_group_id: None,
                    companions: vec![],
                }),
                children,
            },
            scopes,
        )
    }

    fn named_productions(
        &mut self,
        hole: &TypedHole,
        action: OneStepAction,
    ) -> Result<Vec<NamedProduction>> {
        let plain =
            |productions: Vec<Production>| productions.into_iter().map(|p| (p, vec![])).collect();
        match action {
            OneStepAction::Backward => Ok(self
                .ordered_backward(hole)?
                .into_iter()
                .map(|(p, _, scope)| (p, scope.into_iter().collect()))
                .collect()),
            OneStepAction::BackwardAbs => Ok(self
                .abstraction_production(hole)?
                .into_iter()
                .map(|(p, scope)| (p, vec![scope]))
                .collect()),
            OneStepAction::BackwardLit => Ok(plain(self.ordered_literals(hole)?)),
            OneStepAction::BackwardClose | OneStepAction::ForwardClose => {
                Ok(plain(self.ordered_components(hole, true)?))
            }
            OneStepAction::BackwardApp => Ok(plain(self.ordered_components(hole, false)?)),
            OneStepAction::BackwardIf => Ok(plain(vec![self.ordinary_conditional(hole)])),
            _ if hole.hole.refinement_domain => Ok(vec![]),
            OneStepAction::ForwardLetApp => {
                let values = self.ordered_forward(hole)?;
                Ok(values
                    .into_iter()
                    .map(|p| self.let_production(hole, p, hole.hole.expected.clone(), vec![]))
                    .collect())
            }
            OneStepAction::ForwardLetIf => {
                let p = self.ordinary_conditional(hole);
                Ok(vec![self.let_production(
                    hole,
                    p,
                    hole.hole.expected.clone(),
                    vec![],
                )])
            }
            OneStepAction::ForwardLetTapp => {
                let mut found = vec![];
                for (n, ty) in search_bindings(self.ctx, false) {
                    remaining_ms(self.deadline)?;
                    if self.policy.skip(&n)
                        || !printable_binding(n.pretty())
                        || !matches!(
                            &*ty.node,
                            TypeNode::Polymorphism { .. } | TypeNode::RefinementPolymorphism { .. }
                        )
                    {
                        continue;
                    }
                    let entries = search_declaration_instances(
                        self.ctx,
                        &n,
                        &ty,
                        &hole.hole.expected,
                        self.fresh,
                        self.registry,
                    )
                    .map_err(|e| format!("{e:?}"))?;
                    for (replacement, value_type) in entries {
                        found.push(self.let_production(
                            hole,
                            Production {
                                replacement,
                                children: vec![],
                            },
                            value_type,
                            vec![],
                        ));
                    }
                }
                Ok(found)
            }
            OneStepAction::ForwardLetAbs => {
                let mut found = vec![];
                for domain in ["Int", "Bool", "Float"] {
                    let domain = Type::builtin(domain);
                    let (x, ctx) = bind_grammar(self.ctx, "x", &domain, self.fresh);
                    let name = Name::new("tdsyn_hole", self.fresh.fresh());
                    let child = LiteralHole::new(name.clone(), hole.hole.expected.clone());
                    let value = Production {
                        replacement: term(TermNode::Abstraction {
                            var_name: x.clone(),
                            body: term(TermNode::Hole { name: name.clone() }),
                        }),
                        children: vec![TypedHole {
                            hole: child,
                            path: vec![],
                        }],
                    };
                    let ty = Type::new(
                        TypeNode::Abstraction {
                            var_name: x,
                            var_type: domain,
                            result: hole.hole.expected.clone(),
                            multiplicity: Multiplicity::Omega,
                        },
                        crate::ast::default_location(),
                    );
                    found.push(self.let_production(hole, value, ty, vec![(name, ctx)]));
                }
                Ok(found)
            }
            OneStepAction::ForwardLetTabs => {
                let a = Name::new("a", self.fresh.fresh());
                let ctx = self
                    .ctx
                    .with_binding(a.clone(), BinderData::TypeVariable(Kind::Base));
                let name = Name::new("tdsyn_hole", self.fresh.fresh());
                let child = LiteralHole::new(name.clone(), hole.hole.expected.clone());
                let value = Production {
                    replacement: term(TermNode::TypeAbstraction {
                        name: a.clone(),
                        kind: Kind::Base,
                        body: term(TermNode::Hole { name: name.clone() }),
                    }),
                    children: vec![TypedHole {
                        hole: child,
                        path: vec![],
                    }],
                };
                let ty = Type::new(
                    TypeNode::Polymorphism {
                        name: a,
                        kind: Kind::Base,
                        body: hole.hole.expected.clone(),
                    },
                    crate::ast::default_location(),
                );
                Ok(vec![self.let_production(
                    hole,
                    value,
                    ty,
                    vec![(name, ctx)],
                )])
            }
        }
    }

    fn ordered_literals(&mut self, hole: &TypedHole) -> Result<Vec<Production>> {
        let mut found = vec![];
        for replacement in scalar_descriptions(hole) {
            let o = obligations(
                self.ctx,
                hole,
                &replacement,
                &[],
                None,
                self.fresh,
                self.registry,
            )?;
            if candidate_feasible(
                self.ctx,
                &o,
                self.options.eager,
                self.fresh,
                self.registry,
                remaining_ms(self.deadline)?,
            )? {
                found.push(Production {
                    replacement,
                    children: vec![],
                });
            }
        }
        Ok(found)
    }

    /// Generate the actual source backward list before expanding any
    /// partial. In particular a refined goal allocates applications
    /// before the scrutinee, folds, literals, close and branch slices.
    fn ordered_backward(&mut self, hole: &TypedHole) -> Result<Vec<ScopedProduction>> {
        if let Some((p, scope)) = self.abstraction_production(hole)? {
            return Ok(vec![(p, Family::Abstraction, Some(scope))]);
        }
        let refined = !hole.hole.refinement_domain && has_refinement(&hole.hole.expected);
        let mut found = vec![];
        let applications = if refined {
            let applications = self.ordered_components(hole, false)?;
            if let Some(p) = self.scrutinee_eliminator(hole, &applications)? {
                found.push((p, Family::ScrutineeEliminator, None));
            }
            Some(applications)
        } else {
            None
        };
        if base_name(&hole.hole.expected).is_some()
            && !scalar(&hole.hole.expected)
            && !hole.hole.refinement_domain
        {
            let lib = self.library(hole)?;
            let folds = recursive_fold_candidates(
                self.ctx,
                &lib,
                hole,
                self.policy,
                self.fresh,
                self.registry,
                self.options.eager,
                remaining_ms(self.deadline)?,
            )?;
            found.extend(folds.into_iter().map(|p| (p, Family::RecursiveFold, None)));
        }
        found.extend(
            self.ordered_literals(hole)?
                .into_iter()
                .map(|p| (p, Family::Literal, None)),
        );
        found.extend(
            self.ordered_components(hole, true)?
                .into_iter()
                .map(|p| (p, Family::Close, None)),
        );
        let branches = if refined {
            let lib = self.library(hole)?;
            abduced_if_candidates(
                self.ctx,
                &lib,
                hole,
                self.policy,
                self.fresh,
                self.registry,
                self.options.eager,
                remaining_ms(self.deadline)?,
            )?
        } else {
            vec![]
        };
        let inferred = !branches.is_empty();
        found.extend(
            branches
                .into_iter()
                .map(|p| (p, Family::AbducedConditional, None)),
        );
        let applications = match applications {
            Some(a) => a,
            None => self.ordered_components(hole, false)?,
        };
        found.extend(
            applications
                .into_iter()
                .map(|p| (p, Family::Application, None)),
        );
        if !inferred {
            found.push((self.ordinary_conditional(hole), Family::Conditional, None));
        }
        Ok(found)
    }

    fn all(&mut self, partial: &Partial, hole: &TypedHole) -> Result<Vec<ScopedSelection>> {
        let mut selections = vec![];
        // The source isolates the backward and forward actions. Resource
        // exhaustion and deadline are explicit rather than empty lists.
        let backward = match self.ordered_backward(hole) {
            Ok(p) => p,
            Err(WalkError::Unsupported { .. }) => vec![],
            Err(error) => return Err(error),
        };
        for (p, family, child_scope) in backward {
            match self.accept(partial, hole, p, family) {
                Ok(Some(selection)) => selections.push(ScopedSelection {
                    selection,
                    child_scope,
                }),
                Ok(None) | Err(WalkError::Unsupported { .. }) => {}
                Err(error) => return Err(error),
            }
        }
        if self.options.both {
            let forward = match self.ordered_forward(hole) {
                Ok(p) => p,
                Err(WalkError::Unsupported { .. }) => vec![],
                Err(error) => return Err(error),
            };
            for p in forward {
                match self.accept(partial, hole, p, Family::Forward) {
                    Ok(Some(selection)) => selections.push(ScopedSelection {
                        selection,
                        child_scope: None,
                    }),
                    Ok(None) | Err(WalkError::Unsupported { .. }) => {}
                    Err(error) => return Err(error),
                }
            }
        }
        Ok(selections)
    }

    fn action(
        &mut self,
        partial: &Partial,
        hole: &TypedHole,
        action: Action,
        only: bool,
    ) -> Result<Option<Selection>> {
        match action {
            Action::Close | Action::Apply => {
                let lib = self.library(hole)?;
                let close = matches!(action, Action::Close);
                let mut entries = if close {
                    lib.matching(&hole.hole.expected)
                } else {
                    lib.returning(&hole.hole.expected)
                };
                // Source shuffles the whole indexed bucket, then tests
                // constructor classification, shape and feasibility.
                self.engine.random.shuffle(&mut entries)?;
                for entry in entries {
                    let timeout = remaining_ms(self.deadline)?;
                    let (p, family) = if close {
                        (
                            close_candidate(
                                self.ctx,
                                entry,
                                hole,
                                only,
                                self.options.eager,
                                self.fresh,
                                self.registry,
                                timeout,
                            )?,
                            if only {
                                Family::ConstructorClose
                            } else {
                                Family::Close
                            },
                        )
                    } else {
                        (
                            application_candidate(
                                self.ctx,
                                entry,
                                hole,
                                only,
                                self.options.eager,
                                self.fresh,
                                self.registry,
                                timeout,
                            )?,
                            if only {
                                Family::ConstructorApplication
                            } else {
                                Family::Application
                            },
                        )
                    };
                    if let Some(p) = p
                        && let Some(s) = self.accept(partial, hole, p, family)?
                    {
                        return Ok(Some(s));
                    }
                }
            }
            Action::Literal => {
                let mut descriptions = scalar_descriptions(hole);
                self.engine.random.shuffle(&mut descriptions)?;
                for replacement in descriptions {
                    let timeout = remaining_ms(self.deadline)?;
                    let o = obligations(
                        self.ctx,
                        hole,
                        &replacement,
                        &[],
                        None,
                        self.fresh,
                        self.registry,
                    )?;
                    if candidate_feasible(
                        self.ctx,
                        &o,
                        self.options.eager,
                        self.fresh,
                        self.registry,
                        timeout,
                    )? && let Some(s) = self.accept(
                        partial,
                        hole,
                        Production {
                            replacement,
                            children: vec![],
                        },
                        Family::Literal,
                    )? {
                        return Ok(Some(s));
                    }
                }
            }
            Action::Conditional => {
                if !hole.hole.refinement_domain && has_refinement(&hole.hole.expected) {
                    let lib = self.library(hole)?;
                    let inferred = abduced_if_candidates(
                        self.ctx,
                        &lib,
                        hole,
                        self.policy,
                        self.fresh,
                        self.registry,
                        self.options.eager,
                        remaining_ms(self.deadline)?,
                    )?;
                    if !inferred.is_empty() {
                        for p in inferred {
                            if let Some(selected) =
                                self.accept(partial, hole, p, Family::AbducedConditional)?
                            {
                                return Ok(Some(selected));
                            }
                        }
                        return Ok(None);
                    }
                }
                let p = self.ordinary_conditional(hole);
                return self.accept(partial, hole, p, Family::Conditional);
            }
        }
        Ok(None)
    }

    fn forward(&mut self, partial: &Partial, hole: &TypedHole) -> Result<Option<Selection>> {
        let lib = self.library(hole)?;
        let mut variables = concrete_vars(self.ctx, hole.hole.refinement_domain, self.policy);
        self.engine.random.shuffle(&mut variables)?;
        for (name, ty) in variables {
            let mut entries = lib.accepting(&ty);
            self.engine.random.shuffle(&mut entries)?;
            for entry in entries {
                let timeout = remaining_ms(self.deadline)?;
                if let Some(p) = forward_candidate(
                    self.ctx,
                    entry,
                    &(name.clone(), ty.clone()),
                    hole,
                    self.options.eager,
                    self.fresh,
                    self.registry,
                    timeout,
                )? && let Some(s) = self.accept(partial, hole, p, Family::Forward)?
                {
                    return Ok(Some(s));
                }
            }
        }
        Ok(None)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::{Liquid, Literal};

    fn policy() -> SkipPolicy {
        SkipPolicy {
            target: Name::new("target", 900),
            recursion: false,
            unavailable: vec![],
        }
    }
    fn root(ty: Type) -> Partial {
        Partial::leaf(LiteralHole::new(Name::new("h", 701), ty))
    }

    #[test]
    fn deterministic_prefix_does_not_allocate_unrequested_siblings() {
        let ctx = TypingContext::new(vec![])
            .with_var(Name::new("x", 910), Type::builtin("Bool"))
            .with_var(
                Name::new("identity", 911),
                Type::new(
                    TypeNode::Abstraction {
                        var_name: Name::new("arg", 912),
                        var_type: Type::builtin("Bool"),
                        result: Type::builtin("Bool"),
                        multiplicity: Multiplicity::Omega,
                    },
                    crate::ast::default_location(),
                ),
            );
        let reg = ConstructorRegistry::default();
        let mut fresh = FreshCounter::default();
        let mut walker = LazyWalker::new(&7.into()).unwrap();
        let state = initial_partial(&ctx, &Type::builtin("Bool"), false, &mut fresh, &reg).unwrap();
        let before = fresh.count().clone();
        let rng = walker.random_witness();
        let options = WalkOptions {
            max_depth: usize::MAX,
            both: true,
            eager: true,
            timeout_ms: 5000,
        };
        let prefix = walker
            .deterministic_prefix(&ctx, &state, 0, &policy(), &mut fresh, &reg, options, 1)
            .unwrap();
        assert_eq!(prefix.len(), 1);
        assert!(matches!(
            &*prefix[0].term.node,
            TermNode::Literal {
                literal: crate::ast::CoreValue::Bool(true),
                ..
            }
        ));
        assert_eq!(fresh.count(), &before);
        assert_eq!(rng, walker.random_witness());
        let complete = walker
            .deterministic_prefix(&ctx, &state, 0, &policy(), &mut fresh, &reg, options, 20)
            .unwrap();
        assert_eq!(complete.len(), 6);
        assert_eq!(complete[0].fresh_delta, "0");
        assert_eq!(complete[3].holes, 1);
        assert_eq!(complete[4].holes, 3);
        assert_eq!(complete[5].holes, 0);
        assert_eq!(rng, walker.random_witness());
    }

    #[test]
    fn deterministic_cursor_abstraction_is_only_backward_production() {
        let ctx = TypingContext::new(vec![]);
        let reg = ConstructorRegistry::default();
        let mut fresh = FreshCounter::default();
        let mut walker = LazyWalker::new(&7.into()).unwrap();
        let ty = Type::new(
            TypeNode::Abstraction {
                var_name: Name::new("arg", 912),
                var_type: Type::builtin("Bool"),
                result: Type::builtin("Bool"),
                multiplicity: Multiplicity::Omega,
            },
            crate::ast::default_location(),
        );
        let initial = WalkInitial::from_partial(root(ty));
        let p = walker
            .deterministic_prefix(
                &ctx,
                &initial,
                0,
                &policy(),
                &mut fresh,
                &reg,
                WalkOptions {
                    max_depth: usize::MAX,
                    both: false,
                    eager: true,
                    timeout_ms: 5000,
                },
                20,
            )
            .unwrap();
        assert_eq!(p.len(), 1);
        assert_eq!(p[0].holes, 1);
        assert!(matches!(&*p[0].term.node, TermNode::Abstraction { .. }));
    }

    #[test]
    fn named_let_abs_child_scopes_keep_value_and_goal_binders_separate() {
        let ctx = TypingContext::new(vec![])
            .with_var(Name::new("x", 909), Type::builtin("Bool"))
            .with_var(Name::new("v", 910), Type::builtin("Int"));
        let goal = Type::builtin("Bool");
        let reg = ConstructorRegistry::default();
        let mut fresh = FreshCounter::default();
        let mut walker = LazyWalker::new(&0.into()).unwrap();
        let (initial, productions) = prepare_named(
            &mut walker,
            &ctx,
            &goal,
            &policy(),
            &mut fresh,
            &reg,
            OneStepAction::ForwardLetAbs,
            Instant::now() + Duration::from_secs(5),
        )
        .unwrap();
        assert_eq!(productions.len(), 3);
        for (production, scopes) in productions {
            let TermNode::Rec {
                var_name: binding,
                var_value,
                ..
            } = &*production.replacement.node
            else {
                panic!("typed Rec expected")
            };
            let TermNode::Abstraction {
                var_name: formal, ..
            } = &*var_value.node
            else {
                panic!("abstraction expected")
            };
            assert_ne!(binding.pretty(), "v");
            assert_ne!(formal.pretty(), "x");
            let scope_has = |scope: &TypingContext, name: &Name| {
                scope
                    .scope
                    .entries()
                    .iter()
                    .any(|b| b.name().value() == *name)
            };
            let next = expand(
                &ctx,
                &initial.partial,
                &initial.partial.holes[0],
                &production.replacement,
                &production.children,
                1,
                &mut fresh,
                &reg,
            )
            .unwrap();
            let mut state = initial.snapshot();
            state.accept_scopes(0, next, scopes, &ctx);
            assert!(scope_has(state.context_for(&ctx, 0), formal));
            assert!(!scope_has(state.context_for(&ctx, 0), binding));
            assert!(scope_has(state.context_for(&ctx, 1), binding));
            assert!(!scope_has(state.context_for(&ctx, 1), formal));
        }
    }

    #[test]
    fn named_input_continuation_restarts_count_for_each_source_production() {
        let ctx = TypingContext::new(vec![]);
        let reg = ConstructorRegistry::default();
        let mut fresh = FreshCounter::default();
        let mut walker = LazyWalker::new(&0.into()).unwrap();
        let options = EnumerationOptions {
            max_depth: 0,
            max_expansions: Some(1),
            max_worklist: Some(8),
            budget: None,
            timeout_ms: 5000,
        };
        let mut stream = OneStepInputStream::new(
            &mut walker,
            &ctx,
            &Type::builtin("Bool"),
            &policy(),
            &mut fresh,
            &reg,
            OneStepAction::BackwardLit,
            options,
        )
        .unwrap();
        for _ in 0..2 {
            assert!(matches!(
                stream
                    .next_candidate(&mut walker, &ctx, &policy(), &mut fresh, &reg, None)
                    .unwrap(),
                InputPull::Candidate(Some(_))
            ));
        }
        assert!(matches!(
            stream
                .next_candidate(&mut walker, &ctx, &policy(), &mut fresh, &reg, None)
                .unwrap(),
            InputPull::End
        ));
    }

    #[test]
    fn public_one_step_scans_complete_candidates_until_actual_validator_accepts() {
        let ctx = TypingContext::new(vec![]);
        let reg = ConstructorRegistry::default();
        let mut fresh = FreshCounter::default();
        let mut walker = LazyWalker::new(&0.into()).unwrap();
        let mut assessed = 0;
        let result = one_step_action(
            &mut walker,
            &ctx,
            &Type::builtin("Bool"),
            &policy(),
            &mut fresh,
            &reg,
            OneStepAction::BackwardLit,
            5000,
            None,
            &mut |_, _, _, _| {
                assessed += 1;
                Ok(assessed == 2)
            },
        )
        .unwrap();
        assert_eq!(assessed, 2);
        let OneStepOutcome::Complete { term } = result else {
            panic!("complete expected")
        };
        assert!(matches!(
            &*term.node,
            TermNode::Literal {
                literal: crate::ast::CoreValue::Bool(false),
                ..
            }
        ));
    }

    #[test]
    fn public_one_step_renames_holes_without_running_a_continuation() {
        let ctx = TypingContext::new(vec![]);
        let reg = ConstructorRegistry::default();
        let mut fresh = FreshCounter::default();
        let mut walker = LazyWalker::new(&0.into()).unwrap();
        let mut assessments = 0;
        let result = one_step_action(
            &mut walker,
            &ctx,
            &Type::builtin("Bool"),
            &policy(),
            &mut fresh,
            &reg,
            OneStepAction::BackwardIf,
            5000,
            None,
            &mut |_, _, _, _| {
                assessments += 1;
                Ok(true)
            },
        )
        .unwrap();
        let OneStepOutcome::Partial { term } = result else {
            panic!("partial expected")
        };
        assert_eq!(assessments, 0);
        let holes = get_holes(&term).unwrap();
        assert_eq!(
            holes,
            (1..=3)
                .map(|i| Name::new(&format!("target_goal_{i}"), 0))
                .collect::<Vec<_>>()
        );
        assert!(printable_binding("α"));
        assert!(printable_binding("á"));
        assert!(printable_binding("+."));
        assert!(!printable_binding("bad.name"));
        assert!(!printable_binding("⊕"));
    }

    #[test]
    fn td_input_pop_and_child_completion_counts_differ_from_ordinary_fifo() {
        let ctx = TypingContext::new(vec![]);
        let reg = ConstructorRegistry::default();
        let mut fresh = FreshCounter::default();
        let mut engine = LazyWalker::new(&0.into()).unwrap();
        let options = EnumerationOptions {
            max_depth: 0,
            max_expansions: Some(1),
            max_worklist: Some(8),
            budget: None,
            timeout_ms: 5000,
        };
        let goal = Type::builtin("Bool");
        let initial = initial_partial(&ctx, &goal, false, &mut fresh, &reg).unwrap();
        let mut stream =
            TdInputStream::new(&ctx, initial, TdInputMode::Both, options, None).unwrap();
        let mut actual = vec![];
        while let InputPull::Candidate(Some(term)) = stream
            .next_candidate(&mut engine, &ctx, &policy(), &mut fresh, &reg, None)
            .unwrap()
        {
            actual.push(term);
        }
        assert_eq!(stream.pops, 1);
        assert_eq!(actual.len(), 2);
        assert_eq!(stream.end, Some(SearchEnd::ExpansionLimit));

        let initial = initial_partial(&ctx, &goal, false, &mut fresh, &reg).unwrap();
        let mut zero = TdInputStream::new(
            &ctx,
            initial,
            TdInputMode::Both,
            EnumerationOptions {
                max_expansions: Some(0),
                ..options
            },
            None,
        )
        .unwrap();
        assert!(matches!(
            zero.next_candidate(&mut engine, &ctx, &policy(), &mut fresh, &reg, None)
                .unwrap(),
            InputPull::End
        ));
        assert_eq!(zero.pops, 0);
    }

    #[test]
    fn td_random_failed_attempts_are_observable_and_not_end_of_stream() {
        let ctx = TypingContext::new(vec![]);
        let reg = ConstructorRegistry::default();
        let mut fresh = FreshCounter::default();
        let mut engine = LazyWalker::new(&7.into()).unwrap();
        let witness = engine.random_witness();
        let initial =
            initial_partial(&ctx, &Type::builtin("Int"), false, &mut fresh, &reg).unwrap();
        let mut stream = TdInputStream::new(
            &ctx,
            initial,
            TdInputMode::Random,
            EnumerationOptions {
                max_depth: 0,
                max_expansions: Some(3),
                max_worklist: Some(8),
                budget: None,
                timeout_ms: 5000,
            },
            None,
        )
        .unwrap();
        for _ in 0..3 {
            assert!(matches!(
                stream
                    .next_candidate(&mut engine, &ctx, &policy(), &mut fresh, &reg, None)
                    .unwrap(),
                InputPull::Candidate(None)
            ));
        }
        assert!(matches!(
            stream
                .next_candidate(&mut engine, &ctx, &policy(), &mut fresh, &reg, None)
                .unwrap(),
            InputPull::End
        ));
        assert_eq!(stream.end, Some(SearchEnd::AttemptLimit));
        assert_eq!(engine.random_witness(), witness);
    }

    #[test]
    fn td_guidance_uses_exact_free_identity_on_the_first_rec_arg() {
        let actual = Name::new("x", 123);
        let other = Name::new("x", 124);
        let goal = Type::new(
            TypeNode::Refined {
                name: Name::new("v", 133),
                base: Type::builtin("Int"),
                refinement: Liquid::variable(actual.clone()),
            },
            crate::ast::default_location(),
        );
        let rec = term(TermNode::Var {
            name: Name::new("Box_rec", 125),
        });
        let app = |arg| {
            term(TermNode::Application {
                fun: rec.clone(),
                arg: term(TermNode::Var { name: arg }),
            })
        };
        assert!(bound_eliminator(&app(actual), &goal));
        assert!(!bound_eliminator(&app(other), &goal));
        assert!(!bound_eliminator(&rec, &goal));
    }

    #[test]
    fn enumeration_resumes_after_literal_yield_before_expansion() {
        let ctx = TypingContext::new(vec![]);
        let reg = ConstructorRegistry::default();
        let mut fresh = FreshCounter::default();
        let mut walker = LazyWalker::new(&0.into()).unwrap();
        let goal = Type::builtin("Bool");
        let initial = initial_partial(&ctx, &goal, false, &mut fresh, &reg).unwrap();
        let mut stream = EnumerativeStream::new(
            &ctx,
            initial,
            EnumerationOptions {
                max_depth: 0,
                max_expansions: Some(1),
                max_worklist: Some(32),
                timeout_ms: 5000,
                budget: None,
            },
            None,
        )
        .unwrap();
        let witness = walker.random_witness();
        let mut terms = vec![];
        while let Some(t) = stream
            .next_candidate(&mut walker, &ctx, &policy(), &mut fresh, &reg, None)
            .unwrap()
        {
            terms.push(t);
        }
        assert_eq!(stream.expanded(), 1);
        assert_eq!(stream.end, Some(SearchEnd::Exhausted));
        assert_eq!(terms.len(), 2);
        assert!(!terms[0].source_eq(&terms[1]));
        assert_eq!(walker.random_witness(), witness);
    }

    #[test]
    fn completed_leaf_is_gated_before_yield_and_does_not_consume_expansion() {
        let ctx = TypingContext::new(vec![]);
        let reg = ConstructorRegistry::default();
        let mut fresh = FreshCounter::default();
        let mut walker = LazyWalker::new(&0.into()).unwrap();
        let value = Name::new("v", 772);
        let ty = Type::new(
            TypeNode::Refined {
                name: value.clone(),
                base: Type::builtin("Int"),
                refinement: crate::core_typing::app(
                    Name::new("==", 0),
                    vec![
                        Liquid::variable(value),
                        Liquid::literal(Literal::Int(crate::ast::DecimalInt(37.into()))),
                    ],
                ),
            },
            crate::ast::default_location(),
        );
        let initial = initial_partial(&ctx, &ty, false, &mut fresh, &reg).unwrap();
        let options = EnumerationOptions {
            max_depth: 1,
            max_expansions: Some(0),
            max_worklist: Some(32),
            timeout_ms: 5000,
            budget: None,
        };
        let mut stream = EnumerativeStream::new(&ctx, initial.snapshot(), options, None).unwrap();
        let t = stream
            .next_candidate(&mut walker, &ctx, &policy(), &mut fresh, &reg, None)
            .unwrap()
            .unwrap();
        assert!(matches!(&*t.node, TermNode::Literal { .. }));
        assert_eq!(stream.expanded(), 0);
        assert!(
            stream
                .next_candidate(&mut walker, &ctx, &policy(), &mut fresh, &reg, None)
                .unwrap()
                .is_none()
        );
        assert_eq!(stream.end, Some(SearchEnd::ExpansionLimit));
        let check = |t: &Term| Ok(!matches!(&*t.node, TermNode::Literal { .. }));
        let mut rejected = EnumerativeStream::new(&ctx, initial, options, Some(&check)).unwrap();
        assert!(
            rejected
                .next_candidate(&mut walker, &ctx, &policy(), &mut fresh, &reg, Some(&check))
                .unwrap()
                .is_none()
        );
        assert_eq!(rejected.expanded(), 0);
        assert_eq!(rejected.end, Some(SearchEnd::ExpansionLimit));
    }

    #[test]
    fn linked_gate_replaces_all_exact_sites_and_checks_surrounding_abstraction() {
        use crate::multiplicity::Multiplicity;
        let x = Name::new("linear", 780);
        let site = Name::new("site", 781);
        let ty = Type::builtin("Int");
        let pair = Name::new("pair", 783);
        let arrow = |name, result| {
            Type::new(
                TypeNode::Abstraction {
                    var_name: name,
                    var_type: ty.clone(),
                    result,
                    multiplicity: Multiplicity::One,
                },
                crate::ast::default_location(),
            )
        };
        let context = TypingContext::new(vec![]).with_var(
            pair.clone(),
            arrow(Name::new("a", 784), arrow(Name::new("b", 785), ty.clone())),
        );
        let variable = term(TermNode::Var { name: x.clone() });
        let value = term(TermNode::Literal {
            literal: crate::ast::CoreValue::Int(crate::ast::DecimalInt(1.into())),
            ty: ty.clone(),
        });
        let hole = term(TermNode::Hole { name: site.clone() });
        let wrap = |body: Term| {
            term(TermNode::Annotation {
                expr: term(TermNode::Abstraction {
                    var_name: x.clone(),
                    body,
                }),
                ty: Type::new(
                    TypeNode::Abstraction {
                        var_name: x.clone(),
                        var_type: ty.clone(),
                        result: ty.clone(),
                        multiplicity: Multiplicity::One,
                    },
                    crate::ast::default_location(),
                ),
            })
        };
        let program = wrap(hole.clone());
        assert!(
            linked_feasible(
                &program,
                &context,
                &HashMap::from([(site.clone(), variable.clone())])
            )
            .unwrap()
        );
        assert!(
            !linked_feasible(
                &program,
                &context,
                &HashMap::from([(site.clone(), value.clone())])
            )
            .unwrap()
        );
        let applied = |left, right| {
            term(TermNode::Application {
                fun: term(TermNode::Application {
                    fun: term(TermNode::Var { name: pair.clone() }),
                    arg: left,
                }),
                arg: right,
            })
        };
        let single = wrap(applied(hole.clone(), value));
        assert!(
            linked_feasible(
                &single,
                &context,
                &HashMap::from([(site.clone(), variable.clone())])
            )
            .unwrap()
        );
        let repeated = wrap(applied(hole.clone(), hole));
        assert!(!linked_feasible(&repeated, &context, &HashMap::from([(site, variable)])).unwrap());
    }

    #[test]
    fn ordered_expansions_do_not_consume_rng_and_depth_filters_after_generation() {
        let ctx = TypingContext::new(vec![]);
        let mut walker = LazyWalker::new(&0.into()).unwrap();
        let witness = walker.random_witness();
        let reg = ConstructorRegistry::default();
        let mut fresh = FreshCounter::default();
        let p = root(Type::builtin("Int"));
        let options = walker
            .eager_expansions(
                &ctx,
                &p,
                0,
                &policy(),
                &mut fresh,
                &reg,
                WalkOptions {
                    max_depth: 0,
                    eager: false,
                    ..Default::default()
                },
            )
            .unwrap();
        assert_eq!(options.len(), 13);
        assert!(
            options
                .iter()
                .all(|s| matches!(s.family, Family::Literal) && s.partial.holes.is_empty())
        );
        assert_eq!(walker.random_witness(), witness);
        assert!(options[0].partial.term.source_eq(&term(TermNode::Literal {
            literal: crate::ast::CoreValue::Int(crate::ast::DecimalInt((-2).into())),
            ty: Type::builtin("Int")
        })));
    }

    #[test]
    fn exact_cpython_random_and_shuffle_mixed_stream() {
        let seed: BigInt = -((BigInt::from(1u8) << 100usize) + BigInt::from(7u8));
        let mut random = PythonRandom::new(&seed).unwrap();
        assert_eq!(random.random().to_bits(), 4_601_166_359_335_323_476);
        let mut items: Vec<_> = (0..13).collect();
        random.shuffle(&mut items).unwrap();
        assert_eq!(items, [6, 1, 10, 0, 3, 2, 9, 4, 7, 12, 11, 8, 5]);
        assert_eq!(random.random().to_bits(), 4_601_546_273_358_453_460);
    }

    #[test]
    fn exhausted_refined_abduction_uses_actual_three_hole_fallback() {
        let ctx = TypingContext::new(vec![]);
        let mut walker = LazyWalker::new(&0.into()).unwrap();
        let ty = Type::new(
            TypeNode::Refined {
                name: Name::new("v", 133),
                base: Type::builtin("Int"),
                refinement: Liquid::literal(Literal::Bool(false)),
            },
            crate::ast::default_location(),
        );
        let res = walker.first_expansion(
            &ctx,
            &root(ty),
            0,
            &policy(),
            &mut FreshCounter::default(),
            &ConstructorRegistry::default(),
            WalkOptions {
                eager: false,
                ..Default::default()
            },
        );
        let selected = res
            .unwrap()
            .expect("ordinary conditional after exhausted guard inference");
        assert!(matches!(selected.family, Family::Conditional));
        assert_eq!(selected.partial.holes.len(), 3);
    }

    // Keep the original one-second real-wall fixture above unchanged.
    // In the explicit test-only semantic mode, verify the very same
    // impossible refinement selects the real three-hole fallback without
    // conflating a scheduler timeout with an exhausted logical search.
    #[cfg(feature = "parity-probe")]
    #[test]
    fn exhausted_refined_abduction_finite_work_fallback() {
        let ctx = TypingContext::new(vec![]);
        let mut walker = LazyWalker::new(&0.into()).unwrap();
        let ty = Type::new(
            TypeNode::Refined {
                name: Name::new("v", 133),
                base: Type::builtin("Int"),
                refinement: Liquid::literal(Literal::Bool(false)),
            },
            crate::ast::default_location(),
        );
        crate::search_abduction::parity_probe::begin(true);
        let res = walker.first_expansion(
            &ctx,
            &root(ty),
            0,
            &policy(),
            &mut FreshCounter::default(),
            &ConstructorRegistry::default(),
            WalkOptions {
                eager: false,
                timeout_ms: 60_000,
                ..Default::default()
            },
        );
        let events = crate::search_abduction::parity_probe::finish();
        assert!(
            events
                .iter()
                .all(|e| !matches!(e["status"].as_str(), Some("timeout" | "unknown"))),
            "{events:?}"
        );
        let selected = res
            .unwrap()
            .expect("ordinary conditional after exhausted guard inference");
        assert!(matches!(selected.family, Family::Conditional));
        assert_eq!(selected.partial.holes.len(), 3);
    }

    #[test]
    fn budget_exhaustion_is_neither_stuck_nor_complete() {
        let ctx = TypingContext::new(vec![]);
        let p = root(Type::builtin("Int"));
        let mut walker = LazyWalker::new(&1.into()).unwrap();
        let reg = ConstructorRegistry::default();
        for options in [
            WalkOptions {
                timeout_ms: 0,
                ..Default::default()
            },
            WalkOptions {
                max_depth: 129,
                ..Default::default()
            },
        ] {
            let witness = walker.random_witness();
            let report = walker.sample(
                &ctx,
                &p,
                &policy(),
                &mut FreshCounter::default(),
                &reg,
                options,
            );
            assert!(matches!(
                report,
                Err(WalkError::Timeout | WalkError::ResourceLimit)
            ));
            assert_eq!(walker.random_witness(), witness);
        }
    }

    #[test]
    fn same_walker_consumes_stream_across_samples() {
        let ctx = TypingContext::new(vec![]);
        let p = root(Type::builtin("Int"));
        let mut walker = LazyWalker::new(&1.into()).unwrap();
        let mut fresh = FreshCounter::default();
        let before = walker.random_witness();
        let reg = ConstructorRegistry::default();
        let options = WalkOptions {
            max_depth: 1,
            eager: false,
            ..Default::default()
        };
        for _ in 0..5 {
            walker
                .sample(&ctx, &p, &policy(), &mut fresh, &reg, options)
                .unwrap();
        }
        assert_ne!(before, walker.random_witness());
    }
}
