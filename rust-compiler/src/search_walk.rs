//! Native resumable, seeded, demand-driven grammar walk. This implements
//! the source lazy path with lexical scopes and actual branch-first guards.
use crate::{
    ast::{Term, TermNode, Type, TypeNode},
    bindings::BinderData,
    core_typing::TypingContext,
    core_value_substitute::substitution_in_type,
    inductives::ConstructorRegistry,
    literal_models::{self, LiteralHole, base_name, has_refinement},
    location::Location,
    name::{FreshCounter, Name},
    property_sampling::{PreparationError, PythonRandom},
    search_abduction::abduced_if_candidates,
    search_components::{
        ComponentLibrary, LibraryCache, Production, SkipPolicy, application_candidate,
        close_candidate, concrete_vars, forward_candidate,
    },
    search_recursive::{is_eliminator, recursive_fold_candidates},
    search_worklist::{
        Child, Partial, TypedHole, candidate_feasible, expand, obligations, scalar_descriptions,
        substitute_holes_map,
    },
    theorem_completion::search_shapes_match,
};
use num_bigint::BigInt;
use serde::Serialize;
use std::{
    collections::HashMap,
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
    scoped_literal_completions(ctx, ctx, partial, fresh, registry, timeout_ms)
}

fn scoped_literal_completions(
    model_ctx: &TypingContext,
    root_ctx: &TypingContext,
    partial: &Partial,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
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
        if next.qtt_feasible(root_ctx)? {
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

fn open_abstraction(
    ctx: &TypingContext,
    var_name: &Name,
    var_type: &Type,
    result: &Type,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
) -> Result<(Name, Type, TypingContext)> {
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
    let mut name = Name::new(var_name.pretty(), fresh.fresh());
    while bindings.iter().any(|b| b.pretty() == name.pretty()) {
        let hint = format!("{}_{}_{}", var_name.pretty(), bindings.len(), fresh.fresh());
        name = Name::new(&hint, fresh.fresh());
    }
    let context = ctx.with_var(name.clone(), var_type.clone());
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
            policy,
            fresh,
            registry,
            options,
            deadline,
        };
        walk.first(partial, hole)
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
        self.sample_mode(ctx, initial, policy, fresh, registry, options, None, None)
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
    ) -> Result<WalkReport> {
        if prefer_closed.is_some() {
            options.eager = false;
        }
        if options.max_depth > 128 {
            return Err(WalkError::ResourceLimit);
        }
        let deadline = Instant::now() + Duration::from_millis(options.timeout_ms.into());
        let mut partial = initial.clone();
        let mut steps = vec![];
        let mut scopes: HashMap<Name, TypingContext> = initial_scopes
            .into_iter()
            .flat_map(|m| m.iter())
            .map(|(name, ctx)| (name.clone(), ctx.snapshot()))
            .collect();
        remaining_ms(deadline)?;
        if partial.qtt_feasible(ctx)? {
            for _ in 0..options.max_depth * 2 {
                remaining_ms(deadline)?;
                if partial.holes.is_empty() {
                    return Ok(WalkReport {
                        outcome: WalkOutcome::Complete { term: partial.term },
                        steps,
                    });
                }
                let model_ctx = scopes.get(&partial.holes[0].hole.name).unwrap_or(ctx);
                let solved = scoped_literal_completions(
                    model_ctx,
                    ctx,
                    &partial,
                    fresh,
                    registry,
                    remaining_ms(deadline)?,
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
                    u32::try_from(partial.holes.len()).map_err(|_| WalkError::ResourceLimit)?,
                )?;
                let hole = &partial.holes[index];
                let selected_ctx = scopes.get(&hole.hole.name).unwrap_or(ctx);
                let mut walk = WalkStep {
                    engine: self,
                    ctx: selected_ctx,
                    root_ctx: ctx,
                    child_scope: None,
                    policy,
                    fresh,
                    registry,
                    options,
                    deadline,
                };
                let chosen = if let Some(prefer_closed) = prefer_closed {
                    let mut choices = walk.all(&partial, hole)?;
                    if prefer_closed
                        && choices
                            .iter()
                            .any(|c| c.selection.partial.holes.len() < partial.holes.len())
                    {
                        choices.retain(|c| c.selection.partial.holes.len() < partial.holes.len());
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
                    walk.first(&partial, hole)?
                };
                let Some(selection) = chosen else {
                    return Ok(WalkReport {
                        outcome: WalkOutcome::Stuck,
                        steps,
                    });
                };
                // Every new child normally inherits its selected lexical
                // context. Abstraction is the one context-changing
                // production and supplies the actual opened scope.
                let inherited = selected_ctx.snapshot();
                let new_scope = walk.child_scope.take();
                scopes.remove(&hole.hole.name);
                for child in &selection.partial.holes {
                    if !partial
                        .holes
                        .iter()
                        .any(|old| old.hole.name == child.hole.name)
                    {
                        let scope = new_scope
                            .as_ref()
                            .filter(|(name, _)| name == &child.hole.name)
                            .map(|(_, c)| c.snapshot())
                            .unwrap_or_else(|| inherited.snapshot());
                        scopes.insert(child.hole.name.clone(), scope);
                    }
                }
                partial = selection.partial.clone();
                steps.push(Step { index, selection });
            }
            if partial.holes.is_empty() && partial.qtt_feasible(ctx)? {
                return Ok(WalkReport {
                    outcome: WalkOutcome::Complete { term: partial.term },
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

/// A selected partial is only a proposal. Generator descriptions are
/// consumed one at a time: later siblings do not allocate holes, ask the
/// solver, or consume random numbers.
struct WalkStep<'a> {
    engine: &'a mut LazyWalker,
    ctx: &'a TypingContext,
    root_ctx: &'a TypingContext,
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
        let valid = next.qtt_feasible(self.root_ctx)?;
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
                found.push((
                    Production {
                        replacement,
                        children: vec![],
                    },
                    Family::Literal,
                    None,
                ));
            }
        }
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
