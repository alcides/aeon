//! Candidate runtime satisfaction for the supported scalar example/require/CSV
//! goals. A failed runtime query is not a finite observed counterexample.
//! Other goal classes are explicit deferrals, not implicit successes.
use super::{
    Env, Evaluator, RuntimeError, RuntimeValue, Value, float,
    runtime_native_scalar::scalar_native_names,
};
use crate::{
    ast::{CoreValue, DecimalInt, Term, TermNode, default_location},
    decorators::{Goal, GoalKind, GoalLength, Metadata},
    inductives::ConstructorRegistry,
    name::Name,
    theorem_completion::get_holes,
};
use serde::Serialize;
use std::collections::{HashMap, HashSet};

#[derive(Debug, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum RuntimeSpecEnd {
    Passed,
    Rejected { function: Name, kind: GoalKind },
    Error { category: String, reason: String },
    ResourceLimit,
    Timeout,
    Unsupported { reason: String },
    Skipped { reason: String },
}
#[derive(Debug, Serialize)]
pub struct Observation {
    pub function: Name,
    pub kind: GoalKind,
    /// Real generated helper result, never a symbolic assertion.
    pub value: CoreValue,
}
#[derive(Debug, Serialize)]
pub struct RuntimeSpecReport {
    pub end: RuntimeSpecEnd,
    pub observations: Vec<Observation>,
    pub evaluated_bindings: Vec<Name>,
    pub output: String,
}
impl RuntimeSpecReport {
    pub fn skipped(reason: impl Into<String>) -> Self {
        Self {
            end: RuntimeSpecEnd::Skipped {
                reason: reason.into(),
            },
            observations: vec![],
            evaluated_bindings: vec![],
            output: String::new(),
        }
    }
    pub fn passed(&self) -> bool {
        matches!(self.end, RuntimeSpecEnd::Passed)
    }
}
type Result<T> = std::result::Result<T, RuntimeSpecEnd>;
fn unsupported(reason: impl Into<String>) -> RuntimeSpecEnd {
    RuntimeSpecEnd::Unsupported {
        reason: reason.into(),
    }
}
fn runtime_error(error: RuntimeError) -> RuntimeSpecEnd {
    match error {
        RuntimeError::ResourceLimit => RuntimeSpecEnd::ResourceLimit,
        RuntimeError::Timeout => RuntimeSpecEnd::Timeout,
        RuntimeError::UnsupportedNative(reason) => unsupported(reason),
        e => RuntimeSpecEnd::Error {
            category: e.category().into(),
            reason: format!("{e:?}"),
        },
    }
}
fn inventory_error(e: crate::theorem_completion::ProofError) -> RuntimeSpecEnd {
    if matches!(e, crate::theorem_completion::ProofError::ResourceLimit) {
        RuntimeSpecEnd::ResourceLimit
    } else {
        unsupported(format!("{e:?}"))
    }
}
const MAX_BINDINGS: usize = 512;

struct Binding<'a> {
    name: &'a Name,
    value: &'a Term,
    term: &'a Term,
    recursive: bool,
    mutual: Option<&'a DecimalInt>,
}
fn bindings(mut t: &Term) -> Result<Vec<Binding<'_>>> {
    let mut result = vec![];
    let mut names = HashSet::new();
    loop {
        let (name, value, body, recursive, mutual) = match &*t.node {
            TermNode::Let {
                var_name,
                var_value,
                body,
                ..
            } => (var_name, var_value, body, false, None),
            TermNode::Rec {
                var_name,
                var_value,
                body,
                mutual_group_id,
                ..
            } => (var_name, var_value, body, true, mutual_group_id.as_ref()),
            _ => break,
        };
        if result.len() >= MAX_BINDINGS {
            return Err(RuntimeSpecEnd::ResourceLimit);
        }
        if !names.insert(name.clone()) {
            return Err(unsupported("duplicate top-level runtime binding identity"));
        }
        result.push(Binding {
            name,
            value,
            term: t,
            recursive,
            mutual,
        });
        t = body;
    }
    Ok(result)
}
fn variable(n: &Name) -> Term {
    Term::new(TermNode::Var { name: n.clone() }, default_location())
}
fn with_tail(binding: &Binding<'_>) -> Term {
    let mut node = (*binding.term.node).clone();
    match &mut node {
        TermNode::Let { body, .. } | TermNode::Rec { body, .. } => *body = variable(binding.name),
        _ => unreachable!(),
    }
    Term::new(node, binding.term.loc.clone())
}
fn strip_wrappers(mut t: &Term) -> &Term {
    loop {
        t = match &*t.node {
            TermNode::TypeApplication { body, .. }
            | TermNode::RefinementApplication { body, .. }
            | TermNode::TypeAbstraction { body, .. }
            | TermNode::RefinementAbstraction { body, .. } => body,
            TermNode::Annotation { expr, .. } => expr,
            _ => return t,
        };
    }
}

// Source _require_slice walks exact Vars and resolves the host-expression
// free global reads in the visible lexical scope. This first native seam
// supports the actual scalar ABI only. Unknown native syntax is deferred,
// never a claim that the dependent global bindings were unnecessary.
fn references(
    t: &Term,
    visible: &mut HashMap<String, Name>,
    found: &mut HashSet<Name>,
    budget: &mut usize,
    depth: usize,
) -> Result<()> {
    *budget = budget.checked_sub(1).ok_or(RuntimeSpecEnd::ResourceLimit)?;
    if depth > 256 {
        return Err(RuntimeSpecEnd::ResourceLimit);
    }
    let add_local = |visible: &mut HashMap<String, Name>, n: &Name| {
        visible.insert(n.pretty().to_owned(), n.clone())
    };
    let restore = |visible: &mut HashMap<String, Name>, n: &Name, previous: Option<Name>| {
        if let Some(previous) = previous {
            visible.insert(n.pretty().to_owned(), previous);
        } else {
            visible.remove(n.pretty());
        }
    };
    use TermNode::*;
    match &*t.node {
        Var { name } => {
            found.insert(name.clone());
        }
        Application { fun, arg } => {
            if matches!(&*strip_wrappers(fun).node, Var { name } if name == &Name::new("native", 0))
            {
                let Literal {
                    literal: CoreValue::String(code),
                    ..
                } = &*strip_wrappers(arg).node
                else {
                    return Err(unsupported("dynamic native dependency is not ported"));
                };
                let names = scalar_native_names(code)
                    .ok_or_else(|| unsupported("non-scalar native dependency is not ported"))?;
                for name in names {
                    if let Some(n) = visible.get(&name) {
                        found.insert(n.clone());
                    }
                }
            }
            references(fun, visible, found, budget, depth + 1)?;
            references(arg, visible, found, budget, depth + 1)?;
        }
        Abstraction { var_name, body } => {
            let previous = add_local(visible, var_name);
            references(body, visible, found, budget, depth + 1)?;
            restore(visible, var_name, previous);
        }
        Let {
            var_name,
            var_value,
            body,
            ..
        } => {
            references(var_value, visible, found, budget, depth + 1)?;
            let previous = add_local(visible, var_name);
            references(body, visible, found, budget, depth + 1)?;
            restore(visible, var_name, previous);
        }
        Rec {
            var_name,
            var_value,
            body,
            mutual_group_id,
            ..
        } => {
            if mutual_group_id.is_some() {
                return Err(unsupported("mutual runtime dependencies are not ported"));
            }
            let previous = add_local(visible, var_name);
            references(var_value, visible, found, budget, depth + 1)?;
            references(body, visible, found, budget, depth + 1)?;
            restore(visible, var_name, previous);
        }
        If {
            cond,
            then,
            otherwise,
        } => {
            for branch in [cond, then, otherwise] {
                references(branch, visible, found, budget, depth + 1)?;
            }
        }
        RefinementApplication { body, refinement } => {
            references(body, visible, found, budget, depth + 1)?;
            references(refinement, visible, found, budget, depth + 1)?;
        }
        TypeApplication { body, .. }
        | TypeAbstraction { body, .. }
        | RefinementAbstraction { body, .. } => {
            references(body, visible, found, budget, depth + 1)?;
        }
        Annotation { expr, .. } => references(expr, visible, found, budget, depth + 1)?,
        Hole { .. } => return Err(unsupported("open runtime candidate")),
        // Source dependency inventory ignores erased implicit refinement
        // placeholders. Actual execution still rejects them if evaluated.
        Literal { .. } | ImplicitRefinementHole { .. } => {}
    }
    Ok(())
}

struct CandidateRuntime<'term, 'registry> {
    evaluator: Evaluator<'registry>,
    bindings: Vec<Binding<'term>>,
    indices: HashMap<Name, usize>,
    env: Env,
    computed: HashMap<Name, Value>,
    order: Vec<Name>,
    anchor: usize,
    observations: Vec<Observation>,
}
impl<'term, 'registry> CandidateRuntime<'term, 'registry> {
    fn new(
        original: &Term,
        completed: &'term Term,
        registry: &'registry ConstructorRegistry,
    ) -> Result<Self> {
        let source = bindings(original)?;
        let mut anchor = None;
        for (index, binding) in source.iter().enumerate() {
            if !get_holes(binding.value)
                .map_err(inventory_error)?
                .is_empty()
            {
                anchor = Some(index);
                break;
            }
        }
        let anchor = anchor.ok_or_else(|| unsupported("no hole-bearing runtime anchor"))?;
        let completed = bindings(completed)?;
        if source.len() != completed.len()
            || source.iter().zip(&completed).any(|(a, b)| a.name != b.name)
        {
            return Err(unsupported("candidate changed the top-level binding spine"));
        }
        let indices = completed
            .iter()
            .enumerate()
            .map(|(i, b)| (b.name.clone(), i))
            .collect();
        Ok(Self {
            evaluator: Evaluator::new(registry),
            bindings: completed,
            indices,
            env: 0,
            computed: HashMap::new(),
            order: vec![],
            anchor,
            observations: vec![],
        })
    }

    fn bind(&mut self, index: usize) -> Result<()> {
        let binding = &self.bindings[index];
        if self.computed.contains_key(binding.name) {
            return Ok(());
        }
        // Source prebind_prefix and _collect_expression_goals evaluate one
        // binding at a time with its tail replaced. Even a mutual Rec here
        // executes as a singleton group; do NOT tie unseen suffix siblings.
        // Requirement cache uses bind_group instead, with a different seam.
        let value = self
            .evaluator
            .eval(&with_tail(binding), self.env, 0)
            .map_err(runtime_error)?;
        if self
            .evaluator
            .deadline
            .is_some_and(|d| std::time::Instant::now() >= d)
        {
            return Err(RuntimeSpecEnd::Timeout);
        }
        self.env = self
            .evaluator
            .child(self.env, binding.name.clone(), value.clone())
            .map_err(runtime_error)?;
        self.computed.insert(binding.name.clone(), value);
        self.order.push(binding.name.clone());
        Ok(())
    }

    // Source _require_slice operates on the suffix starting at the current
    // anchor, not on the original whole group if that anchor is a later
    // member. All members of the same (contiguous) group in that suffix
    // are required, even when only one member's return is requested.
    fn group_range(&self, index: usize) -> Result<Option<std::ops::Range<usize>>> {
        let Some(gid) = self.bindings[index].mutual else {
            return Ok(None);
        };
        let mut start = index;
        while start > self.anchor && self.bindings[start - 1].mutual == Some(gid) {
            start -= 1;
        }
        let mut end = index + 1;
        while end < self.bindings.len() && self.bindings[end].mutual == Some(gid) {
            end += 1;
        }
        if self.bindings[self.anchor..start]
            .iter()
            .chain(&self.bindings[end..])
            .any(|b| b.mutual == Some(gid))
        {
            return Err(unsupported("noncontiguous mutual runtime group"));
        }
        Ok(Some(start..end))
    }

    fn needed(&self, name: &Name) -> Result<HashSet<usize>> {
        let mut required = HashSet::new();
        let mut pending = vec![name.clone()];
        let mut budget = 100_000;
        while let Some(name) = pending.pop() {
            let Some(&index) = self.indices.get(&name) else {
                continue;
            };
            // Prefix bindings are already evaluated separately by the source
            // prebind_prefix path and are not part of the requirement slice.
            if index < self.anchor {
                continue;
            }
            if !required.insert(index) {
                continue;
            }
            let binding = &self.bindings[index];
            let group = self.group_range(index)?;
            if self.computed.contains_key(&name)
                && group.as_ref().is_none_or(|r| {
                    r.clone()
                        .all(|i| self.computed.contains_key(self.bindings[i].name))
                })
            {
                continue;
            }
            let mut visible = self.bindings[..index]
                .iter()
                .map(|b| (b.name.pretty().to_owned(), b.name.clone()))
                .collect::<HashMap<_, _>>();
            if let Some(group) = group {
                for member in &self.bindings[group] {
                    visible.insert(member.name.pretty().to_owned(), member.name.clone());
                    pending.push(member.name.clone());
                }
            }
            if binding.recursive {
                visible.insert(binding.name.pretty().into(), binding.name.clone());
            }
            let mut refs = HashSet::new();
            references(binding.value, &mut visible, &mut refs, &mut budget, 0)?;
            pending.extend(refs);
        }
        Ok(required)
    }

    fn bind_group(&mut self, group: std::ops::Range<usize>) -> Result<()> {
        // CandidateEvaluationCache.evaluate rebuilds the *entire* contiguous
        // group once per not-yet-cached member, all against the same prior
        // context. Only after every member has evaluated does it extend the
        // context. Closures belonging to that evaluation share its own knots.
        // Reproducing two singleton bindings or one stale group closure would
        // lose actual cross-recursion and observable eager effects.
        if group
            .clone()
            .all(|i| self.computed.contains_key(self.bindings[i].name))
        {
            return Ok(());
        }
        for i in group.clone() {
            let member = self.bindings[i].name;
            if self.computed.contains_key(member) {
                continue;
            }
            let term = replace_suffix_tail(&self.bindings[group.clone()], variable(member));
            let value = self
                .evaluator
                .eval(&term, self.env, 0)
                .map_err(runtime_error)?;
            if self
                .evaluator
                .deadline
                .is_some_and(|d| std::time::Instant::now() >= d)
            {
                return Err(RuntimeSpecEnd::Timeout);
            }
            self.computed.insert(member.clone(), value);
            self.order.push(member.clone());
        }
        for i in group {
            let member = self.bindings[i].name;
            let value = self
                .computed
                .get(member)
                .expect("group members evaluated")
                .clone();
            self.env = self
                .evaluator
                .child(self.env, member.clone(), value)
                .map_err(runtime_error)?;
        }
        Ok(())
    }

    fn compute_goal(&mut self, goal: &Goal) -> Result<()> {
        if self.computed.contains_key(&goal.function) {
            return Ok(());
        }
        let needed = self.needed(&goal.function)?;
        let mut i = self.anchor;
        while i < self.bindings.len() {
            if needed.contains(&i) {
                if let Some(group) = self.group_range(i)? {
                    i = group.end;
                    self.bind_group(group)?;
                    continue;
                }
                self.bind(i)?;
            }
            i += 1;
        }
        Ok(())
    }

    fn observe_goal(&mut self, goal: &Goal) -> Result<bool> {
        if self
            .evaluator
            .deadline
            .is_some_and(|d| std::time::Instant::now() >= d)
        {
            return Err(RuntimeSpecEnd::Timeout);
        }
        let value = self
            .computed
            .get(&goal.function)
            .ok_or_else(|| unsupported("missing generated runtime helper identity"))?;
        // CSV generated helpers return a numeric squared error or an Int
        // mismatch count. Source as_objective_vector converts scores to finite
        // Float before deciding exact fit; preserve the actual raw value too.
        let (success, raw) = if goal.kind == GoalKind::Csv {
            let raw = match &**value {
                RuntimeValue::Int(number) => CoreValue::Int(crate::ast::DecimalInt(number.clone())),
                RuntimeValue::Float(number) => CoreValue::Float(number.to_bits()),
                _ => return Err(unsupported("expected numeric generated CSV helper")),
            };
            let score = float(
                &value
                    .number()
                    .ok_or_else(|| unsupported("expected numeric CSV score"))?,
            )
            .map_err(runtime_error)?;
            if !score.is_finite() {
                return Err(RuntimeSpecEnd::Error {
                    category: "InvalidIndividualException".into(),
                    reason: "nonfinite CSV objective score".into(),
                });
            }
            (score == 0.0, raw)
        } else {
            let RuntimeValue::Int(number) = &**value else {
                return Err(unsupported("expected scalar Int generated helper"));
            };
            (
                number == &0.into(),
                CoreValue::Int(crate::ast::DecimalInt(number.clone())),
            )
        };
        self.observations.push(Observation {
            function: goal.function.clone(),
            kind: goal.kind.clone(),
            value: raw,
        });
        Ok(success)
    }

    fn run(&mut self, goals: &[Goal], deferred: Option<String>) -> Result<RuntimeSpecEnd> {
        for index in 0..self.anchor {
            self.bind(index)?;
        }
        let sliced = goals.iter().any(|goal| goal.kind == GoalKind::Require);
        for goal in goals.iter().filter(|goal| goal.kind == GoalKind::Require) {
            self.compute_goal(goal)?;
            if !self.observe_goal(goal)? {
                return Ok(RuntimeSpecEnd::Rejected {
                    function: goal.function.clone(),
                    kind: goal.kind.clone(),
                });
            }
        }
        if goals
            .iter()
            .any(|goal| matches!(goal.kind, GoalKind::Example | GoalKind::Csv))
            && !sliced
        {
            // Source collection walks the candidate suffix once, even if an
            // unrelated binding fails; require-mode instead uses its cache.
            for index in self.anchor..self.bindings.len() {
                self.bind(index)?;
            }
        }
        // Source collects all expression helper values before converting
        // their numerical vectors. In require-mode keep that exact order and
        // one shared cache; an invalid score is not a reason to run fewer
        // of the already-requested evaluations than the source.
        if sliced {
            for goal in goals
                .iter()
                .filter(|goal| matches!(goal.kind, GoalKind::Example | GoalKind::Csv))
            {
                self.compute_goal(goal)?;
            }
        }
        let mut failed = None;
        for goal in goals
            .iter()
            .filter(|goal| matches!(goal.kind, GoalKind::Example | GoalKind::Csv))
        {
            if !self.observe_goal(goal)? && failed.is_none() {
                failed = Some(RuntimeSpecEnd::Rejected {
                    function: goal.function.clone(),
                    kind: goal.kind.clone(),
                });
            }
        }
        Ok(failed.unwrap_or_else(|| match deferred {
            Some(reason) => unsupported(reason),
            None => RuntimeSpecEnd::Passed,
        }))
    }
}

/// Internal runtime seam; callers must first complete independent
/// logical, ordinary compiler and bounded-CNF validation. The public gate lives in
/// synthesis_problem, which never calls this on an unverified candidate.
pub(crate) fn check_runtime(
    original: &Term,
    completed: &Term,
    metadata: &Metadata,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> RuntimeSpecReport {
    let mut goals = vec![];
    let mut deferred = None;
    for (_, entry) in &metadata.functions {
        for goal in entry.goals.iter().flatten() {
            if goals.contains(goal) {
                continue;
            }
            let expected = match goal.kind {
                GoalKind::Require => 0,
                GoalKind::Example | GoalKind::Csv => 1,
                _ => {
                    deferred = Some(format!("runtime goal {:?} is not ported", goal.kind));
                    continue;
                }
            };
            if !matches!(&goal.length, GoalLength::Integer(n) if n.0 == expected.into()) {
                return RuntimeSpecReport::skipped("unexpected scalar generated helper dimension");
            }
            goals.push(goal.clone());
        }
    }
    if goals.is_empty() {
        return RuntimeSpecReport {
            end: deferred.map_or(RuntimeSpecEnd::Passed, unsupported),
            observations: vec![],
            evaluated_bindings: vec![],
            output: String::new(),
        };
    }
    if timeout_ms == 0 {
        return RuntimeSpecReport {
            end: RuntimeSpecEnd::Timeout,
            observations: vec![],
            evaluated_bindings: vec![],
            output: String::new(),
        };
    }
    let deadline = std::time::Instant::now() + std::time::Duration::from_millis(timeout_ms.into());
    let mut runtime = match CandidateRuntime::new(original, completed, registry) {
        Ok(runtime) => runtime,
        Err(end) => {
            return RuntimeSpecReport {
                end,
                observations: vec![],
                evaluated_bindings: vec![],
                output: String::new(),
            };
        }
    };
    runtime.evaluator.deadline = Some(deadline);
    let mut end = runtime.run(&goals, deferred).unwrap_or_else(|end| end);
    if matches!(
        end,
        RuntimeSpecEnd::Passed | RuntimeSpecEnd::Rejected { .. }
    ) && std::time::Instant::now() >= deadline
    {
        end = RuntimeSpecEnd::Timeout;
    }
    RuntimeSpecReport {
        end,
        observations: runtime.observations,
        evaluated_bindings: runtime.order,
        output: runtime.evaluator.output,
    }
}

/// Sampled property results keep observed failures distinct from faults,
/// while retaining the source's numerical failure-count result whenever
/// every case genuinely ran. No speculative counterexample is fabricated.
#[derive(Debug, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum PropertyTrial {
    Passed,
    False,
    NonBoolean,
    Error { category: String },
    Timeout,
    ResourceLimit,
    Unsupported { reason: String },
}
#[derive(Debug, Serialize)]
pub struct PropertyOutcome {
    pub name: Name,
    pub trials: Vec<PropertyTrial>,
    pub failures: Option<usize>,
}
#[derive(Debug, Serialize)]
pub struct PropertyRuntimeReport {
    pub end: RuntimeSpecEnd,
    pub properties: Vec<PropertyOutcome>,
    pub output: String,
}
impl PropertyRuntimeReport {
    pub fn skipped(reason: impl Into<String>) -> Self {
        Self {
            end: RuntimeSpecEnd::Skipped {
                reason: reason.into(),
            },
            properties: vec![],
            output: String::new(),
        }
    }
    pub fn passed(&self) -> bool {
        matches!(self.end, RuntimeSpecEnd::Passed)
    }
}
fn property_call(corpus: &crate::property_sampling::PropertyCorpus, args: &[Term]) -> Term {
    args.iter().fold(variable(&corpus.name), |fun, arg| {
        Term::new(
            TermNode::Application {
                fun,
                arg: arg.clone(),
            },
            default_location(),
        )
    })
}
fn replace_suffix_tail(bindings: &[Binding<'_>], mut tail: Term) -> Term {
    for binding in bindings.iter().rev() {
        let mut node = (*binding.term.node).clone();
        match &mut node {
            TermNode::Let { body, .. } | TermNode::Rec { body, .. } => *body = tail,
            _ => unreachable!("binding spine"),
        }
        tail = Term::new(node, binding.term.loc.clone());
    }
    tail
}

/// Execute prebuilt call spines with a separately bound property prefix.
fn evaluate_property_calls(
    runtime: &mut CandidateRuntime<'_, '_>,
    name: &Name,
    calls: &[Term],
    deadline: std::time::Instant,
) -> (PropertyOutcome, Option<RuntimeSpecEnd>) {
    let mut outcome = PropertyOutcome {
        name: name.clone(),
        trials: vec![],
        failures: None,
    };
    let mut failures = 0;
    let mut first_error = None;
    for call in calls {
        if std::time::Instant::now() >= deadline {
            outcome.trials.push(PropertyTrial::Timeout);

            return (outcome, Some(RuntimeSpecEnd::Timeout));
        }
        let term = replace_suffix_tail(&runtime.bindings[runtime.anchor..], call.clone());
        let evaluated = runtime.evaluator.eval(&term, runtime.env, 0);
        let evaluated = if std::time::Instant::now() >= deadline {
            Err(RuntimeError::Timeout)
        } else {
            evaluated
        };
        match evaluated.as_deref() {
            Ok(RuntimeValue::Bool(true)) => outcome.trials.push(PropertyTrial::Passed),
            Ok(RuntimeValue::Bool(false)) => {
                outcome.trials.push(PropertyTrial::False);
                failures += 1;
            }
            Ok(_) => {
                outcome.trials.push(PropertyTrial::NonBoolean);
                failures += 1;
            }
            Err(RuntimeError::Timeout) => {
                outcome.trials.push(PropertyTrial::Timeout);

                return (outcome, Some(RuntimeSpecEnd::Timeout));
            }
            Err(RuntimeError::ResourceLimit) => {
                outcome.trials.push(PropertyTrial::ResourceLimit);

                return (outcome, Some(RuntimeSpecEnd::ResourceLimit));
            }
            Err(RuntimeError::UnsupportedNative(reason)) => {
                outcome.trials.push(PropertyTrial::Unsupported {
                    reason: reason.clone(),
                });

                return (outcome, Some(unsupported(reason.clone())));
            }
            Err(error) => {
                // Source counts a raised case as failure, but it does not
                // constitute an independently observed false predicate.
                let category = error.category().to_owned();
                outcome.trials.push(PropertyTrial::Error {
                    category: category.clone(),
                });
                failures += 1;
                if first_error.is_none() {
                    first_error = Some(RuntimeSpecEnd::Error {
                        category,
                        reason: format!("property {name} execution: {error:?}"),
                    });
                }
            }
        }
    }
    outcome.failures = Some(failures);
    (outcome, first_error)
}

/// Execute each fixed source-shaped corpus against the checked completed
/// program, as source make_property_fitness does. The static prefix is
/// evaluated once per property; each argument tuple executes the entire
/// suffix with that prefix, not a stale cached function value from a
/// previous trial or another candidate.
pub(crate) fn check_properties(
    original: &Term,
    completed: &Term,
    plan: &crate::property_sampling::PropertyPlan,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> PropertyRuntimeReport {
    use crate::property_sampling::PropertyPlan;
    let mut report = PropertyRuntimeReport {
        end: RuntimeSpecEnd::Passed,
        properties: vec![],
        output: String::new(),
    };
    let corpora = match plan {
        PropertyPlan::Ready { corpora } => corpora,
        PropertyPlan::Unsupported { reason } => {
            report.end = unsupported(reason.clone());
            return report;
        }
        PropertyPlan::ResourceLimit => {
            report.end = RuntimeSpecEnd::ResourceLimit;
            return report;
        }
        PropertyPlan::Timeout => {
            report.end = RuntimeSpecEnd::Timeout;
            return report;
        }
    };
    if corpora.is_empty() {
        return report;
    }
    let deadline = std::time::Instant::now() + std::time::Duration::from_millis(timeout_ms.into());
    let mut first_failure = None;
    let mut first_error = None;
    for corpus in corpora {
        let mut runtime = match CandidateRuntime::new(original, completed, registry) {
            Ok(runtime) => runtime,
            Err(end) => {
                report.end = end;
                return report;
            }
        };
        runtime.evaluator.deadline = Some(deadline);
        for i in 0..runtime.anchor {
            if let Err(end) = runtime.bind(i) {
                report.end = end;
                report.output.push_str(&runtime.evaluator.output);
                return report;
            }
        }
        let calls: Vec<_> = corpus
            .cases
            .iter()
            .map(|args| property_call(corpus, args))
            .collect();
        let (outcome, error) =
            evaluate_property_calls(&mut runtime, &corpus.name, &calls, deadline);
        let Some(failures) = outcome.failures else {
            report.end = error.unwrap_or(RuntimeSpecEnd::ResourceLimit);
            report.properties.push(outcome);
            report.output.push_str(&runtime.evaluator.output);
            return report;
        };
        if first_error.is_none() {
            first_error = error;
        }
        if failures > 0 && first_failure.is_none() {
            first_failure = Some(RuntimeSpecEnd::Rejected {
                function: corpus.name.clone(),
                kind: GoalKind::Property,
            });
        }
        report.properties.push(outcome);
        report.output.push_str(&runtime.evaluator.output);
    }
    report.end = first_error
        .or(first_failure)
        .unwrap_or(RuntimeSpecEnd::Passed);
    report
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ast::{DecimalInt, Type},
        decorators::FunctionMetadata,
        multiplicity::Multiplicity,
    };
    fn term(node: TermNode) -> Term {
        Term::new(node, default_location())
    }
    fn integer(n: i64) -> Term {
        term(TermNode::Literal {
            literal: CoreValue::Int(DecimalInt(n.into())),
            ty: Type::builtin("Int"),
        })
    }
    fn binding(name: &Name, value: Term, body: Term) -> Term {
        term(TermNode::Rec {
            var_name: name.clone(),
            var_type: Type::builtin("Int"),
            var_value: value,
            body,
            multiplicity: Multiplicity::Omega,
            decreasing_by: vec![],
            mutual_group_id: None,
            companions: vec![],
        })
    }
    fn scenario(score: i64) -> (Term, Term, Metadata, Name, Name) {
        let f = Name::new("f", 10);
        let g = Name::new("generated", 11);
        let hole = term(TermNode::Hole {
            name: Name::new("h", 13),
        });
        let helper = binding(&g, integer(score), integer(1));
        let original = binding(&f, hole, helper.clone());
        let completed = binding(&f, integer(2), helper);
        let goal = Goal {
            function: g.clone(),
            kind: GoalKind::Require,
            minimize: true,
            length: GoalLength::Integer(DecimalInt(0.into())),
        };
        let metadata = Metadata {
            functions: vec![(
                f.clone(),
                FunctionMetadata {
                    goals: Some(vec![goal.clone(), goal]),
                    ..FunctionMetadata::default()
                },
            )],
            core_queue: None,
        };
        (original, completed, metadata, f, g)
    }
    #[test]
    fn mutual_cache_slices_original_suffix_and_rejects_noncontiguous_group() {
        let f = Name::new("f", 1001);
        let g = Name::new("g", 1002);
        let h = Name::new("h", 1003);
        let goal = Name::new("goal", 1004);
        let make_group = |n: &Name, value: Term, body: Term| {
            let b = binding(n, value, body);
            let mut node = (*b.node).clone();
            let TermNode::Rec {
                mutual_group_id, ..
            } = &mut node
            else {
                panic!("rec")
            };
            *mutual_group_id = Some(DecimalInt(77.into()));
            term(node)
        };
        let complete = make_group(
            &f,
            integer(1),
            make_group(&g, integer(2), binding(&goal, variable(&g), integer(0))),
        );
        let original = make_group(
            &f,
            term(TermNode::Hole { name: h.clone() }),
            make_group(&g, integer(2), binding(&goal, variable(&g), integer(0))),
        );
        let reg = ConstructorRegistry::default();
        let mut runtime = CandidateRuntime::new(&original, &complete, &reg).unwrap();
        assert_eq!(runtime.group_range(1).unwrap(), Some(0..2));
        let req = Goal {
            function: goal.clone(),
            kind: GoalKind::Require,
            minimize: true,
            length: GoalLength::Integer(DecimalInt(0.into())),
        };
        assert!(runtime.compute_goal(&req).is_ok());
        assert_eq!(runtime.order, vec![f.clone(), g.clone(), goal.clone()]);
        assert!(runtime.compute_goal(&req).is_ok());
        assert_eq!(runtime.order.len(), 3);
        let later_anchor = make_group(
            &f,
            integer(1),
            make_group(
                &g,
                term(TermNode::Hole { name: h.clone() }),
                binding(&goal, variable(&g), integer(0)),
            ),
        );
        let mut later = CandidateRuntime::new(&later_anchor, &complete, &reg).unwrap();
        assert_eq!(later.group_range(1).unwrap(), Some(1..2));
        assert!(later.bind(0).is_ok());
        assert!(later.compute_goal(&req).is_ok());
        assert_eq!(later.order, vec![f.clone(), g.clone(), goal.clone()]);
        let split = make_group(
            &f,
            integer(1),
            binding(
                &h,
                integer(2),
                make_group(&g, integer(3), binding(&goal, variable(&g), integer(0))),
            ),
        );
        let split_original = make_group(
            &f,
            term(TermNode::Hole {
                name: Name::new("candidate", 0),
            }),
            binding(
                &h,
                integer(2),
                make_group(&g, integer(3), binding(&goal, variable(&g), integer(0))),
            ),
        );
        let mut split_runtime = CandidateRuntime::new(&split_original, &split, &reg).unwrap();
        assert!(matches!(
            split_runtime.compute_goal(&req),
            Err(RuntimeSpecEnd::Unsupported { .. })
        ));
    }

    #[test]
    fn zero_deadline_resource_and_deferred_goals_cannot_be_accepted() {
        let (original, completed, mut metadata, _, g) = scenario(0);
        let registry = ConstructorRegistry::default();
        let check = check_runtime(&original, &completed, &metadata, &registry, 0);
        assert!(matches!(check.end, RuntimeSpecEnd::Timeout));
        assert!(check.evaluated_bindings.is_empty() && check.observations.is_empty());
        let mut runtime = CandidateRuntime::new(&original, &completed, &registry).unwrap();
        runtime.evaluator.fuel = 0;
        assert!(matches!(
            runtime.bind(1),
            Err(RuntimeSpecEnd::ResourceLimit)
        ));
        metadata.functions[0].1.bounded_cnf = Some(DecimalInt(1.into()));
        let blocked = crate::bounded_cnf::check_program(&completed, &metadata);
        assert!(!blocked.passed());
        metadata.functions[0].1.bounded_cnf = None;
        metadata.functions[0].1.goals.as_mut().unwrap().push(Goal {
            function: g.clone(),
            kind: GoalKind::Size,
            minimize: true,
            length: GoalLength::Integer(DecimalInt(1.into())),
        });
        let blocked = check_runtime(&original, &completed, &metadata, &registry, 1000);
        assert!(matches!(blocked.end, RuntimeSpecEnd::Unsupported { .. }));
        assert_eq!(blocked.evaluated_bindings, vec![g]);
    }
    #[test]
    fn csv_uses_finite_float_vector_and_raw_value() {
        let (original, completed, mut metadata, _, g) = scenario(0);
        metadata.functions[0].1.goals = Some(vec![Goal {
            function: g.clone(),
            kind: GoalKind::Csv,
            minimize: true,
            length: GoalLength::Integer(DecimalInt(1.into())),
        }]);
        let registry = ConstructorRegistry::default();
        for (value, expected) in [
            (0.0, "pass"),
            (0.25, "reject"),
            (f64::INFINITY, "error"),
            (f64::NAN, "error"),
        ] {
            let mut runtime = CandidateRuntime::new(&original, &completed, &registry).unwrap();
            runtime
                .computed
                .insert(g.clone(), std::rc::Rc::new(RuntimeValue::Float(value)));
            let result = runtime.observe_goal(&metadata.functions[0].1.goals.as_ref().unwrap()[0]);
            match expected {
                "pass" => assert!(result.unwrap()),
                "reject" => assert!(!result.unwrap()),
                _ => assert!(matches!(result, Err(RuntimeSpecEnd::Error { .. }))),
            }
        }
        let mut runtime = CandidateRuntime::new(&original, &completed, &registry).unwrap();
        runtime.computed.insert(
            g.clone(),
            std::rc::Rc::new(RuntimeValue::Int(num_bigint::BigInt::from(10).pow(400))),
        );
        assert!(
            matches!(runtime.observe_goal(&metadata.functions[0].1.goals.as_ref().unwrap()[0]),Err(RuntimeSpecEnd::Error{category,..}) if category=="OverflowError")
        );
    }

    #[test]
    fn duplicate_requirement_helpers_evaluate_once_and_false_stops() {
        for score in [0, 1] {
            let (original, completed, mut metadata, f, g) = scenario(score);
            let extra = Goal {
                function: f.clone(),
                kind: GoalKind::Example,
                minimize: true,
                length: GoalLength::Integer(DecimalInt(1.into())),
            };
            metadata.functions[0].1.goals.as_mut().unwrap().push(extra);
            let report = check_runtime(
                &original,
                &completed,
                &metadata,
                &ConstructorRegistry::default(),
                1000,
            );
            assert!(matches!(report.end, RuntimeSpecEnd::Rejected { .. }));
            assert_eq!(
                report
                    .evaluated_bindings
                    .iter()
                    .filter(|n| **n == g)
                    .count(),
                1
            );
            if score == 1 {
                assert_eq!(report.evaluated_bindings, vec![g]);
                assert_eq!(report.observations.len(), 1);
            } else {
                assert_eq!(report.evaluated_bindings, vec![g, f]);
                assert_eq!(report.observations.len(), 2);
            }
        }
    }
    #[test]
    fn actual_scalar_native_reads_respect_lexical_shadowing_and_reject_unknown_syntax() {
        let global = Name::new("x", 10);
        let local = Name::new("x", 11);
        let native = |code: &str| {
            term(TermNode::Application {
                fun: variable(&Name::new("native", 0)),
                arg: term(TermNode::Literal {
                    literal: CoreValue::String(code.into()),
                    ty: Type::builtin("String"),
                }),
            })
        };
        let mut scope = HashMap::from([("x".into(), global.clone())]);
        let mut found = HashSet::new();
        references(
            &term(TermNode::Abstraction {
                var_name: local.clone(),
                body: native("x + 1"),
            }),
            &mut scope,
            &mut found,
            &mut 1000,
            0,
        )
        .unwrap();
        assert!(found.contains(&local));
        assert!(!found.contains(&global));
        assert!(matches!(
            references(
                &native("globals()['x']"),
                &mut scope,
                &mut found,
                &mut 1000,
                0
            ),
            Err(RuntimeSpecEnd::Unsupported { .. })
        ));
    }
    #[test]
    fn actual_property_trials_keep_errors_and_partial_timeout_separate() {
        let f = Name::new("f", 70);
        let law = Name::new("law", 71);
        let x = Name::new("x", 72);
        let app = |op: &str, a: Term, b: Term| {
            term(TermNode::Application {
                fun: term(TermNode::Application {
                    fun: variable(&Name::new(op, 0)),
                    arg: a,
                }),
                arg: b,
            })
        };
        let value = term(TermNode::If {
            cond: app("==", variable(&x), integer(0)),
            then: app("==", app("/", integer(1), integer(0)), integer(0)),
            otherwise: term(TermNode::Literal {
                literal: CoreValue::Bool(true),
                ty: Type::builtin("Bool"),
            }),
        });
        let closure = term(TermNode::Abstraction {
            var_name: x.clone(),
            body: value,
        });
        let law_term = binding(&law, closure, integer(1));
        let original = binding(
            &f,
            term(TermNode::Hole {
                name: Name::new("h", 73),
            }),
            law_term.clone(),
        );
        let completed = binding(&f, integer(2), law_term);
        let plan = crate::property_sampling::PropertyPlan::Ready {
            corpora: vec![crate::property_sampling::PropertyCorpus {
                name: law,
                args: vec![(x, Type::builtin("Int"))],
                cases: vec![vec![integer(0)], vec![integer(1)]],
                case_types: vec![vec![Type::builtin("Int")], vec![Type::builtin("Int")]],
            }],
        };
        let registry = ConstructorRegistry::default();
        let report = check_properties(&original, &completed, &plan, &registry, 1000);
        assert!(matches!(report.end, RuntimeSpecEnd::Error { .. }));
        assert_eq!(report.properties[0].failures, Some(1));
        assert!(
            matches!(&report.properties[0].trials[0],PropertyTrial::Error{category} if category=="ZeroDivisionError")
        );
        assert!(matches!(
            report.properties[0].trials[1],
            PropertyTrial::Passed
        ));
        let expired = check_properties(&original, &completed, &plan, &registry, 0);
        assert!(matches!(expired.end, RuntimeSpecEnd::Timeout));
        assert_eq!(expired.properties[0].failures, None);
    }
}

#[path = "runtime_fitness.rs"]
mod runtime_fitness;
pub use runtime_fitness::{BundledFitness, FitnessReport, objective_bits};
