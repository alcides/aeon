//! Candidate runtime satisfaction for the supported scalar example/require/CSV
//! goals. A failed runtime query is not a finite observed counterexample.
//! Other goal classes are explicit deferrals, not implicit successes.
use super::{
    Env, Evaluator, RuntimeError, RuntimeValue, Value, float,
    runtime_native_scalar::scalar_native_names,
};
use crate::{
    ast::{CoreValue, Term, TermNode, default_location},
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
    mutual: bool,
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
            } => (var_name, var_value, body, false, false),
            TermNode::Rec {
                var_name,
                var_value,
                body,
                mutual_group_id,
                ..
            } => (var_name, var_value, body, true, mutual_group_id.is_some()),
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

struct CandidateRuntime<'a> {
    evaluator: Evaluator<'a>,
    bindings: Vec<Binding<'a>>,
    indices: HashMap<Name, usize>,
    env: Env,
    computed: HashMap<Name, Value>,
    order: Vec<Name>,
    anchor: usize,
    observations: Vec<Observation>,
}
impl<'a> CandidateRuntime<'a> {
    fn new(
        original: &'a Term,
        completed: &'a Term,
        registry: &'a ConstructorRegistry,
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
        if binding.mutual {
            return Err(unsupported(
                "mutual runtime binding group is not ported at this seam",
            ));
        }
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

    fn needed(&self, name: &Name) -> Result<HashSet<usize>> {
        let mut required = HashSet::new();
        let mut pending = vec![name.clone()];
        let mut budget = 100_000;
        while let Some(name) = pending.pop() {
            let Some(&index) = self.indices.get(&name) else {
                continue;
            };
            if self.computed.contains_key(&name) || !required.insert(index) {
                continue;
            }
            let binding = &self.bindings[index];
            if binding.mutual {
                return Err(unsupported("mutual runtime dependency group is not ported"));
            }
            let mut visible = self.bindings[..index]
                .iter()
                .map(|b| (b.name.pretty().to_owned(), b.name.clone()))
                .collect::<HashMap<_, _>>();
            if binding.recursive {
                visible.insert(binding.name.pretty().into(), binding.name.clone());
            }
            let mut refs = HashSet::new();
            references(binding.value, &mut visible, &mut refs, &mut budget, 0)?;
            pending.extend(refs);
        }
        Ok(required)
    }

    fn compute_goal(&mut self, goal: &Goal) -> Result<()> {
        let needed = self.needed(&goal.function)?;
        for i in 0..self.bindings.len() {
            if needed.contains(&i) {
                self.bind(i)?;
            }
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
        if entry.property.is_some() {
            deferred = Some("sampled property checks are not ported".into());
        }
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
}
