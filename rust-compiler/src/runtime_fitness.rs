//! Problem-local bundled numeric fitness. This is intentionally distinct
//! from the strict satisfaction gate: a finite nonzero error objective is
//! a score, not a proof failure. Prefix effects and helper order are real.
use super::*;
use crate::{
    decorators::{GoalKind, GoalLength},
    search_walk::WalkError,
    synthesis_assessment::SizePlan,
};
use std::time::{Duration, Instant};

fn invalid(reason: impl Into<String>) -> RuntimeSpecEnd {
    RuntimeSpecEnd::Error {
        category: "InvalidIndividualException".into(),
        reason: reason.into(),
    }
}
fn walk_error(error: WalkError) -> RuntimeSpecEnd {
    match error {
        WalkError::ResourceLimit => RuntimeSpecEnd::ResourceLimit,
        WalkError::Timeout => RuntimeSpecEnd::Timeout,
        WalkError::Unsupported { reason } => unsupported(reason),
    }
}
fn dimension(length: &GoalLength) -> Result<usize> {
    let n = match length {
        GoalLength::Integer(n) if n.0.sign() == num_bigint::Sign::Minus => 0,
        GoalLength::Integer(n) => {
            usize::try_from(&n.0).map_err(|_| RuntimeSpecEnd::ResourceLimit)?
        }
        GoalLength::Boolean(b) => usize::from(*b),
    };
    if n > 100_000 {
        return Err(RuntimeSpecEnd::ResourceLimit);
    }
    if n == 0 {
        return Err(invalid("nonpositive objective dimension"));
    }
    Ok(n)
}

// Unicode 15.0 Decimal_Number zero code points, matching the pinned
// CPython 3.12 reference. These are decimal digits, not every numeric
// character (e.g. superscripts cannot be parsed by Python float).
const DECIMAL_ZERO: &[u32] = &[
    0x30, 0x660, 0x6f0, 0x7c0, 0x966, 0x9e6, 0xa66, 0xae6, 0xb66, 0xbe6, 0xc66, 0xce6, 0xd66,
    0xde6, 0xe50, 0xed0, 0xf20, 0x1040, 0x1090, 0x17e0, 0x1810, 0x1946, 0x19d0, 0x1a80, 0x1a90,
    0x1b50, 0x1bb0, 0x1c40, 0x1c50, 0xa620, 0xa8d0, 0xa900, 0xa9d0, 0xa9f0, 0xaa50, 0xabf0, 0xff10,
    0x104a0, 0x10d30, 0x11066, 0x110f0, 0x11136, 0x111d0, 0x112f0, 0x11450, 0x114d0, 0x11650,
    0x116c0, 0x11730, 0x118e0, 0x11950, 0x11c50, 0x11d50, 0x11da0, 0x11f50, 0x16a60, 0x16ac0,
    0x16b50, 0x1d7ce, 0x1d7d8, 0x1d7e2, 0x1d7ec, 0x1d7f6, 0x1e140, 0x1e2f0, 0x1e4f0, 0x1e950,
    0x1fbf0,
];
fn string_float(s: &str) -> Result<f64> {
    if s.len() > 1_000_000 {
        return Err(RuntimeSpecEnd::ResourceLimit);
    }
    let mut ascii = String::new();
    for c in s.trim_matches(char::is_whitespace).chars() {
        if c.is_ascii() {
            ascii.push(c);
            continue;
        }
        let v = c as u32;
        let index = DECIMAL_ZERO.partition_point(|zero| *zero <= v);
        let Some(zero) = index.checked_sub(1).map(|i| DECIMAL_ZERO[i]) else {
            return Err(invalid("invalid numeric string"));
        };
        if v - zero > 9 {
            return Err(invalid("invalid numeric string"));
        }
        ascii.push((b'0' + (v - zero) as u8) as char);
    }
    let bytes = ascii.as_bytes();
    let mut number = String::with_capacity(ascii.len());
    for (i, &b) in bytes.iter().enumerate() {
        if b == b'_' {
            if i == 0
                || !bytes[i - 1].is_ascii_digit()
                || !bytes.get(i + 1).is_some_and(u8::is_ascii_digit)
            {
                return Err(invalid("invalid numeric separator"));
            }
        } else {
            number.push(b as char);
        }
    }
    number
        .parse::<f64>()
        .map_err(|_| invalid("invalid numeric string"))
}

fn scalar_score(value: &RuntimeValue) -> Result<f64> {
    let score = if let Some(number) = value.number() {
        float(&number).map_err(|_| invalid("numeric overflow"))?
    } else {
        match value {
            RuntimeValue::String(s) => string_float(s)?,
            // Aeon's actual NDArray and read-only views are custom
            // Sequence/owner objects, not Python lists or float-convertible
            // objects. Do not conflate these with NumPy arrays.
            _ => return Err(invalid("not a scalar numeric objective")),
        }
    };
    if !score.is_finite() {
        return Err(invalid("nonfinite objective"));
    }
    Ok(score)
}
fn objective_vector(value: &Value, length: &GoalLength) -> Result<Vec<f64>> {
    let n = dimension(length)?;
    let elements = match &**value {
        RuntimeValue::Tuple(xs) => Some(xs.clone()),
        RuntimeValue::Array(_) | RuntimeValue::ManagedArray(_) => {
            Some(value.array_values().map_err(runtime_error)?)
        }
        _ => None,
    };
    match elements {
        Some(xs) if xs.len() == n => xs.iter().map(|x| scalar_score(x)).collect(),
        Some(_) => Err(invalid("objective vector length mismatch")),
        None if n == 1 => Ok(vec![scalar_score(value)?]),
        None => Err(invalid("expected a list or tuple objective")),
    }
}

/// Standalone conversion probe exercises the same runtime value conversion
/// as compiled fitness; no Python or substitute score path.
pub fn objective_bits(value: &CoreValue, tuple: bool, length: &GoalLength) -> Result<Vec<String>> {
    let value = if tuple {
        let CoreValue::Array(xs) = value else {
            return Err(invalid("tuple probe needs elements"));
        };
        super::super::val(RuntimeValue::Tuple(
            xs.iter().map(super::super::literal).collect(),
        ))
    } else {
        super::super::literal(value)
    };
    Ok(objective_vector(&value, length)?
        .into_iter()
        .map(|v| v.to_bits().to_string())
        .collect())
}

fn is_expression(g: &Goal) -> bool {
    matches!(
        g.kind,
        GoalKind::Expression | GoalKind::Example | GoalKind::Csv | GoalKind::Constraint
    )
}
fn require_zero(value: &RuntimeValue) -> bool {
    match value {
        RuntimeValue::Int(n) => n == &0.into(),
        RuntimeValue::Bool(b) => !b,
        RuntimeValue::Float(f) => *f == 0.0,
        _ => false,
    }
}

#[derive(Debug, Serialize)]
pub struct FitnessReport {
    pub end: RuntimeSpecEnd,
    pub score_bits: Vec<String>,
    /// Prefix effects arrive exactly once; suffix output belongs to the
    /// individual invocation. No diagnostic or measurement is synthesized.
    pub output: String,
    pub evaluated_bindings: Vec<Name>,
}
struct LastCandidate {
    program: Term,
    env: Env,
    computed: HashMap<Name, Value>,
    failures: HashSet<Name>,
}

/// One problem-local native evaluator retains the static prefix environment
/// across candidate calls. In particular closure environment IDs and mutable
/// array aliases remain valid. Environments are not truncated or cloned
/// speculatively: a retained prefix array could hold a candidate closure.
/// Runtime's binding budget remains a hard, explicit resource guard.
pub struct BundledFitness<'registry> {
    registry: &'registry ConstructorRegistry,
    properties: Vec<(Name, Vec<Term>)>,
    evaluator: Option<Evaluator<'registry>>,
    goals: Vec<Goal>,
    sizes: Vec<Option<SizePlan>>,
    spine: Vec<Name>,
    anchor: usize,
    dynamic: bool,
    prefix_env: Env,
    prefix_computed: HashMap<Name, Value>,
    setup_order: Vec<Name>,
    last: Option<LastCandidate>,
}
fn deadline(ms: u32) -> Result<Instant> {
    if ms == 0 {
        return Err(RuntimeSpecEnd::Timeout);
    }
    Ok(Instant::now() + Duration::from_millis(ms.into()))
}

fn make_runtime<'term, 'registry>(
    evaluator: Evaluator<'registry>,
    bindings: Vec<Binding<'term>>,
    anchor: usize,
    env: Env,
    computed: HashMap<Name, Value>,
) -> CandidateRuntime<'term, 'registry> {
    let indices = bindings
        .iter()
        .enumerate()
        .map(|(i, b)| (b.name.clone(), i))
        .collect();
    CandidateRuntime {
        evaluator,
        bindings,
        indices,
        env,
        computed,
        order: vec![],
        anchor,
        observations: vec![],
    }
}

impl<'registry> BundledFitness<'registry> {
    pub fn new(
        original: &Term,
        function: &Name,
        goals: &[Goal],
        registry: &'registry ConstructorRegistry,
        timeout_ms: u32,
    ) -> Result<Self> {
        Self::with_properties(original, function, goals, &[], registry, timeout_ms)
    }

    pub fn with_properties(
        original: &Term,
        function: &Name,
        goals: &[Goal],
        corpora: &[crate::property_sampling::PropertyCorpus],
        registry: &'registry ConstructorRegistry,
        timeout_ms: u32,
    ) -> Result<Self> {
        let properties: Vec<_> = corpora
            .iter()
            .map(|corpus| {
                (
                    corpus.name.clone(),
                    corpus
                        .cases
                        .iter()
                        .map(|args| property_call(corpus, args))
                        .collect(),
                )
            })
            .collect();
        if !goals
            .iter()
            .filter(|g| g.kind == GoalKind::Property)
            .map(|g| &g.function)
            .eq(properties.iter().map(|(name, _)| name))
        {
            return Err(unsupported("missing or misordered native property corpus"));
        }
        if goals.iter().any(|g| {
            !matches!(
                g.kind,
                GoalKind::Size
                    | GoalKind::Require
                    | GoalKind::Expression
                    | GoalKind::Example
                    | GoalKind::Csv
                    | GoalKind::Constraint
                    | GoalKind::Property
                    | GoalKind::Cputime
                    | GoalKind::Energy
            )
        }) {
            return Err(unsupported("unavailable native fitness kind"));
        }
        let sizes = goals
            .iter()
            .map(|g| {
                if g.kind == GoalKind::Size {
                    SizePlan::new(original, &g.function)
                        .map(Some)
                        .map_err(walk_error)
                } else {
                    Ok(None)
                }
            })
            .collect::<Result<Vec<_>>>()?;
        let source = bindings(original)?;
        let spine = source.iter().map(|b| b.name.clone()).collect::<Vec<_>>();
        let anchor = source
            .iter()
            .position(|b| b.name == function)
            .ok_or_else(|| unsupported("missing source fitness anchor"))?;
        let mut dynamic = false;
        for binding in &source[..anchor] {
            if !get_holes(binding.value)
                .map_err(inventory_error)?
                .is_empty()
            {
                dynamic = true;
                break;
            }
        }
        let needs_runtime = goals
            .iter()
            .any(|g| !matches!(g.kind, GoalKind::Size | GoalKind::Property));
        let mut result = Self {
            registry,
            properties,
            evaluator: None,
            goals: goals.to_vec(),
            sizes,
            spine,
            anchor,
            dynamic: needs_runtime && dynamic,
            prefix_env: 0,
            prefix_computed: HashMap::new(),
            setup_order: vec![],
            last: None,
        };
        if needs_runtime || !result.properties.is_empty() {
            let mut runtime =
                make_runtime(Evaluator::new(registry), source, anchor, 0, HashMap::new());
            runtime.evaluator.deadline = Some(deadline(timeout_ms)?);
            if needs_runtime && !dynamic {
                for i in 0..anchor {
                    runtime.bind(i)?;
                }
                result.prefix_env = runtime.env;
                result.prefix_computed = runtime.computed;
                result.setup_order = runtime.order;
            }
            result.evaluator = Some(runtime.evaluator);
        }
        Ok(result)
    }

    pub fn take_setup_effects(&mut self) -> (Vec<Name>, String) {
        let output = self
            .evaluator
            .as_mut()
            .map(|e| std::mem::take(&mut e.output))
            .unwrap_or_default();
        (std::mem::take(&mut self.setup_order), output)
    }

    fn score_inner(
        &self,
        completed: &Term,
        runtime: &mut CandidateRuntime<'_, '_>,
        prefix_env: Env,
        failures: &mut HashSet<Name>,
        requirements_only: bool,
    ) -> Result<Vec<f64>> {
        let goals = &self.goals;
        let sliced = goals.iter().any(|g| g.kind == GoalKind::Require);
        let sizes = &self.sizes;
        let mut properties = self.properties.iter();
        let compute_cached = |runtime: &mut CandidateRuntime<'_, '_>,
                              failures: &mut HashSet<Name>,
                              goal: &Goal|
         -> Result<Value> {
            if failures.contains(&goal.function) {
                return Err(invalid("cached helper evaluation failure"));
            }
            if let Some(value) = runtime.computed.get(&goal.function) {
                return Ok(value.clone());
            }
            let evaluation = (|| {
                runtime.compute_goal(goal)?;
                if let Some(value) = runtime.computed.get(&goal.function) {
                    return Ok(value.clone());
                }
                let value = runtime
                    .evaluator
                    .eval(&variable(&goal.function), runtime.env, 0)
                    .map_err(runtime_error)?;
                runtime
                    .computed
                    .insert(goal.function.clone(), value.clone());
                Ok(value)
            })();
            if matches!(evaluation, Err(RuntimeSpecEnd::Error { .. })) {
                failures.insert(goal.function.clone());
            }
            evaluation
        };
        for goal in goals.iter().filter(|g| g.kind == GoalKind::Require) {
            let value = compute_cached(runtime, failures, goal)?;
            if !require_zero(&value) {
                return Err(RuntimeSpecEnd::Rejected {
                    function: goal.function.clone(),
                    kind: GoalKind::Require,
                });
            }
        }
        if requirements_only {
            return Ok(vec![]);
        }
        let mut expression_values = HashMap::new();
        let expression_functions = goals
            .iter()
            .filter(|g| is_expression(g))
            .map(|g| &g.function)
            .collect::<HashSet<_>>();
        if !expression_functions.is_empty() {
            if sliced {
                for goal in goals
                    .iter()
                    .filter(|g| expression_functions.contains(&g.function))
                {
                    let value = compute_cached(runtime, failures, goal)?;
                    expression_values.insert(goal.function.clone(), value);
                }
            } else {
                // Source collects all suffix expressions *before* converting
                // any vector, even unrelated failing bindings.
                for i in runtime.anchor..runtime.bindings.len() {
                    runtime.bind(i)?;
                }
                for goal in goals.iter().filter(|g| is_expression(g)) {
                    if runtime
                        .indices
                        .get(&goal.function)
                        .is_some_and(|i| *i >= runtime.anchor)
                        && let Some(value) = runtime.computed.get(&goal.function)
                    {
                        expression_values.insert(goal.function.clone(), value.clone());
                    }
                }
            }
        }
        let mut scores = vec![];
        for (goal, size) in goals.iter().zip(sizes) {
            if goal.kind == GoalKind::Require {
                continue;
            }
            if let Some(size) = size {
                scores.push(size.score(completed).map_err(walk_error)?);
            } else if goal.kind == GoalKind::Property {
                let (name, calls) = properties
                    .next()
                    .ok_or_else(|| unsupported("missing property calls"))?;
                let deadline = runtime.evaluator.deadline.ok_or(RuntimeSpecEnd::Timeout)?;
                let mut property = make_runtime(
                    Evaluator::new(self.registry),
                    bindings(completed)?,
                    self.anchor,
                    0,
                    HashMap::new(),
                );
                property.evaluator.deadline = Some(deadline);
                let result = (|| {
                    for i in 0..property.anchor {
                        property.bind(i)?;
                    }
                    let (outcome, error) =
                        evaluate_property_calls(&mut property, name, calls, deadline);
                    outcome
                        .failures
                        .map(|n| n as f64)
                        .ok_or_else(|| error.unwrap_or(RuntimeSpecEnd::ResourceLimit))
                })();
                runtime.order.extend(property.order);
                runtime
                    .evaluator
                    .output
                    .push_str(&property.evaluator.output);
                scores.extend(objective_vector(
                    &super::super::val(RuntimeValue::Float(result?)),
                    &goal.length,
                )?);
            } else if matches!(goal.kind, GoalKind::Cputime | GoalKind::Energy) {
                use crate::resource_meters::{self, MeterError};
                // Even with a numeric helper cache, resource goals measure
                // the entire actual suffix afresh around the real thunk.
                let term = replace_suffix_tail(
                    &runtime.bindings[runtime.anchor..],
                    variable(&goal.function),
                );
                let thunk = || {
                    runtime
                        .evaluator
                        .eval(&term, prefix_env, 0)
                        .map(|_| ())
                        .map_err(runtime_error)
                };
                let measured = match goal.kind {
                    GoalKind::Cputime => resource_meters::measure_cputime(thunk),
                    GoalKind::Energy => resource_meters::measure_energy(thunk),
                    _ => unreachable!(),
                }
                .map_err(|e| match e {
                    MeterError::Evaluation(end) => end,
                    MeterError::Unavailable(reason) => unsupported(reason),
                    MeterError::Read(error) => invalid(format!("energy meter: {error}")),
                })?;
                scores.extend(objective_vector(
                    &super::super::val(RuntimeValue::Float(measured)),
                    &goal.length,
                )?);
            } else if is_expression(goal) {
                let value = if let Some(value) = expression_values.get(&goal.function) {
                    value.clone()
                } else {
                    let term = replace_suffix_tail(
                        &runtime.bindings[runtime.anchor..],
                        variable(&goal.function),
                    );
                    runtime
                        .evaluator
                        .eval(&term, prefix_env, 0)
                        .map_err(runtime_error)?
                };
                scores.extend(objective_vector(&value, &goal.length)?);
            } else {
                return Err(unsupported("unavailable bundled objective"));
            }
        }
        Ok(scores)
    }

    fn score(
        &mut self,
        completed: &Term,
        timeout_ms: u32,
        requirements_only: bool,
    ) -> (Result<Vec<f64>>, Vec<Name>, String) {
        let prepared = (|| {
            let deadline = deadline(timeout_ms)?;
            if !get_holes(completed).map_err(inventory_error)?.is_empty() {
                return Err(invalid("open candidate"));
            }
            let complete = bindings(completed)?;
            if complete.len() != self.spine.len()
                || complete.iter().zip(&self.spine).any(|(b, n)| b.name != n)
            {
                return Err(unsupported("candidate changed the top-level binding spine"));
            }
            Ok((complete, deadline))
        })();
        let (complete, deadline) = match prepared {
            Ok(x) => x,
            Err(e) => return (Err(e), vec![], String::new()),
        };
        let Some(mut evaluator) = self.evaluator.take() else {
            // Size-only/no-goal mode never executes even a failing prefix.
            return (
                self.sizes
                    .iter()
                    .flatten()
                    .map(|p| p.score(completed).map_err(walk_error))
                    .collect(),
                vec![],
                String::new(),
            );
        };
        evaluator.deadline = Some(deadline);
        evaluator.fuel = 1_000_000;
        let mut runtime = make_runtime(
            evaluator,
            complete,
            self.anchor,
            self.prefix_env,
            self.prefix_computed.clone(),
        );
        let mut order = std::mem::take(&mut self.setup_order);
        let sliced = self.goals.iter().any(|g| g.kind == GoalKind::Require);
        let mut failures = HashSet::new();
        let mut invoked = false;
        let result = (|| {
            if self.dynamic {
                for i in 0..self.anchor {
                    runtime.bind(i)?;
                }
            }
            let prefix_env = runtime.env;
            if sliced
                && let Some(last) = self.last.take()
                && last.program.source_eq(completed)
            {
                runtime.env = last.env;
                runtime.computed = last.computed;
                failures = last.failures;
            }
            invoked = true;
            self.score_inner(
                completed,
                &mut runtime,
                prefix_env,
                &mut failures,
                requirements_only,
            )
        })();
        // Preserve the most recent source candidate cache, including ordinary
        // helper failures. Hard native faults are not cached as rejections.
        if sliced
            && invoked
            && !matches!(
                &result,
                Err(RuntimeSpecEnd::Timeout
                    | RuntimeSpecEnd::ResourceLimit
                    | RuntimeSpecEnd::Unsupported { .. })
            )
        {
            self.last = Some(LastCandidate {
                program: completed.clone(),
                env: runtime.env,
                computed: runtime.computed,
                failures,
            });
        }
        order.extend(runtime.order);
        let output = std::mem::take(&mut runtime.evaluator.output);
        self.evaluator = Some(runtime.evaluator);
        let result = if Instant::now() >= deadline {
            Err(RuntimeSpecEnd::Timeout)
        } else {
            result
        };
        (result, order, output)
    }

    pub fn evaluate(&mut self, completed: &Term, timeout_ms: u32) -> FitnessReport {
        let (result, evaluated_bindings, output) = self.score(completed, timeout_ms, false);
        let (end, score_bits) = match result {
            Ok(scores) => (
                RuntimeSpecEnd::Passed,
                scores
                    .into_iter()
                    .map(|v| v.to_bits().to_string())
                    .collect(),
            ),
            Err(end) => (end, vec![]),
        };
        FitnessReport {
            end,
            score_bits,
            output,
            evaluated_bindings,
        }
    }

    /// Mandatory checks contribute no objective dimensions. Joint native
    /// search must check them even when the objective vector is empty, and
    /// reuse the last candidate's runtime cache when subsequently scoring.
    pub(crate) fn check_requirements(&mut self, completed: &Term, timeout_ms: u32) -> Result<()> {
        if self.goals.iter().any(|g| g.kind == GoalKind::Require) {
            self.score(completed, timeout_ms, true).0.map(|_| ())
        } else {
            Ok(())
        }
    }

    pub(crate) fn evaluate_scores(
        &mut self,
        completed: &Term,
        timeout_ms: u32,
    ) -> Result<Vec<f64>> {
        self.score(completed, timeout_ms, false).0
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ast::{DecimalInt, Type},
        multiplicity::Multiplicity,
    };
    fn integer(v: i32) -> Term {
        Term::new(
            TermNode::Literal {
                literal: CoreValue::Int(DecimalInt(v.into())),
                ty: Type::builtin("Int"),
            },
            default_location(),
        )
    }
    fn text(s: &str) -> Term {
        Term::new(
            TermNode::Literal {
                literal: CoreValue::String(s.into()),
                ty: Type::builtin("String"),
            },
            default_location(),
        )
    }
    fn app(name: &str, arg: Term) -> Term {
        Term::new(
            TermNode::Application {
                fun: variable(&Name::new(name, 0)),
                arg,
            },
            default_location(),
        )
    }
    fn let_chain(entries: Vec<(Name, Term)>) -> Term {
        entries
            .into_iter()
            .rev()
            .fold(integer(0), |body, (var_name, var_value)| {
                Term::new(
                    TermNode::Let {
                        var_name,
                        var_value,
                        body,
                        multiplicity: Multiplicity::Omega,
                    },
                    default_location(),
                )
            })
    }
    fn goal(function: Name, length: i32, kind: GoalKind) -> Goal {
        Goal {
            minimize: true,
            length: GoalLength::Integer(DecimalInt(length.into())),
            function,
            kind,
        }
    }

    #[test]
    fn exact_objective_vector_and_raw_require_semantics() {
        let one = GoalLength::Integer(DecimalInt(1.into()));
        let two = GoalLength::Integer(DecimalInt(2.into()));
        assert_eq!(
            objective_bits(
                &CoreValue::String(" \u{ff10}.\u{0661} ".into()),
                false,
                &one
            )
            .unwrap(),
            vec![0.1f64.to_bits().to_string()]
        );
        assert_eq!(
            objective_bits(&CoreValue::String("-0.0".into()), false, &one).unwrap(),
            vec![(-0.0f64).to_bits().to_string()]
        );
        assert_eq!(
            objective_bits(
                &CoreValue::Array(vec![CoreValue::Bool(true), CoreValue::String("2_5".into())]),
                true,
                &two
            )
            .unwrap(),
            vec![1.0f64.to_bits().to_string(), 25.0f64.to_bits().to_string()]
        );
        assert!(objective_bits(&CoreValue::String("1__2".into()), false, &one).is_err());
        assert!(
            objective_bits(
                &CoreValue::Array(vec![CoreValue::Int(DecimalInt(1.into()))]),
                false,
                &two
            )
            .is_err()
        );
        assert!(objective_bits(&CoreValue::Float(f64::INFINITY.to_bits()), false, &one).is_err());
        assert!(!require_zero(&RuntimeValue::String("0".into())));
        assert!(require_zero(&RuntimeValue::Bool(false)));
        assert!(require_zero(&RuntimeValue::Float(-0.0)));
    }

    #[test]
    fn prefix_runs_once_and_require_prevents_objective_execution() {
        let f = Name::new("f", 10);
        let req = Name::new("req", 12);
        let obj = Name::new("obj", 13);
        let pre = Name::new("pre", 14);
        let make = |candidate: Term| {
            let_chain(vec![
                (pre.clone(), app("print", integer(99))),
                (f.clone(), candidate),
                (req.clone(), variable(&f)),
                (obj.clone(), app("native", text("1 // 0"))),
            ])
        };
        let original = make(Term::new(
            TermNode::Hole {
                name: Name::new("h", 11),
            },
            default_location(),
        ));
        let registry = ConstructorRegistry::default();
        let mut fitness = BundledFitness::new(
            &original,
            &f,
            &[
                goal(obj.clone(), 1, GoalKind::Expression),
                goal(req.clone(), 0, GoalKind::Require),
            ],
            &registry,
            5000,
        )
        .unwrap();
        assert_eq!(
            fitness.take_setup_effects(),
            (vec![pre.clone()], "99\n".into())
        );
        let rejected = fitness.evaluate(&make(integer(1)), 5000);
        assert!(matches!(rejected.end, RuntimeSpecEnd::Rejected { .. }));
        assert_eq!(rejected.evaluated_bindings, vec![f.clone(), req.clone()]);
        assert_eq!(rejected.output, "");
        let failed = fitness.evaluate(&make(integer(0)), 5000);
        assert!(matches!(failed.end, RuntimeSpecEnd::Error { .. }));
        assert_eq!(failed.output, "");
        assert!(!failed.evaluated_bindings.contains(&obj)); // the failing binding never completed
    }

    #[test]
    fn fixed_property_counts_ordinary_case_errors_but_not_hard_faults() {
        let f = Name::new("f", 10);
        let pre = Name::new("pre", 11);
        let law = Name::new("law", 12);
        let make = |candidate: Term, prefix: Term, property: Term| {
            let_chain(vec![
                (pre.clone(), prefix),
                (f.clone(), candidate),
                (law.clone(), property),
            ])
        };
        let hole = Term::new(
            TermNode::Hole {
                name: Name::new("h", 13),
            },
            default_location(),
        );
        let registry = ConstructorRegistry::default();
        let goals = [goal(law.clone(), 1, GoalKind::Property)];
        let corpora = [crate::property_sampling::PropertyCorpus {
            name: law.clone(),
            args: vec![],
            cases: vec![vec![], vec![]],
            case_types: vec![vec![], vec![]],
        }];
        let original = make(hole, app("print", integer(99)), integer(0));
        assert!(BundledFitness::new(&original, &f, &goals, &registry, 5000).is_err());
        let mut scorer =
            BundledFitness::with_properties(&original, &f, &goals, &corpora, &registry, 5000)
                .unwrap();
        assert_eq!(scorer.take_setup_effects(), (vec![], String::new()));
        for value in [integer(1), app("native", text("1 // 0"))] {
            let result = scorer.evaluate(&make(integer(1), app("print", integer(99)), value), 5000);
            assert!(matches!(result.end, RuntimeSpecEnd::Passed));
            assert_eq!(result.score_bits, vec![2f64.to_bits().to_string()]);
            assert_eq!(result.output, "99\n");
        }
        let result = scorer.evaluate(
            &make(
                integer(1),
                app("print", integer(99)),
                app("native", text("abs(-3)")),
            ),
            5000,
        );
        assert!(matches!(result.end, RuntimeSpecEnd::Unsupported { .. }));
        assert!(result.score_bits.is_empty());
        let result = scorer.evaluate(
            &make(integer(1), app("native", text("1 // 0")), integer(0)),
            5000,
        );
        assert!(matches!(result.end, RuntimeSpecEnd::Error { .. }));
        assert!(result.score_bits.is_empty());
    }

    #[test]
    fn unsupported_native_is_not_a_score_or_invalid_fitness_conversion() {
        let f = Name::new("f", 10);
        let obj = Name::new("o", 11);
        let make = |candidate: Term| {
            let_chain(vec![
                (f.clone(), candidate),
                (obj.clone(), app("native", text("abs(-3)"))),
            ])
        };
        let original = make(Term::new(
            TermNode::Hole {
                name: Name::new("h", 12),
            },
            default_location(),
        ));
        let reg = ConstructorRegistry::default();
        let mut scorer = BundledFitness::new(
            &original,
            &f,
            &[goal(obj.clone(), 1, GoalKind::Expression)],
            &reg,
            5000,
        )
        .unwrap();
        let outcome = scorer.evaluate(&make(integer(1)), 5000);
        assert!(matches!(outcome.end, RuntimeSpecEnd::Unsupported { .. }));
        assert!(outcome.score_bits.is_empty());
    }
}
