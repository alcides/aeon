//! Unguided BUSTLE's typed, ordered bottom-up value bank. The component
//! collector and learned-guidance/objective archive are separate stages.
//! Actual observations come from the owner-local evaluator, not labels
//! supplied by the caller. Candidate acceptance precedes deduplication.
use crate::{
    ast::{CoreValue, DecimalInt, Literal, Term, TermNode, Type, default_location},
    decorators::GroundValue,
    name::FreshCounter,
    pbe_candidate::{PbeCandidateSession, PbeEnd},
    runtime::{PbeCallable, ProbeError, ProbeObservation},
};
use serde::{Deserialize, Serialize};
use std::{
    collections::{HashMap, HashSet},
    time::Instant,
};

pub type Schemas = HashMap<String, HashMap<String, Vec<String>>>;

pub fn valid_value(value: &GroundValue, key: &str, schemas: &Schemas) -> bool {
    fn visit(
        v: &GroundValue,
        key: &str,
        schemas: &Schemas,
        level: usize,
        fuel: &mut usize,
    ) -> bool {
        if let Some(tags) = schemas.get(key) {
            if level > 16 || *fuel == 0 {
                return false;
            }
            *fuel -= 1;
            return match v {
                GroundValue::Constructor { tag, arguments } => {
                    tags.get(tag).is_some_and(|fields| {
                        fields.len() == arguments.len()
                            && arguments
                                .iter()
                                .zip(fields)
                                .all(|(v, k)| visit(v, k, schemas, level + 1, fuel))
                    })
                }
                _ => false,
            };
        }
        match (key, v) {
            ("Int", GroundValue::Scalar(Literal::Int(DecimalInt(n)))) => {
                n >= &(-1_000_000_000i64).into() && n <= &1_000_000_000i64.into()
            }
            ("Bool", GroundValue::Scalar(Literal::Bool(_))) => true,
            ("String", GroundValue::Scalar(Literal::String(s))) => s.chars().count() <= 256,
            _ => false,
        }
    }
    visit(value, key, schemas, 1, &mut 128)
}

fn scalar(v: Literal) -> GroundValue {
    GroundValue::Scalar(v)
}

/// Source order: common literals, then ordered observed punctuation,
/// then top 32 repeated Unicode substrings, one vote per example string.
pub fn extract_constants(
    columns: &[Vec<GroundValue>],
    expected: &[GroundValue],
) -> Vec<(String, Vec<GroundValue>)> {
    let strings: Vec<_> = columns
        .iter()
        .flat_map(|x| x.iter())
        .chain(expected)
        .filter_map(|v| match v {
            GroundValue::Scalar(Literal::String(s)) => Some(s.as_str()),
            _ => None,
        })
        .collect();
    let mut constants = vec![String::new()];
    constants.extend(
        " ,.!?()[]<>-_/$#:;@%0"
            .chars()
            .filter(|c| strings.iter().any(|s| s.contains(*c)))
            .map(|c| c.to_string()),
    );
    let mut counts = HashMap::<String, usize>::new();
    for s in strings {
        let chars: Vec<_> = s.chars().collect();
        let unique: HashSet<String> = (2..=chars.len().min(16))
            .flat_map(|n| chars.windows(n).map(|w| w.iter().collect()))
            .collect();
        for s in unique {
            *counts.entry(s).or_default() += 1;
        }
    }
    let mut repeated: Vec<_> = counts
        .into_iter()
        .filter(|(_, count)| *count >= 2)
        .collect();
    repeated.sort_by(|(a, x), (b, y)| {
        y.cmp(x)
            .then_with(|| b.chars().count().cmp(&a.chars().count()))
            .then_with(|| a.cmp(b))
    });
    constants.extend(repeated.into_iter().take(32).map(|(s, _)| s));
    vec![
        (
            "Int".into(),
            [0, 1, 2, 3, 99]
                .into_iter()
                .map(|n| scalar(Literal::Int(DecimalInt(n.into()))))
                .collect(),
        ),
        (
            "Bool".into(),
            [false, true]
                .into_iter()
                .map(|b| scalar(Literal::Bool(b)))
                .collect(),
        ),
        (
            "String".into(),
            constants
                .into_iter()
                .map(|s| scalar(Literal::String(s)))
                .collect(),
        ),
    ]
}

#[derive(Clone, Debug, Deserialize)]
pub struct Leaf {
    pub term: Term,
    pub key: String,
}
#[derive(Clone, Debug, Deserialize)]
pub struct OperationSpec {
    pub head: Term,
    pub arg_keys: Vec<String>,
    pub ret_key: String,
    #[serde(default)]
    pub conditional: bool,
}
#[derive(Clone, Debug, Deserialize)]
pub struct SearchRequest {
    pub goal: String,
    pub param_keys: Vec<String>,
    pub schemas: Schemas,
    pub leaves: Vec<Leaf>,
    pub operations: Vec<OperationSpec>,
    pub max_weight: usize,
    pub max_values: usize,
    pub batch_size: usize,
    pub merge_observations: bool,
    #[serde(default)]
    pub include_constants: bool,
}
#[derive(Clone, Debug, Serialize)]
pub struct Value {
    pub term: Term,
    pub key: String,
    pub outputs: Vec<GroundValue>,
    pub weight: usize,
    // Indices of already stored children (all have smaller weight).
    pub children: Vec<usize>,
}
#[derive(Debug, Serialize)]
pub struct Stats {
    pub generated: usize,
    pub unique: usize,
    pub duplicates: usize,
    pub invalid: usize,
    pub model_calls: usize,
    pub reweighted: usize,
    pub final_weight: usize,
    pub stopped: String,
    pub values: Vec<Value>,
}
impl Default for Stats {
    fn default() -> Self {
        Self {
            generated: 0,
            unique: 0,
            duplicates: 0,
            invalid: 0,
            model_calls: 0,
            reweighted: 0,
            final_weight: 1,
            stopped: "exhausted".into(),
            values: vec![],
        }
    }
}
#[derive(Debug, Serialize)]
pub struct Report {
    pub stats: Stats,
    pub result: Option<Value>,
    /// All accepted terms in visitation order. These are not objective
    /// winners: with observation merging disabled, archive selection is
    /// intentionally left to the next stage.
    pub accepted: Vec<Value>,
    pub end: Option<PbeEnd>,
}
#[derive(Hash, Eq, PartialEq)]
enum Identity {
    Observations(String, Vec<GroundValue>),
    Printed(String, String),
}
struct Operation {
    spec: OperationSpec,
    bound: Option<PbeCallable>,
}
type Bank = HashMap<(usize, String), Vec<usize>>;
struct Search<'a, 'b> {
    request: &'a SearchRequest,
    session: &'a mut PbeCandidateSession<'b>,
    fresh: &'a mut FreshCounter,
    report: Report,
    bank: Bank,
    seen: HashSet<Identity>,
    pending: Vec<Value>,
    rows: usize,
    deadline: Instant,
}
fn partitions(total: usize, arity: usize) -> Vec<Vec<usize>> {
    if arity == 1 {
        return if total >= 1 {
            vec![vec![total]]
        } else {
            vec![]
        };
    }
    if total < arity {
        return vec![];
    }
    let mut result = vec![];
    for first in 1..=total - arity + 1 {
        for rest in partitions(total - first, arity - 1) {
            let mut p = vec![first];
            p.extend(rest);
            result.push(p);
        }
    }
    result
}
fn ground(o: ProbeObservation) -> Result<GroundValue, ProbeError> {
    match o {
        ProbeObservation::Ground { value } => Ok(value),
        ProbeObservation::Callable => Err(ProbeError::Error {
            category: "TypeError".into(),
            reason: "callable, not ground observation".into(),
        }),
    }
}
impl Search<'_, '_> {
    fn expired(&mut self) -> bool {
        if Instant::now() >= self.deadline {
            self.report.stats.stopped = "budget".into();
            true
        } else {
            false
        }
    }
    fn store(&mut self, v: Value) {
        let id = self.report.stats.values.len();
        self.bank
            .entry((v.weight, v.key.clone()))
            .or_default()
            .push(id);
        self.report.stats.values.push(v);
    }
    fn flush(&mut self) {
        for v in std::mem::take(&mut self.pending) {
            self.store(v);
        }
    }
    fn stop_end(&mut self, end: PbeEnd) {
        self.report.stats.stopped = if matches!(end, PbeEnd::Timeout) {
            "budget"
        } else {
            "inconclusive"
        }
        .into();
        self.report.end = Some(end);
    }
    fn consider(&mut self, v: Value, leaf: bool) -> bool {
        self.report.stats.generated += 1;
        if v.outputs.len() != self.rows
            || !v
                .outputs
                .iter()
                .all(|x| valid_value(x, &v.key, &self.request.schemas))
        {
            self.report.stats.invalid += 1;
            return false;
        }
        if v.key == self.request.goal {
            let candidate = self
                .session
                .assess_generated(&v.term, &v.outputs, self.fresh);
            match candidate.end {
                PbeEnd::Accepted => {
                    self.report.accepted.push(v.clone());
                    if self.request.merge_observations {
                        self.report.stats.stopped = "solution".into();
                        self.report.result = Some(v);
                        return true;
                    }
                }
                PbeEnd::ExampleRejected | PbeEnd::TypeRejected | PbeEnd::RuntimeRejected => {}
                // These outcomes are not successful rejection judgments.
                end => {
                    self.stop_end(end);
                    return true;
                }
            }
        }
        let id = if self.request.merge_observations {
            Identity::Observations(v.key.clone(), v.outputs.clone())
        } else {
            Identity::Printed(v.key.clone(), v.term.to_string())
        };
        if !self.seen.insert(id) {
            self.report.stats.duplicates += 1;
            return false;
        }
        self.report.stats.unique += 1;
        if leaf {
            self.store(v);
        } else {
            self.pending.push(v);
            if self.pending.len() >= self.request.batch_size {
                self.flush();
            }
        }
        if self.report.stats.unique >= self.request.max_values {
            if !leaf {
                self.flush();
            }
            self.report.stats.stopped = "value limit".into();
            return true;
        }
        false
    }
    fn combine(&mut self, op: &Operation, ids: &[usize], weight: usize) -> bool {
        if self.expired() {
            return true;
        }
        let mut outputs = Vec::with_capacity(self.rows);
        for row in 0..self.rows {
            let args: Vec<_> = ids
                .iter()
                .map(|id| self.report.stats.values[*id].outputs[row].clone())
                .collect();
            let observed = if let Some(callable) = &op.bound {
                self.session.call_bound(callable, &args).and_then(ground)
            } else {
                match &args[0] {
                    GroundValue::Scalar(Literal::Bool(b)) => {
                        Ok(args[if *b { 1 } else { 2 }].clone())
                    }
                    _ => unreachable!("schema-checked conditional"),
                }
            };
            match observed {
                Ok(v) => outputs.push(v),
                Err(ProbeError::Error { .. }) => {
                    self.report.stats.generated += 1;
                    self.report.stats.invalid += 1;
                    return false;
                }
                Err(e) => {
                    self.stop_end(e.into());
                    return true;
                }
            }
        }
        let terms: Vec<_> = ids
            .iter()
            .map(|id| self.report.stats.values[*id].term.clone())
            .collect();
        let term = if op.spec.conditional {
            Term::new(
                TermNode::If {
                    cond: terms[0].clone(),
                    then: terms[1].clone(),
                    otherwise: terms[2].clone(),
                },
                default_location(),
            )
        } else {
            terms.into_iter().fold(op.spec.head.clone(), |fun, arg| {
                Term::new(TermNode::Application { fun, arg }, default_location())
            })
        };
        self.consider(
            Value {
                term,
                key: op.spec.ret_key.clone(),
                outputs,
                weight,
                children: ids.to_vec(),
            },
            false,
        )
    }
    fn product(
        &mut self,
        op: &Operation,
        pools: &[Vec<usize>],
        ids: &mut Vec<usize>,
        weight: usize,
    ) -> bool {
        if ids.len() == pools.len() {
            return self.combine(op, ids, weight);
        }
        for id in &pools[ids.len()] {
            ids.push(*id);
            if self.product(op, pools, ids, weight) {
                return true;
            }
            ids.pop();
        }
        false
    }
    fn run(&mut self, atoms: Vec<Value>, operations: &[Operation]) {
        for atom in atoms {
            if self.expired() || self.consider(atom, true) {
                return;
            }
        }
        for weight in 2..=self.request.max_weight {
            self.report.stats.final_weight = weight;
            for op in operations {
                for partition in partitions(weight - 1, op.spec.arg_keys.len()) {
                    let pools: Vec<_> = partition
                        .into_iter()
                        .zip(&op.spec.arg_keys)
                        .map(|(w, k)| self.bank.get(&(w, k.clone())).cloned().unwrap_or_default())
                        .collect();
                    if pools.iter().any(Vec::is_empty) {
                        continue;
                    }
                    if self.product(op, &pools, &mut vec![], weight) {
                        return;
                    }
                }
            }
            self.flush();
        }
    }
}

fn unsupported(reason: &str) -> PbeEnd {
    PbeEnd::Unsupported {
        reason: reason.into(),
    }
}
/// Staged real executable search. The compiler-derived component collector
/// will supply these typed heads; this API is not the public BUSTLE backend.
/// No arbitrary output vectors or accept callbacks are taken from callers.
pub fn search(
    session: &mut PbeCandidateSession<'_>,
    request: &SearchRequest,
    fresh: &mut FreshCounter,
) -> Result<Report, PbeEnd> {
    let deadline = session.deadline();
    let rows = session.rows().to_vec();
    let supported =
        |k: &str| matches!(k, "Int" | "Bool" | "String") || request.schemas.contains_key(k);
    if request
        .schemas
        .keys()
        .any(|k| matches!(k.as_str(), "Int" | "Bool" | "String"))
        || !supported(&request.goal)
        || !(1..=3).contains(&request.param_keys.len())
        || request.param_keys.iter().any(|k| !supported(k))
        || request.max_weight == 0
        || request.max_values == 0
        || request.batch_size == 0
        || rows.iter().any(|(ins, out)| {
            ins.len() != request.param_keys.len()
                || !valid_value(out, &request.goal, &request.schemas)
                || ins
                    .iter()
                    .zip(&request.param_keys)
                    .any(|(v, k)| !valid_value(v, k, &request.schemas))
        })
    {
        return Err(unsupported(
            "invalid BUSTLE bounds, schemas or example types",
        ));
    }
    // Cap staged API resource exposure explicitly; ordinary source limits fit.
    if request.max_weight > 40
        || request.max_values > 20_000
        || request.leaves.len() > 4096
        || request.operations.len() > 4096
    {
        return Err(PbeEnd::ResourceLimit);
    }
    let mut atoms = vec![];
    if session.params().len() != request.param_keys.len() {
        return Err(unsupported("BUSTLE parameter arity mismatch"));
    }
    for (i, (name, key)) in session.params().iter().zip(&request.param_keys).enumerate() {
        atoms.push(Value {
            term: Term::new(TermNode::Var { name: name.clone() }, default_location()),
            key: key.clone(),
            outputs: rows.iter().map(|(ins, _)| ins[i].clone()).collect(),
            weight: 1,
            children: vec![],
        });
    }
    if request.include_constants {
        let columns: Vec<Vec<_>> = (0..request.param_keys.len())
            .map(|i| rows.iter().map(|(ins, _)| ins[i].clone()).collect())
            .collect();
        let expected: Vec<_> = rows.iter().map(|(_, v)| v.clone()).collect();
        for (key, values) in extract_constants(&columns, &expected) {
            for value in values {
                let GroundValue::Scalar(lit) = &value else {
                    unreachable!()
                };
                atoms.push(Value {
                    term: Term::new(
                        TermNode::Literal {
                            literal: CoreValue::from(lit.clone()),
                            ty: Type::builtin(&key),
                        },
                        default_location(),
                    ),
                    key: key.clone(),
                    outputs: vec![value; rows.len()],
                    weight: 1,
                    children: vec![],
                });
            }
        }
    }
    for leaf in &request.leaves {
        if !supported(&leaf.key) {
            return Err(unsupported("unsupported BUSTLE leaf sort"));
        }
        let mut outputs = vec![];
        for (ins, _) in &rows {
            match session.probe(&leaf.term, ins, &[]).and_then(ground) {
                Ok(v) => outputs.push(v),
                Err(ProbeError::Error { .. }) => {
                    outputs.clear();
                    break;
                }
                Err(e) => return Err(e.into()),
            }
        }
        if outputs.len() == rows.len() {
            atoms.push(Value {
                term: leaf.term.clone(),
                key: leaf.key.clone(),
                outputs,
                weight: 1,
                children: vec![],
            });
        }
    }
    let mut operations = vec![];
    for spec in &request.operations {
        if !(1..=3).contains(&spec.arg_keys.len())
            || !supported(&spec.ret_key)
            || spec.arg_keys.iter().any(|k| !supported(k))
            || (spec.conditional && spec.arg_keys != ["Bool", &spec.ret_key, &spec.ret_key])
        {
            return Err(unsupported("invalid BUSTLE operation signature"));
        }
        let bound = if spec.conditional {
            None
        } else {
            match session.bind_callable(&spec.head, &rows[0].0) {
                Ok(f) => Some(f),
                Err(ProbeError::Error { .. }) => continue,
                Err(e) => return Err(e.into()),
            }
        };
        operations.push(Operation {
            spec: spec.clone(),
            bound,
        });
    }
    let mut state = Search {
        request,
        session,
        fresh,
        report: Report {
            stats: Stats::default(),
            result: None,
            accepted: vec![],
            end: None,
        },
        bank: HashMap::new(),
        seen: HashSet::new(),
        pending: vec![],
        rows: rows.len(),
        deadline,
    };
    state.run(atoms, &operations);
    Ok(state.report)
}
