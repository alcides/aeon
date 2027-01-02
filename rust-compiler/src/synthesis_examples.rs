//! Source-shaped local adapter for non-refinement-derived example metadata.
//! Labels must come from independently executable, fully applied equalities,
//! not from a guessed target or a candidate. The original property remains
//! a runtime obligation. This is the requires_examples=false source path.
use crate::{
    ast::{Literal, Term, TermNode},
    core_liquid::substitute_term,
    decorators::{FunctionMetadata, GroundValue, IoExample},
    inductives::ConstructorRegistry,
    name::Name,
    property_sampling::{PropertyCorpus, references},
    runtime::{Evaluator, RuntimeError, RuntimeValue},
    search_walk::WalkError,
    theorem_completion::get_holes,
};
use serde::Serialize;
use std::{
    collections::{HashMap, HashSet},
    time::{Duration, Instant},
};

type Result<T> = std::result::Result<T, WalkError>;
const MAX_DEFS: usize = 512;
const MAX_ROWS: usize = 64;
const MAX_WORK: usize = 100_000;

#[derive(Debug, Serialize)]
pub struct AdaptedExamples {
    pub metadata: FunctionMetadata,
    // Separate markers retained by the actual source adapter; they need
    // not be serialized as globally shared compiler metadata.
    pub evaluated_examples: Vec<IoExample>,
    pub property_examples: Vec<IoExample>,
    pub budget_exhausted: bool,
}
struct Binding<'a> {
    term: &'a Term,
    name: &'a Name,
    value: &'a Term,
}
fn bindings(mut t: &Term) -> Result<Vec<Binding<'_>>> {
    let mut result = vec![];
    loop {
        match &*t.node {
            TermNode::Let {
                var_name,
                var_value,
                body,
                ..
            }
            | TermNode::Rec {
                var_name,
                var_value,
                body,
                ..
            } => {
                if result.len() >= MAX_DEFS {
                    return Err(WalkError::ResourceLimit);
                }
                result.push(Binding {
                    term: t,
                    name: var_name,
                    value: var_value,
                });
                t = body;
            }
            _ => return Ok(result),
        }
    }
}
fn parameters(mut body: &Term) -> (Vec<Name>, &Term) {
    let mut names = vec![];
    while let TermNode::Abstraction {
        var_name,
        body: next,
    } = &*body.node
    {
        names.push(var_name.clone());
        body = next;
    }
    (names, body)
}
fn unwrap(mut t: &Term) -> &Term {
    loop {
        match &*t.node {
            TermNode::Annotation { expr, .. } => t = expr,
            TermNode::TypeApplication { body, .. }
            | TermNode::RefinementApplication { body, .. } => t = body,
            _ => return t,
        }
    }
}
fn call(mut t: &Term) -> (&Term, Vec<Term>) {
    let mut args = vec![];
    t = unwrap(t);
    while let TermNode::Application { fun, arg } = &*t.node {
        args.push(arg.clone());
        t = unwrap(fun);
    }
    args.reverse();
    (t, args)
}
fn equations(
    term: &Term,
    target: &Name,
    arity: usize,
    work: &mut usize,
    depth: usize,
    rows: &mut Vec<(Vec<Term>, Term)>,
) -> Result<()> {
    *work = work.checked_sub(1).ok_or(WalkError::ResourceLimit)?;
    if depth > 256 {
        return Err(WalkError::ResourceLimit);
    }
    let term = unwrap(term);
    if let TermNode::Let {
        var_name,
        var_value,
        body,
        ..
    } = &*term.node
    {
        let t = substitute_term(body, var_value, var_name)
            .map_err(|e| WalkError::from(format!("{e:?}")))?;
        return equations(&t, target, arity, work, depth + 1, rows);
    }
    let (operator, args) = call(term);
    let TermNode::Var { name } = &*operator.node else {
        return Ok(());
    };
    if args.len() != 2 {
        return Ok(());
    }
    match name.pretty() {
        "&&" => {
            for t in args {
                equations(&t, target, arity, work, depth + 1, rows)?;
            }
        }
        "==" => {
            for (call_side, expected) in [(&args[0], &args[1]), (&args[1], &args[0])] {
                let (fun, inputs) = call(call_side);
                if matches!(&*fun.node, TermNode::Var { name } if name == target)
                    && inputs.len() == arity
                {
                    rows.push((inputs, expected.clone()));
                }
            }
        }
        _ => {}
    }
    Ok(())
}

fn ground(v: &RuntimeValue, registry: &ConstructorRegistry, depth: usize) -> Option<GroundValue> {
    if let Some(lit) = v.scalar().and_then(|v| v.scalar()) {
        return (!matches!(lit, Literal::Unit)).then_some(GroundValue::Scalar(lit));
    }
    if depth >= 16 {
        return None;
    }
    let RuntimeValue::Tuple(values) = v else {
        return None;
    };
    let (tag, arguments) = values.split_first()?;
    let RuntimeValue::String(tag) = &**tag else {
        return None;
    };
    if registry.constructor_fields(tag)?.len() != arguments.len() {
        return None;
    }
    Some(GroundValue::Constructor {
        tag: tag.clone(),
        arguments: arguments
            .iter()
            .map(|x| ground(x, registry, depth + 1))
            .collect::<Option<_>>()?,
    })
}
fn legacy(v: &GroundValue) -> GroundValue {
    // The source recursively flattens only the actual List tags; it does
    // not walk fields of other constructors. A tuple tail is expanded as
    // a Python tuple, even if it is another constructor-shaped tuple.
    match v {
        GroundValue::Constructor { tag, arguments }
            if tag == "List_nil" && arguments.is_empty() =>
        {
            GroundValue::List(vec![])
        }
        GroundValue::Constructor { tag, arguments }
            if tag == "List_cons" && arguments.len() == 2 =>
        {
            let tail = legacy(&arguments[1]);
            let mut out = vec![legacy(&arguments[0])];
            match tail {
                GroundValue::List(values) => {
                    out.extend(values.into_iter().map(GroundValue::Scalar))
                }
                GroundValue::NestedList(values) => out.extend(values),
                GroundValue::Constructor { tag, arguments } => {
                    out.push(GroundValue::Scalar(Literal::String(tag)));
                    out.extend(arguments);
                }
                GroundValue::Scalar(_) => return v.clone(),
            }
            if out.iter().all(|v| matches!(v, GroundValue::Scalar(_))) {
                GroundValue::List(
                    out.into_iter()
                        .map(|v| match v {
                            GroundValue::Scalar(l) => l,
                            _ => unreachable!(),
                        })
                        .collect(),
                )
            } else {
                GroundValue::NestedList(out)
            }
        }
        _ => v.clone(),
    }
}

// Python deduplicates by repr, not equality (bool/int, int/float and signed
// zero differ). All represented finite scalar identities retain this
// distinction; Python repr canonicalizes floating NaNs. Constructor tuples
// and flattened tuple data share the same key if their exact values agree.
#[derive(Hash, Eq, PartialEq)]
enum DataKey {
    Scalar(Literal),
    Tuple(Vec<DataKey>),
}
fn key_literal(l: &Literal) -> DataKey {
    DataKey::Scalar(match l {
        Literal::Float(bits) if f64::from_bits(*bits).is_nan() => {
            Literal::Float(f64::NAN.to_bits())
        }
        _ => l.clone(),
    })
}
fn key(v: &GroundValue) -> DataKey {
    match v {
        GroundValue::Scalar(v) => key_literal(v),
        GroundValue::List(xs) => DataKey::Tuple(xs.iter().map(key_literal).collect()),
        GroundValue::NestedList(xs) => DataKey::Tuple(xs.iter().map(key).collect()),
        GroundValue::Constructor { tag, arguments } => DataKey::Tuple(
            std::iter::once(key_literal(&Literal::String(tag.clone())))
                .chain(arguments.iter().map(key))
                .collect(),
        ),
    }
}
fn row_key(row: &IoExample) -> (Vec<DataKey>, DataKey) {
    (row.0.iter().map(key).collect(), key(&row.1))
}
fn append_rows(existing: &mut Option<Vec<IoExample>>, added: Vec<IoExample>) {
    if added.is_empty() {
        return;
    }
    let rows = existing.get_or_insert_default();
    let mut seen: HashSet<_> = rows.iter().map(row_key).collect();
    for row in added {
        if seen.insert(row_key(&row)) {
            rows.push(row);
        }
    }
}
fn append_numeric(existing: &mut Option<Vec<Vec<Literal>>>, added: Vec<Vec<Literal>>) {
    if added.is_empty() {
        return;
    }
    let rows = existing.get_or_insert_default();
    let mut seen: HashSet<Vec<DataKey>> = rows
        .iter()
        .map(|r| r.iter().map(key_literal).collect())
        .collect();
    for row in added {
        if seen.insert(row.iter().map(key_literal).collect()) {
            rows.push(row);
        }
    }
}

struct Adapter<'a> {
    bindings: Vec<Binding<'a>>,
    refs: HashMap<Name, HashSet<Name>>,
    forbidden: HashSet<Name>,
    target: &'a Name,
    params: Vec<Name>,
    registry: &'a ConstructorRegistry,
    deadline: Instant,
    eval_budget: Duration,
    work: usize,
    exhausted: bool,
}
impl<'a> Adapter<'a> {
    fn independent(&mut self, expr: &Term) -> Result<Option<Term>> {
        let mut pending = references(expr)?.into_iter().collect::<Vec<_>>();
        let mut needed = HashSet::new();
        while let Some(n) = pending.pop() {
            self.work = self.work.checked_sub(1).ok_or(WalkError::ResourceLimit)?;
            if self.forbidden.contains(&n) {
                return Ok(None);
            }
            if needed.insert(n.clone())
                && let Some(refs) = self.refs.get(&n)
            {
                pending.extend(refs.iter().cloned());
            }
        }
        let mut result = expr.clone();
        for binding in self.bindings.iter().rev() {
            if needed.contains(binding.name) {
                let mut node = (*binding.term.node).clone();
                match &mut node {
                    TermNode::Let { body, .. } | TermNode::Rec { body, .. } => *body = result,
                    _ => unreachable!(),
                }
                result = Term::new(node, binding.term.loc.clone());
            }
        }
        Ok(Some(result))
    }
    fn value(&mut self, expr: &Term) -> Result<Option<GroundValue>> {
        let Some(t) = self.independent(expr)? else {
            return Ok(None);
        };
        let now = Instant::now();
        if now >= self.deadline {
            self.exhausted = true;
            return Ok(None);
        }
        let mut eval = Evaluator::new(self.registry);
        match eval.evaluate_until(&t, self.deadline.min(now + self.eval_budget)) {
            Ok(v) => Ok(ground(&v, self.registry, 0)),
            Err(RuntimeError::UnsupportedNative(reason)) => Err(WalkError::Unsupported { reason }),
            Err(RuntimeError::ResourceLimit) => Err(WalkError::ResourceLimit),
            Err(RuntimeError::Timeout) => {
                self.exhausted = true;
                Ok(None)
            }
            // Source worker returns ordinary runtime errors as failed
            // evaluations; an error is never a label.
            Err(_) => Ok(None),
        }
    }
    fn derive(&mut self, samples: &[(Name, Vec<Vec<Term>>)]) -> Result<Vec<IoExample>> {
        let mut rows = vec![];
        let mut seen = HashSet::new();
        for (name, cases) in samples {
            let Some(binding) = self.bindings.iter().rev().find(|b| b.name == name) else {
                continue;
            };
            let (params, body) = parameters(binding.value);
            let body = body.clone();
            for case in cases {
                if case.len() != params.len() {
                    continue;
                }
                let mut term = body.clone();
                for (n, arg) in params.iter().zip(case) {
                    term = substitute_term(&term, arg, n)
                        .map_err(|e| WalkError::from(format!("{e:?}")))?;
                }
                let mut qs = vec![];
                equations(
                    &term,
                    self.target,
                    self.params.len(),
                    &mut self.work,
                    0,
                    &mut qs,
                )?;
                for (inputs, output) in qs {
                    let mut values = vec![];
                    for expr in inputs.iter().chain(std::iter::once(&output)) {
                        if rows.len() >= MAX_ROWS {
                            return Ok(rows);
                        }
                        if Instant::now() >= self.deadline {
                            self.exhausted = true;
                            return Ok(rows);
                        }
                        let Some(value) = self.value(expr)? else {
                            break;
                        };
                        values.push(value);
                    }
                    if values.len() == inputs.len() + 1 {
                        let output = values.pop().unwrap();
                        let row = (values, output);
                        if seen.insert(row_key(&row)) {
                            rows.push(row);
                        }
                    }
                }
            }
        }
        Ok(rows)
    }
}
fn merge_derived(meta: &mut FunctionMetadata, rows: &[IoExample], params: &[Name]) {
    if rows.is_empty() {
        return;
    }
    append_rows(&mut meta.constructor_io_examples, rows.to_vec());
    append_rows(
        &mut meta.io_examples,
        rows.iter()
            .map(|(ins, out)| (ins.iter().map(legacy).collect(), legacy(out)))
            .collect(),
    );
    let numeric = rows
        .iter()
        .filter_map(|(ins, out)| {
            ins.iter()
                .chain(std::iter::once(out))
                .map(|v| match v {
                    GroundValue::Scalar(v @ (Literal::Int(_) | Literal::Float(_))) => {
                        Some(v.clone())
                    }
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()
        })
        .collect();
    append_numeric(&mut meta.training_data, numeric);
    meta.io_params = Some(params.to_vec());
}

/// The selected member's current sketch and original metadata are not
/// mutated. CSV rows precede independently evaluated example helpers,
/// then actual fixed property samples; the source adapter's refinement
/// fallback for example-required backends is still explicitly deferred.
pub fn adapt_examples(
    program: &Term,
    target: &Name,
    entry: &FunctionMetadata,
    corpora: &[PropertyCorpus],
    registry: &ConstructorRegistry,
    budget_ms: u32,
) -> Result<AdaptedExamples> {
    let started = Instant::now();
    let mut metadata = entry.clone();
    if let Some(csv) = &entry.csv_examples {
        let rows: Vec<IoExample> = csv
            .iter()
            .map(|(ins, out)| {
                (
                    ins.iter().cloned().map(GroundValue::Scalar).collect(),
                    GroundValue::Scalar(out.clone()),
                )
            })
            .collect();
        append_rows(&mut metadata.io_examples, rows.clone());
        append_rows(&mut metadata.constructor_io_examples, rows);
    }
    let mut report = AdaptedExamples {
        metadata,
        evaluated_examples: vec![],
        property_examples: vec![],
        budget_exhausted: false,
    };
    if budget_ms == 0 || (entry.examples.as_ref().is_none_or(Vec::is_empty) && corpora.is_empty()) {
        return Ok(report);
    }
    let bindings = bindings(program)?;
    let Some(target_binding) = bindings.iter().rev().find(|b| b.name == target) else {
        return Ok(report);
    };
    let (params, _) = parameters(target_binding.value);
    let mut forbidden = HashSet::from([target.clone()]);
    let mut refs = HashMap::new();
    for b in &bindings {
        if !get_holes(b.value)
            .map_err(|e| WalkError::from(format!("{e:?}")))?
            .is_empty()
        {
            forbidden.insert(b.name.clone());
        }
        refs.insert(b.name.clone(), references(b.value)?);
    }
    let budget = Duration::from_millis(budget_ms.into());
    let mut adapter = Adapter {
        bindings,
        refs,
        forbidden,
        target,
        params,
        registry,
        deadline: started + budget,
        eval_budget: budget.min(Duration::from_millis(100)),
        work: MAX_WORK,
        exhausted: false,
    };
    let assertions = entry
        .examples
        .iter()
        .flatten()
        .map(|e| (e.function.clone(), vec![vec![]]))
        .collect::<Vec<_>>();
    report.evaluated_examples = adapter.derive(&assertions)?;
    merge_derived(
        &mut report.metadata,
        &report.evaluated_examples,
        &adapter.params,
    );
    let samples = corpora
        .iter()
        .map(|c| (c.name.clone(), c.cases.clone()))
        .collect::<Vec<_>>();
    report.property_examples = adapter.derive(&samples)?;
    merge_derived(
        &mut report.metadata,
        &report.property_examples,
        &adapter.params,
    );
    report.budget_exhausted = adapter.exhausted;
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scalar(v: Literal) -> GroundValue {
        GroundValue::Scalar(v)
    }
    fn cons(head: GroundValue, tail: GroundValue) -> GroundValue {
        GroundValue::Constructor {
            tag: "List_cons".into(),
            arguments: vec![head, tail],
        }
    }
    fn nil() -> GroundValue {
        GroundValue::Constructor {
            tag: "List_nil".into(),
            arguments: vec![],
        }
    }
    #[test]
    fn repr_keys_preserve_types_contradictions_and_signed_zero() {
        let input = |out| {
            (
                vec![scalar(Literal::Int(crate::ast::DecimalInt(1.into())))],
                scalar(out),
            )
        };
        let values = [
            Literal::Int(crate::ast::DecimalInt(1.into())),
            Literal::Bool(true),
            Literal::from_float(1.0),
            Literal::from_float(0.0),
            Literal::from_float(-0.0),
            Literal::from_float(f64::NAN),
            Literal::Float(0x7ff8_0000_0000_0012),
        ];
        let mut rows = None;
        append_rows(&mut rows, values.into_iter().map(input).collect());
        assert_eq!(rows.as_ref().unwrap().len(), 6);
        append_rows(
            &mut rows,
            vec![
                input(Literal::Bool(true)),
                input(Literal::Int(crate::ast::DecimalInt(2.into()))),
            ],
        );
        assert_eq!(rows.unwrap().len(), 7);
    }
    #[test]
    fn legacy_flattens_nested_list_but_preserves_constructor_fields() {
        let one = scalar(Literal::Int(crate::ast::DecimalInt(1.into())));
        let inner = cons(one.clone(), nil());
        let outer = cons(inner.clone(), nil());
        assert_eq!(
            legacy(&inner),
            GroundValue::List(vec![Literal::Int(crate::ast::DecimalInt(1.into()))])
        );
        assert_eq!(
            legacy(&outer),
            GroundValue::NestedList(vec![GroundValue::List(vec![Literal::Int(
                crate::ast::DecimalInt(1.into())
            )])])
        );
        let wrapped = GroundValue::Constructor {
            tag: "Box_box".into(),
            arguments: vec![inner],
        };
        assert_eq!(legacy(&wrapped), wrapped);
        // Both are Python tuple data, so exact tuple repr is identical.
        let flattened = GroundValue::List(vec![
            Literal::String("Box_box".into()),
            Literal::Int(crate::ast::DecimalInt(1.into())),
        ]);
        let tree = GroundValue::Constructor {
            tag: "Box_box".into(),
            arguments: vec![one],
        };
        assert!(key(&flattened) == key(&tree));
    }
}
