//! Native scalar trace-guided co-synthesis refinement. This is the source
//! Contata ground observation/unsat-core phase, not a proof of a synthesized
//! group. Nothing in this module accepts a program or waives type/PBT checks.
use crate::{
    ast::{DecimalInt, Literal, Term, TermNode, Type, default_location},
    decorators::{GroundValue, Metadata},
    inductives::ConstructorRegistry,
    name::Name,
    runtime::{Evaluator, RuntimeError, RuntimeValue, TraceEntry},
    smt_model_values,
    smt_numeric::{HostNumber, real},
};
use serde::{Deserialize, Serialize};
use std::{
    cmp::Ordering,
    collections::{HashMap, HashSet},
    rc::Rc,
    str::FromStr,
    time::{Duration, Instant},
};
use z3::{
    FuncDecl, Params, SatResult, Solver, Sort, Symbol,
    ast::{Ast, Bool, Dynamic, Int},
};

#[derive(Clone, Debug, Eq, PartialEq, Hash, Serialize, Deserialize)]
pub struct Call {
    pub name: Name,
    pub args: Vec<Literal>,
}
#[derive(Clone, Debug, Eq, PartialEq, Hash, Serialize, Deserialize)]
pub struct Fact {
    pub call: Call,
    pub result: Literal,
}
#[derive(Clone, Debug, Eq, PartialEq, Hash, Serialize, Deserialize)]
pub struct Edge {
    pub parent: Call,
    pub child: Call,
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum TraceResult {
    Scalar { value: Literal },
    Callable,
    Incomplete,
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ScalarTraceEntry {
    pub call: Call,
    pub result: TraceResult,
    pub parent: Option<usize>,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum RelOp {
    #[serde(rename = "==")]
    Eq,
    #[serde(rename = "!=")]
    Ne,
    #[serde(rename = "&&")]
    And,
    #[serde(rename = "||")]
    Or,
    #[serde(rename = "<")]
    Lt,
    #[serde(rename = "<=")]
    Le,
    #[serde(rename = ">")]
    Gt,
    #[serde(rename = ">=")]
    Ge,
}
impl RelOp {
    fn parse(name: &str) -> Option<Self> {
        Some(match name {
            "==" => Self::Eq,
            "!=" => Self::Ne,
            "&&" => Self::And,
            "||" => Self::Or,
            "<" => Self::Lt,
            "<=" => Self::Le,
            ">" => Self::Gt,
            ">=" => Self::Ge,
            _ => return None,
        })
    }
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum RelIr {
    Val {
        value: Literal,
    },
    App {
        name: String,
        args: Vec<Literal>,
    },
    Not {
        inner: Box<RelIr>,
    },
    Bin {
        op: RelOp,
        left: Box<RelIr>,
        right: Box<RelIr>,
    },
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", content = "reason", rename_all = "snake_case")]
pub enum RefinementError {
    Unsupported(String),
    Invalid(String),
    Timeout,
    ResourceLimit,
}
type Result<T> = std::result::Result<T, RefinementError>;
type Value = Rc<RuntimeValue>;
fn unsupported(s: impl Into<String>) -> RefinementError {
    RefinementError::Unsupported(s.into())
}
fn invalid(s: impl Into<String>) -> RefinementError {
    RefinementError::Invalid(s.into())
}
const MAX_FACTS: usize = 8192;
const MAX_ARGS: usize = 64;
const MAX_DEPTH: usize = 256;
fn check_scalar(value: &Literal) -> Result<()> {
    match value {
        Literal::Float(bits) if !f64::from_bits(*bits).is_finite() => {
            Err(unsupported("non-finite trace/SMT Float"))
        }
        Literal::Int(n) if n.0.bits() > 1_000_000 => Err(RefinementError::ResourceLimit),
        Literal::String(s) if s.len() > 65_536 => Err(RefinementError::ResourceLimit),
        _ => Ok(()),
    }
}
fn check_args(args: &[Literal]) -> Result<()> {
    if args.len() > MAX_ARGS {
        return Err(RefinementError::ResourceLimit);
    }
    for value in args {
        check_scalar(value)?;
    }
    Ok(())
}
fn host_number(v: &Literal) -> Option<HostNumber> {
    Some(match v {
        Literal::Bool(b) => HostNumber::Int(u8::from(*b).into()),
        Literal::Int(n) => HostNumber::Int(n.0.clone()),
        Literal::Float(v) => HostNumber::Float(f64::from_bits(*v)),
        _ => return None,
    })
}
/// Python equality for concrete scalar results and pinned argument tuples,
/// as distinct from the repr-shaped trace dedup key (e.g. True versus 1,
/// signed zero, or integer versus Float).
fn scalar_equal(a: &Literal, b: &Literal) -> bool {
    if let (Some(a), Some(b)) = (host_number(a), host_number(b)) {
        return a.compare(&b) == Some(Ordering::Equal);
    }
    a == b
}
fn args_equal(a: &[Literal], b: &[Literal]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(a, b)| scalar_equal(a, b))
}
type TextCall = (String, Vec<Literal>);
fn key(call: &Call) -> TextCall {
    (call.name.pretty().to_owned(), call.args.clone())
}
/// Finite scalar repr keys are injective per variant, including signed
/// zero. Never use Name ids or Python numeric equality as the dedup key.
#[derive(Default, Debug)]
pub struct TraceAccumulator {
    pub observed: Vec<Fact>,
    pub symbolic: Vec<Edge>,
    seen_obs: HashSet<(TextCall, Literal)>,
    seen_sym: HashSet<(TextCall, TextCall)>,
}
impl TraceAccumulator {
    pub fn accumulate(&mut self, trace: &[ScalarTraceEntry]) -> Result<()> {
        if trace.len() > MAX_FACTS {
            return Err(RefinementError::ResourceLimit);
        }
        // Validate first so malformed traces cannot partially change state.
        for (i, e) in trace.iter().enumerate() {
            if e.parent.is_some_and(|p| p >= i) {
                return Err(invalid("trace parent is not an earlier call"));
            }
            if let TraceResult::Scalar { value } = &e.result {
                check_args(&e.call.args)?;
                check_scalar(value)?;
            } else if e.result == TraceResult::Incomplete {
                return Err(invalid("incomplete runtime call trace"));
            }
        }
        if self.observed.len().saturating_add(trace.len()) > MAX_FACTS
            || self.symbolic.len().saturating_add(trace.len()) > MAX_FACTS
        {
            return Err(RefinementError::ResourceLimit);
        }
        for e in trace {
            if let TraceResult::Scalar { value } = &e.result
                && self.seen_obs.insert((key(&e.call), value.clone()))
            {
                self.observed.push(Fact {
                    call: e.call.clone(),
                    result: value.clone(),
                });
            }
        }
        for e in trace {
            if let Some(p) = e.parent
                && let (TraceResult::Scalar { value: parent }, TraceResult::Scalar { value: child }) =
                    (&trace[p].result, &e.result)
                && scalar_equal(parent, child)
            {
                let edge = (key(&trace[p].call), key(&e.call));
                if edge.0 != edge.1 && self.seen_sym.insert(edge) {
                    self.symbolic.push(Edge {
                        parent: trace[p].call.clone(),
                        child: e.call.clone(),
                    });
                }
            }
        }
        Ok(())
    }
    /// Adapt actual native evaluator traces. Partial (callable) results
    /// are skipped by the source, not fabricated as a completed call.
    pub fn accumulate_runtime(&mut self, trace: &[TraceEntry]) -> Result<()> {
        let mut scalar = Vec::with_capacity(trace.len());
        if trace.len() > MAX_FACTS {
            return Err(RefinementError::ResourceLimit);
        }
        for entry in trace {
            let Some(result) = &entry.result else {
                return Err(invalid("incomplete runtime call"));
            };
            let (args, result) = if matches!(&**result, RuntimeValue::Callable(_)) {
                (vec![], TraceResult::Callable)
            } else {
                (
                    vec![runtime_scalar(&entry.argument)?],
                    TraceResult::Scalar {
                        value: runtime_scalar(result)?,
                    },
                )
            };
            scalar.push(ScalarTraceEntry {
                call: Call {
                    name: entry.name.clone(),
                    args,
                },
                result,
                parent: entry.parent,
            });
        }
        self.accumulate(&scalar)
    }
}
fn runtime_scalar(v: &Value) -> Result<Literal> {
    let v = v
        .scalar()
        .and_then(|v| v.scalar())
        .ok_or_else(|| unsupported("non-scalar Contata runtime value"))?;
    check_scalar(&v)?;
    Ok(v)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ObligationStatus {
    Consistent,
    Unknown,
    NoBlamedObservation,
    InconsistentSpec,
    NoDecodedObligation,
    Obligations,
}
#[derive(Clone, Debug, Serialize)]
pub struct ObligationReport {
    pub status: ObligationStatus,
    pub obligations: Vec<Fact>,
    pub skipped_relational: usize,
    pub blamed: Vec<Fact>,
}
fn report(
    status: ObligationStatus,
    skipped_relational: usize,
    blamed: Vec<Fact>,
    obligations: Vec<Fact>,
) -> ObligationReport {
    ObligationReport {
        status,
        obligations,
        skipped_relational,
        blamed,
    }
}

struct Signature {
    domain: Vec<Sort>,
    decl: FuncDecl,
}
struct Translation {
    val_sort: Sort,
    funcs: HashMap<String, Signature>,
    // Source uses opaque Val constants (not the SMT String sort) and
    // tracks the inverse of the *literal AST* only. No distinctness axioms.
    opaque: Vec<(Literal, Dynamic)>,
}
impl Translation {
    fn new() -> Self {
        Self {
            val_sort: Sort::uninterpreted(Symbol::String("Val".into())),
            funcs: HashMap::new(),
            opaque: vec![],
        }
    }
    fn sort(&self, value: &Literal) -> Sort {
        match value {
            Literal::Int(_) => Sort::int(),
            Literal::Bool(_) => Sort::bool(),
            Literal::Float(_) => Sort::real(),
            _ => self.val_sort.clone(),
        }
    }
    fn value(&mut self, v: &Literal) -> Result<Dynamic> {
        check_scalar(v)?;
        Ok(match v {
            Literal::Int(n) => Int::from_str(&n.0.to_string())
                .map_err(|_| invalid("invalid Int numeral"))?
                .into(),
            Literal::Bool(b) => Bool::from_bool(*b).into(),
            Literal::Float(bits) => real(f64::from_bits(*bits)).map_err(unsupported)?.into(),
            Literal::String(_) | Literal::Unit => {
                if let Some((_, ast)) = self.opaque.iter().find(|(k, _)| k == v) {
                    ast.clone()
                } else {
                    let ast = Dynamic::new_const(format!("v{}", self.opaque.len()), &self.val_sort);
                    self.opaque.push((v.clone(), ast.clone()));
                    ast
                }
            }
        })
    }
    fn declare(&mut self, fact: &Fact) -> Result<()> {
        let name = fact.call.name.pretty();
        if name.contains('\0') {
            return Err(invalid("invalid function symbol"));
        }
        if self.funcs.contains_key(name) {
            return Ok(());
        }
        check_args(&fact.call.args)?;
        check_scalar(&fact.result)?;
        let domain: Vec<_> = fact.call.args.iter().map(|a| self.sort(a)).collect();
        let range = self.sort(&fact.result);
        let decl = FuncDecl::new(name, &domain.iter().collect::<Vec<_>>(), &range);
        self.funcs.insert(name.into(), Signature { domain, decl });
        Ok(())
    }
    fn app(&mut self, name: &str, args: &[Literal]) -> Result<Dynamic> {
        check_args(args)?;
        let vals = args
            .iter()
            .map(|v| self.value(v))
            .collect::<Result<Vec<_>>>()?;
        let sig = self
            .funcs
            .get(name)
            .ok_or_else(|| unsupported("undeclared Contata function"))?;
        if vals.len() != sig.domain.len() {
            return Err(unsupported("mixed Contata function arity"));
        }
        let vals = vals
            .into_iter()
            .zip(&sig.domain)
            .map(|(v, s)| coerce(v, s))
            .collect::<Result<Vec<_>>>()?;
        Ok(sig
            .decl
            .apply(&vals.iter().map(|v| v as &dyn Ast).collect::<Vec<_>>()))
    }
    fn fact(&mut self, f: &Fact) -> Result<Bool> {
        let app = self.app(f.call.name.pretty(), &f.call.args)?;
        let v = self.value(&f.result)?;
        // Python equality permits Int/Real numeric promotion; reject other
        // unsupported mixed sorts instead of relying on a Z3 assertion.
        let (a, b) = align(app, v)?;
        Ok(a.eq(&b))
    }
    fn edge(&mut self, e: &Edge) -> Result<Option<Bool>> {
        if !self.funcs.contains_key(e.parent.name.pretty())
            || !self.funcs.contains_key(e.child.name.pretty())
        {
            return Ok(None);
        }
        let a = self.app(e.parent.name.pretty(), &e.parent.args)?;
        let b = self.app(e.child.name.pretty(), &e.child.args)?;
        let (a, b) = align(a, b)?;
        Ok(Some(a.eq(&b)))
    }
    fn ir(&mut self, ir: &RelIr, depth: usize) -> Result<Dynamic> {
        if depth > MAX_DEPTH {
            return Err(RefinementError::ResourceLimit);
        }
        Ok(match ir {
            RelIr::Val { value } => self.value(value)?,
            RelIr::App { name, args } => self.app(name, args)?,
            RelIr::Not { inner } => self
                .ir(inner, depth + 1)?
                .as_bool()
                .ok_or_else(|| unsupported("non-Bool not"))?
                .not()
                .into(),
            RelIr::Bin { op, left, right } => {
                let a = self.ir(left, depth + 1)?;
                let b = self.ir(right, depth + 1)?;
                let (a, b) = align(a, b)?;
                match op {
                    RelOp::Eq => a.eq(&b).into(),
                    RelOp::Ne => a.eq(&b).not().into(),
                    RelOp::And | RelOp::Or => {
                        let a = a
                            .as_bool()
                            .ok_or_else(|| unsupported("non-Bool relational operand"))?;
                        let b = b
                            .as_bool()
                            .ok_or_else(|| unsupported("non-Bool relational operand"))?;
                        if *op == RelOp::And {
                            Bool::and(&[a, b]).into()
                        } else {
                            Bool::or(&[a, b]).into()
                        }
                    }
                    RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge => {
                        if let (Some(a), Some(b)) = (a.as_int(), b.as_int()) {
                            match op {
                                RelOp::Lt => a.lt(&b),
                                RelOp::Le => a.le(&b),
                                RelOp::Gt => a.gt(&b),
                                RelOp::Ge => a.ge(&b),
                                _ => unreachable!(),
                            }
                            .into()
                        } else if let (Some(a), Some(b)) = (a.as_real(), b.as_real()) {
                            match op {
                                RelOp::Lt => a.lt(&b),
                                RelOp::Le => a.le(&b),
                                RelOp::Gt => a.gt(&b),
                                RelOp::Ge => a.ge(&b),
                                _ => unreachable!(),
                            }
                            .into()
                        } else {
                            return Err(unsupported("non-numeric relational ordering"));
                        }
                    }
                }
            }
        })
    }
    fn decode(&self, model: &z3::Model, v: &Dynamic) -> Option<Literal> {
        // Source does not complete the model; a non-literal UF application
        // is not an obligation. Opaque model values rarely reverse-map.
        if v.as_bool().is_some() {
            return v.as_bool()?.as_bool().map(Literal::Bool);
        }
        if v.as_int().is_some() || v.as_real().is_some() {
            if smt_model_values::numeral(v).is_ok() {
                return smt_model_values::extract(model, v).ok();
            }
            return None;
        }
        self.opaque
            .iter()
            .find(|(_, a)| a == v)
            .and_then(|(literal, _)| (!matches!(literal, Literal::Unit)).then(|| literal.clone()))
    }
}
fn coerce(v: Dynamic, target: &Sort) -> Result<Dynamic> {
    if &v.get_sort() == target {
        return Ok(v);
    }
    if target == &Sort::real()
        && let Some(i) = v.as_int()
    {
        return Ok(i.to_real().into());
    }
    Err(unsupported("incompatible Contata argument or result sort"))
}
fn align(a: Dynamic, b: Dynamic) -> Result<(Dynamic, Dynamic)> {
    if a.get_sort() == b.get_sort() {
        return Ok((a, b));
    }
    if a.as_real().is_some() && b.as_int().is_some() {
        return Ok((a, coerce(b, &Sort::real())?));
    }
    if b.as_real().is_some() && a.as_int().is_some() {
        return Ok((coerce(a, &Sort::real())?, b));
    }
    Err(unsupported("incompatible Contata comparison sorts"))
}
fn configure_solver(s: &Solver, timeout_ms: u32, rlimit: Option<u32>, track: bool) -> Result<()> {
    let mut p = Params::new();
    p.set_u32("timeout", timeout_ms);
    if track {
        p.set_bool("unsat_core", true);
    }
    if let Some(r) = rlimit {
        p.set_u32("rlimit", r);
        p.set_u32("random_seed", 0);
    }
    s.set_params(&p)
        .map_err(|e| invalid(format!("solver parameters: {e:?}")))
}
fn remaining_ms(deadline: Instant, total: u32) -> Option<u32> {
    let remaining = deadline
        .saturating_duration_since(Instant::now())
        .as_millis();
    (remaining > 0).then(|| remaining.min(total as u128) as u32)
}
/// Actual tracked solver and independent spec-only model. Unknown is explicit
/// and never an acceptance result. Core order is a solver choice; preserve
/// source label association and compare obligation sets at the oracle seam.
pub fn solve_obligations(
    spec: &[Fact],
    observed: &[Fact],
    symbolic: &[Edge],
    members: &[String],
    relations: &[RelIr],
    timeout_ms: u32,
    rlimit: Option<u32>,
) -> Result<ObligationReport> {
    if spec
        .len()
        .saturating_add(observed.len())
        .saturating_add(symbolic.len())
        .saturating_add(relations.len())
        > MAX_FACTS
    {
        return Err(RefinementError::ResourceLimit);
    }
    if timeout_ms == 0 {
        return Err(RefinementError::Timeout);
    }
    let deadline = Instant::now() + Duration::from_millis(timeout_ms.into());
    let mut t = Translation::new();
    for f in spec.iter().chain(observed) {
        if remaining_ms(deadline, timeout_ms).is_none() {
            return Err(RefinementError::Timeout);
        }
        check_args(&f.call.args)?;
        check_scalar(&f.result)?;
        t.declare(f)?;
    }
    let mut base = Vec::new();
    let mut labels: Vec<(Bool, Option<usize>)> = Vec::new();
    let s = Solver::new();
    configure_solver(&s, timeout_ms, rlimit, true)?;
    let mut track = |form: Bool, obs: Option<usize>| {
        let label = Bool::new_const(format!("p{}", labels.len()));
        s.assert_and_track(&form, &label);
        labels.push((label, obs));
    };
    for fact in spec {
        let form = t.fact(fact)?;
        track(form.clone(), None);
        base.push(form);
    }
    for (index, fact) in observed.iter().enumerate() {
        if remaining_ms(deadline, timeout_ms).is_none() {
            return Err(RefinementError::Timeout);
        }
        if spec.iter().any(|f| {
            f.call.name.pretty() == fact.call.name.pretty()
                && args_equal(&f.call.args, &fact.call.args)
        }) {
            continue;
        }
        track(t.fact(fact)?, Some(index));
    }
    for edge in symbolic {
        if let Some(form) = t.edge(edge)? {
            track(form.clone(), None);
            base.push(form);
        }
    }
    let mut skipped = 0;
    for ir in relations {
        match t.ir(ir, 0) {
            Ok(form) => {
                if let Some(form) = form.as_bool() {
                    track(form.clone(), None);
                    base.push(form);
                } else {
                    skipped += 1;
                }
            }
            Err(RefinementError::Unsupported(_) | RefinementError::Invalid(_)) => skipped += 1,
            Err(e) => return Err(e),
        }
    }
    let Some(remaining) = remaining_ms(deadline, timeout_ms) else {
        return Ok(report(ObligationStatus::Unknown, skipped, vec![], vec![]));
    };
    configure_solver(&s, remaining, rlimit, true)?;
    match s.check() {
        SatResult::Sat => {
            return Ok(report(
                ObligationStatus::Consistent,
                skipped,
                vec![],
                vec![],
            ));
        }
        SatResult::Unknown => {
            return Ok(report(ObligationStatus::Unknown, skipped, vec![], vec![]));
        }
        SatResult::Unsat => {}
    }
    let core = s.get_unsat_core();
    let blamed: Vec<Fact> = labels
        .iter()
        .filter(|(label, _)| core.contains(label))
        .filter_map(|(_, obs)| obs.map(|index| observed[index].clone()))
        .collect();
    if blamed.is_empty() {
        return Ok(report(
            ObligationStatus::NoBlamedObservation,
            skipped,
            blamed,
            vec![],
        ));
    }
    let Some(remaining) = remaining_ms(deadline, timeout_ms) else {
        return Ok(report(ObligationStatus::Unknown, skipped, blamed, vec![]));
    };
    let model_solver = Solver::new();
    configure_solver(&model_solver, remaining, rlimit, false)?;
    for f in base {
        model_solver.assert(&f);
    }
    match model_solver.check() {
        SatResult::Unsat => {
            return Ok(report(
                ObligationStatus::InconsistentSpec,
                skipped,
                blamed,
                vec![],
            ));
        }
        SatResult::Unknown => {
            return Ok(report(ObligationStatus::Unknown, skipped, blamed, vec![]));
        }
        SatResult::Sat => {}
    }
    let model = model_solver
        .get_model()
        .ok_or_else(|| invalid("missing satisfiable model"))?;
    let mut obligations = Vec::new();
    for f in &blamed {
        if !members.iter().any(|n| n == f.call.name.pretty()) {
            continue;
        }
        let app = t.app(f.call.name.pretty(), &f.call.args)?;
        if let Some(value) = model.eval(&app, false).and_then(|v| t.decode(&model, &v))
            && !scalar_equal(&value, &f.result)
        {
            obligations.push(Fact {
                call: f.call.clone(),
                result: value,
            });
        }
    }
    Ok(report(
        if obligations.is_empty() {
            ObligationStatus::NoDecodedObligation
        } else {
            ObligationStatus::Obligations
        },
        skipped,
        blamed,
        obligations,
    ))
}

fn ground(v: &GroundValue) -> Result<Literal> {
    match v {
        GroundValue::Scalar(v) => {
            check_scalar(v)?;
            Ok(v.clone())
        }
        _ => Err(unsupported("non-scalar Contata IO example")),
    }
}
fn literal(v: Literal) -> Result<Term> {
    check_scalar(&v)?;
    let ty = match v {
        Literal::Int(_) => "Int",
        Literal::Bool(_) => "Bool",
        Literal::Float(_) => "Float",
        Literal::String(_) => "String",
        Literal::Unit => return Err(unsupported("Unit is not a source scalar trace argument")),
    };
    Ok(Term::new(
        TermNode::Literal {
            literal: v.into(),
            ty: Type::builtin(ty),
        },
        default_location(),
    ))
}
fn var(n: Name) -> Term {
    Term::new(TermNode::Var { name: n }, default_location())
}
fn application(fun: Term, arg: Term) -> Term {
    Term::new(TermNode::Application { fun, arg }, default_location())
}
fn call_term(c: &Call) -> Result<Term> {
    c.args.iter().try_fold(var(c.name.clone()), |fun, v| {
        Ok(application(fun, literal(v.clone())?))
    })
}
fn set_tail(program: &Term, mut tail: Term) -> Result<Term> {
    let mut spine = Vec::new();
    let mut cursor = program;
    while let TermNode::Rec { body, .. } | TermNode::Let { body, .. } = &*cursor.node {
        if spine.len() >= MAX_FACTS {
            return Err(RefinementError::ResourceLimit);
        }
        spine.push(cursor);
        cursor = body;
    }
    for binding in spine.into_iter().rev() {
        let mut node = (*binding.node).clone();
        match &mut node {
            TermNode::Rec { body, .. } | TermNode::Let { body, .. } => *body = tail,
            _ => unreachable!(),
        }
        tail = Term::new(node, binding.loc.clone());
    }
    Ok(tail)
}
fn runtime_fault(e: RuntimeError) -> Result<()> {
    match e {
        RuntimeError::ResourceLimit => Err(RefinementError::ResourceLimit),
        RuntimeError::Timeout => Err(RefinementError::Timeout),
        RuntimeError::UnsupportedNative(reason) => Err(unsupported(reason)),
        _ => Ok(()), // source catches ordinary evaluation failures and skips trace
    }
}
fn evaluate(
    program: &Term,
    tail: Term,
    reg: &ConstructorRegistry,
    deadline: Instant,
) -> Result<Option<Value>> {
    let mut e = Evaluator::new(reg);
    match e.evaluate_until(&set_tail(program, tail)?, deadline) {
        Ok(v) => Ok(Some(v)),
        Err(e) => {
            runtime_fault(e)?;
            Ok(None)
        }
    }
}
fn probe_trace(
    program: &Term,
    c: &Call,
    reg: &ConstructorRegistry,
    deadline: Instant,
    acc: &mut TraceAccumulator,
) -> Result<bool> {
    let mut evaluator = Evaluator::new(reg);
    evaluator.enable_trace();
    match evaluator.evaluate_until(&set_tail(program, call_term(c)?)?, deadline) {
        Ok(_) => {
            acc.accumulate_runtime(evaluator.trace.as_deref().expect("enabled trace"))?;
            Ok(true)
        }
        Err(e) => {
            runtime_fault(e)?;
            Ok(false)
        }
    }
}
fn contains_member(t: &Term, members: &HashSet<&str>, depth: usize) -> Result<bool> {
    if depth > MAX_DEPTH {
        return Err(RefinementError::ResourceLimit);
    }
    let sub = |t: &Term| contains_member(t, members, depth + 1);
    Ok(match &*t.node {
        TermNode::Var { name } => members.contains(name.pretty()),
        TermNode::Application { fun, arg } => sub(fun)? || sub(arg)?,
        TermNode::Annotation { expr, .. } => sub(expr)?,
        TermNode::If {
            cond,
            then,
            otherwise,
        } => sub(cond)? || sub(then)? || sub(otherwise)?,
        _ => false,
    })
}
fn find_property<'a>(mut core: &'a Term, name: &str) -> Option<(&'a Name, &'a Term)> {
    while let TermNode::Rec {
        var_name,
        var_value,
        body,
        ..
    } = &*core.node
    {
        if var_name.pretty() == name {
            if let TermNode::Abstraction { var_name, body } = &*var_value.node
                && !matches!(&*body.node, TermNode::Abstraction { .. })
            {
                return Some((var_name, body));
            }
            return None;
        }
        core = body;
    }
    None
}
fn property_ir(
    t: &Term,
    program: &Term,
    members: &HashSet<&str>,
    reg: &ConstructorRegistry,
    deadline: Instant,
    depth: usize,
) -> Result<Option<RelIr>> {
    if depth > MAX_DEPTH {
        return Err(RefinementError::ResourceLimit);
    }
    if !contains_member(t, members, 0)? {
        return evaluate(program, t.clone(), reg, deadline)?
            .map(|v| runtime_scalar(&v).map(|value| RelIr::Val { value }))
            .transpose();
    }
    let mut head = t;
    let mut args = Vec::new();
    while let TermNode::Application { fun, arg } = &*head.node {
        if args.len() >= MAX_ARGS {
            return Err(RefinementError::ResourceLimit);
        }
        args.push(arg);
        head = fun;
    }
    args.reverse();
    while let TermNode::TypeApplication { body, .. }
    | TermNode::RefinementApplication { body, .. } = &*head.node
    {
        head = body;
    }
    let TermNode::Var { name } = &*head.node else {
        return Ok(None);
    };
    let nm = name.pretty();
    if members.contains(nm) {
        let mut values = Vec::new();
        for arg in args {
            let Some(v) = evaluate(program, arg.clone(), reg, deadline)? else {
                return Ok(None);
            };
            values.push(runtime_scalar(&v)?);
        }
        return Ok(Some(RelIr::App {
            name: nm.into(),
            args: values,
        }));
    }
    if nm == "!" && args.len() == 1 {
        return Ok(
            property_ir(args[0], program, members, reg, deadline, depth + 1)?.map(|inner| {
                RelIr::Not {
                    inner: Box::new(inner),
                }
            }),
        );
    }
    if let Some(op) = RelOp::parse(nm)
        && args.len() == 2
        && let (Some(left), Some(right)) = (
            property_ir(args[0], program, members, reg, deadline, depth + 1)?,
            property_ir(args[1], program, members, reg, deadline, depth + 1)?,
        )
    {
        return Ok(Some(RelIr::Bin {
            op,
            left: Box::new(left),
            right: Box::new(right),
        }));
    }
    Ok(None)
}
fn member_calls(ir: &RelIr, acc: &mut Vec<(String, Vec<Literal>)>) {
    match ir {
        RelIr::App { name, args } => {
            if !acc.iter().any(|(n, a)| n == name && args_equal(a, args)) {
                acc.push((name.clone(), args.clone()));
            }
        }
        RelIr::Not { inner } => member_calls(inner, acc),
        RelIr::Bin { left, right, .. } => {
            member_calls(left, acc);
            member_calls(right, acc);
        }
        RelIr::Val { .. } => {}
    }
}
#[derive(Debug, Serialize)]
pub struct RefinementReport {
    pub spec: Vec<Fact>,
    pub observed: Vec<Fact>,
    pub symbolic: Vec<Edge>,
    pub relational: Vec<RelIr>,
    pub solved: ObligationReport,
    pub added: Vec<Fact>,
    pub skipped_runtime: usize,
    pub skipped_properties: usize,
}
/// Execute actual filled-core example calls, and drive source unary integer
/// counterexample properties on 0..=8. Rerun each distinct member call in its
/// own fresh instrumented evaluator; do not construct edges across runs.
/// Append only new scalar member observations recovered by the actual solver.
/// This stage does not accept a program; whole-group acceptance stays guarded.
pub fn refine_obligations(
    program: &Term,
    members: &[Name],
    metadata: &mut Metadata,
    reg: &ConstructorRegistry,
    timeout_ms: u32,
    rlimit: Option<u32>,
) -> Result<RefinementReport> {
    if timeout_ms == 0 {
        return Err(RefinementError::Timeout);
    }
    if members.len() > MAX_FACTS {
        return Err(RefinementError::ResourceLimit);
    }
    let deadline = Instant::now() + Duration::from_millis(timeout_ms.into());
    let mut spec = Vec::new();
    for name in members {
        for (args, value) in metadata
            .get(name)
            .and_then(|m| m.io_examples.as_ref())
            .into_iter()
            .flatten()
        {
            if spec.len() >= MAX_FACTS {
                return Err(RefinementError::ResourceLimit);
            }
            let args = args.iter().map(ground).collect::<Result<Vec<_>>>()?;
            spec.push(Fact {
                call: Call {
                    name: name.clone(),
                    args,
                },
                result: ground(value)?,
            });
        }
    }
    let mut accumulator = TraceAccumulator::default();
    let mut skipped_runtime = 0;
    for f in &spec {
        if !probe_trace(program, &f.call, reg, deadline, &mut accumulator)? {
            skipped_runtime += 1;
        }
    }
    let member_names: HashSet<_> = members.iter().map(Name::pretty).collect();
    let mut relational = Vec::new();
    let mut calls = Vec::new();
    let mut skipped_properties = 0;
    for (name, m) in &metadata.functions {
        if m.property.is_none() {
            continue;
        }
        let Some((param, body)) = find_property(program, name.pretty()) else {
            skipped_properties += 1;
            continue;
        };
        for v in 0..=8 {
            let arg = Literal::Int(DecimalInt(v.into()));
            let Some(result) = evaluate(
                program,
                application(var(name.clone()), literal(arg.clone())?),
                reg,
                deadline,
            )?
            else {
                skipped_properties += 1;
                break;
            };
            if !matches!(&*result, RuntimeValue::Bool(false)) {
                continue;
            }
            let instantiated = crate::core_liquid::substitute_term(body, &literal(arg)?, param)
                .map_err(|e| unsupported(format!("property substitution: {e:?}")))?;
            if let Some(ir) = property_ir(&instantiated, program, &member_names, reg, deadline, 0)?
            {
                member_calls(&ir, &mut calls);
                relational.push(ir);
            } else {
                skipped_properties += 1;
            }
        }
    }
    // Source's set iteration is not ordered; first-encounter order gives
    // a stable native schedule without claiming unsat-core/model uniqueness.
    let by_name: HashMap<_, _> = members.iter().map(|n| (n.pretty(), n)).collect();
    for (name, args) in calls {
        if let Some(target) = by_name.get(name.as_str()) {
            let c = Call {
                name: (*target).clone(),
                args,
            };
            if !probe_trace(program, &c, reg, deadline, &mut accumulator)? {
                skipped_runtime += 1;
            }
        }
    }
    let remaining = deadline
        .saturating_duration_since(Instant::now())
        .as_millis();
    if remaining == 0 {
        return Err(RefinementError::Timeout);
    }
    let names = members
        .iter()
        .map(|n| n.pretty().to_owned())
        .collect::<Vec<_>>();
    let solved = solve_obligations(
        &spec,
        &accumulator.observed,
        &accumulator.symbolic,
        &names,
        &relational,
        remaining.min(timeout_ms as u128) as u32,
        rlimit,
    )?;
    let mut added = vec![];
    for f in &solved.obligations {
        let name = by_name
            .get(f.call.name.pretty())
            .copied()
            .unwrap_or(&f.call.name);
        let existing = metadata
            .entry(name)
            .io_examples
            .get_or_insert_with(Vec::new);
        let duplicate = existing.iter().any(|(args, out)| {
            args.iter()
                .map(ground)
                .collect::<Result<Vec<_>>>()
                .is_ok_and(|args| args_equal(&args, &f.call.args))
                && ground(out).is_ok_and(|v| scalar_equal(&v, &f.result))
        });
        if !duplicate {
            existing.push((
                f.call
                    .args
                    .iter()
                    .cloned()
                    .map(GroundValue::Scalar)
                    .collect(),
                GroundValue::Scalar(f.result.clone()),
            ));
            added.push(Fact {
                call: Call {
                    name: name.clone(),
                    args: f.call.args.clone(),
                },
                result: f.result.clone(),
            });
        }
    }
    Ok(RefinementReport {
        spec,
        observed: accumulator.observed,
        symbolic: accumulator.symbolic,
        relational,
        solved,
        added,
        skipped_runtime,
        skipped_properties,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    fn n(s: &str) -> Name {
        Name::new(s, 1)
    }
    fn i(v: i64) -> Literal {
        Literal::Int(DecimalInt(v.into()))
    }
    fn b(v: bool) -> Literal {
        Literal::Bool(v)
    }
    fn c(s: &str, args: Vec<Literal>) -> Call {
        Call { name: n(s), args }
    }
    fn f(s: &str, arg: i64, result: Literal) -> Fact {
        Fact {
            call: c(s, vec![i(arg)]),
            result,
        }
    }
    fn row(call: Call, result: Literal, parent: Option<usize>) -> ScalarTraceEntry {
        ScalarTraceEntry {
            call,
            result: TraceResult::Scalar { value: result },
            parent,
        }
    }
    #[test]
    fn actual_trace_parent_not_equal_result_grouping() {
        let mut a = TraceAccumulator::default();
        let trace = vec![
            row(c("f", vec![i(2)]), b(true), None),
            row(c("g", vec![i(1)]), i(1), Some(0)),
            row(c("h", vec![i(1)]), b(true), None),
            row(c("f", vec![i(0)]), b(false), Some(2)),
            ScalarTraceEntry {
                call: c("partial", vec![i(1)]),
                result: TraceResult::Callable,
                parent: Some(2),
            },
            row(c("h", vec![i(0)]), b(true), Some(4)),
        ];
        a.accumulate(&trace).unwrap();
        a.accumulate(&trace).unwrap();
        assert_eq!(a.observed.len(), 5);
        assert_eq!(
            a.symbolic,
            vec![Edge {
                parent: c("f", vec![i(2)]),
                child: c("g", vec![i(1)])
            }]
        );
        let bad = vec![row(c("late", vec![]), b(true), Some(9))];
        assert!(matches!(
            a.accumulate(&bad),
            Err(RefinementError::Invalid(_))
        ));
        assert_eq!(a.observed.len(), 5);
    }
    #[test]
    fn traced_zero_repr_is_not_python_equality() {
        let mut a = TraceAccumulator::default();
        let plus = Literal::from_float(0.0);
        let minus = Literal::from_float(-0.0);
        a.accumulate(&[
            row(c("f", vec![plus.clone()]), minus.clone(), None),
            row(c("f", vec![minus.clone()]), plus.clone(), Some(0)),
        ])
        .unwrap();
        assert_eq!(a.observed.len(), 2);
        assert_eq!(a.symbolic.len(), 1);
        assert!(scalar_equal(&plus, &minus));
    }
    #[test]
    fn actual_unsat_core_blames_only_unpinned_member() {
        let spec = [f("even", 2, b(true))];
        let observed = [
            f("even", 2, b(false)),
            f("odd", 1, b(false)),
            f("outside", 0, b(false)),
        ];
        let edge = Edge {
            parent: spec[0].call.clone(),
            child: observed[1].call.clone(),
        };
        let r = solve_obligations(
            &spec,
            &observed,
            std::slice::from_ref(&edge),
            &["even".into(), "odd".into()],
            &[],
            1000,
            None,
        )
        .unwrap();
        assert_eq!(r.status, ObligationStatus::Obligations);
        assert_eq!(r.blamed, vec![observed[1].clone()]);
        assert_eq!(r.obligations, vec![f("odd", 1, b(true))]);
        let not_member =
            solve_obligations(&spec, &observed, &[edge], &["even".into()], &[], 1000, None)
                .unwrap();
        assert_eq!(not_member.status, ObligationStatus::NoDecodedObligation);
        assert!(not_member.obligations.is_empty());
    }
    #[test]
    fn unsat_base_and_solver_unknown_do_not_invent_obligations() {
        let a = f("f", 0, i(1));
        let bad = f("f", 0, i(2));
        let r = solve_obligations(
            &[a.clone(), bad],
            &[f("g", 1, i(2))],
            &[],
            &["g".into()],
            &[],
            1000,
            None,
        )
        .unwrap();
        assert_eq!(r.status, ObligationStatus::NoBlamedObservation);
        assert!(r.obligations.is_empty());
        let r = solve_obligations(&[a], &[], &[], &[], &[], 1000, Some(1)).unwrap();
        assert_eq!(r.status, ObligationStatus::Unknown);
        assert!(r.obligations.is_empty());
        assert_eq!(
            solve_obligations(&[], &[], &[], &[], &[], 0, None).unwrap_err(),
            RefinementError::Timeout
        );
    }
    #[test]
    fn opaque_values_do_not_acquire_false_distinctness() {
        let spec = [f("f", 0, Literal::String("left".into()))];
        let observed = [f("g", 1, Literal::String("right".into()))];
        let edge = Edge {
            parent: spec[0].call.clone(),
            child: observed[0].call.clone(),
        };
        let r =
            solve_obligations(&spec, &observed, &[edge], &["g".into()], &[], 1000, None).unwrap();
        assert_eq!(r.status, ObligationStatus::Consistent);
        assert!(r.obligations.is_empty());
        let nonfinite = f("f", 0, Literal::from_float(f64::NAN));
        assert!(matches!(
            solve_obligations(&[nonfinite], &[], &[], &[], &[], 1000, None),
            Err(RefinementError::Unsupported(_))
        ));
    }
    #[test]
    fn actual_native_relational_ir_forces_model_value() {
        let spec = [f("f", 0, b(true))];
        let observed = [f("g", 0, b(true))];
        let rel = RelIr::Bin {
            op: RelOp::Eq,
            left: Box::new(RelIr::App {
                name: "f".into(),
                args: vec![i(0)],
            }),
            right: Box::new(RelIr::Not {
                inner: Box::new(RelIr::App {
                    name: "g".into(),
                    args: vec![i(0)],
                }),
            }),
        };
        let r =
            solve_obligations(&spec, &observed, &[], &["g".into()], &[rel], 1000, None).unwrap();
        assert_eq!(r.status, ObligationStatus::Obligations);
        assert_eq!(r.obligations, vec![f("g", 0, b(false))]);
    }
}
