//! Pure operational semantics of the core interpreter, without Python eval,
//! arbitrary host Python or a TTY; selected CPU scalar targets use LLVM.
//! Generated inductive operations are a narrow, registry-checked native ABI.
use crate::{
    ast::{CoreValue, DecimalInt, Term, TermNode},
    inductives::ConstructorRegistry,
    llvm_cpu::CpuProgram,
    multiplicity::Multiplicity,
    name::Name,
    smt_numeric::HostNumber,
};
use num_bigint::{BigInt, Sign};
use std::{cell::RefCell, cmp::Ordering, rc::Rc};
#[path = "runtime_array.rs"]
mod runtime_array;
#[path = "runtime_ndarray.rs"]
mod runtime_ndarray;
pub(crate) use runtime_ndarray::shape_info as ndarray_shape_info;
pub use runtime_ndarray::{BorrowedBuffer, ManagedArray, NDArray, ReadOnlyBuffer};
#[path = "pbe_runtime.rs"]
mod pbe_runtime;
#[path = "runtime_contracts.rs"]
mod runtime_contracts;
#[path = "runtime_native_scalar.rs"]
mod runtime_native_scalar;
pub use pbe_runtime::{PbeCallable, PbeProbe, ProbeError, ProbeObservation};
pub(crate) use pbe_runtime::{exact_value, validate_pbe_value};
#[path = "synthesis_runtime.rs"]
mod synthesis_runtime;
pub use runtime_contracts::{Blame, ContractViolation};
use runtime_contracts::{ContractClosure, ContractState};
pub use synthesis_runtime::{
    BundledFitness, FitnessReport, Observation, PropertyOutcome, PropertyRuntimeReport,
    PropertyTrial, RuntimeSpecEnd, RuntimeSpecReport, objective_bits,
};
pub(crate) use synthesis_runtime::{check_properties, check_runtime};

type Value = Rc<RuntimeValue>;
type Env = usize;
type Result<T> = std::result::Result<T, RuntimeError>;
type Bindings = Vec<(Name, Value)>;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeProvider {
    Math,
    Functools,
    // Provider identity only. NumPy conversion/operators are not ported.
    NumPy,
}
impl NativeProvider {
    pub fn name(self) -> &'static str {
        match self {
            Self::Math => "math",
            Self::Functools => "functools",
            Self::NumPy => "numpy",
        }
    }
}

#[derive(Clone, Debug)]
pub enum RuntimeValue {
    Unit,
    /// Explicit standard-library provider identity, not a Python object
    /// and not Unit. Only implemented native operations may be evaluated.
    NativeModule(NativeProvider),
    Bool(bool),
    Int(BigInt),
    Float(f64),
    String(String),
    // Python list identity must survive a checked consuming Array.set.
    // The Rust value holds actual mutable storage shared by Rc aliases.
    Array(RefCell<Vec<Value>>),
    ManagedArray(ManagedArray),
    ReadOnlyBuffer(ReadOnlyBuffer),
    NDArray(NDArray),
    BorrowedBuffer(BorrowedBuffer),
    Tuple(Vec<Value>),
    Set(Vec<Value>),
    Callable(Callable),
}
#[derive(Clone, Debug)]
pub enum Callable {
    Contract(ContractClosure),
    Compiled {
        program: Rc<CpuProgram>,
        index: usize,
        arity: usize,
        args: Vec<Value>,
    },
    Closure {
        env: Env,
        parameter: Name,
        body: Term,
        recursive: Option<Name>,
        trace_name: Option<Name>,
    },
    Primitive {
        op: &'static str,
        args: Vec<Value>,
    },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RuntimeError {
    MissingName(Name),
    NativeName(String),
    TypeError,
    ZeroDivision,
    Overflow,
    Index,
    FilterLength,
    NDArrayValue,
    InvalidConstructor,
    Hole,
    Assertion,
    UnsupportedNative(String),
    ResourceLimit,
    Timeout,
    ContractViolation(Box<ContractViolation>),
    BackendRuntime(String),
}
impl RuntimeError {
    pub fn category(&self) -> &'static str {
        match self {
            Self::MissingName(_) => "KeyError",
            Self::NativeName(_) => "NameError",
            Self::TypeError => "TypeError",
            Self::ZeroDivision => "ZeroDivisionError",
            Self::Overflow => "OverflowError",
            Self::Index => "IndexError",
            Self::FilterLength | Self::NDArrayValue => "ValueError",
            Self::InvalidConstructor => "Exception",
            Self::Hole => "HoleEvaluationError",
            Self::Assertion => "AssertionError",
            Self::UnsupportedNative(_) => "UnsupportedNative",
            Self::ResourceLimit => "ResourceLimit",
            Self::Timeout => "Timeout",
            Self::ContractViolation(_) => "ContractViolationError",
            Self::BackendRuntime(_) => "LLVMBackendError",
        }
    }
}

fn val(v: RuntimeValue) -> Value {
    Rc::new(v)
}
fn unit() -> Value {
    val(RuntimeValue::Unit)
}
fn boolean(b: bool) -> Value {
    val(RuntimeValue::Bool(b))
}
fn int(n: impl Into<BigInt>) -> Value {
    val(RuntimeValue::Int(n.into()))
}
fn literal(v: &CoreValue) -> Value {
    val(match v {
        CoreValue::Unit => RuntimeValue::Unit,
        CoreValue::Bool(v) => RuntimeValue::Bool(*v),
        CoreValue::Int(v) => RuntimeValue::Int(v.0.clone()),
        CoreValue::Float(v) => RuntimeValue::Float(f64::from_bits(*v)),
        CoreValue::String(v) => RuntimeValue::String(v.clone()),
        CoreValue::Array(v) => RuntimeValue::Array(RefCell::new(v.iter().map(literal).collect())),
    })
}
impl RuntimeValue {
    pub fn array_cells(&self) -> Option<&RefCell<Vec<Value>>> {
        match self {
            Self::Array(xs) => Some(xs),
            Self::ManagedArray(xs) => Some(&xs.cells),
            _ => None,
        }
    }

    pub(crate) fn array_values(&self) -> Result<Vec<Value>> {
        if let Some(xs) = self.array_cells() {
            let xs = xs.borrow();
            if xs.len() > 100_000 {
                return Err(RuntimeError::ResourceLimit);
            }
            return Ok(xs.clone());
        }
        match self {
            Self::ReadOnlyBuffer(xs) => xs.values(),
            Self::BorrowedBuffer(xs) => xs.values(),
            _ => Err(RuntimeError::TypeError),
        }
    }

    fn is_read_only(&self) -> bool {
        matches!(self, Self::ReadOnlyBuffer(_) | Self::BorrowedBuffer(_))
    }

    fn sequence_values(&self) -> Result<Option<Vec<Value>>> {
        Ok(match self {
            Self::String(s) => Some(
                s.chars()
                    .map(|c| val(Self::String(c.to_string())))
                    .collect(),
            ),
            Self::Tuple(xs) => Some(xs.clone()),
            Self::Array(_)
            | Self::ManagedArray(_)
            | Self::ReadOnlyBuffer(_)
            | Self::BorrowedBuffer(_) => Some(self.array_values()?),
            _ => None,
        })
    }
    pub fn scalar(&self) -> Option<CoreValue> {
        Some(match self {
            Self::Unit => CoreValue::Unit,
            Self::Bool(b) => CoreValue::Bool(*b),
            Self::Int(n) => CoreValue::Int(DecimalInt(n.clone())),
            Self::Float(f) => CoreValue::Float(f.to_bits()),
            Self::String(s) => CoreValue::String(s.clone()),
            _ => return None,
        })
    }
    fn truth(&self) -> Result<bool> {
        Ok(match self {
            Self::Unit => false,
            Self::Bool(v) => *v,
            Self::Int(v) => v.sign() != Sign::NoSign,
            Self::Float(v) => *v != 0.0,
            Self::String(v) => !v.is_empty(),
            Self::Array(v) => !v.borrow().is_empty(),
            Self::ManagedArray(v) => !v.cells.borrow().is_empty(),
            Self::ReadOnlyBuffer(v) => v.is_nonempty()?,
            Self::Tuple(v) | Self::Set(v) => !v.is_empty(),
            Self::Callable(_) | Self::NativeModule(_) | Self::NDArray(_) => true,
            Self::BorrowedBuffer(b) => b.is_nonempty()?,
        })
    }
    fn number(&self) -> Option<HostNumber> {
        Some(match self {
            Self::Int(n) => HostNumber::Int(n.clone()),
            Self::Bool(b) => HostNumber::Int(u8::from(*b).into()),
            Self::Float(f) => HostNumber::Float(*f),
            _ => return None,
        })
    }
    fn hashable(&self) -> bool {
        match self {
            Self::Array(_)
            | Self::ManagedArray(_)
            | Self::ReadOnlyBuffer(_)
            | Self::Set(_)
            | Self::BorrowedBuffer(_) => false,
            Self::Tuple(v) => v.iter().all(|v| v.hashable()),
            _ => true,
        }
    }
    fn repr(&self, top: bool) -> Result<String> {
        let mut out = String::new();
        self.render_into(&mut out, top, 0)?;
        Ok(out)
    }
    fn render_into(&self, out: &mut String, top: bool, depth: usize) -> Result<()> {
        // The output boundary must also bound rendering itself, before
        // allocating a potentially exponential shared-array representation.
        if depth > 128 {
            return Err(RuntimeError::ResourceLimit);
        }
        let append = |out: &mut String, text: &str| {
            if out.len().saturating_add(text.len()) > 1_000_000 {
                return Err(RuntimeError::ResourceLimit);
            }
            out.push_str(text);
            Ok(())
        };
        match self {
            Self::Unit => append(out, "None"),
            Self::Bool(true) => append(out, "True"),
            Self::Bool(false) => append(out, "False"),
            Self::Int(n) => {
                if n.bits() > 1_000_000 {
                    return Err(RuntimeError::ResourceLimit);
                }
                append(out, &n.to_string())
            }
            Self::Float(f) => append(out, &crate::ast::python_float(*f)),
            Self::String(s) if top => append(out, s),
            Self::String(s) => {
                if s.len() > 1_000_000 {
                    return Err(RuntimeError::ResourceLimit);
                }
                append(out, &crate::vcs::python_string_repr(s))
            }
            Self::Array(_) | Self::ManagedArray(_) => {
                let v = self.array_cells().expect("list variant");
                append(out, "[")?;
                for (i, x) in v.borrow().iter().enumerate() {
                    if i != 0 {
                        append(out, ", ")?;
                    }
                    x.render_into(out, false, depth + 1)?;
                }
                append(out, "]")
            }
            Self::Tuple(v) => {
                append(out, "(")?;
                for (i, x) in v.iter().enumerate() {
                    if i != 0 {
                        append(out, ", ")?;
                    }
                    x.render_into(out, false, depth + 1)?;
                }
                if v.len() == 1 {
                    append(out, ",")?;
                }
                append(out, ")")
            }
            // Python set iteration and function repr depend on hashing/addresses.
            // Report the still-unported observable, not an invented print result.
            Self::BorrowedBuffer(_) | Self::ReadOnlyBuffer(_) => {
                RuntimeValue::Array(RefCell::new(self.array_values()?)).render_into(out, top, depth)
            }
            Self::NDArray(_) | Self::Set(_) | Self::Callable(_) | Self::NativeModule(_) => {
                Err(RuntimeError::UnsupportedNative("print repr".into()))
            }
        }
    }
}

// Value identity matters for Python's list/tuple/set element comparison (NaN
// is unequal to itself as a scalar but an identical object compares equal
// inside a Python sequence or hash container).
fn item_eq(a: &Value, b: &Value) -> Result<bool> {
    if Rc::ptr_eq(a, b) {
        return Ok(true);
    }
    equal(a, b)
}
fn sequence_equal(a: &[Value], b: &[Value]) -> Result<bool> {
    if a.len() != b.len() {
        return Ok(false);
    }
    for (a, b) in a.iter().zip(b) {
        if !item_eq(a, b)? {
            return Ok(false);
        }
    }
    Ok(true)
}
fn contains(items: &[Value], value: &Value) -> Result<bool> {
    for x in items {
        if item_eq(x, value)? {
            return Ok(true);
        }
    }
    Ok(false)
}
fn equal(a: &Value, b: &Value) -> Result<bool> {
    if let (Some(a), Some(b)) = (a.number(), b.number()) {
        return Ok(a.compare(&b) == Some(Ordering::Equal));
    }
    // ReadOnlyBuffer.__eq__ accepts all Sequences, including tuples,
    // lists and strings. Expired borrows fail even in nested comparison.
    if a.is_read_only() || b.is_read_only() {
        let sequence = |v: &RuntimeValue| {
            v.array_cells().is_some()
                || v.is_read_only()
                || matches!(v, RuntimeValue::Tuple(_) | RuntimeValue::String(_))
        };
        if !sequence(a) || !sequence(b) {
            return Ok(false);
        }
        return match (a.sequence_values()?, b.sequence_values()?) {
            (Some(a), Some(b)) => sequence_equal(&a, &b),
            _ => Ok(false),
        };
    }
    if let (Some(a), Some(b)) = (a.array_cells(), b.array_cells()) {
        return sequence_equal(&a.borrow(), &b.borrow());
    }
    Ok(match (&**a, &**b) {
        (RuntimeValue::Unit, RuntimeValue::Unit) => true,
        (RuntimeValue::NativeModule(a), RuntimeValue::NativeModule(b)) => a == b,
        (RuntimeValue::String(a), RuntimeValue::String(b)) => a == b,
        (RuntimeValue::Tuple(a), RuntimeValue::Tuple(b)) => sequence_equal(a, b)?,
        (RuntimeValue::Set(a), RuntimeValue::Set(b)) => a.len() == b.len() && subset(a, b)?,
        (RuntimeValue::Callable(_), RuntimeValue::Callable(_))
        | (RuntimeValue::NDArray(_), RuntimeValue::NDArray(_)) => Rc::ptr_eq(a, b),
        _ => false,
    })
}
fn subset(a: &[Value], b: &[Value]) -> Result<bool> {
    for x in a {
        if !contains(b, x)? {
            return Ok(false);
        }
    }
    Ok(true)
}
fn compare(a: &Value, b: &Value) -> Result<Option<Ordering>> {
    if let (Some(a), Some(b)) = (a.number(), b.number()) {
        return Ok(a.compare(&b));
    }
    if let (Some(a), Some(b)) = (a.array_cells(), b.array_cells()) {
        return compare_sequence(&a.borrow(), &b.borrow());
    }
    match (&**a, &**b) {
        (RuntimeValue::String(a), RuntimeValue::String(b)) => Ok(Some(a.cmp(b))),
        (RuntimeValue::Tuple(a), RuntimeValue::Tuple(b)) => compare_sequence(a, b),
        _ => Err(RuntimeError::TypeError),
    }
}
fn compare_sequence(a: &[Value], b: &[Value]) -> Result<Option<Ordering>> {
    for (x, y) in a.iter().zip(b) {
        if !item_eq(x, y)? {
            return compare(x, y);
        }
    }
    Ok(Some(a.len().cmp(&b.len())))
}
fn from_num(n: HostNumber) -> Value {
    val(match n {
        HostNumber::Int(n) => RuntimeValue::Int(n),
        HostNumber::Float(f) => RuntimeValue::Float(f),
    })
}
fn float(n: &HostNumber) -> Result<f64> {
    n.float().map_err(|_| RuntimeError::Overflow)
}
fn numeric(op: &str, a: &RuntimeValue, b: &RuntimeValue) -> Result<Value> {
    let a = a.number().ok_or(RuntimeError::TypeError)?;
    let b = b.number().ok_or(RuntimeError::TypeError)?;
    if matches!(op, "+" | "-" | "*") {
        return a.arithmetic(op, &b).map(from_num).map_err(|e| {
            if e.contains("resource limit") {
                RuntimeError::ResourceLimit
            } else {
                RuntimeError::Overflow
            }
        });
    }
    if let (HostNumber::Int(a), HostNumber::Int(b)) = (&a, &b) {
        if b.sign() == Sign::NoSign {
            return Err(RuntimeError::ZeroDivision);
        }
        let mut q = a / b;
        let mut r = a % b;
        if r.sign() != Sign::NoSign && r.sign() != b.sign() {
            q -= 1;
            r += b;
        }
        return Ok(int(if op == "/" { q } else { r }));
    }
    let a = float(&a)?;
    let b = float(&b)?;
    if b == 0.0 {
        return Err(RuntimeError::ZeroDivision);
    }
    let f = if op == "/" {
        a / b
    } else {
        let mut r = a % b;
        if r != 0.0 {
            if r.is_sign_negative() != b.is_sign_negative() {
                r += b;
            }
        } else {
            r = 0.0f64.copysign(b);
        }
        r
    };
    Ok(val(RuntimeValue::Float(f)))
}

fn put(bindings: &mut Bindings, name: Name, value: Value) {
    if let Some((_, v)) = bindings.iter_mut().find(|(n, _)| *n == name) {
        *v = value;
    } else {
        bindings.push((name, value));
    }
}
fn peel(mut t: &Term) -> &Term {
    while let TermNode::TypeAbstraction { body, .. }
    | TermNode::RefinementAbstraction { body, .. } = &*t.node
    {
        t = body;
    }
    t
}

#[derive(Clone, Debug)]
pub struct TraceEntry {
    pub name: Name,
    pub argument: Value,
    pub result: Option<Value>,
    pub parent: Option<usize>,
}

pub struct Evaluator<'a> {
    registry: &'a ConstructorRegistry,
    envs: Vec<Bindings>,
    fuel: usize,
    deadline: Option<std::time::Instant>,
    binding_budget: usize,
    math_imported: bool,
    functools_imported: bool,
    contracts: Option<ContractState>,
    cpu: Option<Rc<CpuProgram>>,
    pub output: String,
    pub trace: Option<Vec<TraceEntry>>,
    trace_stack: Vec<usize>,
}
pub const PRELUDE_NAMES: &[&str] = &[
    "native",
    "native_import",
    "unit",
    "print",
    "==",
    "!=",
    "<",
    "<=",
    ">",
    ">=",
    "+",
    "-",
    "*",
    "/",
    "%",
    "toFloat",
    "&&",
    "||",
    "-->",
    "!",
    "Set_empty",
    "Set_sng",
    "Set_cup",
    "Set_cap",
    "Set_dif",
    "Set_mem",
    "Set_sub",
    "$",
    "__index__",
];

impl<'a> Evaluator<'a> {
    pub fn new(registry: &'a ConstructorRegistry) -> Self {
        let bindings = PRELUDE_NAMES
            .iter()
            .map(|op| {
                let v = match *op {
                    "unit" => unit(),
                    "Set_empty" => val(RuntimeValue::Set(vec![])),
                    _ => val(RuntimeValue::Callable(Callable::Primitive {
                        op,
                        args: vec![],
                    })),
                };
                (Name::new(op, 0), v)
            })
            .collect();
        Self {
            registry,
            envs: vec![bindings],
            fuel: 1_000_000,
            deadline: None,
            binding_budget: 4_000_000,
            math_imported: false,
            functools_imported: false,
            contracts: None,
            cpu: None,
            output: String::new(),
            trace: None,
            trace_stack: vec![],
        }
    }
    pub(crate) fn enable_cpu(&mut self, program: Rc<CpuProgram>) {
        self.cpu = Some(program);
    }
    pub(crate) fn cpu_calls(&self) -> usize {
        self.cpu.as_ref().map_or(0, |p| p.calls())
    }
    pub fn enable_trace(&mut self) {
        self.trace = Some(vec![]);
        self.trace_stack.clear();
    }
    pub fn evaluate(&mut self, t: &Term) -> Result<Value> {
        self.eval(t, 0, 0)
    }
    /// Use the same evaluator with a bounded input-construction deadline.
    pub(crate) fn evaluate_until(
        &mut self,
        t: &Term,
        deadline: std::time::Instant,
    ) -> Result<Value> {
        self.deadline = Some(deadline);
        self.evaluate(t)
    }
    fn tick(&mut self, depth: usize) -> Result<()> {
        if self
            .deadline
            .is_some_and(|deadline| std::time::Instant::now() >= deadline)
        {
            return Err(RuntimeError::Timeout);
        }
        self.fuel = self
            .fuel
            .checked_sub(1)
            .ok_or(RuntimeError::ResourceLimit)?;
        if depth > 1024 {
            return Err(RuntimeError::ResourceLimit);
        }
        Ok(())
    }
    fn snapshot(&mut self, env: Env) -> Result<Env> {
        self.binding_budget = self
            .binding_budget
            .checked_sub(self.envs[env].len() + 1)
            .ok_or(RuntimeError::ResourceLimit)?;
        let copy = self.envs[env].clone();
        let id = self.envs.len();
        self.envs.push(copy);
        Ok(id)
    }
    fn child(&mut self, env: Env, name: Name, v: Value) -> Result<Env> {
        let child = self.snapshot(env)?;
        self.register_contract_callable(&name, &v);
        put(&mut self.envs[child], name, v);
        Ok(child)
    }
    fn lookup(&self, env: Env, name: &Name) -> Result<Value> {
        self.envs[env]
            .iter()
            .find(|(n, _)| n == name)
            .map(|(_, v)| v.clone())
            .ok_or_else(|| RuntimeError::MissingName(name.clone()))
    }
    fn bare(&self, env: Env, name: &str) -> Result<Value> {
        self.envs[env]
            .iter()
            .rev()
            .find(|(n, _)| n.pretty() == name)
            .map(|(_, v)| v.clone())
            .ok_or_else(|| RuntimeError::NativeName(name.into()))
    }
    fn closure(
        env: Env,
        parameter: &Name,
        body: &Term,
        recursive: Option<Name>,
        trace_name: Option<Name>,
    ) -> Value {
        val(RuntimeValue::Callable(Callable::Closure {
            env,
            parameter: parameter.clone(),
            body: body.clone(),
            recursive,
            trace_name,
        }))
    }
    fn eval(&mut self, t: &Term, mut env: Env, depth: usize) -> Result<Value> {
        use TermNode::*;
        let mut t = t;
        loop {
            self.tick(depth)?;
            match &*t.node {
                Literal { literal: l, .. } => return Ok(literal(l)),
                Var { name } => return self.lookup(env, name),
                Hole { .. } => return Err(RuntimeError::Hole),
                ImplicitRefinementHole { .. } => return Err(RuntimeError::Assertion),
                Abstraction { var_name, body } => {
                    return Ok(Self::closure(env, var_name, body, None, None));
                }
                Application { fun, arg } => {
                    let f = self.eval(fun, env, depth + 1)?;
                    let a = self.eval(arg, env, depth + 1)?;
                    let v = self.apply(f, a, env, depth + 1)?;
                    // Source native_import records its module under the
                    // imported provider name for later native expressions,
                    // while a lexical binding may shadow that name.
                    let mut head = fun;
                    while let TypeApplication { body, .. } = &*head.node {
                        head = body;
                    }
                    if matches!(&*head.node,Var{name} if name.pretty()=="native_import") {
                        match &*v {
                            RuntimeValue::NativeModule(NativeProvider::Math) => {
                                self.math_imported = true
                            }
                            RuntimeValue::NativeModule(NativeProvider::Functools) => {
                                self.functools_imported = true
                            }
                            _ => {}
                        }
                    }
                    return Ok(v);
                }
                Let {
                    var_name,
                    var_value,
                    body,
                    multiplicity,
                } => {
                    let v = if *multiplicity == Multiplicity::Zero {
                        unit()
                    } else {
                        self.eval(var_value, env, depth + 1)?
                    };
                    env = self.child(env, var_name.clone(), v)?;
                    t = body;
                }
                Rec {
                    var_name,
                    body,
                    multiplicity: Multiplicity::Zero,
                    ..
                } => {
                    env = self.child(env, var_name.clone(), unit())?;
                    t = body;
                }
                Rec {
                    mutual_group_id: Some(gid),
                    ..
                } => {
                    let shared = self.snapshot(env)?;
                    while let Rec {
                        var_name,
                        var_type,
                        var_value,
                        body,
                        mutual_group_id: Some(g),
                        ..
                    } = &*t.node
                    {
                        if g != gid {
                            break;
                        }
                        let inner = peel(var_value);
                        let v = if let Abstraction { var_name: p, body } = &*inner.node {
                            let closure =
                                Self::closure(shared, p, body, None, Some(var_name.clone()));
                            self.wrap_rec_contract(
                                closure, var_type, var_name, &inner.loc, shared, false,
                            )?
                        } else {
                            put(&mut self.envs[shared], var_name.clone(), unit());
                            let v = self.eval(var_value, shared, depth + 1)?;
                            put(&mut self.envs[shared], var_name.clone(), v.clone());
                            self.check_binding_contract(
                                &v,
                                var_type,
                                var_name,
                                &t.loc,
                                shared,
                                depth + 1,
                            )?;
                            v
                        };
                        put(&mut self.envs[shared], var_name.clone(), v);
                        t = body;
                        self.tick(depth)?;
                    }
                    env = shared;
                }
                Rec {
                    var_name,
                    var_type,
                    var_value,
                    body,
                    ..
                } => {
                    if let Some((program, index, arity)) = self
                        .cpu
                        .as_ref()
                        .and_then(|p| p.lookup(var_name).map(|(i, a)| (p.clone(), i, a)))
                    {
                        let value = if arity == 0 {
                            program.invoke(index, &[])?
                        } else {
                            let closure = val(RuntimeValue::Callable(Callable::Compiled {
                                program,
                                index,
                                arity,
                                args: vec![],
                            }));
                            self.wrap_rec_contract(closure, var_type, var_name, &t.loc, env, false)?
                        };
                        self.check_binding_contract(
                            &value,
                            var_type,
                            var_name,
                            &t.loc,
                            env,
                            depth + 1,
                        )?;
                        env = self.child(env, var_name.clone(), value)?;
                        t = body;
                        continue;
                    }
                    let v = if let Abstraction { var_name: p, body } = &*peel(var_value).node {
                        let closure = Self::closure(
                            env,
                            p,
                            body,
                            Some(var_name.clone()),
                            Some(var_name.clone()),
                        );
                        self.wrap_rec_contract(closure, var_type, var_name, &t.loc, env, true)?
                    } else {
                        let shared = self.child(env, var_name.clone(), unit())?;
                        let v = self.eval(var_value, shared, depth + 1)?;
                        put(&mut self.envs[shared], var_name.clone(), v.clone());
                        self.check_binding_contract(
                            &v,
                            var_type,
                            var_name,
                            &t.loc,
                            shared,
                            depth + 1,
                        )?;
                        v
                    };
                    env = self.child(env, var_name.clone(), v)?;
                    t = body;
                }
                If {
                    cond,
                    then,
                    otherwise,
                } => {
                    t = if self.eval(cond, env, depth + 1)?.truth()? {
                        then
                    } else {
                        otherwise
                    }
                }
                Annotation { expr, ty } => {
                    if self.contracts.is_some() {
                        let v = self.eval(expr, env, depth + 1)?;
                        self.check_binding_contract(
                            &v,
                            ty,
                            &Name::new("<annotation>", 0),
                            &expr.loc,
                            env,
                            depth + 1,
                        )?;
                        return Ok(v);
                    }
                    t = expr;
                }
                TypeAbstraction { body, .. }
                | RefinementAbstraction { body, .. }
                | TypeApplication { body, .. }
                | RefinementApplication { body, .. } => t = body,
            }
        }
    }
    fn apply(&mut self, f: Value, a: Value, caller: Env, depth: usize) -> Result<Value> {
        self.apply_with_self(f, a, caller, depth, None)
    }
    fn apply_with_self(
        &mut self,
        f: Value,
        a: Value,
        caller: Env,
        depth: usize,
        recursive_self: Option<Value>,
    ) -> Result<Value> {
        self.tick(depth)?;
        let RuntimeValue::Callable(fun) = &*f else {
            return Err(RuntimeError::TypeError);
        };
        match fun {
            Callable::Contract(contract) => {
                self.apply_contract(f.clone(), contract, a, caller, depth)
            }

            Callable::Compiled {
                program,
                index,
                arity,
                args,
            } => {
                let mut args = args.clone();
                args.push(a);
                if args.len() < *arity {
                    return Ok(val(RuntimeValue::Callable(Callable::Compiled {
                        program: program.clone(),
                        index: *index,
                        arity: *arity,
                        args,
                    })));
                }
                program.invoke(*index, &args)
            }
            Callable::Closure {
                env,
                parameter,
                body,
                recursive,
                trace_name,
            } => {
                let mut env = *env;
                if let Some(name) = recursive {
                    env = self.child(
                        env,
                        name.clone(),
                        recursive_self.unwrap_or_else(|| f.clone()),
                    )?;
                }
                let env = self.child(env, parameter.clone(), a.clone())?;
                if let (Some(name), Some(trace)) = (trace_name, self.trace.as_mut()) {
                    let idx = trace.len();
                    trace.push(TraceEntry {
                        name: name.clone(),
                        argument: a,
                        result: None,
                        parent: self.trace_stack.last().copied(),
                    });
                    self.trace_stack.push(idx);
                    let result = self.eval(body, env, depth + 1);
                    self.trace_stack.pop();
                    if let Ok(v) = &result {
                        self.trace.as_mut().expect("active trace")[idx].result = Some(v.clone());
                    }
                    result
                } else {
                    self.eval(body, env, depth + 1)
                }
            }
            Callable::Primitive { op, args } => {
                let mut args = args.clone();
                args.push(a);
                let arity = if matches!(
                    *op,
                    "native" | "native_import" | "print" | "toFloat" | "!" | "Set_sng"
                ) {
                    1
                } else {
                    2
                };
                if args.len() < arity {
                    return Ok(val(RuntimeValue::Callable(Callable::Primitive {
                        op,
                        args,
                    })));
                }
                self.primitive(op, &args, caller, depth + 1)
            }
        }
    }
    fn primitive(&mut self, op: &str, args: &[Value], env: Env, depth: usize) -> Result<Value> {
        use RuntimeValue::*;
        let a = &args[0];
        match op {
            "native" => {
                if let String(s) = &**a {
                    self.generated(s, env, depth)
                } else {
                    Err(RuntimeError::Assertion)
                }
            }
            "native_import" => match &**a {
                String(s) if s == "math" => Ok(val(NativeModule(NativeProvider::Math))),
                String(s) if s == "functools" => Ok(val(NativeModule(NativeProvider::Functools))),
                String(s) if s == "numpy" => Ok(val(NativeModule(NativeProvider::NumPy))),
                _ => Err(RuntimeError::UnsupportedNative("native_import".into())),
            },
            "print" => {
                let text = a.repr(true)?;
                if self
                    .output
                    .len()
                    .saturating_add(text.len())
                    .saturating_add(1)
                    > 1_000_000
                {
                    return Err(RuntimeError::ResourceLimit);
                }
                self.output.push_str(&text);
                self.output.push('\n');
                Ok(int(0))
            }
            "!" => Ok(boolean(!a.truth()?)),
            "toFloat" => Ok(val(Float(float(
                &a.number().ok_or(RuntimeError::TypeError)?,
            )?))),
            "Set_sng" => {
                if a.hashable() {
                    Ok(val(Set(vec![a.clone()])))
                } else {
                    Err(RuntimeError::TypeError)
                }
            }
            _ => {
                let b = &args[1];
                match op {
                    "$" => self.apply(a.clone(), b.clone(), env, depth + 1),
                    "&&" => Ok(if a.truth()? { b } else { a }.clone()),
                    "||" => Ok(if a.truth()? { a } else { b }.clone()),
                    "-->" => Ok(if a.truth()? { b.clone() } else { boolean(true) }),
                    "==" => Ok(boolean(equal(a, b)?)),
                    "!=" => Ok(boolean(!equal(a, b)?)),
                    "<" | "<=" | ">" | ">=" => {
                        if let (Set(x), Set(y)) = (&**a, &**b) {
                            return Ok(boolean(match op {
                                "<" => x.len() < y.len() && subset(x, y)?,
                                "<=" => subset(x, y)?,
                                ">" => x.len() > y.len() && subset(y, x)?,
                                _ => subset(y, x)?,
                            }));
                        }
                        let c = compare(a, b)?;
                        Ok(boolean(match op {
                            "<" => c == Some(Ordering::Less),
                            "<=" => matches!(c, Some(Ordering::Less | Ordering::Equal)),
                            ">" => c == Some(Ordering::Greater),
                            _ => matches!(c, Some(Ordering::Greater | Ordering::Equal)),
                        }))
                    }
                    "+" => match (&**a, &**b) {
                        (String(x), String(y)) => {
                            if x.len() + y.len() > 1_000_000 {
                                return Err(RuntimeError::ResourceLimit);
                            }
                            Ok(val(String(format!("{x}{y}"))))
                        }
                        _ if a.array_cells().is_some() && b.array_cells().is_some() => {
                            runtime_array::concat_arrays(a, b)
                        }
                        (Tuple(x), Tuple(y)) => Ok(val(Tuple(concat(x, y)?))),
                        _ => numeric(op, a, b),
                    },
                    "-" | "*" | "/" | "%" => numeric(op, a, b),
                    "Set_mem" => {
                        if let Set(s) = &**b {
                            if !a.hashable() {
                                Err(RuntimeError::TypeError)
                            } else {
                                Ok(boolean(contains(s, a)?))
                            }
                        } else {
                            Err(RuntimeError::TypeError)
                        }
                    }
                    "Set_cup" | "Set_cap" | "Set_dif" | "Set_sub" => {
                        let (Set(x), Set(y)) = (&**a, &**b) else {
                            return Err(RuntimeError::TypeError);
                        };
                        if op == "Set_sub" {
                            return Ok(boolean(subset(x, y)?));
                        }
                        // CPython intersection iterates the smaller operand
                        // (right on ties), preserving that operand's equal
                        // representative, e.g. +0.0 versus -0.0.
                        if op == "Set_cap" {
                            let (small, large) = if x.len() < y.len() { (x, y) } else { (y, x) };
                            let mut result = Vec::new();
                            for v in small {
                                if contains(large, v)? {
                                    result.push(v.clone());
                                }
                            }
                            return Ok(val(Set(result)));
                        }
                        let mut out = vec![];
                        for v in x {
                            if op == "Set_cup" || !contains(y, v)? {
                                out.push(v.clone());
                            }
                        }
                        if op == "Set_cup" {
                            for v in y {
                                if !contains(&out, v)? {
                                    out.push(v.clone());
                                }
                            }
                        }
                        Ok(val(Set(out)))
                    }
                    "__index__" => {
                        let Some(HostNumber::Int(i)) = b.number() else {
                            return Err(RuntimeError::TypeError);
                        };
                        match &**a {
                            Array(_) | ManagedArray(_) | ReadOnlyBuffer(_) | BorrowedBuffer(_) => {
                                runtime_array::array_at(a, i)
                            }
                            Tuple(xs) => Ok(xs[index(i, xs.len())?].clone()),
                            String(s) => {
                                let i = index(i, s.chars().count())?;
                                Ok(val(String(
                                    s.chars().nth(i).ok_or(RuntimeError::Index)?.to_string(),
                                )))
                            }
                            _ => Err(RuntimeError::TypeError),
                        }
                    }
                    _ => Err(RuntimeError::UnsupportedNative(op.into())),
                }
            }
        }
    }
    fn generated(&mut self, s: &str, env: Env, depth: usize) -> Result<Value> {
        use RuntimeValue::*;
        // Actual bundled Array ABI, restricted to the exact source snippets.
        if let Some(result) = self.array_native(s, env, depth) {
            return result;
        }
        if let Some(result) = self.ndarray_native(s, env, depth) {
            return result;
        }
        // Native math's actual module handle and four source top-level
        // scalar constants. This deliberately does not evaluate arbitrary
        // snippets (or grant an import merely because a string says math).
        if let Some(constant) = match s {
            "math.pi" => Some(std::f64::consts::PI),
            "math.e" => Some(std::f64::consts::E),
            "math.tau" => Some(std::f64::consts::TAU),
            "math.inf" => Some(f64::INFINITY),
            _ => None,
        } {
            let provider = match self.bare(env, "math") {
                Ok(v) => matches!(&*v, NativeModule(NativeProvider::Math)),
                Err(RuntimeError::NativeName(_)) if self.math_imported => true,
                Err(e) => return Err(e),
            };
            if provider {
                return Ok(val(Float(constant)));
            }
            return Err(RuntimeError::UnsupportedNative(s.into()));
        }
        // Canonical source-generated constructor tuple. No Python execution
        // or generic string evaluator. The registry validates tag and arity.
        if let Some(inner) = s.strip_prefix("('").and_then(|s| s.strip_suffix(')'))
            && let Some((tag, fields)) = inner.split_once("', ")
            && let Some(types) = self.registry.constructor_fields(tag)
        {
            let fields: Vec<_> = if fields.is_empty() {
                vec![]
            } else {
                fields.split(", ").collect()
            };
            if fields.len() == types.len() && fields.iter().all(|n| identifier(n)) {
                let mut values = vec![val(String(tag.into()))];
                for name in fields {
                    values.push(self.bare(env, name)?);
                }
                return Ok(val(Tuple(values)));
            }
        }
        // Recreate exactly the generated source recursor expression, then
        // dispatch through the actual handlers (nullary cases are values).
        for (group, ctors) in &self.registry.groups {
            let Some(expr) = recursor_expression(self.registry, group, ctors) else {
                continue;
            };
            if s != expr {
                continue;
            }
            let this = self.bare(env, "this")?;
            let Tuple(items) = &*this else {
                return Err(RuntimeError::TypeError);
            };
            let Some(tag) = items.first() else {
                return Err(RuntimeError::Index);
            };
            let String(tag) = &**tag else {
                return Err(RuntimeError::InvalidConstructor);
            };
            if !ctors.contains(tag) {
                return Err(RuntimeError::InvalidConstructor);
            }
            let arity = self
                .registry
                .constructor_fields(tag)
                .ok_or(RuntimeError::InvalidConstructor)?
                .len();
            let suffix = tag
                .strip_prefix(&format!("{group}_"))
                .ok_or(RuntimeError::InvalidConstructor)?;
            let mut case = self.bare(env, &format!("case_{suffix}"))?;
            for i in 1..=arity {
                let arg = items.get(i).ok_or(RuntimeError::Index)?.clone();
                case = self.apply(case, arg, env, depth + 1)?;
            }
            return Ok(case);
        }
        // Generated typeclass dictionary projection and explicit curried
        // parameter applications. Validate the entire grammar before calling
        // anything; only a registered tuple and a fixed positive slot.
        if let Some((name, rest)) = s.split_once('[')
            && identifier(name)
            && let Some((slot, mut suffix)) = rest.split_once(']')
            && let Ok(i) = slot.parse::<usize>()
            && i > 0
            && slot == i.to_string()
        {
            let mut params = vec![];
            while !suffix.is_empty() {
                let Some((param, remaining)) =
                    suffix.strip_prefix('(').and_then(|s| s.split_once(')'))
                else {
                    return Err(RuntimeError::UnsupportedNative(s.into()));
                };
                if !identifier(param) {
                    return Err(RuntimeError::UnsupportedNative(s.into()));
                }
                params.push(param);
                suffix = remaining;
            }
            let dict = self.bare(env, name)?;
            if let Tuple(items) = &*dict
                && let Some(tag) = items.first()
                && let String(tag) = &**tag
                && let Some(fields) = self.registry.constructor_fields(tag)
                && i <= fields.len()
            {
                let mut value = items.get(i).cloned().ok_or(RuntimeError::Index)?;
                for param in params {
                    let arg = self.bare(env, param)?;
                    value = self.apply(value, arg, env, depth + 1)?;
                }
                return Ok(value);
            }
        }
        // A bare identifier in a native expression can only recover an
        // existing lexical value. Do not resolve host globals/builtins or
        // evaluate an arbitrary Python expression.
        if s.is_ascii()
            && identifier(s)
            && !matches!(
                s,
                "False"
                    | "None"
                    | "True"
                    | "and"
                    | "as"
                    | "assert"
                    | "async"
                    | "await"
                    | "break"
                    | "class"
                    | "continue"
                    | "def"
                    | "del"
                    | "elif"
                    | "else"
                    | "except"
                    | "finally"
                    | "for"
                    | "from"
                    | "global"
                    | "if"
                    | "import"
                    | "in"
                    | "is"
                    | "lambda"
                    | "nonlocal"
                    | "not"
                    | "or"
                    | "pass"
                    | "raise"
                    | "return"
                    | "try"
                    | "while"
                    | "with"
                    | "yield"
            )
            && let Ok(v) = self.bare(env, s)
        {
            return Ok(v);
        }
        if let Some(result) = self.scalar_native(s, env, depth) {
            return result;
        }
        Err(RuntimeError::UnsupportedNative(s.into()))
    }
}
fn identifier(s: &str) -> bool {
    let mut c = s.chars();
    c.next().is_some_and(|c| c == '_' || c.is_alphabetic())
        && c.all(|c| c == '_' || c.is_alphanumeric())
}
fn recursor_expression(
    registry: &ConstructorRegistry,
    group: &str,
    ctors: &[String],
) -> Option<String> {
    let mut expr = "(_ for _ in ()).throw(Exception('Invalid constructor'))".to_owned();
    for tag in ctors.iter().rev() {
        let suffix = tag.strip_prefix(&format!("{group}_"))?;
        let n = registry.constructor_fields(tag)?.len();
        let fields = (1..=n).map(|i| format!("(this[{i}])")).collect::<String>();
        expr = format!("(case_{suffix}{fields} if this[0] == '{tag}' else {expr})");
    }
    Some(expr)
}
fn concat(a: &[Value], b: &[Value]) -> Result<Vec<Value>> {
    if a.len().saturating_add(b.len()) > 100_000 {
        return Err(RuntimeError::ResourceLimit);
    }
    Ok(a.iter().chain(b).cloned().collect())
}
fn index(mut i: BigInt, n: usize) -> Result<usize> {
    if i.sign() == Sign::Minus {
        i += n;
    }
    let i = usize::try_from(i).map_err(|_| RuntimeError::Index)?;
    if i < n {
        Ok(i)
    } else {
        Err(RuntimeError::Index)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn arithmetic_floor_and_mixed_numeric() {
        let a = int(-7);
        let b = int(-3);
        assert!(equal(&numeric("/", &a, &b).unwrap(), &int(2)).unwrap());
        assert!(equal(&numeric("%", &int(7), &b).unwrap(), &int(-2)).unwrap());
        assert!(
            !equal(
                &int(BigInt::from(1u64 << 53) + 1),
                &val(RuntimeValue::Float((1u64 << 53) as f64))
            )
            .unwrap()
        );
        assert_eq!(
            numeric("/", &a, &int(0)).unwrap_err(),
            RuntimeError::ZeroDivision
        );
    }
    #[test]
    fn arbitrary_native_never_executes() {
        let reg = ConstructorRegistry::default();
        let mut e = Evaluator::new(&reg);
        assert!(matches!(
            e.generated("abs(-3)", 0, 0),
            Err(RuntimeError::UnsupportedNative(_))
        ));
        assert!(equal(&e.generated("1 + 2", 0, 0).unwrap(), &int(3)).unwrap());
        assert!(matches!(
            e.generated("('D_nil', )", 0, 0),
            Err(RuntimeError::UnsupportedNative(_))
        ));
        let tagged = e
            .child(
                0,
                Name::new("tag", 1),
                val(RuntimeValue::String("D_nil".into())),
            )
            .unwrap();
        assert!(matches!(
            e.generated("(tag,)", tagged, 0),
            Err(RuntimeError::UnsupportedNative(_))
        ));
        let displayed = e.generated("(1, 2)", 0, 0).unwrap();
        assert!(matches!(&*displayed, RuntimeValue::Tuple(values) if values.len() == 2));
    }
    #[test]
    fn math_provider_must_be_present_and_does_not_leak_between_evaluators() {
        let reg = ConstructorRegistry::default();
        let mut e = Evaluator::new(&reg);
        assert!(matches!(
            e.generated("math.pi", 0, 0),
            Err(RuntimeError::NativeName(_))
        ));
        let imported = e
            .primitive(
                "native_import",
                &[val(RuntimeValue::String("math".into()))],
                0,
                0,
            )
            .unwrap();
        assert!(matches!(
            &*imported,
            RuntimeValue::NativeModule(NativeProvider::Math)
        ));
        let env = e.child(0, Name::new("math", 1), imported).unwrap();
        assert!(
            matches!(&*e.generated("math.pi",env,0).unwrap(),RuntimeValue::Float(f) if f.to_bits()==std::f64::consts::PI.to_bits())
        );
        let shadow = e.child(env, Name::new("math", 1), int(7)).unwrap();
        assert!(matches!(
            e.generated("math.pi", shadow, 0),
            Err(RuntimeError::UnsupportedNative(_))
        ));
        assert!(matches!(
            Evaluator::new(&reg).generated("math.pi", 0, 0),
            Err(RuntimeError::NativeName(_))
        ));
        assert!(matches!(
            e.primitive(
                "native_import",
                &[val(RuntimeValue::String("other".into()))],
                0,
                0
            ),
            Err(RuntimeError::UnsupportedNative(_))
        ));
    }
    #[test]
    fn container_identity_and_set_membership() {
        let nan = val(RuntimeValue::Float(f64::NAN));
        assert!(!equal(&nan, &nan).unwrap());
        assert!(item_eq(&nan, &nan).unwrap());
        assert!(subset(&[int(1)], &[boolean(true)]).unwrap());
        assert!(!val(RuntimeValue::Array(RefCell::new(vec![]))).hashable());
    }
}
