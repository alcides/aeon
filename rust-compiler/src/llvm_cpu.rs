//! Native CPU backend for scalars, concrete Arrays and ranked NDArrays.
//! Emits checked typed LLVM IR and invokes actual verified machine code
//! through a fixed slot ABI; Arrays carry checked buffer length sidecars.
//! Bounded allocating map/zip/nested filter use native-owned temporary
//! storage; selected filter has a distinct owning host entry. Managed and
//! read-only Array buffers, ranked NDArray descriptors and scalar indexing/reshape
//! use native staging; general collective plans, ADTs, higher-order
//! lowering and GPU remain separate.

mod arrays;
mod engine;
mod ndarrays;
mod ordinary;
mod refinements;
mod schedule;

use refinements::{Atom, Compare, Operand, Range, atoms, parameter_atoms, range_for};

use crate::{
    ast::{CoreValue, Term, TermNode, Type, TypeNode},
    execution::BackendTarget,
    multiplicity::Multiplicity,
    name::Name,
    runtime::{RuntimeError, RuntimeValue},
};
use num_bigint::{BigInt, Sign};
use std::{
    collections::{HashMap, HashSet},
    rc::Rc,
};

const MAX_TARGETS: usize = 128;
const MAX_ARGS: usize = 64;
const MAX_NODES: usize = 4_096;
const MAX_DEPTH: usize = 128;
const FUEL: u64 = 1_000_000;
const CALL_DEPTH: u64 = 128;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Scalar {
    // Canonical zero byte for the private machine ABI of source Unit.
    // It is not a numeric/boolean source type.
    Unit,
    Bool,
    I32,
    I64,
    F32,
    F64,
    ArrayI32,
    ArrayF32,
    NDArray(ndarrays::Element, u8),
    // Internal SSA pointer, never a source ABI type.
    Ptr,
}

impl Scalar {
    fn ir(self) -> &'static str {
        match self {
            Self::Unit => "i8",
            Self::Bool => "i1",
            Self::I32 => "i32",
            Self::I64 => "i64",
            Self::F32 => "float",
            Self::F64 => "double",
            Self::ArrayI32 | Self::ArrayF32 => "{ ptr, i64 }",
            Self::Ptr | Self::NDArray(..) => "ptr",
        }
    }
    fn int_width(self) -> Option<u32> {
        match self {
            Self::Bool => Some(1),
            Self::I32 => Some(32),
            Self::I64 => Some(64),
            _ => None,
        }
    }
    fn is_float(self) -> bool {
        matches!(self, Self::F32 | Self::F64)
    }
    fn zero(self) -> &'static str {
        match self {
            Self::ArrayI32 | Self::ArrayF32 => "zeroinitializer",
            Self::Ptr | Self::NDArray(..) => "null",
            t if t.is_float() => "0.0",
            _ => "0",
        }
    }
    fn of(ty: &Type) -> Result<Self, String> {
        let mut ty = ty;
        for _ in 0..MAX_DEPTH {
            match &*ty.node {
                TypeNode::Refined { base, .. } => ty = base,
                TypeNode::Constructor {
                    name,
                    args,
                    refinements,
                } if args.is_empty() && refinements.is_empty() => {
                    return match name.pretty() {
                        "Unit" => Ok(Self::Unit),
                        "Bool" => Ok(Self::Bool),
                        "Int" => Ok(Self::I32),
                        "Long" => Ok(Self::I64),
                        "Float" => Ok(Self::F32),
                        "Double" => Ok(Self::F64),
                        n => Err(format!("LLVM CPU scalar type {n} is not implemented")),
                    };
                }
                TypeNode::Constructor { name, args, .. }
                    if matches!(name.pretty(), "Array" | "Array_Array") && args.len() == 1 =>
                {
                    return match arrays::element_type(&args[0])? {
                        Self::I32 => Ok(Self::ArrayI32),
                        Self::F32 => Ok(Self::ArrayF32),
                        _ => Err("LLVM CPU Array element type is not implemented".into()),
                    };
                }
                TypeNode::Constructor { name, args, .. }
                    if matches!(name.pretty(), "NDArray" | "NDArray_NDArray")
                        && args.len() == 2 =>
                {
                    return ndarrays::nd_type(args);
                }
                _ => {
                    return Err("LLVM CPU target requires a concrete scalar/Array signature".into());
                }
            }
        }
        Err("LLVM CPU type depth limit".into())
    }
}

#[derive(Clone, Debug)]
struct Signature {
    args: Vec<Scalar>,
    result: Scalar,
}
impl Signature {
    fn slot_count(&self) -> usize {
        self.args
            .iter()
            .map(|t| if t.array_element().is_some() { 2 } else { 1 })
            .sum()
    }
    fn of(mut ty: &Type) -> Result<Self, String> {
        let mut args = vec![];
        loop {
            match &*ty.node {
                TypeNode::Abstraction {
                    var_type, result, ..
                } => {
                    if args.len() >= MAX_ARGS {
                        return Err("LLVM CPU scalar argument limit".into());
                    }
                    let arg = Scalar::of(var_type)?;
                    // Source CPU maps LLVMVoid only to a return ABI:
                    // a public Unit parameter fails ctypes binding.
                    // Do not widen accepted source entry signatures.
                    if arg == Scalar::Unit {
                        return Err("LLVM CPU Unit parameter ABI is not implemented".into());
                    }
                    args.push(arg);
                    ty = result;
                }
                _ => {
                    return Ok(Self {
                        args,
                        result: Scalar::of(ty)?,
                    });
                }
            }
        }
    }
}

#[derive(Clone, Debug)]
struct Definition {
    name: Name,
    sig: Signature,
    params: Vec<Name>,
    body: Term,
    facts: Vec<Atom>,
    result_fact: Option<Range>,
}

fn peel(mut t: &Term) -> Result<&Term, String> {
    for _ in 0..MAX_DEPTH {
        match &*t.node {
            TermNode::Annotation { expr: body, .. }
            | TermNode::TypeApplication { body, .. }
            | TermNode::RefinementApplication { body, .. }
            | TermNode::TypeAbstraction { body, .. }
            | TermNode::RefinementAbstraction { body, .. } => t = body,
            _ => return Ok(t),
        }
    }
    Err("LLVM CPU scalar wrapper depth limit".into())
}

fn definitions(core: &Term, targets: &[BackendTarget]) -> Result<Vec<Definition>, String> {
    if targets.len() > MAX_TARGETS {
        return Err("LLVM CPU target limit".into());
    }
    let wanted: HashSet<_> = targets.iter().map(|t| t.name.clone()).collect();
    let mut defs = vec![];
    let mut t = core;
    loop {
        match &*t.node {
            TermNode::Let { body, .. } => t = body,
            TermNode::Rec {
                var_name,
                var_type,
                var_value,
                body,
                mutual_group_id,
                multiplicity,
                ..
            } => {
                if wanted.contains(var_name) {
                    if mutual_group_id.is_some() || *multiplicity == Multiplicity::Zero {
                        return Err(format!(
                            "LLVM CPU mutual/erased target {} is not implemented",
                            var_name.pretty()
                        ));
                    }
                    let sig = Signature::of(var_type)?;
                    let mut expr = var_value;
                    let mut params = vec![];
                    // Peel wrappers only while looking for an actual lambda;
                    // retain a final value annotation for checked hints.
                    while let TermNode::Abstraction { var_name, body } = &*peel(expr)?.node {
                        params.push(var_name.clone());
                        if params.len() > MAX_ARGS {
                            return Err("LLVM CPU lambda arity limit".into());
                        }
                        expr = body;
                    }
                    if params.len() != sig.args.len() {
                        return Err(format!(
                            "LLVM CPU target {} requires concrete flattened lambdas (got {}, expected {})",
                            var_name.pretty(),
                            params.len(),
                            sig.args.len()
                        ));
                    }
                    if defs.iter().any(|d: &Definition| d.name == *var_name) {
                        return Err("Duplicate LLVM CPU target identity".into());
                    }
                    let mut result_type = var_type;
                    while let TypeNode::Abstraction { result, .. } = &*result_type.node {
                        result_type = result;
                    }
                    let result_fact = match (&*result_type.node, Range::full(sig.result)) {
                        (
                            TypeNode::Refined {
                                name, refinement, ..
                            },
                            Some(full),
                        ) => range_for(&atoms(refinement, &HashMap::new()), name, full),
                        _ => None,
                    };
                    defs.push(Definition {
                        name: var_name.clone(),
                        sig,
                        result_fact,
                        facts: parameter_atoms(var_type, &params),
                        params,
                        body: expr.clone(),
                    });
                }
                t = body;
            }
            _ => break,
        }
    }
    if defs.len() != wanted.len() {
        return Err("LLVM CPU selected target missing from linked spine".into());
    }
    Ok(defs)
}

// A source LLVMInt expression can generate an i64 SSA value. Keep its
// source *logical* type separately: branch PHIs and call/return ABI narrow
// to their declared width, whereas a scalar let keeps the emitted value.
#[derive(Clone, Debug)]
struct Value {
    logical: Scalar,
    machine: Scalar,
    text: String,
    // Range of the actual SSA value, conditional on the guarded facts in
    // the hinted branch. Never a mathematical range of the source value.
    range: Option<Range>,
}
impl Value {
    fn new(ty: Scalar, text: impl Into<String>) -> Self {
        Self {
            logical: ty,
            machine: ty,
            text: text.into(),
            range: Range::full(ty),
        }
    }
    fn widened(logical: Scalar, text: String, range: Option<Range>) -> Self {
        Self {
            logical,
            machine: Scalar::I64,
            text,
            range,
        }
    }
    fn typed(&self) -> String {
        format!("{} {}", self.machine.ir(), self.text)
    }
}

fn bits(n: &BigInt, width: u32) -> u64 {
    let mask = (BigInt::from(1u8) << width) - 1u8;
    (n & mask).to_u64_digits().1.first().copied().unwrap_or(0)
}

struct Emitter<'a> {
    code: String,
    next: usize,
    next_label: usize,
    block: String,
    work: usize,
    functions: &'a HashMap<Name, usize>,
    ordinary_start: usize,
    defs: &'a [Definition],
    array_ops: &'a HashMap<Name, arrays::ArrayOp>,
    safe: bool,
    hints: bool,
    direct_filter: bool,
    plan: Option<&'a ndarrays::PlanEntry>,
    // Result range proven independently on the all-machine-input plain pass.
    return_bounds: &'a [Option<Range>],
    observed_return: Option<Range>,
}

#[derive(Clone, Copy)]
enum Mode {
    Analyze,
    Plain,
    Guarded,
}

impl<'a> Emitter<'a> {
    fn new(
        functions: &'a HashMap<Name, usize>,
        defs: &'a [Definition],
        array_ops: &'a HashMap<Name, arrays::ArrayOp>,
        return_bounds: &'a [Option<Range>],
    ) -> Self {
        Self {
            code: String::new(),
            next: 0,
            next_label: 0,
            block: String::new(),
            work: MAX_NODES,
            functions,
            ordinary_start: usize::MAX,
            defs,
            array_ops,
            safe: true,
            hints: false,
            direct_filter: false,
            plan: None,
            return_bounds,
            observed_return: None,
        }
    }
    fn line(&mut self, text: impl AsRef<str>) {
        self.code.push_str("  ");
        self.code.push_str(text.as_ref());
        self.code.push('\n');
    }
    fn raw_reg(&mut self, instr: impl AsRef<str>) -> String {
        let name = format!("%v{}", self.next);
        self.next += 1;
        self.line(format!("{name} = {}", instr.as_ref()));
        name
    }
    fn reg(&mut self, ty: Scalar, instr: impl AsRef<str>) -> Value {
        Value::new(ty, self.raw_reg(instr))
    }
    fn label_name(&mut self) -> String {
        let label = format!("b{}", self.next_label);
        self.next_label += 1;
        label
    }
    fn start(&mut self, label: impl Into<String>) {
        self.block = label.into();
        self.code.push_str(&format!("{}:\n", self.block));
    }
    fn branch(&mut self, label: &str) {
        self.line(format!("br label %{label}"));
    }
    fn cond(&mut self, v: &Value, a: &str, b: &str) {
        self.line(format!("br i1 {}, label %{a}, label %{b}", v.text));
    }
    fn op(&mut self, op: &str, a: &Value, b: &Value, ty: Scalar) -> Value {
        self.reg(ty, format!("{op} {}, {}", a.typed(), b.text))
    }
    fn cast(&mut self, value: Value, ty: Scalar) -> Result<Value, String> {
        let from = value.machine;
        if from == ty {
            return Ok(Value {
                logical: ty,
                ..value
            });
        }
        if let (Some(a), Some(b)) = (from.int_width(), ty.int_width()) {
            let op = if a > b { "trunc" } else { "sext" };
            let mut out = self.reg(ty, format!("{op} {} to {}", value.typed(), ty.ir()));
            if let (Some(range), Some(full)) = (value.range, Range::full(ty)) {
                if range.fits(full) {
                    out.range = Some(range);
                } else {
                    self.safe = false; // narrowing may change a mathematical value
                }
            }
            return Ok(out);
        }
        if from.is_float() && ty.is_float() {
            let op = if ty == Scalar::F32 {
                "fptrunc"
            } else {
                "fpext"
            };
            return Ok(self.reg(ty, format!("{op} {} to {}", value.typed(), ty.ir())));
        }
        Err(format!(
            "Unsupported LLVM CPU scalar conversion {} -> {}",
            from.ir(),
            ty.ir()
        ))
    }
    fn literal(&mut self, l: &CoreValue, ty: &Type) -> Result<Value, String> {
        let ty = Scalar::of(ty)?;
        let text = match (l, ty) {
            (CoreValue::Unit, Scalar::Unit) => "0".into(),
            (CoreValue::Bool(b), Scalar::Bool) => u8::from(*b).to_string(),
            (CoreValue::Int(n), Scalar::I32 | Scalar::I64) => {
                bits(&n.0, ty.int_width().unwrap()).to_string()
            }
            (CoreValue::Float(f), Scalar::F32) => format!(
                "bitcast (i32 {} to float)",
                (f64::from_bits(*f) as f32).to_bits()
            ),
            (CoreValue::Float(f), Scalar::F64) => format!("bitcast (i64 {f} to double)"),
            _ => return Err("LLVM CPU literal has unsupported source scalar type/value".into()),
        };
        let mut value = Value::new(ty, text);
        if let (CoreValue::Int(n), Some(full)) = (l, value.range) {
            let width = ty.int_width().unwrap();
            let raw = bits(&n.0, width);
            let actual = if width == 32 {
                i128::from(raw as u32 as i32)
            } else {
                i128::from(raw as i64)
            };
            value.range = Some(Range::point(actual));
            if !i128::try_from(&n.0).is_ok_and(|n| full.contains(n)) {
                self.safe = false;
            }
        }
        Ok(value)
    }

    /// Check arithmetic against the source logical integer width, not
    /// merely the i64 SSA intermediate. Keep actual machine bounds
    /// separately; an overflow loses hints for the whole module.
    fn integer_result(&mut self, logical: Scalar, range: Option<Range>) -> Option<Range> {
        if let Some(full) = Range::full(logical)
            && !range.is_some_and(|r| r.fits(full))
        {
            self.safe = false;
        }
        let machine = Range::full(Scalar::I64).unwrap();
        Some(range.filter(|r| r.fits(machine)).unwrap_or(machine))
    }

    fn resolved_atom(&self, atom: &Atom, env: &HashMap<Name, Value>) -> Option<(Value, Value)> {
        let variable = |op: &Operand| match op {
            Operand::Var(n) => env.get(n).cloned(),
            Operand::Int(_) => None,
        };
        let ty = variable(&atom.left)
            .or_else(|| variable(&atom.right))?
            .machine;
        let full = Range::full(ty)?;
        let resolve = |op: &Operand| match op {
            Operand::Var(n) => env.get(n).filter(|v| v.machine == ty).cloned(),
            Operand::Int(n) if full.contains(*n) => {
                let mut v = Value::new(ty, n.to_string());
                v.range = Some(Range::point(*n));
                Some(v)
            }
            Operand::Int(_) => None,
        };
        Some((resolve(&atom.left)?, resolve(&atom.right)?))
    }

    fn parameter_env(def: &Definition, use_ranges: bool) -> HashMap<Name, Value> {
        def.params
            .iter()
            .zip(&def.sig.args)
            .enumerate()
            .map(|(i, (n, t))| {
                let mut value = Value::new(*t, format!("%arg{i}"));
                if use_ranges
                    && let Some(full) = value.range
                    && let Some(range) = range_for(&def.facts, n, full)
                {
                    value.range = Some(range);
                }
                (n.clone(), value)
            })
            .collect()
    }

    fn entry_condition(&mut self, def: &Definition, env: &HashMap<Name, Value>) -> Option<Value> {
        let mut result = None;
        for fact in &def.facts {
            let Some((a, b)) = self.resolved_atom(fact, env) else {
                continue;
            };
            let condition = self.op(&format!("icmp {}", fact.op.ir()), &a, &b, Scalar::Bool);
            result = Some(match result {
                None => condition,
                Some(previous) => self.op("and", &previous, &condition, Scalar::Bool),
            });
        }
        result
    }

    fn proven_annotation(&mut self, ty: &Type, value: &Value, env: &HashMap<Name, Value>) {
        if !self.hints {
            return;
        }
        let TypeNode::Refined {
            name, refinement, ..
        } = &*ty.node
        else {
            return;
        };
        let mut local = env.clone();
        local.insert(name.clone(), value.clone());
        for fact in atoms(refinement, &HashMap::new()) {
            let Some((a, b)) = self.resolved_atom(&fact, &local) else {
                continue;
            };
            if let (Some(ar), Some(br)) = (a.range, b.range)
                && fact.op.proves(ar, br)
            {
                let condition = self.op(&format!("icmp {}", fact.op.ir()), &a, &b, Scalar::Bool);
                self.line(format!("call void @llvm.assume(i1 {})", condition.text));
            }
        }
    }

    /// Scope a direct machine comparison to its actual taken branch.
    /// No facts from the true side may annotate an earlier SSA value
    /// on the false side. Unsupported comparisons simply add no facts.
    fn branch_env(
        &self,
        cond: &Term,
        env: &HashMap<Name, Value>,
        taken: bool,
    ) -> HashMap<Name, Value> {
        let mut result = env.clone();
        if !self.hints {
            return result;
        }
        let atom = (|| {
            let TermNode::Application { fun, arg: right } = &*peel(cond).ok()?.node else {
                return None;
            };
            let TermNode::Application { fun, arg: left } = &*peel(fun).ok()?.node else {
                return None;
            };
            let TermNode::Var { name } = &*peel(fun).ok()?.node else {
                return None;
            };
            let op = Compare::from(name)?;
            let operand = |t: &Term| -> Option<Operand> {
                match &*peel(t).ok()?.node {
                    TermNode::Var { name }
                        if env.get(name).and_then(|v| Range::full(v.machine)).is_some() =>
                    {
                        Some(Operand::Var(name.clone()))
                    }
                    TermNode::Literal {
                        literal: CoreValue::Int(n),
                        ty,
                    } => {
                        let n = i128::try_from(&n.0).ok()?;
                        Range::full(Scalar::of(ty).ok()?)?
                            .contains(n)
                            .then_some(Operand::Int(n))
                    }
                    _ => None,
                }
            };
            Some(Atom {
                op: if taken { op } else { op.inverse() },
                left: operand(left)?,
                right: operand(right)?,
            })
        })();
        if let Some(atom) = atom {
            for (name, value) in &mut result {
                if let (Some(full), Some(range)) = (Range::full(value.machine), value.range)
                    && let Some(bound) = range_for(std::slice::from_ref(&atom), name, full)
                    && let Some(intersection) = range.intersect(bound)
                {
                    value.range = Some(intersection);
                }
            }
        }
        result
    }

    fn guard_division(&mut self, a: &Value, b: &Value) -> Value {
        // LLVM sdiv/srem have undefined behavior for zero and MIN/-1.
        // On unsupported dishonest foreign input record a real explicit
        // runtime failure and use a harmless divisor; no LLVM poison.
        let zero = self.reg(Scalar::Bool, format!("icmp eq i64 {}, 0", b.text));
        let min = self.reg(
            Scalar::Bool,
            format!("icmp eq i64 {}, -9223372036854775808", a.text),
        );
        let neg1 = self.reg(Scalar::Bool, format!("icmp eq i64 {}, -1", b.text));
        let overflow = self.op("and", &min, &neg1, Scalar::Bool);
        let bad = self.op("or", &zero, &overflow, Scalar::Bool);
        let previous = self.reg(Scalar::I64, "load i64, ptr %state, align 8");
        let empty = self.reg(Scalar::Bool, format!("icmp eq i64 {}, 0", previous.text));
        let mark = self.op("and", &bad, &empty, Scalar::Bool);
        let code = self.reg(
            Scalar::I64,
            format!("select i1 {}, i64 1, i64 2", zero.text),
        );
        let next = self.reg(
            Scalar::I64,
            format!(
                "select i1 {}, i64 {}, i64 {}",
                mark.text, code.text, previous.text
            ),
        );
        self.line(format!("store {}, ptr %state, align 8", next.typed()));
        self.reg(
            Scalar::I64,
            format!("select i1 {}, i64 1, i64 {}", bad.text, b.text),
        )
    }
    fn operator(&mut self, op: &str, mut args: Vec<Value>) -> Result<Value, String> {
        if op == "!" && args.len() == 1 && args[0].machine == Scalar::Bool {
            return Ok(self.reg(Scalar::Bool, format!("xor i1 {}, true", args[0].text)));
        }
        if op == "-" && args.len() == 1 {
            let a = args.remove(0);
            let logical = a.logical;
            if a.machine.is_float() {
                let v = self.reg(a.machine, format!("fneg {}", a.typed()));
                return Ok(Value { logical, ..v });
            }
            if a.machine.int_width().is_some() {
                let a = self.cast(a, Scalar::I64)?;
                let range = self.integer_result(logical, a.range.map(|r| Range::point(0).sub(r)));
                let v = self.reg(Scalar::I64, format!("sub i64 0, {}", a.text));
                return Ok(Value::widened(logical, v.text, range));
            }
        }
        if args.len() != 2 {
            return Err(format!("LLVM CPU unsupported operator arity {op}"));
        }
        let logical = args[0].logical;
        let b = args.pop().unwrap();
        let a = args.pop().unwrap();
        if matches!(op, "&&" | "||") {
            if a.machine != Scalar::Bool || b.machine != Scalar::Bool {
                return Err("LLVM CPU logical operation expects Bool".into());
            }
            return Ok(self.op(if op == "&&" { "and" } else { "or" }, &a, &b, Scalar::Bool));
        }
        if a.machine.is_float() {
            if a.machine != b.machine {
                return Err("LLVM CPU arithmetic has mismatched Float widths".into());
            }
            let instr = match op {
                "+" => "fadd",
                "-" => "fsub",
                "*" => "fmul",
                "/" => "fdiv",
                "%" => "frem",
                "==" => "fcmp oeq",
                "!=" => "fcmp une",
                "<" => "fcmp olt",
                "<=" => "fcmp ole",
                ">" => "fcmp ogt",
                ">=" => "fcmp oge",
                _ => return Err(format!("LLVM CPU unsupported Float operator {op}")),
            };
            let result = if instr.starts_with("fcmp") {
                Scalar::Bool
            } else {
                a.machine
            };
            let v = self.op(instr, &a, &b, result);
            return Ok(Value {
                logical: if result == Scalar::Bool {
                    Scalar::Bool
                } else {
                    logical
                },
                ..v
            });
        }
        if a.machine.int_width().is_none() || b.machine.int_width().is_none() {
            return Err("LLVM CPU arithmetic mixes incompatible scalar types".into());
        }
        let a = self.cast(a, Scalar::I64)?;
        let b = self.cast(b, Scalar::I64)?;
        let ranges = a.range.zip(b.range);
        let range = match op {
            "+" => ranges.map(|(a, b)| a.add(b)),
            "-" => ranges.map(|(a, b)| a.sub(b)),
            "*" => ranges.map(|(a, b)| a.mul(b)),
            "/" | "%" => {
                if let Some((ar, br)) = ranges {
                    if br.contains(0)
                        || Range::full(logical)
                            .is_some_and(|full| ar.contains(full.lo) && br.contains(-1))
                    {
                        self.safe = false;
                    }
                    if op == "/" { ar.div(br) } else { ar.rem(br) }
                } else {
                    self.safe = false;
                    None
                }
            }
            _ => None,
        };
        let result_range = if matches!(op, "+" | "-" | "*" | "/" | "%") {
            self.integer_result(logical, range)
        } else {
            None
        };
        // A guarded refinement can justify the same nonnegative
        // power-of-two shift selected by the source LLVM optimizer.
        // On the generic path retain exact signed floor division, even
        // for an input that violates a trusted foreign declaration.
        if self.hints
            && matches!(op, "/" | "%")
            && let Some((ar, br)) = ranges
            && ar.lo >= 0
            && br.lo == br.hi
            && br.lo > 0
            && (br.lo as u128).is_power_of_two()
        {
            let instr = if op == "/" {
                format!("lshr i64 {}, {}", a.text, (br.lo as u128).trailing_zeros())
            } else {
                format!("and i64 {}, {}", a.text, br.lo - 1)
            };
            let v = self.reg(Scalar::I64, instr);
            return Ok(Value::widened(logical, v.text, result_range));
        }
        let v = match op {
            "+" | "-" | "*" => self.op(
                match op {
                    "+" => "add",
                    "-" => "sub",
                    _ => "mul",
                },
                &a,
                &b,
                Scalar::I64,
            ),
            "/" | "%" => {
                let b = self.guard_division(&a, &b);
                let r = self.op("srem", &a, &b, Scalar::I64);
                let nonzero = self.reg(Scalar::Bool, format!("icmp ne i64 {}, 0", r.text));
                let xor = self.op("xor", &a, &b, Scalar::I64);
                let sign = self.reg(Scalar::Bool, format!("icmp slt i64 {}, 0", xor.text));
                let adjust = self.op("and", &nonzero, &sign, Scalar::Bool);
                if op == "/" {
                    let q = self.op("sdiv", &a, &b, Scalar::I64);
                    let step = self.reg(Scalar::I64, format!("zext {} to i64", adjust.typed()));
                    self.op("sub", &q, &step, Scalar::I64)
                } else {
                    let fix = self.op("add", &r, &b, Scalar::I64);
                    self.reg(
                        Scalar::I64,
                        format!(
                            "select i1 {}, i64 {}, i64 {}",
                            adjust.text, fix.text, r.text
                        ),
                    )
                }
            }
            "==" | "!=" | "<" | "<=" | ">" | ">=" => {
                let cmp = match op {
                    "==" => "eq",
                    "!=" => "ne",
                    "<" => "slt",
                    "<=" => "sle",
                    ">" => "sgt",
                    _ => "sge",
                };
                return Ok(self.op(&format!("icmp {cmp}"), &a, &b, Scalar::Bool));
            }
            _ => return Err(format!("LLVM CPU unsupported operator {op}")),
        };
        Ok(Value::widened(logical, v.text, result_range))
    }
    fn expr(
        &mut self,
        t: &Term,
        env: &mut HashMap<Name, Value>,
        depth: usize,
    ) -> Result<Value, String> {
        self.work = self
            .work
            .checked_sub(1)
            .ok_or("LLVM CPU scalar lowering work limit")?;
        if depth > MAX_DEPTH {
            return Err("LLVM CPU scalar lowering depth limit".into());
        }
        // Erased type/predicate wrappers are not evaluated. Charge wrapper
        // nodes too (no unbounded skip in directly supplied core).
        match &*t.node {
            TermNode::Literal { literal, ty } => self.literal(literal, ty),
            TermNode::Var { name } => env
                .get(name)
                .cloned()
                .ok_or_else(|| format!("LLVM CPU unresolved non-scalar value {}", name.pretty())),
            TermNode::Annotation { expr, ty } => {
                let value = self.expr(expr, env, depth + 1)?;
                self.proven_annotation(ty, &value, env);
                Ok(value)
            }
            TermNode::TypeApplication { body: expr, .. }
            | TermNode::RefinementApplication { body: expr, .. }
            | TermNode::TypeAbstraction { body: expr, .. }
            | TermNode::RefinementAbstraction { body: expr, .. } => self.expr(expr, env, depth + 1),
            TermNode::Let {
                var_name,
                var_value,
                body,
                multiplicity,
            } => {
                if *multiplicity == Multiplicity::Zero {
                    return Err("LLVM CPU erased local binding not yet lowered".into());
                }
                let value = self.expr(var_value, env, depth + 1)?;
                let old = env.insert(var_name.clone(), value);
                let value = self.expr(body, env, depth + 1);
                if let Some(old) = old {
                    env.insert(var_name.clone(), old);
                } else {
                    env.remove(var_name);
                }
                value
            }
            // The source represents an explicitly typed local value as
            // Rec even when it is not a recursive function. Like the
            // original LLVM lowerer, retain its SSA value and refinement;
            // this is not a new function or a machine-width ABI boundary.
            TermNode::Rec {
                var_name,
                var_type,
                var_value,
                body,
                multiplicity,
                mutual_group_id,
                ..
            } => {
                if *multiplicity == Multiplicity::Zero || mutual_group_id.is_some() {
                    return Err("LLVM CPU erased/mutual local value not yet lowered".into());
                }
                let declared = Scalar::of(var_type)?;
                // No self binding exists while evaluating a scalar RHS.
                // A genuinely recursive local value or higher-order local
                // function therefore fails rather than reading a dummy.
                let old = env.remove(var_name);
                let result = (|| {
                    let value = self.expr(var_value, env, depth + 1)?;
                    if value.logical != declared {
                        return Err("LLVM CPU typed local scalar type mismatch".into());
                    }
                    self.proven_annotation(var_type, &value, env);
                    env.insert(var_name.clone(), value);
                    self.expr(body, env, depth + 1)
                })();
                if let Some(old) = old {
                    env.insert(var_name.clone(), old);
                } else {
                    env.remove(var_name);
                }
                result
            }
            TermNode::If {
                cond,
                then,
                otherwise,
            } => {
                let condition = self.expr(cond, env, depth + 1)?;
                if condition.machine != Scalar::Bool {
                    return Err("LLVM CPU if condition must be Bool".into());
                }
                let then_label = self.label_name();
                let else_label = self.label_name();
                let join = self.label_name();
                self.cond(&condition, &then_label, &else_label);
                self.start(then_label);
                let lv = if self.hints {
                    self.expr(then, &mut self.branch_env(cond, env, true), depth + 1)?
                } else {
                    self.expr(then, env, depth + 1)?
                };
                let logical = lv.logical;
                let lv = self.cast(lv, logical)?;
                let le = self.block.clone();
                self.branch(&join);
                self.start(else_label);
                let rv = if self.hints {
                    self.expr(otherwise, &mut self.branch_env(cond, env, false), depth + 1)?
                } else {
                    self.expr(otherwise, env, depth + 1)?
                };
                let rv = self.cast(rv, logical)?;
                let re = self.block.clone();
                self.branch(&join);
                self.start(join);
                let mut value = self.reg(
                    logical,
                    format!(
                        "phi {} [ {}, %{le} ], [ {}, %{re} ]",
                        logical.ir(),
                        lv.text,
                        rv.text
                    ),
                );
                if let Some((left, right)) = lv.range.zip(rv.range) {
                    value.range = Some(left.union(right));
                }
                Ok(value)
            }
            TermNode::Application { .. } => {
                let mut root = t;
                let mut raw_args = vec![];
                let mut scans = 0usize;
                loop {
                    scans += 1;
                    if scans > MAX_DEPTH * 4 {
                        return Err("LLVM CPU application spine limit".into());
                    }
                    match &*root.node {
                        TermNode::Application { fun, arg } => {
                            raw_args.push(arg);
                            if raw_args.len() > MAX_ARGS {
                                return Err("LLVM CPU application arity limit".into());
                            }
                            root = fun;
                        }
                        TermNode::Annotation { expr, .. }
                        | TermNode::TypeApplication { body: expr, .. }
                        | TermNode::RefinementApplication { body: expr, .. } => root = expr,
                        _ => break,
                    }
                }
                raw_args.reverse();
                let TermNode::Var { name } = &*root.node else {
                    return Err("LLVM CPU higher-order application not yet lowered".into());
                };
                if let Some(op) = self.array_ops.get(name).copied() {
                    return self.array_access(op, &raw_args, env, depth);
                }
                let args = raw_args
                    .into_iter()
                    .map(|a| self.expr(a, env, depth + 1))
                    .collect::<Result<Vec<_>, _>>()?;
                if name.id() == &BigInt::from(0)
                    && matches!(
                        name.pretty(),
                        "+" | "-"
                            | "*"
                            | "/"
                            | "%"
                            | "=="
                            | "!="
                            | "<"
                            | "<="
                            | ">"
                            | ">="
                            | "&&"
                            | "||"
                            | "!"
                    )
                {
                    return self.operator(name.pretty(), args);
                }
                let index = *self.functions.get(name).ok_or_else(|| {
                    format!(
                        "LLVM CPU call {} is not a selected scalar target or operator",
                        name.pretty()
                    )
                })?;
                let sig = &self.defs[index].sig;
                if args.len() != sig.args.len() {
                    return Err("LLVM CPU local partial/oversaturated call not yet lowered".into());
                }
                if index >= self.ordinary_start
                    && args.iter().zip(&sig.args).any(|(v, ty)| v.logical != *ty)
                {
                    return Err("LLVM CPU ordinary local call argument type mismatch".into());
                }
                let args = args
                    .into_iter()
                    .zip(&sig.args)
                    .map(|(v, t)| self.cast(v, *t).map(|v| v.typed()))
                    .collect::<Result<Vec<_>, _>>()?;
                let mut all = vec!["ptr %state".to_owned()];
                all.extend(args);
                let proven = self.return_bounds.get(index).copied().flatten();
                let mut instr = format!(
                    "call {} @aeon_fn_{index}({})",
                    sig.result.ir(),
                    all.join(", ")
                );
                if self.hints
                    && let Some(bound) = proven
                {
                    // This is a fresh call result, not a reused SSA value.
                    // Include zero from early resource/failed-state returns
                    // in the proof. Exclusive endpoint is a machine pattern.
                    let width = sig.result.int_width().unwrap();
                    let endpoint = |n: i128| {
                        if width == 32 {
                            i128::from(n as i32)
                        } else {
                            i128::from(n as i64)
                        }
                    };
                    instr.push_str(&format!(
                        ", !range !{{{} {}, {} {}}}",
                        sig.result.ir(),
                        endpoint(bound.lo),
                        sig.result.ir(),
                        endpoint(bound.hi + 1)
                    ));
                }
                let mut result = self.reg(sig.result, instr);
                if proven.is_some() {
                    result.range = proven;
                }
                Ok(result)
            }
            _ => Err("LLVM CPU non-scalar core term not yet lowered".into()),
        }
    }
    fn function(
        mut self,
        index: usize,
        def: &Definition,
        mode: Mode,
    ) -> Result<(String, bool, Option<Range>), String> {
        let params = def
            .sig
            .args
            .iter()
            .enumerate()
            .map(|(i, ty)| format!("{} %arg{i}", ty.ir()))
            .collect::<Vec<_>>();
        let mut all_params = vec!["ptr %state".to_owned()];
        all_params.extend(params);
        self.code.push_str(&format!(
            "define internal {} @aeon_fn_{index}({}) {{\n",
            def.sig.result.ir(),
            all_params.join(", ")
        ));
        self.start("entry");
        let error = self.reg(Scalar::I64, "load i64, ptr %state, align 8");
        let failed = self.reg(Scalar::Bool, format!("icmp ne i64 {}, 0", error.text));
        self.cond(&failed, "blocked", "fuel");
        self.start("blocked");
        self.line(format!(
            "ret {} {}",
            def.sig.result.ir(),
            def.sig.result.zero()
        ));
        self.start("fuel");
        // Slots 0=first runtime failure, 1=call fuel, 2=call depth.
        // The fixed trampoline allocates and initializes all seven.
        self.line("%fuelptr = getelementptr i64, ptr %state, i64 1");
        self.line("%depthptr = getelementptr i64, ptr %state, i64 2");
        let fuel = self.reg(Scalar::I64, "load i64, ptr %fuelptr, align 8");
        let depth = self.reg(Scalar::I64, "load i64, ptr %depthptr, align 8");
        let empty = self.reg(Scalar::Bool, format!("icmp eq i64 {}, 0", fuel.text));
        let deep = self.reg(
            Scalar::Bool,
            format!("icmp uge i64 {}, {CALL_DEPTH}", depth.text),
        );
        let exhausted = self.op("or", &empty, &deep, Scalar::Bool);
        self.cond(&exhausted, "spent", "work");
        self.start("spent");
        self.line("store i64 3, ptr %state, align 8");
        self.line(format!(
            "ret {} {}",
            def.sig.result.ir(),
            def.sig.result.zero()
        ));
        self.start("work");
        let rem = self.reg(Scalar::I64, format!("sub i64 {}, 1", fuel.text));
        let next = self.reg(Scalar::I64, format!("add i64 {}, 1", depth.text));
        self.line(format!("store {}, ptr %fuelptr, align 8", rem.typed()));
        self.line(format!("store {}, ptr %depthptr, align 8", next.typed()));
        let mut env = Self::parameter_env(def, matches!(mode, Mode::Analyze));
        if matches!(mode, Mode::Guarded) {
            if let Some(condition) = self.entry_condition(def, &env) {
                let hinted = self.label_name();
                let plain = self.label_name();
                self.cond(&condition, &hinted, &plain);
                self.start(hinted);
                // The actual machine-width condition dominates this
                // assume. The alternative is compiled generic code, not
                // the interpreter and not an invalid-argument trap.
                self.line(format!("call void @llvm.assume(i1 {})", condition.text));
                self.hints = true;
                self.finish_body(def, &mut Self::parameter_env(def, true), &depth)?;
                self.start(plain);
                self.hints = false;
                self.work = MAX_NODES;
            } else {
                // A constant/locally proved annotation needs no entry guard.
                self.hints = true;
            }
        }
        self.finish_body(def, &mut env, &depth)?;
        self.code.push_str("}\n");
        Ok((self.code, self.safe, self.observed_return))
    }

    fn finish_body(
        &mut self,
        def: &Definition,
        env: &mut HashMap<Name, Value>,
        depth: &Value,
    ) -> Result<(), String> {
        let result = if let Some(plan) = self.plan {
            self.nd_destination_plan(plan, def, env)?
        } else {
            self.expr(&def.body, env, 0)?
        };
        let result = self.cast(result, def.sig.result)?;
        if let Some(range) = result.range {
            // 'blocked' and 'spent' both return machine zero even if
            // the source result specification excludes it.
            let range = range.union(Range::point(0));
            self.observed_return = Some(self.observed_return.map_or(range, |r| r.union(range)));
        }
        // Restore depth even after an inner error; no unbounded recursion.
        self.line(format!("store {}, ptr %depthptr, align 8", depth.typed()));
        self.line(format!("ret {}", result.typed()));
        Ok(())
    }
}

fn trampoline(index: usize, target: usize, sig: &Signature) -> String {
    let mut out = format!(
        "define i32 @aeon_entry_{index}(ptr %args, ptr %out, ptr %arena, i64 %capacity) {{\nentry:\n  %state = alloca [7 x i64], align 8\n  %sf = getelementptr i64, ptr %state, i64 1\n  %sd = getelementptr i64, ptr %state, i64 2\n  store i64 0, ptr %state, align 8\n  store i64 {FUEL}, ptr %sf, align 8\n  store i64 0, ptr %sd, align 8\n  %sa = getelementptr i64, ptr %state, i64 3\n  %sc = getelementptr i64, ptr %state, i64 4\n  %su = getelementptr i64, ptr %state, i64 5\n  store ptr %arena, ptr %sa, align 8\n  store i64 %capacity, ptr %sc, align 8\n  store i64 0, ptr %su, align 8\n  %sfcount = getelementptr i64, ptr %state, i64 6\n  store i64 0, ptr %sfcount, align 8\n"
    );
    let mut typed = vec!["ptr %state".to_owned()];
    let mut slot = 0;
    for (i, t) in sig.args.iter().enumerate() {
        out.push_str(&format!("  %p{i} = getelementptr i64, ptr %args, i64 {slot}\n  %raw{i} = load i64, ptr %p{i}, align 8\n"));
        slot += 1;
        let v = match t {
            Scalar::ArrayI32 | Scalar::ArrayF32 => {
                out.push_str(&format!("  %ptr{i} = inttoptr i64 %raw{i} to ptr\n  %lp{i} = getelementptr i64, ptr %args, i64 {slot}\n  %len{i} = load i64, ptr %lp{i}, align 8\n  %a0_{i} = insertvalue {{ ptr, i64 }} zeroinitializer, ptr %ptr{i}, 0\n  %a{i} = insertvalue {{ ptr, i64 }} %a0_{i}, i64 %len{i}, 1\n"));
                slot += 1;
                format!("%a{i}")
            }
            Scalar::NDArray(..) => {
                out.push_str(&format!("  %a{i} = inttoptr i64 %raw{i} to ptr\n"));
                format!("%a{i}")
            }
            Scalar::Ptr => unreachable!("not a source ABI type"),
            Scalar::I64 => format!("%raw{i}"),
            Scalar::Unit | Scalar::Bool | Scalar::I32 => {
                out.push_str(&format!("  %a{i} = trunc i64 %raw{i} to {}\n", t.ir()));
                format!("%a{i}")
            }
            Scalar::F32 => {
                out.push_str(&format!(
                    "  %n{i} = trunc i64 %raw{i} to i32\n  %a{i} = bitcast i32 %n{i} to float\n"
                ));
                format!("%a{i}")
            }
            Scalar::F64 => {
                out.push_str(&format!("  %a{i} = bitcast i64 %raw{i} to double\n"));
                format!("%a{i}")
            }
        };
        typed.push(format!("{} {v}", t.ir()));
    }
    out.push_str(&format!(
        "  %r = call {} @aeon_fn_{target}({})\n",
        sig.result.ir(),
        typed.join(", ")
    ));
    let v = match sig.result {
        Scalar::ArrayI32 | Scalar::ArrayF32 => {
            out.push_str("  %retptr = extractvalue { ptr, i64 } %r, 0\n  %bits = ptrtoint ptr %retptr to i64\n  %retlen = extractvalue { ptr, i64 } %r, 1\n  %ol = getelementptr i64, ptr %out, i64 1\n  store i64 %retlen, ptr %ol, align 8\n");
            "%bits"
        }
        Scalar::NDArray(..) => {
            out.push_str("  %bits = ptrtoint ptr %r to i64\n  %retlen = load i64, ptr %sfcount, align 8\n  %ol = getelementptr i64, ptr %out, i64 1\n  store i64 %retlen, ptr %ol, align 8\n");
            "%bits"
        }
        Scalar::Ptr => unreachable!("not a source ABI type"),
        Scalar::I64 => "%r",
        Scalar::Unit | Scalar::I32 | Scalar::Bool => {
            out.push_str(&format!("  %bits = zext {} %r to i64\n", sig.result.ir()));
            "%bits"
        }
        Scalar::F32 => {
            out.push_str("  %f = bitcast float %r to i32\n  %bits = zext i32 %f to i64\n");
            "%bits"
        }
        Scalar::F64 => {
            out.push_str("  %bits = bitcast double %r to i64\n");
            "%bits"
        }
    };
    out.push_str(&format!("  store i64 {v}, ptr %out, align 8\n  %ou = getelementptr i64, ptr %out, i64 2\n  %used = load i64, ptr %su, align 8\n  store i64 %used, ptr %ou, align 8\n  %status = load i64, ptr %state, align 8\n  %s = trunc i64 %status to i32\n  ret i32 %s\n}}\n"));
    out
}

#[cfg(test)]
fn module_ir(defs: &[Definition]) -> Result<String, String> {
    module_ir_with_arrays(defs, &HashMap::new())
}

#[cfg(test)]
fn module_ir_with_arrays(
    defs: &[Definition],
    array_ops: &HashMap<Name, arrays::ArrayOp>,
) -> Result<String, String> {
    module_ir_entries(defs, array_ops, &HashSet::new())
}

fn module_ir_entries(
    defs: &[Definition],
    array_ops: &HashMap<Name, arrays::ArrayOp>,
    private: &HashSet<usize>,
) -> Result<String, String> {
    let host_entry_count = defs.len();
    let lifted = ordinary::lift(defs, array_ops, private)?;
    let defs = lifted.as_slice();
    let plans = defs
        .iter()
        .map(|d| ndarrays::PlanEntry::select(d, array_ops))
        .collect::<Vec<_>>();
    // Planned functions have a distinct stage ABI. They cannot be
    // called as ordinary machine targets until normalization/inlining.
    let functions = defs
        .iter()
        .enumerate()
        .filter(|(i, _)| plans[*i].is_none() && !private.contains(i))
        .map(|(i, d)| (d.name.clone(), i))
        .collect();
    let stages = defs
        .iter()
        .zip(&plans)
        .map(|(d, p)| match p {
            Some(p) => p.stage(d),
            None => d.clone(),
        })
        .collect::<Vec<_>>();
    let defs = stages.as_slice();
    let emitter = |i: usize, bounds| {
        let mut e = Emitter::new(&functions, defs, array_ops, bounds);
        e.plan = plans[i].as_ref();
        e.ordinary_start = host_entry_count;
        e
    };
    // Analyze the actual scalar lowering with range hypotheses but
    // without emitting any assumptions. A possibly overflowing source
    // intermediate disables hints for every definition in this module.
    let mut return_bounds = vec![];
    // No declared argument ranges, no assumptions and no callee range
    // hypotheses during this pass. A return fact is reusable only when
    // every possible machine input (and error-state zero) proves it.
    for (i, d) in defs.iter().enumerate() {
        let (_, _, actual) = emitter(i, &[])
            .function(i, d, Mode::Plain)
            .map_err(|e| format!("{}: {e}", d.name.pretty()))?;
        return_bounds.push(
            d.result_fact
                .filter(|bound| actual.is_some_and(|r| r.fits(*bound))),
        );
    }
    let mut safe = true;
    for (i, d) in defs.iter().enumerate() {
        let (_, definition_safe, _) = emitter(i, &return_bounds)
            .function(i, d, Mode::Analyze)
            .map_err(|e| format!("{}: {e}", d.name.pretty()))?;
        safe &= definition_safe;
    }
    let generate = |mode| -> Result<String, String> {
        let mut code = String::from(
            "; aeon-native scalar LLVM CPU module\ndeclare { i64, i1 } @llvm.umul.with.overflow.i64(i64, i64)\n",
        );
        for (i, d) in defs.iter().enumerate() {
            let (ir, _, _) = emitter(i, &return_bounds)
                .function(i, d, mode)
                .map_err(|e| format!("{}: {e}", d.name.pretty()))?;
            code.push_str(&ir);
            if i >= host_entry_count {
                // Real internal functions share the caller's machine
                // state and never receive public host trampolines.
                continue;
            }
            let entry_target = if let Some(entry) = arrays::FilterEntry::select(d, array_ops) {
                let id = defs.len() + i;
                let mut emitter = Emitter::new(&functions, defs, array_ops, &return_bounds);
                emitter.direct_filter = true;
                emitter.ordinary_start = host_entry_count;
                let mut selected = d.clone();
                selected.body = entry.body;
                let (ir, _, _) = emitter
                    .function(id, &selected, mode)
                    .map_err(|e| format!("{} direct filter: {e}", d.name.pretty()))?;
                code.push_str(&ir);
                id
            } else {
                i
            };
            code.push_str(&trampoline(i, entry_target, &d.sig));
            if code.len() > 2_000_000 {
                return Err("LLVM CPU IR module resource limit".into());
            }
        }
        if code.contains("call void @llvm.assume(") {
            code.push_str("declare void @llvm.assume(i1)\n");
        }
        if code.len() > 2_000_000 {
            return Err("LLVM CPU IR module resource limit".into());
        }
        Ok(code)
    };
    if safe {
        match generate(Mode::Guarded) {
            Ok(code) => return Ok(code),
            // Hints must not make an otherwise supported program exceed
            // the IR construction budget. Only this known expansion limit
            // can fall back to the same compiled plain IR.
            Err(e) if e == "LLVM CPU IR module resource limit" => {}
            Err(e) => return Err(e),
        }
    }
    generate(Mode::Plain)
}

/// Read-only interval diagnostic for a representable signed refinement.
/// Endpoints are mathematical i128 values [lo, hi), encoded as bit patterns
/// only at the eventual LLVM boundary. Unsupported or empty facts give None.
pub fn integer_refinement_bounds(
    predicate: &crate::ast::Liquid,
    binder: &Name,
    bits: u32,
) -> Option<(i128, i128)> {
    if !(1..=64).contains(&bits) {
        return None;
    }
    let full = Range {
        lo: -(1_i128 << (bits - 1)),
        hi: (1_i128 << (bits - 1)) - 1,
    };
    range_for(&refinements::source_range_atoms(predicate), binder, full).map(|r| (r.lo, r.hi + 1))
}

/// A successfully verified and compiled native machine-code program. Only
/// the checked-core backend builder can construct this object.
#[derive(Debug)]
pub struct CpuProgram {
    engine: engine::Engine,
    signatures: Vec<Signature>,
    filters: Vec<Option<arrays::FilterEntry>>,
    plans: Vec<Option<ndarrays::PlanEntry>>,
    schedules: HashMap<usize, schedule::Schedule>,
    names: Vec<Name>,
    ir: String,
}
impl CpuProgram {
    pub(crate) fn prepare(core: &Term, targets: &[BackendTarget]) -> Result<Self, String> {
        if targets.is_empty() || targets.iter().any(|t| !t.cpu || t.gpu.is_some()) {
            return Err("LLVM CPU preparation requires actual CPU-only selected targets".into());
        }
        let defs = definitions(core, targets)?;
        let ops = arrays::linked_ops(core);
        Self::compile(&defs, &ops)
    }

    fn compile(defs: &[Definition], ops: &HashMap<Name, arrays::ArrayOp>) -> Result<Self, String> {
        let names = defs.iter().map(|d| d.name.clone()).collect();
        let expanded = schedule::expand(defs, ops)?;
        let defs = expanded.definitions;
        let ir = module_ir_entries(&defs, ops, &expanded.private)?;
        let plans = defs
            .iter()
            .map(|d| ndarrays::PlanEntry::select(d, ops))
            .collect::<Vec<_>>();
        let arities = defs
            .iter()
            .zip(&plans)
            .map(|(d, p)| {
                p.as_ref()
                    .map_or_else(|| d.sig.slot_count(), |p| p.signature(&d.sig).slot_count())
            })
            .collect::<Vec<_>>();
        let engine = engine::Engine::compile(&ir, &arities)?;
        Ok(Self {
            engine,
            signatures: defs.iter().map(|d| d.sig.clone()).collect(),
            filters: defs
                .iter()
                .map(|d| arrays::FilterEntry::select(d, ops))
                .collect(),
            plans,
            schedules: expanded.schedules,
            names,
            ir,
        })
    }
    pub(crate) fn calls(&self) -> usize {
        self.engine.calls()
    }
    pub fn version(&self) -> &str {
        self.engine.version()
    }
    /// Actual post-O3 LLVM IR observation; the optimizer may simplify the
    /// guarded fast/generic branch into an equivalent signed shift.
    pub fn optimized_shift(&self) -> bool {
        self.engine.optimized_shift()
    }
    /// Read-only diagnostic view of the actual generated scalar IR.
    pub fn ir(&self) -> &str {
        &self.ir
    }
    pub(crate) fn lookup(&self, name: &Name) -> Option<(usize, usize)> {
        // Match source exact target first, then last top-level same base.
        self.names
            .iter()
            .position(|n| n == name)
            .or_else(|| self.names.iter().rposition(|n| n.pretty() == name.pretty()))
            .map(|i| {
                (
                    i,
                    self.schedules
                        .get(&i)
                        .map_or(self.signatures[i].args.len(), |s| s.signature.args.len()),
                )
            })
    }
    pub(crate) fn invoke(
        &self,
        index: usize,
        args: &[Rc<RuntimeValue>],
    ) -> Result<Rc<RuntimeValue>, RuntimeError> {
        if index >= self.names.len() {
            return Err(RuntimeError::BackendRuntime(
                "unknown LLVM CPU target".into(),
            ));
        }
        if let Some(schedule) = self.schedules.get(&index) {
            if args.len() != schedule.signature.args.len() {
                return Err(RuntimeError::TypeError);
            }
            let mut values = vec![None; schedule.slots];
            for (slot, arg) in values.iter_mut().zip(args) {
                *slot = Some(arg.clone());
            }
            self.run_schedule(&schedule.steps, &mut values)?;
            return values
                .get(schedule.result)
                .and_then(|v| v.clone())
                .ok_or(RuntimeError::TypeError);
        }
        self.invoke_stage(index, args)
    }

    fn run_schedule(
        &self,
        steps: &[schedule::Step],
        values: &mut [Option<Rc<RuntimeValue>>],
    ) -> Result<(), RuntimeError> {
        use schedule::{Condition, Step};
        fn read(
            values: &[Option<Rc<RuntimeValue>>],
            index: usize,
        ) -> Result<Rc<RuntimeValue>, RuntimeError> {
            values
                .get(index)
                .and_then(|v| v.clone())
                .ok_or(RuntimeError::TypeError)
        }
        for step in steps {
            let (output, result) = match step {
                Step::Constant { output, value } => {
                    let result = match value {
                        CoreValue::Unit => RuntimeValue::Unit,
                        CoreValue::Bool(b) => RuntimeValue::Bool(*b),
                        CoreValue::Int(n) => RuntimeValue::Int(n.0.clone()),
                        CoreValue::Float(f) => RuntimeValue::Float(f64::from_bits(*f)),
                        _ => return Err(RuntimeError::TypeError),
                    };
                    (*output, Rc::new(result))
                }
                Step::Launch {
                    entry,
                    inputs,
                    output,
                } => {
                    let args = inputs
                        .iter()
                        .map(|&i| read(values, i))
                        .collect::<Result<Vec<_>, _>>()?;
                    (*output, self.invoke_stage(*entry, &args)?)
                }
                Step::Branch {
                    condition,
                    yes,
                    no,
                    yes_result,
                    no_result,
                    output,
                } => {
                    let take_yes = match condition {
                        Condition::Literal(b) => *b,
                        Condition::Slot(i) => {
                            let value = read(values, *i)?;
                            let RuntimeValue::Bool(b) = &*value else {
                                return Err(RuntimeError::TypeError);
                            };
                            *b
                        }
                    };
                    let (arm, slot) = if take_yes {
                        (yes, yes_result)
                    } else {
                        (no, no_result)
                    };
                    self.run_schedule(arm, values)?;
                    (*output, read(values, *slot)?)
                }
            };
            let cell = values.get_mut(output).ok_or(RuntimeError::TypeError)?;
            if cell.is_some() {
                return Err(RuntimeError::TypeError);
            }
            *cell = Some(result);
        }
        Ok(())
    }

    fn invoke_stage(
        &self,
        index: usize,
        args: &[Rc<RuntimeValue>],
    ) -> Result<Rc<RuntimeValue>, RuntimeError> {
        let sig = self
            .signatures
            .get(index)
            .ok_or_else(|| RuntimeError::BackendRuntime("unknown LLVM CPU target".into()))?;
        if sig.args.len() != args.len() {
            return Err(RuntimeError::TypeError);
        }
        let entry = self.filters[index].as_ref();
        if let Some(entry) = entry
            && let Some(owner) = entry.untouched(args)?
        {
            return Ok(owner);
        }
        let filter = entry.map(|entry| &entry.launch);
        let requested = filter.map(|f| f.requested(args)).transpose()?;
        let plan = self.plans[index].as_ref();
        let staged_sig;
        let staged_args;
        let (sig, args) = if let Some(plan) = plan {
            staged_args = plan.arguments(sig, args)?;
            staged_sig = plan.signature(sig);
            (&staged_sig, staged_args.as_slice())
        } else {
            (sig, args)
        };
        let mut buffers = vec![];
        let mut descriptors = vec![];
        let mut slots = Vec::with_capacity(sig.slot_count());
        for (value, t) in args.iter().zip(&sig.args) {
            if let Some(element) = t.array_element() {
                let mut buffer = arrays::Buffer::stage(value, element)?;
                slots.extend(buffer.slots());
                buffers.push(buffer);
            } else if let Scalar::NDArray(element, rank) = t {
                let mut descriptor = ndarrays::Staged::new(value, *element, *rank)?;
                slots.push(descriptor.address());
                descriptors.push(descriptor);
            } else {
                slots.push(slot(value, *t)?);
            }
        }
        // SAFETY: scalar slots are width-checked; array pointers and
        // NDArray descriptor pointers and actual extents originate only
        // in exclusively owned, aligned staging allocations, alive and
        // unmodified by Rust until JIT returns.
        let mut arena = if buffers.is_empty() {
            vec![]
        } else {
            vec![0u32; arrays::MAX_ARENA]
        };
        let (status, output) = unsafe { self.engine.call(index, &slots, &mut arena) }
            .map_err(RuntimeError::BackendRuntime)?;
        let result = output[0];
        if status == 0
            && let Some((filter, requested)) = filter.zip(requested)
        {
            return filter.finish(output, requested, sig, args, &buffers, &mut descriptors);
        }
        if plan.is_some() && status == 0 {
            let Scalar::NDArray(element, rank) = sig.result else {
                return Err(RuntimeError::NDArrayValue);
            };
            // Only the exact separately staged output descriptor is valid,
            // even when it shares the logical owner of the input.
            if !descriptors
                .last()
                .is_some_and(|d| d.matches(result, element))
            {
                return Err(RuntimeError::NDArrayValue);
            }
            for d in &mut descriptors {
                d.writeback()?;
            }
            return descriptors
                .pop()
                .ok_or(RuntimeError::NDArrayValue)?
                .finish(rank);
        }
        if status == 0 || (plan.is_none() && matches!(status, 5 | 6)) {
            arrays::writeback_managed(sig, args, &buffers)?;
            for descriptor in &mut descriptors {
                descriptor.writeback()?;
            }
        }
        match status {
            0 if sig.result.array_element().is_some() => {
                arrays::copy_result(output, sig, args, &buffers, &arena)
            }
            0 if let Scalar::NDArray(element, rank) = sig.result => descriptors
                .into_iter()
                .find(|d| d.matches(result, element))
                .ok_or(RuntimeError::NDArrayValue)?
                .finish(rank),
            0 => Ok(Rc::new(match sig.result {
                Scalar::ArrayI32 | Scalar::ArrayF32 | Scalar::NDArray(..) | Scalar::Ptr => {
                    return Err(RuntimeError::TypeError);
                }
                Scalar::Unit if result == 0 => RuntimeValue::Unit,
                Scalar::Unit => return Err(RuntimeError::TypeError),
                Scalar::Bool => RuntimeValue::Bool(result & 1 != 0),
                Scalar::I32 => RuntimeValue::Int(BigInt::from(result as u32 as i32)),
                Scalar::I64 => RuntimeValue::Int(BigInt::from(result as i64)),
                Scalar::F32 => RuntimeValue::Float(f32::from_bits(result as u32) as f64),
                Scalar::F64 => RuntimeValue::Float(f64::from_bits(result)),
            })),
            1 => Err(RuntimeError::ZeroDivision),
            2 => Err(RuntimeError::Overflow),
            3 => Err(RuntimeError::ResourceLimit),
            4 | 5 => Err(RuntimeError::Index),
            6 => Err(RuntimeError::NDArrayValue),
            _ => Err(RuntimeError::BackendRuntime(
                "unexpected LLVM scalar status".into(),
            )),
        }
    }
}

fn slot(v: &RuntimeValue, t: Scalar) -> Result<u64, RuntimeError> {
    match t {
        Scalar::Unit if matches!(v, RuntimeValue::Unit) => Ok(0),
        Scalar::Unit => Err(RuntimeError::TypeError),
        Scalar::ArrayI32 | Scalar::ArrayF32 | Scalar::NDArray(..) | Scalar::Ptr => {
            Err(RuntimeError::TypeError)
        }
        Scalar::Bool => Ok(u64::from(match v {
            RuntimeValue::Bool(b) => *b,
            RuntimeValue::Int(i) => i.sign() != Sign::NoSign,
            RuntimeValue::Float(f) => *f != 0.0,
            _ => return Err(RuntimeError::TypeError),
        })),
        Scalar::I32 | Scalar::I64 => {
            let n = match v {
                RuntimeValue::Int(n) => n.clone(),
                RuntimeValue::Bool(b) => BigInt::from(u8::from(*b)),
                RuntimeValue::Float(f) if f.is_finite() => format!("{:.0}", f.trunc())
                    .parse::<BigInt>()
                    .map_err(|_| RuntimeError::Overflow)?,
                RuntimeValue::Float(_) => return Err(RuntimeError::Overflow),
                _ => return Err(RuntimeError::TypeError),
            };
            Ok(bits(&n, t.int_width().unwrap()))
        }
        Scalar::F32 | Scalar::F64 => {
            let f = match v {
                RuntimeValue::Float(f) => *f,
                RuntimeValue::Int(n) => {
                    let f = n
                        .to_string()
                        .parse::<f64>()
                        .map_err(|_| RuntimeError::Overflow)?;
                    if !f.is_finite() {
                        return Err(RuntimeError::Overflow);
                    }
                    f
                }
                RuntimeValue::Bool(b) => u8::from(*b) as f64,
                _ => return Err(RuntimeError::TypeError),
            };
            Ok(if t == Scalar::F32 {
                (f as f32).to_bits() as u64
            } else {
                f.to_bits()
            })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::default_location;

    fn var(n: &Name) -> Term {
        Term::new(TermNode::Var { name: n.clone() }, default_location())
    }
    fn application(f: Term, a: Term) -> Term {
        Term::new(TermNode::Application { fun: f, arg: a }, default_location())
    }
    fn binary(op: &str, a: Term, b: Term) -> Term {
        application(application(var(&Name::new(op, 0)), a), b)
    }
    fn def(op: &str, ty: Scalar) -> Definition {
        let x = Name::new("x", 1);
        let y = Name::new("y", 2);
        Definition {
            name: Name::new("f", 3),
            sig: Signature {
                args: vec![ty, ty],
                result: ty,
            },
            params: vec![x.clone(), y.clone()],
            body: binary(op, var(&x), var(&y)),
            facts: vec![],
            result_fact: None,
        }
    }

    #[test]
    fn unit_is_a_result_abi_not_a_public_argument() {
        let function = |arg, result| {
            Type::new(
                TypeNode::Abstraction {
                    var_name: Name::new("x", 1),
                    var_type: Type::builtin(arg),
                    result: Type::builtin(result),
                    multiplicity: Multiplicity::Omega,
                },
                default_location(),
            )
        };
        assert_eq!(
            Signature::of(&function("Int", "Unit")).unwrap().result,
            Scalar::Unit
        );
        assert!(
            Signature::of(&function("Unit", "Int"))
                .unwrap_err()
                .contains("Unit parameter ABI")
        );
        assert!(Signature::of(&function("Unit", "Unit")).is_err());
    }

    #[test]
    fn generator_preserves_source_machine_width_and_checks_divisors() {
        let ir = module_ir(&[def("+", Scalar::I32), def("/", Scalar::I64)]).unwrap();
        assert!(ir.contains("define internal i32 @aeon_fn_0(ptr %state, i32 %arg0, i32 %arg1)"));
        assert!(ir.contains("add i64"));
        assert!(ir.contains("trunc i64"));
        assert!(ir.contains("sdiv i64"));
        assert!(ir.contains("select i1"));
        assert!(ir.contains("-9223372036854775808"));
        assert!(
            ir.contains("define i32 @aeon_entry_0(ptr %args, ptr %out, ptr %arena, i64 %capacity)")
        );
    }

    #[test]
    fn generator_rejects_unselected_calls_without_arbitrary_host_ir() {
        let mut d = def("+", Scalar::I32);
        d.body = application(var(&Name::new("native", 0)), var(&Name::new("x", 1)));
        assert!(
            module_ir(&[d])
                .unwrap_err()
                .contains("not a selected scalar target or operator")
        );
    }

    fn int(n: i64) -> Term {
        Term::new(
            TermNode::Literal {
                literal: CoreValue::Int(crate::ast::DecimalInt(BigInt::from(n))),
                ty: Type::builtin("Int"),
            },
            default_location(),
        )
    }

    fn scalar_def(name: &str, body: Term) -> Definition {
        Definition {
            name: Name::new(name, 10),
            sig: Signature {
                args: vec![Scalar::I32],
                result: Scalar::I32,
            },
            params: vec![Name::new("x", 1)],
            body,
            facts: vec![],
            result_fact: None,
        }
    }

    fn nonnegative(def: &mut Definition) {
        def.facts.push(Atom {
            op: Compare::Ge,
            left: Operand::Var(def.params[0].clone()),
            right: Operand::Int(0),
        });
    }

    #[test]
    fn source_width_safety_is_module_wide_and_facts_are_guarded() {
        let x = var(&Name::new("x", 1));
        let mut half = scalar_def("half", binary("/", x.clone(), int(2)));
        nonnegative(&mut half);
        let ir = module_ir(std::slice::from_ref(&half)).unwrap();
        assert!(ir.contains("icmp sge i32 %arg0, 0"));
        assert!(ir.contains("call void @llvm.assume(i1"));
        assert!(ir.contains("lshr i64"));
        assert!(
            ir.contains("sdiv i64"),
            "must retain generic compiled floor division"
        );
        let mut bounded = scalar_def("bounded", binary("+", x.clone(), int(1)));
        nonnegative(&mut bounded);
        bounded.facts.push(Atom {
            op: Compare::Lt,
            left: Operand::Var(bounded.params[0].clone()),
            right: Operand::Int(100),
        });
        let ir = module_ir(&[half.clone(), bounded]).unwrap();
        assert!(ir.contains("llvm.assume"));
        // Unbounded mathematical addition of an unrelated definition
        // disables useful facts across the whole module (#519).
        let overflowing = scalar_def("overflow", binary("+", x, int(1)));
        let ir = module_ir(&[half, overflowing]).unwrap();
        assert!(!ir.contains("llvm.assume"));
        assert!(!ir.contains("lshr i64"));
        assert!(!ir.contains("!range"));
    }

    #[test]
    fn a_result_fact_excluding_error_state_zero_is_not_llvm_metadata() {
        let mut f = scalar_def("positive", int(1));
        f.result_fact = Some(Range { lo: 1, hi: 1 });
        let g = scalar_def("caller", application(var(&f.name), var(&Name::new("x", 1))));
        let ir = module_ir(&[f, g]).unwrap();
        assert!(!ir.contains("!range"));
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    fn scalar_test_call(jit: &engine::Engine, index: usize, slots: &[u64]) -> (u32, u64) {
        // SAFETY: the two tests below compile exclusively scalar signatures.
        let (status, output) = unsafe { jit.call(index, slots, &mut []) }.unwrap();
        (status, output[0])
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn actual_guarded_machine_code_keeps_generic_and_range_proof_safe() {
        let x = var(&Name::new("x", 1));
        let mut half = scalar_def("half", binary("/", x.clone(), int(2)));
        nonnegative(&mut half);
        let mut f = scalar_def(
            "f",
            Term::new(
                TermNode::If {
                    cond: binary(">", x.clone(), int(0)),
                    then: int(1),
                    otherwise: int(0),
                },
                default_location(),
            ),
        );
        f.result_fact = Some(Range { lo: 0, hi: 1 });
        let g = scalar_def(
            "g",
            binary("/", application(var(&f.name), x.clone()), int(2)),
        );
        // A declared range that requires the input hypothesis may not be
        // attached to the call made in the generic compiled path.
        let mut conditional_range = scalar_def("h", x.clone());
        nonnegative(&mut conditional_range);
        conditional_range.result_fact = Some(Range {
            lo: 0,
            hi: i128::from(i32::MAX),
        });
        let caller = scalar_def("caller", application(var(&conditional_range.name), x));
        let ir = module_ir(&[half, f, g, conditional_range, caller]).unwrap();
        assert!(ir.contains("!range !{i32 0, i32 2}"));
        assert!(!ir.contains("!range !{i32 0, i32 -2147483648}"));
        assert!(ir.contains("lshr i64"));
        let jit = match engine::Engine::compile(&ir, &[1, 1, 1, 1, 1]) {
            Ok(jit) => jit,
            Err(e)
                if std::env::var_os("AEON_REQUIRE_LLVM").is_none()
                    && e.contains("shared library not found") =>
            {
                eprintln!("optional LLVM19 runtime unavailable: {e}");
                return;
            }
            Err(e) => panic!("actual guarded LLVM JIT: {e}"),
        };
        let slot = |n: i32| u64::from(n as u32);
        for n in [i32::MIN, -17, -7, -1, 0, 1, 17, i32::MAX] {
            // Negative inputs here are native-only machine ABI tests;
            // executing the source with violated assumptions is undefined.
            assert_eq!(
                scalar_test_call(&jit, 0, &[slot(n)]),
                (0, slot(n.div_euclid(2)))
            );
            assert_eq!(scalar_test_call(&jit, 2, &[slot(n)]), (0, 0));
            assert_eq!(scalar_test_call(&jit, 4, &[slot(n)]), (0, slot(n)));
        }
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn real_llvm_machine_code_width_float_and_guard_status() {
        let mut recursive = def("+", Scalar::I32);
        recursive.name = Name::new("loop", 4);
        recursive.params.truncate(1);
        recursive.sig.args.truncate(1);
        recursive.body = application(var(&recursive.name), var(&recursive.params[0]));
        // Distinct exact names keep target lookup unambiguous.
        let mut divide = def("/", Scalar::I32);
        divide.name = Name::new("divide", 5);
        let mut wide_divide = def("/", Scalar::I64);
        wide_divide.name = Name::new("wide_divide", 6);
        let mut add_float = def("+", Scalar::F32);
        add_float.name = Name::new("add_float", 7);
        let defs = [
            def("+", Scalar::I32),
            divide,
            wide_divide,
            add_float,
            recursive,
        ];
        let ir = module_ir(&defs).unwrap();
        let jit = match engine::Engine::compile(&ir, &[2, 2, 2, 2, 1]) {
            Ok(jit) => jit,
            Err(e)
                if std::env::var_os("AEON_REQUIRE_LLVM").is_none()
                    && e.contains("shared library not found") =>
            {
                eprintln!("optional LLVM19 runtime unavailable: {e}");
                return;
            }
            Err(e) => panic!("actual LLVM JIT: {e}"),
        };
        assert!(jit.version().starts_with("19.1."));
        assert_eq!(scalar_test_call(&jit, 0, &[2147483647, 1]), (0, 2147483648));
        assert_eq!(
            scalar_test_call(&jit, 1, &[(-7i32) as u32 as u64, 3]),
            (0, (-3i32) as u32 as u64)
        );
        assert_eq!(scalar_test_call(&jit, 1, &[1, 0]).0, 1);
        assert_eq!(
            scalar_test_call(&jit, 2, &[i64::MIN as u64, (-1i64) as u64]).0,
            2
        );
        assert_eq!(
            scalar_test_call(&jit, 3, &[0.1f32.to_bits() as u64, 0.2f32.to_bits() as u64]),
            (0, (0.1f32 + 0.2f32).to_bits() as u64)
        );
        assert_eq!(scalar_test_call(&jit, 4, &[1]).0, 3);
    }
}
