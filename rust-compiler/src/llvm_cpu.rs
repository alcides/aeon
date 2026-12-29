//! Native scalar CPU backend. Emits actual typed LLVM IR from the checked
//! core, verifies it with LLVM, and invokes compiled machine code through
//! a fixed slot ABI. No source-language evaluator in the LLVM path.
//! Vector/pointer/ADT/higher-order LLVM lowering and GPU remain separate.

mod engine;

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
    Bool,
    I32,
    I64,
    F32,
    F64,
}

impl Scalar {
    fn ir(self) -> &'static str {
        match self {
            Self::Bool => "i1",
            Self::I32 => "i32",
            Self::I64 => "i64",
            Self::F32 => "float",
            Self::F64 => "double",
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
        if self.is_float() { "0.0" } else { "0" }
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
                        "Bool" => Ok(Self::Bool),
                        "Int" => Ok(Self::I32),
                        "Long" => Ok(Self::I64),
                        "Float" => Ok(Self::F32),
                        "Double" => Ok(Self::F64),
                        n => Err(format!("LLVM CPU scalar type {n} is not implemented")),
                    };
                }
                _ => return Err("LLVM CPU target requires a concrete scalar signature".into()),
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
                    args.push(Scalar::of(var_type)?);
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
                    let mut expr = peel(var_value)?;
                    let mut params = vec![];
                    while let TermNode::Abstraction { var_name, body } = &*expr.node {
                        params.push(var_name.clone());
                        if params.len() > MAX_ARGS {
                            return Err("LLVM CPU lambda arity limit".into());
                        }
                        expr = peel(body)?;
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
                    defs.push(Definition {
                        name: var_name.clone(),
                        sig,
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
}
impl Value {
    fn new(ty: Scalar, text: impl Into<String>) -> Self {
        Self {
            logical: ty,
            machine: ty,
            text: text.into(),
        }
    }
    fn widened(logical: Scalar, text: String) -> Self {
        Self {
            logical,
            machine: Scalar::I64,
            text,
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
    defs: &'a [Definition],
}

impl<'a> Emitter<'a> {
    fn new(functions: &'a HashMap<Name, usize>, defs: &'a [Definition]) -> Self {
        Self {
            code: String::new(),
            next: 0,
            next_label: 0,
            block: String::new(),
            work: MAX_NODES,
            functions,
            defs,
        }
    }
    fn line(&mut self, text: impl AsRef<str>) {
        self.code.push_str("  ");
        self.code.push_str(text.as_ref());
        self.code.push('\n');
    }
    fn reg(&mut self, ty: Scalar, instr: impl AsRef<str>) -> Value {
        let name = format!("%v{}", self.next);
        self.next += 1;
        self.line(format!("{name} = {}", instr.as_ref()));
        Value::new(ty, name)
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
            return Ok(self.reg(ty, format!("{op} {} to {}", value.typed(), ty.ir())));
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
        Ok(Value::new(ty, text))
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
                let v = self.reg(Scalar::I64, format!("sub i64 0, {}", a.text));
                return Ok(Value::widened(logical, v.text));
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
        Ok(Value::widened(logical, v.text))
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
            TermNode::Annotation { expr, .. }
            | TermNode::TypeApplication { body: expr, .. }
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
            TermNode::If {
                cond,
                then,
                otherwise,
            } => {
                let cond = self.expr(cond, env, depth + 1)?;
                if cond.machine != Scalar::Bool {
                    return Err("LLVM CPU if condition must be Bool".into());
                }
                let then_label = self.label_name();
                let else_label = self.label_name();
                let join = self.label_name();
                self.cond(&cond, &then_label, &else_label);
                self.start(then_label);
                let lv = self.expr(then, env, depth + 1)?;
                let logical = lv.logical;
                let lv = self.cast(lv, logical)?;
                let le = self.block.clone();
                self.branch(&join);
                self.start(else_label);
                let rv = self.expr(otherwise, env, depth + 1)?;
                let rv = self.cast(rv, logical)?;
                let re = self.block.clone();
                self.branch(&join);
                self.start(join);
                Ok(self.reg(
                    logical,
                    format!(
                        "phi {} [ {}, %{le} ], [ {}, %{re} ]",
                        logical.ir(),
                        lv.text,
                        rv.text
                    ),
                ))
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
                let args = args
                    .into_iter()
                    .zip(&sig.args)
                    .map(|(v, t)| self.cast(v, *t).map(|v| v.typed()))
                    .collect::<Result<Vec<_>, _>>()?;
                let mut all = vec!["ptr %state".to_owned()];
                all.extend(args);
                Ok(self.reg(
                    sig.result,
                    format!(
                        "call {} @aeon_fn_{index}({})",
                        sig.result.ir(),
                        all.join(", ")
                    ),
                ))
            }
            _ => Err("LLVM CPU non-scalar core term not yet lowered".into()),
        }
    }
    fn function(mut self, index: usize, def: &Definition) -> Result<String, String> {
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
        // The fixed trampoline allocates and initializes all three.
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
        let mut env = def
            .params
            .iter()
            .zip(&def.sig.args)
            .enumerate()
            .map(|(i, (n, t))| (n.clone(), Value::new(*t, format!("%arg{i}"))))
            .collect();
        let result = self.expr(&def.body, &mut env, 0)?;
        let result = self.cast(result, def.sig.result)?;
        // Restore depth even after an inner error; no unbounded recursion.
        self.line(format!("store {}, ptr %depthptr, align 8", depth.typed()));
        self.line(format!("ret {}", result.typed()));
        self.code.push_str("}\n");
        Ok(self.code)
    }
}

fn trampoline(index: usize, sig: &Signature) -> String {
    let mut out = format!(
        "define i32 @aeon_entry_{index}(ptr %args, ptr %out) {{\nentry:\n  %state = alloca [3 x i64], align 8\n  %sf = getelementptr i64, ptr %state, i64 1\n  %sd = getelementptr i64, ptr %state, i64 2\n  store i64 0, ptr %state, align 8\n  store i64 {FUEL}, ptr %sf, align 8\n  store i64 0, ptr %sd, align 8\n"
    );
    let mut typed = vec!["ptr %state".to_owned()];
    for (i, t) in sig.args.iter().enumerate() {
        out.push_str(&format!("  %p{i} = getelementptr i64, ptr %args, i64 {i}\n  %raw{i} = load i64, ptr %p{i}, align 8\n"));
        let v = match t {
            Scalar::I64 => format!("%raw{i}"),
            Scalar::Bool | Scalar::I32 => {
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
        "  %r = call {} @aeon_fn_{index}({})\n",
        sig.result.ir(),
        typed.join(", ")
    ));
    let v = match sig.result {
        Scalar::I64 => "%r",
        Scalar::I32 | Scalar::Bool => {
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
    out.push_str(&format!("  store i64 {v}, ptr %out, align 8\n  %status = load i64, ptr %state, align 8\n  %s = trunc i64 %status to i32\n  ret i32 %s\n}}\n"));
    out
}

fn module_ir(defs: &[Definition]) -> Result<String, String> {
    let functions = defs
        .iter()
        .enumerate()
        .map(|(i, d)| (d.name.clone(), i))
        .collect();
    let mut code = String::from("; aeon-native scalar LLVM CPU module\n");
    for (i, d) in defs.iter().enumerate() {
        code.push_str(
            &Emitter::new(&functions, defs)
                .function(i, d)
                .map_err(|e| format!("{}: {e}", d.name.pretty()))?,
        );
        code.push_str(&trampoline(i, &d.sig));
        if code.len() > 2_000_000 {
            return Err("LLVM CPU IR module resource limit".into());
        }
    }
    Ok(code)
}

/// A successfully verified and compiled native machine-code program. Only
/// the checked-core backend builder can construct this object.
#[derive(Debug)]
pub struct CpuProgram {
    engine: engine::Engine,
    signatures: Vec<Signature>,
    names: Vec<Name>,
    ir: String,
}
impl CpuProgram {
    pub(crate) fn prepare(core: &Term, targets: &[BackendTarget]) -> Result<Self, String> {
        if targets.is_empty() || targets.iter().any(|t| !t.cpu || t.gpu.is_some()) {
            return Err("LLVM CPU preparation requires actual CPU-only selected targets".into());
        }
        let defs = definitions(core, targets)?;
        let ir = module_ir(&defs)?;
        let arities = defs.iter().map(|d| d.sig.args.len()).collect::<Vec<_>>();
        let engine = engine::Engine::compile(&ir, &arities)?;
        Ok(Self {
            engine,
            signatures: defs.iter().map(|d| d.sig.clone()).collect(),
            names: defs.into_iter().map(|d| d.name).collect(),
            ir,
        })
    }
    pub(crate) fn calls(&self) -> usize {
        self.engine.calls()
    }
    pub fn version(&self) -> &str {
        self.engine.version()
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
            .map(|i| (i, self.signatures[i].args.len()))
    }
    pub(crate) fn invoke(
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
        let slots = args
            .iter()
            .zip(&sig.args)
            .map(|(value, t)| slot(value, *t))
            .collect::<Result<Vec<_>, _>>()?;
        let (status, result) = self
            .engine
            .call(index, &slots)
            .map_err(RuntimeError::BackendRuntime)?;
        match status {
            0 => Ok(Rc::new(match sig.result {
                Scalar::Bool => RuntimeValue::Bool(result & 1 != 0),
                Scalar::I32 => RuntimeValue::Int(BigInt::from(result as u32 as i32)),
                Scalar::I64 => RuntimeValue::Int(BigInt::from(result as i64)),
                Scalar::F32 => RuntimeValue::Float(f32::from_bits(result as u32) as f64),
                Scalar::F64 => RuntimeValue::Float(f64::from_bits(result)),
            })),
            1 => Err(RuntimeError::ZeroDivision),
            2 => Err(RuntimeError::Overflow),
            3 => Err(RuntimeError::ResourceLimit),
            _ => Err(RuntimeError::BackendRuntime(
                "unexpected LLVM scalar status".into(),
            )),
        }
    }
}

fn slot(v: &RuntimeValue, t: Scalar) -> Result<u64, RuntimeError> {
    match t {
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
        }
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
        assert!(ir.contains("define i32 @aeon_entry_0(ptr %args, ptr %out)"));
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
        assert_eq!(jit.call(0, &[2147483647, 1]).unwrap(), (0, 2147483648));
        assert_eq!(
            jit.call(1, &[(-7i32) as u32 as u64, 3]).unwrap(),
            (0, (-3i32) as u32 as u64)
        );
        assert_eq!(jit.call(1, &[1, 0]).unwrap().0, 1);
        assert_eq!(
            jit.call(2, &[i64::MIN as u64, (-1i64) as u64]).unwrap().0,
            2
        );
        assert_eq!(
            jit.call(3, &[0.1f32.to_bits() as u64, 0.2f32.to_bits() as u64])
                .unwrap(),
            (0, (0.1f32 + 0.2f32).to_bits() as u64)
        );
        assert_eq!(jit.call(4, &[1]).unwrap().0, 3);
    }
}
