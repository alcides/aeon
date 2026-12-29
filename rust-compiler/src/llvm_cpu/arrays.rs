//! CPU Array bridge. The source CPU pipeline stages ordinary lists, but
//! does not write their buffers back; only a distinct ManagedArray is
//! registered for same-object return. Rust's current Array is the ordinary
//! list representation. Keep this distinction, including the source's
//! last-Int result extent convention, without reading outside a buffer.
use super::*;
use std::cell::RefCell;

const MAX_ARRAY: usize = 100_000;
// Bound total temporary storage per invocation, including allocation
// headers and the reserved unique cell for each empty result. Never
// expose an allocator or raw pointers to Aeon source code.
pub(super) const MAX_ARENA: usize = 4 * (MAX_ARRAY + 1);

impl Scalar {
    pub(super) fn array_element(self) -> Option<Scalar> {
        match self {
            Self::ArrayI32 => Some(Self::I32),
            Self::ArrayF32 => Some(Self::F32),
            _ => None,
        }
    }
}

pub(super) fn element_type(mut ty: &Type) -> Result<Scalar, String> {
    for _ in 0..MAX_DEPTH {
        match &*ty.node {
            TypeNode::Refined { base, .. } => ty = base,
            TypeNode::Constructor { args, .. } if args.is_empty() => return Scalar::of(ty),
            _ => return Err("LLVM CPU Array requires a concrete scalar element".into()),
        }
    }
    Err("LLVM CPU Array element type depth limit".into())
}

#[derive(Clone, Copy, Debug)]
pub(super) enum ArrayOp {
    Get,
    Set,
    Reduce(Scalar),
    Count,
    Map(Scalar),
    Zip,
}

// Discover the exact linked identity and native operation body. Never
// treat an arbitrary same-spelling user function or a callback as an
// intrinsic. The checked source library uses polymorphic wrappers and
// (for get) an erased Copy evidence argument.
pub(super) fn linked_ops(core: &Term) -> HashMap<Name, ArrayOp> {
    let mut found = HashMap::new();
    let mut t = core;
    loop {
        match &*t.node {
            TermNode::Let { body, .. } => t = body,
            TermNode::Rec {
                var_name,
                var_value,
                body,
                ..
            } => {
                let pattern = match var_name.pretty() {
                    "Array_get" => Some((ArrayOp::Get, "arr[i]", &["_evidence", "arr", "i"][..])),
                    "Array_set" => Some((
                        ArrayOp::Set,
                        "(arr.__setitem__(i, x), arr)[1]",
                        &["arr", "i", "x"][..],
                    )),
                    "ArrayKernels_reduce_n_int" => Some((
                        ArrayOp::Reduce(Scalar::I32),
                        "functools.reduce(lambda acc, curr: f(acc)(curr), arr, z)",
                        &["f", "z", "arr", "n"][..],
                    )),
                    "ArrayKernels_reduce_n_float" => Some((
                        ArrayOp::Reduce(Scalar::F32),
                        "functools.reduce(lambda acc, curr: f(acc)(curr), arr, z)",
                        &["f", "z", "arr", "n"][..],
                    )),
                    "ArrayKernels_map_n_int" => Some((
                        ArrayOp::Map(Scalar::I32),
                        "list(map(f, arr))",
                        &["f", "arr", "n"][..],
                    )),
                    "ArrayKernels_map_n_float" => Some((
                        ArrayOp::Map(Scalar::F32),
                        "list(map(f, arr))",
                        &["f", "arr", "n"][..],
                    )),
                    "ArrayKernels_zipWith_n_int" => Some((
                        ArrayOp::Zip,
                        "[f(x)(y) for x, y in zip(xs, ys)]",
                        &["f", "xs", "ys", "n"][..],
                    )),
                    "ArrayKernels_count_n_int" => Some((
                        ArrayOp::Count,
                        "sum(1 for x in arr if f(x))",
                        &["f", "arr", "n"][..],
                    )),
                    _ => None,
                };
                if let Some((op, text, count)) = pattern
                    && native_body(var_value, text, count)
                {
                    found.insert(var_name.clone(), op);
                }
                t = body;
            }
            _ => break,
        }
    }
    found
}

fn native_body(mut t: &Term, expected: &str, params: &[&str]) -> bool {
    for param in params {
        let Ok(inner) = peel(t) else {
            return false;
        };
        let TermNode::Abstraction { var_name, body } = &*inner.node else {
            return false;
        };
        if *param != "_evidence" && var_name.pretty() != *param {
            return false;
        }
        t = body;
    }
    let Ok(t) = peel(t) else {
        return false;
    };
    let TermNode::Application { fun, arg } = &*t.node else {
        return false;
    };
    let Ok(fun) = peel(fun) else {
        return false;
    };
    let Ok(arg) = peel(arg) else {
        return false;
    };
    matches!(&*fun.node, TermNode::Var { name } if name.pretty() == "native" && name.id() == &BigInt::from(0))
        && matches!(&*arg.node, TermNode::Literal { literal: CoreValue::String(text), .. } if text == expected)
}

impl Emitter<'_> {
    pub(super) fn array_access(
        &mut self,
        op: ArrayOp,
        raw: &[&Term],
        env: &mut HashMap<Name, Value>,
        depth: usize,
    ) -> Result<Value, String> {
        if matches!(op, ArrayOp::Map(_) | ArrayOp::Zip) {
            return self.array_allocate(op, raw, env, depth);
        }
        if matches!(op, ArrayOp::Reduce(_) | ArrayOp::Count) {
            return self.array_reduce(op, raw, env, depth);
        }
        let args = match (op, raw.len()) {
            (ArrayOp::Get, 3) => {
                if !matches!(&*peel(raw[0])?.node, TermNode::Var { .. }) {
                    return Err("LLVM CPU Array get requires static Copy evidence".into());
                }
                &raw[1..]
            }
            (ArrayOp::Get, 2) | (ArrayOp::Set, 3) => raw,
            _ => return Err("LLVM CPU Array operation must be fully applied".into()),
        };
        let array = self.expr(args[0], env, depth + 1)?;
        let element = array
            .logical
            .array_element()
            .ok_or("LLVM CPU Array access requires concrete array")?;
        let idx = self.expr(args[1], env, depth + 1)?;
        if idx.logical != Scalar::I32 {
            return Err("LLVM CPU Array index must be Int".into());
        }
        // The source GEP uses the actual emitted index (which may be a
        // widened i64 arithmetic result). Never truncate an out-of-range
        // index back into the allocation before checking its true value.
        let idx = self.cast(idx, Scalar::I64)?;
        let data = self.reg(Scalar::Ptr, format!("extractvalue {}, 0", array.typed()));
        let len = self.reg(Scalar::I64, format!("extractvalue {}, 1", array.typed()));
        let updated = if matches!(op, ArrayOp::Set) {
            let v = self.expr(args[2], env, depth + 1)?;
            Some(self.cast(v, element)?)
        } else {
            None
        };
        // Unsigned comparison rejects negative signed indices. Only
        // actual staged length, not an asserted refinement, establishes
        // memory safety, and no GEP is emitted on the rejected branch.
        let in_bounds = self.op("icmp ult", &idx, &len, Scalar::Bool);
        let state = self.reg(Scalar::I64, "load i64, ptr %state, align 8");
        let ok = self.reg(Scalar::Bool, format!("icmp eq i64 {}, 0", state.text));
        let valid = self.op("and", &in_bounds, &ok, Scalar::Bool);
        let yes = self.label_name();
        let no = self.label_name();
        let join = self.label_name();
        self.cond(&valid, &yes, &no);
        self.start(yes);
        let ptr = self.reg(
            Scalar::Ptr,
            format!(
                "getelementptr {}, {}, {}",
                element.ir(),
                data.typed(),
                idx.typed()
            ),
        );
        let result = if let Some(v) = updated {
            self.line(format!("store {}, {}, align 4", v.typed(), ptr.typed()));
            array.clone()
        } else {
            self.reg(
                element,
                format!("load {}, {}, align 4", element.ir(), ptr.typed()),
            )
        };
        let from_good = self.block.clone();
        self.branch(&join);
        self.start(no);
        let err = self.reg(
            Scalar::I64,
            format!("select i1 {}, i64 4, i64 {}", ok.text, state.text),
        );
        self.line(format!("store {}, ptr %state, align 8", err.typed()));
        let from_bad = self.block.clone();
        self.branch(&join);
        self.start(join);
        // No optimization facts about memory contents are asserted.
        Ok(self.reg(
            result.logical,
            format!(
                "phi {} [ {}, %{from_good} ], [ {}, %{from_bad} ]",
                result.logical.ir(),
                result.text,
                result.logical.zero()
            ),
        ))
    }
    /// Allocating CPU map/zip. The caller owns an initialized, bounded
    /// arena for this invocation. Each result gets a private header and
    /// its own range, even when empty. Nested machine calls share state.
    fn array_allocate(
        &mut self,
        op: ArrayOp,
        raw: &[&Term],
        env: &mut HashMap<Name, Value>,
        depth: usize,
    ) -> Result<Value, String> {
        let (element, cb, inputs, n) = match (op, raw) {
            (ArrayOp::Map(element), [cb, arr, n]) => (element, *cb, vec![*arr], *n),
            (ArrayOp::Zip, [cb, xs, ys, n]) => (Scalar::I32, *cb, vec![*xs, *ys], *n),
            _ => return Err("LLVM CPU allocating Array arity".into()),
        };
        let TermNode::Var { name } = &*peel(cb)?.node else {
            return Err("LLVM CPU allocating Array requires selected scalar callback".into());
        };
        let cb_id = *self
            .functions
            .get(name)
            .ok_or("LLVM CPU allocating Array callback not selected")?;
        let sig = &self.defs[cb_id].sig;
        if sig.args != vec![element; inputs.len()] || sig.result != element {
            return Err("LLVM CPU allocating Array callback signature mismatch".into());
        }
        let mut arrays = Vec::new();
        for input in inputs {
            let arr = self.expr(input, env, depth + 1)?;
            if arr.logical.array_element() != Some(element) {
                return Err("LLVM CPU allocating Array element mismatch".into());
            }
            arrays.push(arr);
        }
        let array_type = arrays[0].logical;
        let n = self.expr(n, env, depth + 1)?;
        if n.logical != Scalar::I32 {
            return Err("LLVM CPU allocating Array count must be Int".into());
        }
        let limit = self.cast(n, Scalar::I64)?;
        let mut data = Vec::new();
        let mut valid = Value::new(Scalar::Bool, "true");
        for arr in arrays {
            data.push(self.reg(Scalar::Ptr, format!("extractvalue {}, 0", arr.typed())));
            let len = self.reg(Scalar::I64, format!("extractvalue {}, 1", arr.typed()));
            let within = self.op("icmp ule", &limit, &len, Scalar::Bool);
            valid = self.op("and", &valid, &within, Scalar::Bool);
        }
        let prior = self.reg(Scalar::I64, "load i64, ptr %state, align 8");
        let ok = self.reg(Scalar::Bool, format!("icmp eq i64 {}, 0", prior.text));
        let can_read = self.op("and", &valid, &ok, Scalar::Bool);
        let alloc = self.label_name();
        let invalid = self.label_name();
        let exhausted = self.label_name();
        let entry = self.label_name();
        let test = self.label_name();
        let body = self.label_name();
        let write = self.label_name();
        let end = self.label_name();
        let join = self.label_name();
        self.cond(&can_read, &alloc, &invalid);
        self.start(invalid.clone());
        let err = self.reg(
            Scalar::I64,
            format!("select i1 {}, i64 4, i64 {}", ok.text, prior.text),
        );
        self.line(format!("store {}, ptr %state, align 8", err.typed()));
        self.branch(&join);
        self.start(alloc);
        let ac = self.reg(Scalar::Ptr, "getelementptr i64, ptr %state, i64 3");
        let base = self.reg(Scalar::Ptr, format!("load ptr, {}, align 8", ac.typed()));
        let cp = self.reg(Scalar::Ptr, "getelementptr i64, ptr %state, i64 4");
        let cap = self.reg(Scalar::I64, format!("load i64, {}, align 8", cp.typed()));
        let up = self.reg(Scalar::Ptr, "getelementptr i64, ptr %state, i64 5");
        let used = self.reg(Scalar::I64, format!("load i64, {}, align 8", up.typed()));
        // limit is already bounded by the actual descriptor lengths. It
        // is at most MAX_ARRAY; reserve one cell even for empty arrays.
        let empty = self.reg(Scalar::Bool, format!("icmp eq i64 {}, 0", limit.text));
        let count = self.reg(
            Scalar::I64,
            format!("select i1 {}, i64 1, i64 {}", empty.text, limit.text),
        );
        let reserve = self.reg(Scalar::I64, format!("add {}, 1", count.typed()));
        let used_ok = self.op("icmp ule", &used, &cap, Scalar::Bool);
        let remaining = self.op("sub", &cap, &used, Scalar::I64);
        let fits = self.op("icmp ule", &reserve, &remaining, Scalar::Bool);
        let available = self.op("and", &used_ok, &fits, Scalar::Bool);
        self.cond(&available, &entry, &exhausted);
        self.start(exhausted.clone());
        self.line("store i64 3, ptr %state, align 8");
        self.branch(&join);
        self.start(entry.clone());
        let header = self.reg(
            Scalar::Ptr,
            format!("getelementptr i32, {}, {}", base.typed(), used.typed()),
        );
        let narrow = self.reg(Scalar::I32, format!("trunc {} to i32", limit.typed()));
        self.line(format!(
            "store {}, {}, align 4",
            narrow.typed(),
            header.typed()
        ));
        let output = self.reg(
            Scalar::Ptr,
            format!("getelementptr i32, {}, i64 1", header.typed()),
        );
        let next_used = self.op("add", &used, &reserve, Scalar::I64);
        self.line(format!(
            "store {}, {}, align 8",
            next_used.typed(),
            up.typed()
        ));
        self.branch(&test);
        self.start(test.clone());
        let next = format!("%idx_next_{write}");
        let index = self.reg(
            Scalar::I64,
            format!("phi i64 [ 0, %{entry} ], [ {next}, %{write} ]"),
        );
        let more = self.op("icmp ult", &index, &limit, Scalar::Bool);
        let now = self.reg(Scalar::I64, "load i64, ptr %state, align 8");
        let success = self.reg(Scalar::Bool, format!("icmp eq i64 {}, 0", now.text));
        let more = self.op("and", &more, &success, Scalar::Bool);
        self.cond(&more, &body, &end);
        self.start(body);
        let mut args = Vec::new();
        for ptr in data {
            let addr = self.reg(
                Scalar::Ptr,
                format!(
                    "getelementptr {}, {}, {}",
                    element.ir(),
                    ptr.typed(),
                    index.typed()
                ),
            );
            args.push(
                self.reg(
                    element,
                    format!("load {}, {}, align 4", element.ir(), addr.typed()),
                )
                .typed(),
            );
        }
        let mapped = self.reg(
            element,
            format!(
                "call {} @aeon_fn_{cb_id}(ptr %state, {})",
                element.ir(),
                args.join(", ")
            ),
        );
        let now = self.reg(Scalar::I64, "load i64, ptr %state, align 8");
        let success = self.reg(Scalar::Bool, format!("icmp eq i64 {}, 0", now.text));
        self.cond(&success, &write, &end);
        self.start(write);
        let addr = self.reg(
            Scalar::Ptr,
            format!(
                "getelementptr {}, {}, {}",
                element.ir(),
                output.typed(),
                index.typed()
            ),
        );
        self.line(format!(
            "store {}, {}, align 4",
            mapped.typed(),
            addr.typed()
        ));
        self.line(format!("{next} = add {}, 1", index.typed()));
        self.branch(&test);
        self.start(end.clone());
        let descriptor = self.reg(
            array_type,
            format!(
                "insertvalue {{ ptr, i64 }} zeroinitializer, {}, 0",
                output.typed()
            ),
        );
        let descriptor = self.reg(
            array_type,
            format!("insertvalue {}, {}, 1", descriptor.typed(), limit.typed()),
        );
        self.branch(&join);
        self.start(join);
        Ok(self.reg(array_type, format!("phi {{ ptr, i64 }} [ zeroinitializer, %{invalid} ], [ zeroinitializer, %{exhausted} ], [ {}, %{end} ]", descriptor.text)))
    }

    /// Real machine-code loops, with only statically selected scalar
    /// callbacks. Each callback uses the same invocation error/fuel/depth
    /// state as nested selected calls. No iterator/host callback substitute.
    fn array_reduce(
        &mut self,
        op: ArrayOp,
        raw: &[&Term],
        env: &mut HashMap<Name, Value>,
        depth: usize,
    ) -> Result<Value, String> {
        let (element, count) = match op {
            ArrayOp::Reduce(t) => (t, false),
            ArrayOp::Count => (Scalar::I32, true),
            _ => return Err("unsupported Array loop".into()),
        };
        let (cb, initial, array, n) = match (count, raw) {
            (false, [cb, z, arr, n]) => {
                let v = self.expr(z, env, depth + 1)?;
                (*cb, self.cast(v, element)?, *arr, *n)
            }
            (true, [cb, arr, n]) => (*cb, Value::new(Scalar::I32, "0"), *arr, *n),
            _ => return Err("LLVM CPU Array loop arity".into()),
        };
        let TermNode::Var { name } = &*peel(cb)?.node else {
            return Err("LLVM CPU Array loop requires a selected scalar callback".into());
        };
        let cb_id = *self
            .functions
            .get(name)
            .ok_or("LLVM CPU Array loop callback is not selected")?;
        let sig = &self.defs[cb_id].sig;
        let cb_result = if count { Scalar::Bool } else { element };
        let cb_args = if count {
            vec![element]
        } else {
            vec![element, element]
        };
        if sig.args != cb_args || sig.result != cb_result {
            return Err("LLVM CPU Array loop callback signature mismatch".into());
        }
        let arr = self.expr(array, env, depth + 1)?;
        if arr.logical.array_element() != Some(element) {
            return Err("LLVM CPU Array loop element type mismatch".into());
        }
        let n = self.expr(n, env, depth + 1)?;
        if n.logical != Scalar::I32 {
            return Err("LLVM CPU Array loop count must be Int".into());
        }
        let limit = self.cast(n, Scalar::I64)?;
        let data = self.reg(Scalar::Ptr, format!("extractvalue {}, 0", arr.typed()));
        let len = self.reg(Scalar::I64, format!("extractvalue {}, 1", arr.typed()));
        let valid_size = self.op("icmp ule", &limit, &len, Scalar::Bool);
        let state = self.reg(Scalar::I64, "load i64, ptr %state, align 8");
        let ok = self.reg(Scalar::Bool, format!("icmp eq i64 {}, 0", state.text));
        let valid = self.op("and", &valid_size, &ok, Scalar::Bool);
        let entry = self.label_name();
        let bad = self.label_name();
        let test = self.label_name();
        let body = self.label_name();
        let end = self.label_name();
        let join = self.label_name();
        self.cond(&valid, &entry, &bad);
        self.start(bad.clone());
        let err = self.reg(
            Scalar::I64,
            format!("select i1 {}, i64 4, i64 {}", ok.text, state.text),
        );
        self.line(format!("store {}, ptr %state, align 8", err.typed()));
        self.branch(&join);
        self.start(entry.clone());
        self.branch(&test);
        self.start(test.clone());
        let next_index = format!("%idx_next_{body}");
        let next_acc = format!("%acc_next_{body}");
        let index = self.reg(
            Scalar::I64,
            format!("phi i64 [ 0, %{entry} ], [ {next_index}, %{body} ]"),
        );
        let acc = self.reg(
            element,
            format!(
                "phi {} [ {}, %{entry} ], [ {next_acc}, %{body} ]",
                element.ir(),
                initial.text
            ),
        );
        let more = self.op("icmp ult", &index, &limit, Scalar::Bool);
        let now = self.reg(Scalar::I64, "load i64, ptr %state, align 8");
        let ok = self.reg(Scalar::Bool, format!("icmp eq i64 {}, 0", now.text));
        let more = self.op("and", &more, &ok, Scalar::Bool);
        self.cond(&more, &body, &end);
        self.start(body.clone());
        let ptr = self.reg(
            Scalar::Ptr,
            format!(
                "getelementptr {}, {}, {}",
                element.ir(),
                data.typed(),
                index.typed()
            ),
        );
        let item = self.reg(
            element,
            format!("load {}, {}, align 4", element.ir(), ptr.typed()),
        );
        let args = if count {
            item.typed()
        } else {
            format!("{}, {}", acc.typed(), item.typed())
        };
        let call = self.reg(
            cb_result,
            format!(
                "call {} @aeon_fn_{cb_id}(ptr %state, {args})",
                cb_result.ir()
            ),
        );
        if count {
            let one = self.reg(Scalar::I32, format!("zext {} to i32", call.typed()));
            self.line(format!("{next_acc} = add {}, {}", acc.typed(), one.text));
        } else {
            // Alias SSA result without floating-point arithmetic (including
            // signed zero/NaN). A select preserves the original exact bits.
            self.line(format!(
                "{next_acc} = select i1 true, {}, {}",
                call.typed(),
                call.typed()
            ));
        }
        self.line(format!("{next_index} = add {}, 1", index.typed()));
        self.branch(&test);
        self.start(end.clone());
        self.branch(&join);
        self.start(join);
        // Array loads and loop callback results do not prove refinements.
        Ok(self.reg(
            element,
            format!(
                "phi {} [ {}, %{bad} ], [ {}, %{end} ]",
                element.ir(),
                element.zero(),
                acc.text
            ),
        ))
    }
}

// Staging copies mirror ctypes ordinary-list staging. The allocation
// always has at least one reserved element even when logical length is
// zero, so separate empty buffers cannot share a dangling address.
pub(super) enum Buffer {
    Int(Vec<i32>),
    Float(Vec<f32>),
}
impl Buffer {
    pub(super) fn stage(v: &RuntimeValue, element: Scalar) -> Result<Self, RuntimeError> {
        let RuntimeValue::Array(items) = v else {
            return Err(RuntimeError::TypeError);
        };
        let items = items.borrow();
        if items.len() > MAX_ARRAY {
            return Err(RuntimeError::ResourceLimit);
        }
        match element {
            Scalar::I32 => {
                let mut data = Vec::with_capacity(items.len().max(1));
                for v in items.iter() {
                    data.push(slot(v, element)? as u32 as i32);
                }
                Ok(Self::Int(data))
            }
            Scalar::F32 => {
                let mut data = Vec::with_capacity(items.len().max(1));
                for v in items.iter() {
                    data.push(f32::from_bits(slot(v, element)? as u32));
                }
                Ok(Self::Float(data))
            }
            _ => Err(RuntimeError::TypeError),
        }
    }
    pub(super) fn slots(&mut self) -> [u64; 2] {
        match self {
            Self::Int(v) => [v.as_mut_ptr() as usize as u64, v.len() as u64],
            Self::Float(v) => [v.as_mut_ptr() as usize as u64, v.len() as u64],
        }
    }
    fn matches(&self, addr: u64, element: Scalar) -> bool {
        match self {
            Self::Int(v) => element == Scalar::I32 && addr == v.as_ptr() as usize as u64,
            Self::Float(v) => element == Scalar::F32 && addr == v.as_ptr() as usize as u64,
        }
    }
    fn copy(&self, n: usize) -> Result<Rc<RuntimeValue>, RuntimeError> {
        let elements = match self {
            Self::Int(v) => v
                .get(..n)
                .ok_or(RuntimeError::Index)?
                .iter()
                .map(|&x| Rc::new(RuntimeValue::Int(x.into())))
                .collect(),
            Self::Float(v) => v
                .get(..n)
                .ok_or(RuntimeError::Index)?
                .iter()
                .map(|&x| Rc::new(RuntimeValue::Float(f64::from(x))))
                .collect(),
        };
        Ok(Rc::new(RuntimeValue::Array(RefCell::new(elements))))
    }
}

pub(super) fn copy_result(
    output: [u64; 3],
    sig: &Signature,
    args: &[Rc<RuntimeValue>],
    buffers: &[Buffer],
    arena: &[u32],
) -> Result<Rc<RuntimeValue>, RuntimeError> {
    let [addr, length, used] = output;
    let logical = usize::try_from(length).map_err(|_| RuntimeError::Index)?;
    let elem = sig.result.array_element().ok_or(RuntimeError::TypeError)?;
    // Source _infer_result_size uses the last host Int (not narrowed to
    // i32), otherwise length of the first ordinary list. An oversized
    // inferred extent would read unowned storage in the source; fail
    // explicitly in the native bridge rather than replicate that UB.
    let mut extent = None;
    for (arg, ty) in args.iter().zip(&sig.args).rev() {
        if matches!(ty, Scalar::I32 | Scalar::I64) {
            match &**arg {
                RuntimeValue::Int(n) => {
                    extent = Some(usize::try_from(n).map_err(|_| RuntimeError::Index)?);
                    break;
                }
                RuntimeValue::Bool(b) => {
                    extent = Some(usize::from(*b));
                    break;
                }
                _ => {}
            }
        }
    }
    if extent.is_none() {
        extent = args.iter().find_map(|arg| {
            if let RuntimeValue::Array(v) = &**arg {
                Some(v.borrow().len())
            } else {
                None
            }
        });
    }
    let n = extent.ok_or(RuntimeError::TypeError)?;
    if n > logical {
        return Err(RuntimeError::Index);
    }
    if let Some(buffer) = buffers.iter().find(|b| b.matches(addr, elem)) {
        return buffer.copy(n);
    }
    let raw = arena_result(arena, addr, logical, used)?;
    let elements = raw[..n]
        .iter()
        .map(|&bits| {
            Rc::new(match elem {
                Scalar::I32 => RuntimeValue::Int((bits as i32).into()),
                Scalar::F32 => RuntimeValue::Float(f64::from(f32::from_bits(bits))),
                _ => unreachable!("checked Array element"),
            })
        })
        .collect();
    Ok(Rc::new(RuntimeValue::Array(RefCell::new(elements))))
}

// Validate against exact recorded allocation starts and lengths, never
// dereference machine-returned addresses. Use safe slices of Rust-owned
// storage. An interior address or mismatched descriptor is not a result.
fn arena_result(
    arena: &[u32],
    addr: u64,
    length: usize,
    used: u64,
) -> Result<&[u32], RuntimeError> {
    let bad =
        || RuntimeError::BackendRuntime("LLVM Array result is not an owned allocation".into());
    let used = usize::try_from(used).map_err(|_| bad())?;
    let arena = arena.get(..used).ok_or_else(bad)?;
    let mut i = 0;
    while i < arena.len() {
        let n = arena[i] as usize;
        if n > MAX_ARRAY {
            return Err(bad());
        }
        let start = i + 1;
        let next = start.checked_add(n.max(1)).ok_or_else(bad)?;
        if next > arena.len() {
            return Err(bad());
        }
        if arena[start..].as_ptr() as usize as u64 == addr {
            if n != length {
                return Err(bad());
            }
            return Ok(&arena[start..start + n]);
        }
        i = next;
    }
    Err(bad())
}

#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
mod tests {
    use super::*;
    use crate::ast::{DecimalInt, default_location};

    fn var(n: &Name) -> Term {
        Term::new(TermNode::Var { name: n.clone() }, default_location())
    }
    fn int(n: i64) -> Term {
        Term::new(
            TermNode::Literal {
                literal: CoreValue::Int(DecimalInt(n.into())),
                ty: Type::builtin("Int"),
            },
            default_location(),
        )
    }
    fn app(name: &Name, args: Vec<Term>) -> Term {
        args.into_iter().fold(var(name), |fun, arg| {
            Term::new(TermNode::Application { fun, arg }, default_location())
        })
    }
    fn def(
        name: &str,
        id: u32,
        params: Vec<Name>,
        args: Vec<Scalar>,
        result: Scalar,
        body: Term,
    ) -> Definition {
        Definition {
            name: Name::new(name, id),
            sig: Signature { args, result },
            params,
            body,
            facts: vec![],
            result_fact: None,
        }
    }
    fn machine(defs: Vec<Definition>, ops: &HashMap<Name, ArrayOp>) -> Option<CpuProgram> {
        let ir = module_ir_with_arrays(&defs, ops).unwrap();
        let sizes = defs.iter().map(|d| d.sig.slot_count()).collect::<Vec<_>>();
        let engine = match engine::Engine::compile(&ir, &sizes) {
            Ok(jit) => jit,
            Err(e)
                if std::env::var_os("AEON_REQUIRE_LLVM").is_none()
                    && e.contains("shared library not found") =>
            {
                eprintln!("optional LLVM19 runtime unavailable: {e}");
                return None;
            }
            Err(e) => panic!("actual array LLVM JIT: {e}"),
        };
        Some(CpuProgram {
            engine,
            signatures: defs.iter().map(|d| d.sig.clone()).collect(),
            names: defs.into_iter().map(|d| d.name).collect(),
            ir,
        })
    }
    fn host_int(n: i64) -> Rc<RuntimeValue> {
        Rc::new(RuntimeValue::Int(n.into()))
    }
    fn array(xs: &[i64]) -> Rc<RuntimeValue> {
        Rc::new(RuntimeValue::Array(RefCell::new(
            xs.iter().map(|&x| host_int(x)).collect(),
        )))
    }
    fn values(v: &RuntimeValue) -> Vec<i64> {
        let RuntimeValue::Array(xs) = v else {
            panic!("Array expected")
        };
        xs.borrow()
            .iter()
            .map(|x| {
                let RuntimeValue::Int(n) = &**x else {
                    panic!("Int expected")
                };
                i64::try_from(n).unwrap()
            })
            .collect()
    }

    #[test]
    fn actual_array_bridge_bounds_copy_identity_and_nested_store() {
        let arr = Name::new("arr", 1);
        let i = Name::new("i", 2);
        let set = Name::new("Array_set", 3);
        let get = Name::new("Array_get", 4);
        let ops = HashMap::from([(set.clone(), ArrayOp::Set), (get.clone(), ArrayOp::Get)]);
        let writer = def(
            "write",
            5,
            vec![arr.clone()],
            vec![Scalar::ArrayI32],
            Scalar::ArrayI32,
            app(&set, vec![var(&arr), int(1), int(42)]),
        );
        let read = def(
            "read",
            6,
            vec![arr.clone(), i.clone()],
            vec![Scalar::ArrayI32, Scalar::I32],
            Scalar::I32,
            app(&get, vec![var(&arr), var(&i)]),
        );
        let id = def(
            "identity",
            7,
            vec![arr.clone()],
            vec![Scalar::ArrayI32],
            Scalar::ArrayI32,
            var(&arr),
        );
        let nested = def(
            "nested",
            8,
            vec![arr.clone()],
            vec![Scalar::ArrayI32],
            Scalar::I32,
            app(&get, vec![app(&writer.name, vec![var(&arr)]), int(1)]),
        );
        let prefix = def(
            "prefix",
            9,
            vec![arr.clone(), i.clone()],
            vec![Scalar::ArrayI32, Scalar::I32],
            Scalar::ArrayI32,
            var(&arr),
        );
        let wide = def(
            "read_wide",
            10,
            vec![arr.clone(), i.clone()],
            vec![Scalar::ArrayI32, Scalar::I32],
            Scalar::I32,
            app(
                &get,
                vec![var(&arr), app(&Name::new("*", 0), vec![var(&i), var(&i)])],
            ),
        );
        let Some(program) = machine(vec![writer, read, id, nested, prefix, wide], &ops) else {
            return;
        };
        assert!(program.ir().contains("getelementptr i32"));
        assert!(program.ir().contains("store i32"));
        assert!(program.ir().contains("extractvalue { ptr, i64 }"));

        let original = array(&[1, 2, 3]);
        let result = program.invoke(0, std::slice::from_ref(&original)).unwrap();
        assert_eq!(values(&result), [1, 42, 3]);
        assert_eq!(values(&original), [1, 2, 3]);
        assert!(!Rc::ptr_eq(&original, &result));
        assert_eq!(
            slot(
                &program.invoke(1, &[result.clone(), host_int(1)]).unwrap(),
                Scalar::I32
            )
            .unwrap(),
            42
        );
        assert_eq!(
            slot(
                &program.invoke(3, std::slice::from_ref(&original)).unwrap(),
                Scalar::I32
            )
            .unwrap(),
            42
        );
        // Plain Python lists are not registered for ManagedArray identity,
        // even for an unchanged input or a zero-length input.
        let empty = array(&[]);
        let copied = program.invoke(2, std::slice::from_ref(&empty)).unwrap();
        assert!(!Rc::ptr_eq(&empty, &copied));
        assert!(values(&copied).is_empty());
        assert_eq!(
            values(&program.invoke(4, &[original.clone(), host_int(2)]).unwrap()),
            [1, 2]
        );
        for idx in [-1, 3, 100000] {
            assert!(matches!(
                program.invoke(1, &[original.clone(), host_int(idx)]),
                Err(RuntimeError::Index)
            ));
        }
        assert!(matches!(
            program.invoke(0, std::slice::from_ref(&empty)),
            Err(RuntimeError::Index)
        ));
        assert!(matches!(
            program.invoke(4, &[original.clone(), host_int(4)]),
            Err(RuntimeError::Index)
        ));
        assert!(matches!(
            program.invoke(4, &[original.clone(), host_int(-1)]),
            Err(RuntimeError::Index)
        ));
        assert!(matches!(
            program.invoke(2, &[array(&vec![0; MAX_ARRAY + 1])]),
            Err(RuntimeError::ResourceLimit)
        ));
        assert_eq!(values(&original), [1, 2, 3]);
        assert!(matches!(
            program.invoke(5, &[original.clone(), host_int(65536)]),
            Err(RuntimeError::Index)
        ));
        assert_eq!(
            slot(
                &program.invoke(5, &[original.clone(), host_int(1)]).unwrap(),
                Scalar::I32
            )
            .unwrap(),
            2
        );
        assert_eq!(program.calls(), 13);
    }

    #[test]
    fn real_array_loop_guards_length_and_failed_callback() {
        let arr = Name::new("arr", 1);
        let n = Name::new("n", 2);
        let x = Name::new("x", 3);
        let y = Name::new("y", 4);
        let reduce = Name::new("ArrayKernels_reduce_n_int", 5);
        let count = Name::new("ArrayKernels_count_n_int", 6);
        let ops = HashMap::from([
            (reduce.clone(), ArrayOp::Reduce(Scalar::I32)),
            (count.clone(), ArrayOp::Count),
        ]);
        let callback = def(
            "subtract",
            7,
            vec![x.clone(), y.clone()],
            vec![Scalar::I32, Scalar::I32],
            Scalar::I32,
            app(&Name::new("-", 0), vec![var(&x), var(&y)]),
        );
        let div = def(
            "divide",
            8,
            vec![x.clone(), y.clone()],
            vec![Scalar::I32, Scalar::I32],
            Scalar::I32,
            app(&Name::new("/", 0), vec![var(&x), var(&y)]),
        );
        let pred = def(
            "positive",
            9,
            vec![x.clone()],
            vec![Scalar::I32],
            Scalar::Bool,
            app(&Name::new(">", 0), vec![var(&x), int(0)]),
        );
        let reduce_fn = |cb: &Definition, id| {
            def(
                "fold",
                id,
                vec![arr.clone(), n.clone()],
                vec![Scalar::ArrayI32, Scalar::I32],
                Scalar::I32,
                app(&reduce, vec![var(&cb.name), int(100), var(&arr), var(&n)]),
            )
        };
        let fold = reduce_fn(&callback, 10);
        let fail = reduce_fn(&div, 11);
        let count_fn = def(
            "count",
            12,
            vec![arr.clone(), n.clone()],
            vec![Scalar::ArrayI32, Scalar::I32],
            Scalar::I32,
            app(&count, vec![var(&pred.name), var(&arr), var(&n)]),
        );
        let Some(program) = machine(vec![callback, div, pred, fold, fail, count_fn], &ops) else {
            return;
        };
        let xs = array(&[1, 2, 0, -1]);
        let run = |idx, n| program.invoke(idx, &[xs.clone(), host_int(n)]);
        assert_eq!(slot(&run(3, 4).unwrap(), Scalar::I32).unwrap(), 98);
        assert_eq!(slot(&run(3, 0).unwrap(), Scalar::I32).unwrap(), 100);
        assert_eq!(slot(&run(5, 4).unwrap(), Scalar::I32).unwrap(), 2);
        assert_eq!(slot(&run(5, 0).unwrap(), Scalar::I32).unwrap(), 0);
        assert!(matches!(run(3, -1), Err(RuntimeError::Index)));
        assert!(matches!(run(5, 5), Err(RuntimeError::Index)));
        assert!(matches!(run(4, 4), Err(RuntimeError::ZeroDivision)));
        assert_eq!(values(&xs), [1, 2, 0, -1]);
        assert_eq!(program.calls(), 7);
    }

    #[test]
    fn actual_allocating_map_zip_return_distinct_buffers_and_compose() {
        let arr = Name::new("arr", 1);
        let ys = Name::new("ys", 2);
        let n = Name::new("n", 3);
        let x = Name::new("x", 4);
        let y = Name::new("y", 5);
        let map = Name::new("map", 6);
        let zip = Name::new("zip", 7);
        let set = Name::new("set", 8);
        let ops = HashMap::from([
            (map.clone(), ArrayOp::Map(Scalar::I32)),
            (zip.clone(), ArrayOp::Zip),
            (set.clone(), ArrayOp::Set),
        ]);
        let inc = def(
            "inc",
            9,
            vec![x.clone()],
            vec![Scalar::I32],
            Scalar::I32,
            app(&Name::new("+", 0), vec![var(&x), int(1)]),
        );
        let sub = def(
            "sub",
            10,
            vec![x.clone(), y.clone()],
            vec![Scalar::I32, Scalar::I32],
            Scalar::I32,
            app(&Name::new("-", 0), vec![var(&x), var(&y)]),
        );
        let div = def(
            "div",
            11,
            vec![x.clone()],
            vec![Scalar::I32],
            Scalar::I32,
            app(&Name::new("/", 0), vec![int(10), var(&x)]),
        );
        let m = |cb: &Definition, input: Term| app(&map, vec![var(&cb.name), input, var(&n)]);
        let mapped = def(
            "mapped",
            12,
            vec![arr.clone(), n.clone()],
            vec![Scalar::ArrayI32, Scalar::I32],
            Scalar::ArrayI32,
            m(&inc, var(&arr)),
        );
        let twice = def(
            "twice",
            13,
            vec![arr.clone(), n.clone()],
            vec![Scalar::ArrayI32, Scalar::I32],
            Scalar::ArrayI32,
            app(&mapped.name, vec![m(&inc, var(&arr)), var(&n)]),
        );
        let zipped = def(
            "zipped",
            14,
            vec![arr.clone(), ys.clone(), n.clone()],
            vec![Scalar::ArrayI32, Scalar::ArrayI32, Scalar::I32],
            Scalar::ArrayI32,
            app(
                &zip,
                vec![var(&sub.name), m(&inc, var(&arr)), var(&ys), var(&n)],
            ),
        );
        let failed = def(
            "failed",
            15,
            vec![arr.clone(), n.clone()],
            vec![Scalar::ArrayI32, Scalar::I32],
            Scalar::ArrayI32,
            m(&div, var(&arr)),
        );
        let changed = def(
            "changed",
            16,
            vec![arr.clone(), n.clone()],
            vec![Scalar::ArrayI32, Scalar::I32],
            Scalar::ArrayI32,
            app(&set, vec![m(&inc, var(&arr)), int(1), int(77)]),
        );
        let Some(program) = machine(
            vec![inc, sub, div, mapped, twice, zipped, failed, changed],
            &ops,
        ) else {
            return;
        };
        let xs = array(&[1, 0, 3]);
        let run = |idx, n| program.invoke(idx, &[xs.clone(), host_int(n)]);
        assert_eq!(values(&run(3, 3).unwrap()), [2, 1, 4]);
        assert_eq!(values(&run(4, 3).unwrap()), [3, 2, 5]);
        assert_eq!(values(&run(7, 3).unwrap()), [2, 77, 4]);
        let ys = array(&[10, 20, 30]);
        assert_eq!(
            values(
                &program
                    .invoke(5, &[xs.clone(), ys.clone(), host_int(3)])
                    .unwrap()
            ),
            [-8, -19, -26]
        );
        assert_eq!(values(&xs), [1, 0, 3]);
        assert_eq!(values(&ys), [10, 20, 30]);
        assert!(matches!(run(6, 3), Err(RuntimeError::ZeroDivision)));
        assert!(matches!(run(3, -1), Err(RuntimeError::Index)));
        assert!(matches!(run(3, 4), Err(RuntimeError::Index)));
        assert!(matches!(
            program.invoke(5, &[xs.clone(), array(&[1]), host_int(3)]),
            Err(RuntimeError::Index)
        ));
        let empty = array(&[]);
        let result = program.invoke(4, &[empty.clone(), host_int(0)]).unwrap();
        assert!(values(&result).is_empty());
        assert!(!Rc::ptr_eq(&empty, &result));
        assert_eq!(values(&run(3, 2).unwrap()), [2, 1]);

        // Force actual JIT exhaustion with a deliberately tiny valid
        // arena, without a huge test allocation or an unsafe source call.
        let mut staged = Buffer::stage(&xs, Scalar::I32).unwrap();
        let [ptr, len] = staged.slots();
        let mut arena = [0u32; 7];
        // SAFETY: staged live buffer and exclusive arena remain valid
        // for the complete invocation. Two 3-element maps need 8 slots.
        let (status, _) = unsafe { program.engine.call(4, &[ptr, len, 3], &mut arena) }.unwrap();
        assert_eq!(status, 3);
        assert_eq!(staged.copy(3).map(|v| values(&v)).unwrap(), [1, 0, 3]);
        let mut arena = [0u32; 8];
        // SAFETY: same staging contract; this arena fits exactly.
        let (status, out) = unsafe { program.engine.call(4, &[ptr, len, 3], &mut arena) }.unwrap();
        assert_eq!(status, 0);
        assert_eq!(out[2], 8);
        assert_eq!(arena_result(&arena, out[0], 3, out[2]).unwrap(), &[3, 2, 5]);
    }

    #[test]
    fn arena_result_is_exact_owned_start_not_arbitrary_pointer() {
        let arena = [0u32, 0, 3, 11, 12, 13];
        let first = arena[1..].as_ptr() as usize as u64;
        let second = arena[3..].as_ptr() as usize as u64;
        assert_ne!(first, second);
        assert!(arena_result(&arena, first, 0, 6).unwrap().is_empty());
        assert_eq!(arena_result(&arena, second, 3, 6).unwrap(), &[11, 12, 13]);
        for (addr, len, used) in [
            (0, 3, 6),
            (second + 4, 2, 6),
            (second, 2, 6),
            (second, 3, 5),
            (second, 3, 7),
        ] {
            assert!(arena_result(&arena, addr, len, used).is_err());
        }
    }

    #[test]
    fn arbitrary_same_spelling_does_not_establish_intrinsic_identity() {
        let arr = Name::new("arr", 1);
        let name = Name::new("Array_set", 99);
        let d = def(
            "write",
            10,
            vec![arr.clone()],
            vec![Scalar::ArrayI32],
            Scalar::ArrayI32,
            app(&name, vec![var(&arr), int(0), int(1)]),
        );
        assert!(
            module_ir_with_arrays(
                &[d],
                &HashMap::from([(Name::new("Array_set", 3), ArrayOp::Set)])
            )
            .is_err()
        );
    }
}
