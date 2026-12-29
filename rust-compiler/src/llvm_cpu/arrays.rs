//! CPU Array bridge. The source CPU pipeline stages ordinary lists, but
//! does not normally write their buffers back; distinct ManagedArray
//! and the direct selected filter launch have same-object return rules.
//! Rust's current Array is the ordinary list representation. Preserve the
//! source last-Int extent convention outside direct owning filters.
use super::*;
use std::cell::RefCell;

const MAX_ARRAY: usize = 100_000;
// Bound total temporary storage per invocation, including allocation
// headers and the reserved unique cell for each empty result. Never
// expose an allocator or raw pointers to Aeon source code.
pub(super) const MAX_ARENA: usize = 4 * (MAX_ARRAY + 2);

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
    Filter(Scalar),
    Zip,
    ND(ndarrays::Op),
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
                    "ArrayKernels_filter_n_int" => Some((
                        ArrayOp::Filter(Scalar::I32),
                        "list(filter(f, arr[:n]))",
                        &["f", "arr", "n"][..],
                    )),
                    "ArrayKernels_filter_n_float" => Some((
                        ArrayOp::Filter(Scalar::F32),
                        "list(filter(f, arr[:n]))",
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
                    name => ndarrays::pattern(name)
                        .map(|(op, text, params)| (ArrayOp::ND(op), text, params)),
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

#[derive(Clone, Debug)]
pub(super) enum FilterCount {
    Arg(usize),
    Literal(BigInt),
    Elements,
}

#[derive(Clone, Debug)]
pub(super) struct FilterLaunch {
    array_index: usize,
    count: FilterCount,
}

impl FilterLaunch {
    /// Source wrapper selection is structural: a direct filter whose
    /// vector is a parameter and whose count is a parameter or literal
    /// (ordinary Array), or the actual descriptor extent (NDArray).
    /// Nested calls use the ordinary machine body, never the selected
    /// owning host wrapper (allocating Array or descriptor compaction).
    pub(super) fn select(def: &Definition, ops: &HashMap<Name, ArrayOp>) -> Option<Self> {
        let mut root = peel(&def.body).ok()?;
        let mut raw = Vec::new();
        while let TermNode::Application { fun, arg } = &*root.node {
            raw.push(arg);
            if raw.len() > 3 {
                return None;
            }
            root = peel(fun).ok()?;
        }
        let TermNode::Var { name } = &*root.node else {
            return None;
        };
        let op = ops.get(name)?;
        if matches!(op, ArrayOp::ND(ndarrays::Op::Filter)) {
            // The core spine is reversed; Copy evidence, when present,
            // follows the array in this representation.
            let arr = match raw.as_slice() {
                [_, arr] | [_, arr, _] => arr,
                _ => return None,
            };
            let TermNode::Var { name } = &*peel(arr).ok()?.node else {
                return None;
            };
            let array_index = def.params.iter().position(|p| p == name)?;
            let Scalar::NDArray(element, _) = def.sig.args[array_index] else {
                return None;
            };
            if def.sig.result != Scalar::NDArray(element, 1) {
                return None;
            }
            return Some(Self {
                array_index,
                count: FilterCount::Elements,
            });
        }
        let ArrayOp::Filter(element) = op else {
            return None;
        };
        let [n, arr, _cb] = raw.as_slice() else {
            return None;
        };
        let TermNode::Var { name } = &*peel(arr).ok()?.node else {
            return None;
        };
        let array_index = def.params.iter().position(|p| p == name)?;
        if def.sig.args[array_index].array_element() != Some(*element)
            || def.sig.result != def.sig.args[array_index]
        {
            return None;
        }
        let count = match &*peel(n).ok()?.node {
            TermNode::Var { name } => {
                let i = def.params.iter().position(|p| p == name)?;
                if def.sig.args[i] != Scalar::I32 {
                    return None;
                }
                FilterCount::Arg(i)
            }
            TermNode::Literal {
                literal: CoreValue::Int(n),
                ..
            } => FilterCount::Literal(n.0.clone()),
            _ => return None,
        };
        Some(Self { array_index, count })
    }

    pub(super) fn requested(&self, args: &[Rc<RuntimeValue>]) -> Result<usize, RuntimeError> {
        if matches!(self.count, FilterCount::Elements) {
            let RuntimeValue::NDArray(a) = &*args[self.array_index] else {
                return Err(RuntimeError::FilterLength);
            };
            let (_, count) = crate::runtime::ndarray_shape_info(&a.machine_shape()?)?;
            return Ok(count);
        }
        let items = args[self.array_index]
            .array_cells()
            .ok_or(RuntimeError::TypeError)?;
        // Use the original host Int before machine-width narrowing; Bool
        // is not an Int for the source FilterLaunch.count boundary.
        let n = match &self.count {
            FilterCount::Arg(i) => match &*args[*i] {
                RuntimeValue::Int(n) => n,
                _ => return Err(RuntimeError::FilterLength),
            },
            FilterCount::Literal(n) => n,
            FilterCount::Elements => unreachable!("NDArray handled above"),
        };
        let n = usize::try_from(n).map_err(|_| RuntimeError::FilterLength)?;
        if n > items.borrow().len().min(i32::MAX as usize) {
            return Err(RuntimeError::FilterLength);
        }
        Ok(n)
    }

    pub(super) fn finish(
        &self,
        output: [u64; 3],
        requested: usize,
        sig: &Signature,
        args: &[Rc<RuntimeValue>],
        buffers: &[Buffer],
        descriptors: &mut [ndarrays::Staged],
    ) -> Result<Rc<RuntimeValue>, RuntimeError> {
        if matches!(self.count, FilterCount::Elements) {
            let Scalar::NDArray(element, 1) = sig.result else {
                return Err(RuntimeError::TypeError);
            };
            let staged_index = sig.args[..self.array_index]
                .iter()
                .filter(|t| matches!(t, Scalar::NDArray(..)))
                .count();
            let descriptor = &descriptors[staged_index];
            let count = usize::try_from(output[1]).map_err(|_| RuntimeError::FilterLength)?;
            if !descriptor.matches(output[0], element) || count > requested {
                return Err(RuntimeError::BackendRuntime(
                    "LLVM NDArray filter result must be the selected input with a bounded count"
                        .into(),
                ));
            }
            writeback_managed(sig, args, buffers)?;
            for descriptor in descriptors {
                descriptor.writeback()?;
            }
            let owner = &args[self.array_index];
            let RuntimeValue::NDArray(a) = &**owner else {
                return Err(RuntimeError::TypeError);
            };
            a.machine_finish_filter(count)?;
            return Ok(owner.clone());
        }
        let elem = sig.result.array_element().ok_or(RuntimeError::TypeError)?;
        let staged_index = sig.args[..self.array_index]
            .iter()
            .filter(|t| t.array_element().is_some())
            .count();
        let buffer = &buffers[staged_index];
        let bad = || {
            RuntimeError::BackendRuntime(
                "LLVM filter result must be the selected input with a bounded count".into(),
            )
        };
        let count = usize::try_from(output[1]).map_err(|_| bad())?;
        // Do not accept another live staged pointer or count measured
        // against total capacity instead of the original requested prefix.
        if !buffer.matches(output[0], elem) || count > requested {
            return Err(bad());
        }
        writeback_managed(sig, args, buffers)?;
        for descriptor in descriptors {
            descriptor.writeback()?;
        }
        let owner = &args[self.array_index];
        if let RuntimeValue::ManagedArray(target) = &**owner {
            target.truncate_filter(count)?;
        } else {
            let target = owner.array_cells().ok_or(RuntimeError::TypeError)?;
            target.replace(buffer.values(count)?);
        }
        Ok(owner.clone())
    }
}

/// Small independently characterized host ArrayPlan subset: a direct
/// filter arm and an existing Array parameter arm, selected by a Bool
/// parameter. The untouched arm performs no machine call. The filter
/// arm gets its own owning entry. Internal machine calls still use the
/// ordinary compiled conditional, not a host dispatch.
#[derive(Clone, Debug)]
pub(super) struct FilterEntry {
    pub(super) launch: FilterLaunch,
    pub(super) body: Term,
    // condition parameter, Bool value selecting filter, untouched owner.
    bypass: Option<(usize, bool, usize)>,
}

impl FilterEntry {
    pub(super) fn select(def: &Definition, ops: &HashMap<Name, ArrayOp>) -> Option<Self> {
        if let Some(launch) = FilterLaunch::select(def, ops) {
            return Some(Self {
                launch,
                body: def.body.clone(),
                bypass: None,
            });
        }
        let TermNode::If {
            cond,
            then,
            otherwise,
        } = &*peel(&def.body).ok()?.node
        else {
            return None;
        };
        let TermNode::Var { name } = &*peel(cond).ok()?.node else {
            return None;
        };
        let condition = def.params.iter().position(|p| p == name)?;
        if def.sig.args[condition] != Scalar::Bool {
            return None;
        }
        for (filter_when, branch, unchanged) in [(true, then, otherwise), (false, otherwise, then)]
        {
            let Ok(unchanged) = peel(unchanged) else {
                continue;
            };
            let TermNode::Var { name } = &*unchanged.node else {
                continue;
            };
            let Some(owner) = def.params.iter().position(|p| p == name) else {
                continue;
            };
            if def.sig.args[owner] != def.sig.result || def.sig.result.array_element().is_none() {
                continue;
            }
            let mut selected = def.clone();
            selected.body = branch.clone();
            if let Some(launch) = FilterLaunch::select(&selected, ops) {
                return Some(Self {
                    launch,
                    body: selected.body,
                    bypass: Some((condition, filter_when, owner)),
                });
            }
        }
        None
    }

    pub(super) fn untouched(
        &self,
        args: &[Rc<RuntimeValue>],
    ) -> Result<Option<Rc<RuntimeValue>>, RuntimeError> {
        let Some((condition, filter_when, owner)) = self.bypass else {
            return Ok(None);
        };
        let selected = slot(&args[condition], Scalar::Bool)? != 0;
        if selected == filter_when {
            return Ok(None);
        }
        if args[owner].array_cells().is_none() {
            return Err(RuntimeError::TypeError);
        }
        Ok(Some(args[owner].clone()))
    }
}

impl Emitter<'_> {
    pub(super) fn array_access(
        &mut self,
        op: ArrayOp,
        raw: &[&Term],
        env: &mut HashMap<Name, Value>,
        depth: usize,
    ) -> Result<Value, String> {
        if let ArrayOp::ND(op) = op {
            return self.ndarray_access(op, raw, env, depth);
        }
        if matches!(op, ArrayOp::Map(_) | ArrayOp::Zip | ArrayOp::Filter(_)) {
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
    /// CPU map/zip and filter. The caller owns an initialized, bounded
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
            (ArrayOp::Map(element) | ArrayOp::Filter(element), [cb, arr, n]) => {
                (element, *cb, vec![*arr], *n)
            }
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
        let filter = matches!(op, ArrayOp::Filter(_));
        let direct = filter && self.direct_filter;
        let cb_result = if filter { Scalar::Bool } else { element };
        if sig.args != vec![element; inputs.len()] || sig.result != cb_result {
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
        let (output, logical_header) = if direct {
            // Selected owning entry compacts the same staged input; all
            // reads still use original requested prefix, all writes use
            // selected index <= current read index.
            let output = data[0].clone();
            self.branch(&entry);
            self.start(entry.clone());
            (output, None)
        } else {
            let ac = self.reg(Scalar::Ptr, "getelementptr i64, ptr %state, i64 3");
            let base = self.reg(Scalar::Ptr, format!("load ptr, {}, align 8", ac.typed()));
            let cp = self.reg(Scalar::Ptr, "getelementptr i64, ptr %state, i64 4");
            let cap = self.reg(Scalar::I64, format!("load i64, {}, align 8", cp.typed()));
            let up = self.reg(Scalar::Ptr, "getelementptr i64, ptr %state, i64 5");
            let used = self.reg(Scalar::I64, format!("load i64, {}, align 8", up.typed()));
            // The input count is at most MAX_ARRAY. Reserve two header
            // cells (capacity and initialized logical length) plus at
            // least one distinct result cell, even for empty arrays.
            let empty = self.reg(Scalar::Bool, format!("icmp eq i64 {}, 0", limit.text));
            let count = self.reg(
                Scalar::I64,
                format!("select i1 {}, i64 1, i64 {}", empty.text, limit.text),
            );
            let reserve = self.reg(Scalar::I64, format!("add {}, 2", count.typed()));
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
            let logical = self.reg(
                Scalar::Ptr,
                format!("getelementptr i32, {}, i64 1", header.typed()),
            );
            self.line(format!("store i32 0, {}, align 4", logical.typed()));
            let output = self.reg(
                Scalar::Ptr,
                format!("getelementptr i32, {}, i64 2", header.typed()),
            );
            let next_used = self.op("add", &used, &reserve, Scalar::I64);
            self.line(format!(
                "store {}, {}, align 8",
                next_used.typed(),
                up.typed()
            ));
            (output, Some(logical))
        };
        let dispatch = self.label_name();
        let advance = self.label_name();
        self.branch(&test);
        self.start(test.clone());
        let next = format!("%idx_next_{advance}");
        let index = self.reg(
            Scalar::I64,
            format!("phi i64 [ 0, %{entry} ], [ {next}, %{advance} ]"),
        );
        let selected_next = format!("%selected_next_{advance}");
        let selected = if filter {
            self.reg(
                Scalar::I64,
                format!("phi i64 [ 0, %{entry} ], [ {selected_next}, %{advance} ]"),
            )
        } else {
            index.clone()
        };
        let more = self.op("icmp ult", &index, &limit, Scalar::Bool);
        let now = self.reg(Scalar::I64, "load i64, ptr %state, align 8");
        let success = self.reg(Scalar::Bool, format!("icmp eq i64 {}, 0", now.text));
        let more = self.op("and", &more, &success, Scalar::Bool);
        self.cond(&more, &body, &end);
        self.start(body);
        let mut args = Vec::new();
        let mut input = None;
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
            let item = self.reg(
                element,
                format!("load {}, {}, align 4", element.ir(), addr.typed()),
            );
            args.push(item.typed());
            input = Some(item);
        }
        let result = self.reg(
            cb_result,
            format!(
                "call {} @aeon_fn_{cb_id}(ptr %state, {})",
                cb_result.ir(),
                args.join(", ")
            ),
        );
        let now = self.reg(Scalar::I64, "load i64, ptr %state, align 8");
        let success = self.reg(Scalar::Bool, format!("icmp eq i64 {}, 0", now.text));
        self.cond(&success, &dispatch, &end);
        self.start(dispatch);
        if filter {
            self.cond(&result, &write, &advance);
        } else {
            self.branch(&write);
        }
        self.start(write);
        let addr = self.reg(
            Scalar::Ptr,
            format!(
                "getelementptr {}, {}, {}",
                element.ir(),
                output.typed(),
                selected.typed()
            ),
        );
        let stored = if filter {
            input.ok_or("filter input missing")?
        } else {
            result.clone()
        };
        self.line(format!(
            "store {}, {}, align 4",
            stored.typed(),
            addr.typed()
        ));
        self.branch(&advance);
        self.start(advance);
        if filter {
            let keep = self.reg(Scalar::I64, format!("zext {} to i64", result.typed()));
            self.line(format!(
                "{selected_next} = add {}, {}",
                selected.typed(),
                keep.text
            ));
        }
        self.line(format!("{next} = add {}, 1", index.typed()));
        self.branch(&test);
        self.start(end.clone());
        let logical = if filter { selected } else { limit };
        if let Some(header) = logical_header {
            let narrow = self.reg(Scalar::I32, format!("trunc {} to i32", logical.typed()));
            self.line(format!(
                "store {}, {}, align 4",
                narrow.typed(),
                header.typed()
            ));
        }
        let descriptor = self.reg(
            array_type,
            format!(
                "insertvalue {{ ptr, i64 }} zeroinitializer, {}, 0",
                output.typed()
            ),
        );
        let descriptor = self.reg(
            array_type,
            format!("insertvalue {}, {}, 1", descriptor.typed(), logical.typed()),
        );
        self.branch(&join);
        self.start(join);
        let exhausted_phi = if direct {
            String::new()
        } else {
            format!(", [ zeroinitializer, %{exhausted} ]")
        };
        Ok(self.reg(
            array_type,
            format!(
                "phi {{ ptr, i64 }} [ zeroinitializer, %{invalid} ]{exhausted_phi}, [ {}, %{end} ]",
                descriptor.text
            ),
        ))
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
        let items = v.array_values()?;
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
    fn len(&self) -> usize {
        match self {
            Self::Int(v) => v.len(),
            Self::Float(v) => v.len(),
        }
    }
    fn values(&self, n: usize) -> Result<Vec<Rc<RuntimeValue>>, RuntimeError> {
        Ok(match self {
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
        })
    }
    fn copy(&self, n: usize) -> Result<Rc<RuntimeValue>, RuntimeError> {
        Ok(Rc::new(RuntimeValue::Array(RefCell::new(self.values(n)?))))
    }
}

/// Source stages every argument independently and publishes managed
/// copies in argument order, even when the result is a scalar.
pub(super) fn writeback_managed(
    sig: &Signature,
    args: &[Rc<RuntimeValue>],
    buffers: &[Buffer],
) -> Result<(), RuntimeError> {
    let staged = args
        .iter()
        .zip(&sig.args)
        .filter(|(_, ty)| ty.array_element().is_some())
        .zip(buffers);
    for ((arg, _), buffer) in staged {
        if let RuntimeValue::ManagedArray(a) = &**arg {
            a.replace(buffer.values(buffer.len())?)?;
        }
    }
    Ok(())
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
    for ((arg, ty), buffer) in args
        .iter()
        .zip(&sig.args)
        .filter(|(_, t)| t.array_element().is_some())
        .zip(buffers)
    {
        if matches!(&**arg, RuntimeValue::ManagedArray(_))
            && ty.array_element() == Some(elem)
            && buffer.matches(addr, elem)
        {
            // The source returns the managed list by exact staged pointer
            // before applying legacy size inference. Its real list length
            // survives any unrelated scalar argument.
            return Ok(arg.clone());
        }
    }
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
        extent = args
            .iter()
            .find_map(|arg| arg.array_cells().map(|v| v.borrow().len()));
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
        let capacity = arena[i] as usize;
        let n = *arena.get(i + 1).ok_or_else(bad)? as usize;
        if capacity > MAX_ARRAY || n > capacity {
            return Err(bad());
        }
        let start = i + 2;
        let next = start.checked_add(capacity.max(1)).ok_or_else(bad)?;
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
        let plans = defs
            .iter()
            .map(|d| ndarrays::PlanEntry::select(d, ops))
            .collect::<Vec<_>>();
        let sizes = defs
            .iter()
            .zip(&plans)
            .map(|(d, p)| {
                p.as_ref()
                    .map_or_else(|| d.sig.slot_count(), |p| p.signature(&d.sig).slot_count())
            })
            .collect::<Vec<_>>();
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
            filters: defs.iter().map(|d| FilterEntry::select(d, ops)).collect(),
            plans,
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
        let xs = v.array_cells().expect("Array expected");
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

    fn lambda(name: &Name, body: Term) -> Term {
        Term::new(
            TermNode::Abstraction {
                var_name: name.clone(),
                body,
            },
            default_location(),
        )
    }

    #[test]
    fn actual_ndarray_rows_disjoint_and_capture_scalar() {
        use super::ndarrays::{Element, Op};
        use crate::runtime::NDArray;
        let a = Name::new("matrix", 1);
        let salt = Name::new("salt", 2);
        let i = Name::new("index", 3);
        let row = Name::new("row", 4);
        let map = Name::new("NDArray_map_rows", 5);
        let fill = Name::new("NDArray_fill", 6);
        let ops = HashMap::from([
            (map.clone(), ArrayOp::ND(Op::MapRows)),
            (fill.clone(), ArrayOp::ND(Op::Fill)),
        ]);
        let two = Scalar::NDArray(Element::Int, 2);
        let callback = lambda(
            &i,
            lambda(
                &row,
                app(
                    &fill,
                    vec![
                        var(&row),
                        app(&Name::new("+", 0), vec![var(&i), var(&salt)]),
                    ],
                ),
            ),
        );
        let Some(program) = machine(
            vec![def(
                "rows",
                10,
                vec![a.clone(), salt.clone()],
                vec![two, Scalar::I32],
                two,
                app(&map, vec![var(&a), callback]),
            )],
            &ops,
        ) else {
            return;
        };
        for (r, c) in [(0, 7), (5, 0), (1, 3), (256, 1), (257, 7), (513, 3)] {
            let storage = array(&vec![-1; r * c]);
            let owner = NDArray::from_host(storage.clone(), vec![r as u64, c as u64]).unwrap();
            let result = program.invoke(0, &[owner.clone(), host_int(11)]).unwrap();
            assert!(Rc::ptr_eq(&owner, &result));
            assert_eq!(
                values(&storage),
                (0..r)
                    .flat_map(|j| std::iter::repeat_n(j as i64 + 11, c))
                    .collect::<Vec<_>>()
            );
        }
        let huge = NDArray::from_host(array(&[]), vec![i32::MAX as u64, 0]).unwrap();
        assert!(matches!(
            program.invoke(0, &[huge, host_int(11)]),
            Err(RuntimeError::ResourceLimit)
        ));
    }

    #[test]
    fn actual_ndarray_rows_all_scalar_widths() {
        use super::ndarrays::{Element, Op};
        use crate::runtime::NDArray;
        let a = Name::new("matrix", 1);
        let v = Name::new("value", 2);
        let i = Name::new("index", 3);
        let row = Name::new("row", 4);
        let map = Name::new("NDArray_map_rows", 5);
        let fill = Name::new("NDArray_fill", 6);
        let ops = HashMap::from([
            (map.clone(), ArrayOp::ND(Op::MapRows)),
            (fill.clone(), ArrayOp::ND(Op::Fill)),
        ]);
        for (element, scalar, value) in [
            (Element::Int, Scalar::I32, host_int(42)),
            (Element::Long, Scalar::I64, host_int(1 << 40)),
            (
                Element::Float,
                Scalar::F32,
                Rc::new(RuntimeValue::Float(1.25)),
            ),
            (
                Element::Double,
                Scalar::F64,
                Rc::new(RuntimeValue::Float(1e100)),
            ),
            (
                Element::Bool,
                Scalar::Bool,
                Rc::new(RuntimeValue::Bool(true)),
            ),
        ] {
            let two = Scalar::NDArray(element, 2);
            let callback = lambda(&i, lambda(&row, app(&fill, vec![var(&row), var(&v)])));
            let Some(program) = machine(
                vec![def(
                    "rows",
                    10,
                    vec![a.clone(), v.clone()],
                    vec![two, scalar],
                    two,
                    app(&map, vec![var(&a), callback]),
                )],
                &ops,
            ) else {
                return;
            };
            let storage = array(&vec![0; 257 * 3]);
            let owner = NDArray::from_host(storage.clone(), vec![257, 3]).unwrap();
            let result = program.invoke(0, &[owner.clone(), value.clone()]).unwrap();
            assert!(Rc::ptr_eq(&owner, &result));
            assert!(
                storage
                    .array_cells()
                    .unwrap()
                    .borrow()
                    .iter()
                    .all(|v| slot(v, scalar).unwrap() == slot(&value, scalar).unwrap())
            );
        }
    }

    #[test]
    fn actual_ndarray_rows_bounds_and_no_owned_capture() {
        use super::ndarrays::{Element, Op};
        use crate::runtime::NDArray;
        let a = Name::new("matrix", 1);
        let col = Name::new("column", 2);
        let i = Name::new("index", 3);
        let row = Name::new("row", 4);
        let map = Name::new("NDArray_map_rows", 5);
        let set = Name::new("NDArray_set1", 6);
        let fill = Name::new("NDArray_fill", 7);
        let other = Name::new("other", 8);
        let ops = HashMap::from([
            (map.clone(), ArrayOp::ND(Op::MapRows)),
            (set.clone(), ArrayOp::ND(Op::Set(1))),
            (fill.clone(), ArrayOp::ND(Op::Fill)),
        ]);
        let two = Scalar::NDArray(Element::Int, 2);
        let one = Scalar::NDArray(Element::Int, 1);
        let bad_capture = def(
            "bad",
            10,
            vec![a.clone(), other.clone()],
            vec![two, one],
            two,
            app(
                &map,
                vec![
                    var(&a),
                    lambda(&i, lambda(&row, app(&fill, vec![var(&other), var(&i)]))),
                ],
            ),
        );
        assert!(module_ir_with_arrays(&[bad_capture], &ops).is_err());
        let callback = lambda(
            &i,
            lambda(&row, app(&set, vec![var(&row), var(&col), var(&i)])),
        );
        let Some(program) = machine(
            vec![def(
                "rows",
                10,
                vec![a.clone(), col.clone()],
                vec![two, Scalar::I32],
                two,
                app(&map, vec![var(&a), callback]),
            )],
            &ops,
        ) else {
            return;
        };
        for c in [-1, 3] {
            let storage = array(&vec![7; 257 * 3]);
            let owner = NDArray::from_host(storage.clone(), vec![257, 3]).unwrap();
            assert!(matches!(
                program.invoke(0, &[owner, host_int(c)]),
                Err(RuntimeError::Index)
            ));
            assert_eq!(values(&storage), vec![7; 257 * 3]);
        }
        let storage = array(&[7; 12]);
        let owner = NDArray::from_host(storage.clone(), vec![4, 3]).unwrap();
        assert!(Rc::ptr_eq(
            &owner,
            &program.invoke(0, &[owner.clone(), host_int(2)]).unwrap()
        ));
        assert_eq!(values(&storage), vec![7, 7, 0, 7, 7, 1, 7, 7, 2, 7, 7, 3]);
    }

    #[test]
    fn actual_ndarray_nested_rows_preserve_parent_offset() {
        use super::ndarrays::{Element, Op};
        use crate::runtime::NDArray;
        let a = Name::new("matrix", 1);
        let i = Name::new("index", 2);
        let row = Name::new("row", 3);
        let j = Name::new("inner_index", 4);
        let inner = Name::new("inner_row", 5);
        let map = Name::new("NDArray_map_rows", 6);
        let fill = Name::new("NDArray_fill", 7);
        let reshape = Name::new("NDArray_from_1d2", 8);
        let flatten = Name::new("NDArray_to_1d", 9);
        let plus = Name::new("+", 0);
        let ops = HashMap::from([
            (map.clone(), ArrayOp::ND(Op::MapRows)),
            (fill.clone(), ArrayOp::ND(Op::Fill)),
            (reshape.clone(), ArrayOp::ND(Op::Reshape(2))),
            (flatten.clone(), ArrayOp::ND(Op::Reshape(1))),
        ]);
        let two = Scalar::NDArray(Element::Int, 2);
        let nested = lambda(
            &j,
            lambda(
                &inner,
                app(
                    &fill,
                    vec![
                        var(&inner),
                        app(&plus, vec![app(&plus, vec![var(&i), var(&j)]), int(20)]),
                    ],
                ),
            ),
        );
        let cb = lambda(
            &i,
            lambda(
                &row,
                app(
                    &flatten,
                    vec![app(
                        &map,
                        vec![app(&reshape, vec![var(&row), int(1), int(3)]), nested],
                    )],
                ),
            ),
        );
        let Some(program) = machine(
            vec![def(
                "nested",
                10,
                vec![a.clone()],
                vec![two],
                two,
                app(&map, vec![var(&a), cb]),
            )],
            &ops,
        ) else {
            return;
        };
        let storage = array(&[0; 12]);
        let owner = NDArray::from_host(storage.clone(), vec![4, 3]).unwrap();
        assert!(Rc::ptr_eq(
            &owner,
            &program.invoke(0, std::slice::from_ref(&owner)).unwrap()
        ));
        assert_eq!(
            values(&storage),
            vec![20, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 23]
        );
    }

    #[test]
    fn actual_ndarray_reduce_row_major_order_and_empty() {
        use super::ndarrays::{Element, Op};
        use crate::runtime::NDArray;
        let a = Name::new("matrix", 1);
        let seed = Name::new("seed", 2);
        let acc = Name::new("acc", 3);
        let x = Name::new("x", 4);
        let reduce = Name::new("NDArray_reduce", 5);
        let sub = Name::new("-", 0);
        let ops = HashMap::from([(reduce.clone(), ArrayOp::ND(Op::Reduce))]);
        let callback = lambda(&acc, lambda(&x, app(&sub, vec![var(&acc), var(&x)])));
        let Some(program) = machine(
            (1..=3)
                .map(|rank| {
                    let ty = Scalar::NDArray(Element::Int, rank);
                    def(
                        "fold",
                        10 + u32::from(rank),
                        vec![a.clone(), seed.clone()],
                        vec![ty, Scalar::I32],
                        Scalar::I32,
                        app(&reduce, vec![var(&a), callback.clone(), var(&seed)]),
                    )
                })
                .collect(),
            &ops,
        ) else {
            return;
        };
        for (index, shape) in [
            (0, vec![6]),
            (1, vec![2, 3]),
            (2, vec![1, 2, 3]),
            (0, vec![0]),
            (1, vec![5, 0]),
            (2, vec![0, 7, 3]),
        ] {
            let source = if shape.contains(&0) {
                vec![]
            } else {
                vec![1, 2, 3, 4, 5, 6]
            };
            let storage = array(&source);
            let owner = NDArray::from_host(storage.clone(), shape.clone()).unwrap();
            let result = program
                .invoke(index, &[owner.clone(), host_int(100)])
                .unwrap();
            assert!(
                matches!(&*result, RuntimeValue::Int(n) if *n == (100 - source.iter().sum::<i64>()).into())
            );
            assert_eq!(values(&storage), source);
            let RuntimeValue::NDArray(a) = &*owner else {
                panic!()
            };
            assert_eq!(a.machine_shape().unwrap(), shape);
        }
    }

    #[test]
    fn actual_ndarray_collective_scalar_widths_and_named_callback() {
        use super::ndarrays::{Element, Op};
        use crate::runtime::NDArray;
        let a = Name::new("matrix", 1);
        let seed = Name::new("seed", 2);
        let acc = Name::new("acc", 3);
        let x = Name::new("x", 4);
        let reduce = Name::new("NDArray_reduce", 5);
        let filter = Name::new("NDArray_filter", 6);
        let flag = Name::new("keep", 7);
        let ops = HashMap::from([
            (reduce.clone(), ArrayOp::ND(Op::Reduce)),
            (filter.clone(), ArrayOp::ND(Op::Filter)),
        ]);
        for (element, scalar, value) in [
            (Element::Int, Scalar::I32, host_int(42)),
            (Element::Long, Scalar::I64, host_int(1 << 40)),
            (
                Element::Float,
                Scalar::F32,
                Rc::new(RuntimeValue::Float(1.25)),
            ),
            (
                Element::Double,
                Scalar::F64,
                Rc::new(RuntimeValue::Float(1e100)),
            ),
            (
                Element::Bool,
                Scalar::Bool,
                Rc::new(RuntimeValue::Bool(true)),
            ),
        ] {
            let two = Scalar::NDArray(element, 2);
            let one = Scalar::NDArray(element, 1);
            // The helper returns the last visited element, not the seed.
            let helper = def(
                "last",
                10,
                vec![acc.clone(), x.clone()],
                vec![scalar, scalar],
                scalar,
                var(&x),
            );
            let keep = def(
                "keep",
                11,
                vec![x.clone()],
                vec![scalar],
                Scalar::Bool,
                Term::new(
                    TermNode::Literal {
                        literal: CoreValue::Bool(true),
                        ty: Type::builtin("Bool"),
                    },
                    default_location(),
                ),
            );
            let Some(program) = machine(
                vec![
                    helper.clone(),
                    keep.clone(),
                    def(
                        "fold",
                        12,
                        vec![a.clone(), seed.clone()],
                        vec![two, scalar],
                        scalar,
                        app(&reduce, vec![var(&a), var(&helper.name), var(&seed)]),
                    ),
                    def(
                        "select",
                        13,
                        vec![a.clone(), flag.clone()],
                        vec![two, Scalar::Bool],
                        one,
                        app(&filter, vec![var(&a), var(&keep.name)]),
                    ),
                ],
                &ops,
            ) else {
                return;
            };
            let storage = Rc::new(RuntimeValue::Array(RefCell::new(vec![value.clone(); 6])));
            let owner = NDArray::from_host(storage.clone(), vec![2, 3]).unwrap();
            let result = program.invoke(2, &[owner.clone(), value.clone()]).unwrap();
            assert_eq!(
                slot(&result, scalar).unwrap(),
                slot(&value, scalar).unwrap()
            );
            let result = program
                .invoke(3, &[owner.clone(), Rc::new(RuntimeValue::Bool(true))])
                .unwrap();
            assert!(Rc::ptr_eq(&owner, &result));
            let RuntimeValue::NDArray(a) = &*result else {
                panic!()
            };
            assert_eq!(a.machine_shape().unwrap(), vec![6]);
            assert!(
                storage
                    .array_cells()
                    .unwrap()
                    .borrow()
                    .iter()
                    .all(|v| slot(v, scalar).unwrap() == slot(&value, scalar).unwrap())
            );
        }
    }

    #[test]
    fn actual_ndarray_numeric_collectives_preserve_all_widths() {
        use super::ndarrays::{Element, Op};
        use crate::runtime::NDArray;
        let a = Name::new("matrix", 1);
        let seed = Name::new("seed", 2);
        let acc = Name::new("acc", 3);
        let x = Name::new("x", 4);
        let reduce = Name::new("NDArray_reduce", 5);
        let filter = Name::new("NDArray_filter", 6);
        let ops = HashMap::from([
            (reduce.clone(), ArrayOp::ND(Op::Reduce)),
            (filter.clone(), ArrayOp::ND(Op::Filter)),
        ]);
        let floats = |xs: &[f64]| {
            xs.iter()
                .map(|&x| Rc::new(RuntimeValue::Float(x)))
                .collect::<Vec<_>>()
        };
        let fp = |x| Rc::new(RuntimeValue::Float(x));
        let boolean = |x| Rc::new(RuntimeValue::Bool(x));
        for (element, scalar, input, zero, sum, expected) in [
            (
                Element::Int,
                Scalar::I32,
                vec![host_int(-4), host_int(0), host_int(6), host_int(3)],
                host_int(0),
                host_int(5),
                vec![host_int(6), host_int(3)],
            ),
            (
                Element::Long,
                Scalar::I64,
                vec![
                    host_int(-(1 << 35)),
                    host_int(0),
                    host_int(1 << 35),
                    host_int(2),
                ],
                host_int(0),
                host_int(2),
                vec![host_int(1 << 35), host_int(2)],
            ),
            (
                Element::Float,
                Scalar::F32,
                floats(&[-1.25, 0.0, 1.5, 3.75]),
                fp(0.0),
                fp(4.0),
                floats(&[1.5, 3.75]),
            ),
            (
                Element::Double,
                Scalar::F64,
                floats(&[-1.25, 0.0, 1.5, 3.75]),
                fp(0.0),
                fp(4.0),
                floats(&[1.5, 3.75]),
            ),
            (
                Element::Bool,
                Scalar::Bool,
                vec![boolean(true), boolean(false), boolean(false), boolean(true)],
                boolean(false),
                boolean(true),
                vec![boolean(true), boolean(true)],
            ),
        ] {
            let one = Scalar::NDArray(element, 1);
            let op = if element == Element::Bool { "||" } else { "+" };
            let combine = lambda(
                &acc,
                lambda(&x, app(&Name::new(op, 0), vec![var(&acc), var(&x)])),
            );
            let pred = lambda(
                &x,
                if element == Element::Bool {
                    var(&x)
                } else {
                    app(&Name::new(">", 0), vec![var(&x), var(&seed)])
                },
            );
            let Some(program) = machine(
                vec![
                    def(
                        "fold",
                        10,
                        vec![a.clone(), seed.clone()],
                        vec![one, scalar],
                        scalar,
                        app(&reduce, vec![var(&a), combine, var(&seed)]),
                    ),
                    def(
                        "filter",
                        11,
                        vec![a.clone(), seed.clone()],
                        vec![one, scalar],
                        one,
                        app(&filter, vec![var(&a), pred]),
                    ),
                ],
                &ops,
            ) else {
                return;
            };
            let host = Rc::new(RuntimeValue::Array(RefCell::new(input)));
            let owner = NDArray::from_host(host.clone(), vec![4]).unwrap();
            let result = program.invoke(0, &[owner.clone(), zero.clone()]).unwrap();
            assert_eq!(slot(&result, scalar).unwrap(), slot(&sum, scalar).unwrap());
            assert!(Rc::ptr_eq(
                &owner,
                &program.invoke(1, &[owner.clone(), zero]).unwrap()
            ));
            let to_slots = |xs: &[Rc<RuntimeValue>]| {
                xs.iter()
                    .map(|v| slot(v, scalar).unwrap())
                    .collect::<Vec<_>>()
            };
            assert_eq!(
                to_slots(&host.array_cells().unwrap().borrow()),
                to_slots(&expected)
            );
        }
    }

    #[test]
    fn actual_ndarray_elementwise_plan_identity_and_shape_guard() {
        use super::ndarrays::{Element, Op};
        use crate::runtime::{ManagedArray, NDArray};
        let a = Name::new("a", 1);
        let b = Name::new("b", 2);
        let x = Name::new("x", 3);
        let y = Name::new("y", 4);
        let bias = Name::new("bias", 5);
        let map = Name::new("NDArray_map", 6);
        let zip = Name::new("NDArray_zipWith", 7);
        let ops = HashMap::from([
            (map.clone(), ArrayOp::ND(Op::Map)),
            (zip.clone(), ArrayOp::ND(Op::ZipWith)),
        ]);
        let two = Scalar::NDArray(Element::Int, 2);
        let sum = |x: &Name, y: &Name| app(&Name::new("+", 0), vec![var(x), var(y)]);
        let Some(program) = machine(
            vec![
                def(
                    "map_it",
                    10,
                    vec![bias.clone(), a.clone()],
                    vec![Scalar::I32, two],
                    two,
                    app(&map, vec![var(&a), lambda(&x, sum(&x, &bias))]),
                ),
                // Public argument order is reversed relative to the stage's
                // source/other order; the destination still reuses source a.
                def(
                    "zip_it",
                    11,
                    vec![b.clone(), a.clone(), bias.clone()],
                    vec![two, two, Scalar::I32],
                    two,
                    app(
                        &zip,
                        vec![
                            var(&a),
                            var(&b),
                            lambda(
                                &x,
                                lambda(&y, app(&Name::new("-", 0), vec![sum(&x, &bias), var(&y)])),
                            ),
                        ],
                    ),
                ),
            ],
            &ops,
        ) else {
            return;
        };
        for shape in [vec![2, 3], vec![0, 7], vec![5, 0]] {
            let input = if shape.contains(&0) {
                vec![]
            } else {
                vec![1, 2, 3, 4, 5, 6]
            };
            let host = Rc::new(RuntimeValue::ManagedArray(ManagedArray::new(
                input.iter().map(|&v| host_int(v)).collect(),
            )));
            let first = NDArray::from_host(host.clone(), shape.clone()).unwrap();
            let RuntimeValue::NDArray(nd) = &*first else {
                panic!()
            };
            let RuntimeValue::ManagedArray(managed) = &*host else {
                panic!()
            };
            let version = managed.version();
            let result = program.invoke(0, &[host_int(10), first.clone()]).unwrap();
            assert!(Rc::ptr_eq(&result, &first));
            assert_eq!(
                values(&host),
                input.iter().map(|v| v + 10).collect::<Vec<_>>()
            );
            assert_eq!(managed.version(), version + u64::from(!input.is_empty()));
            let other_host = array(&vec![3; input.len()]);
            let other = NDArray::from_host(other_host.clone(), shape.clone()).unwrap();
            let result = program
                .invoke(1, &[other, first.clone(), host_int(4)])
                .unwrap();
            assert!(Rc::ptr_eq(&result, &first));
            assert_eq!(
                values(&host),
                input.iter().map(|v| v + 11).collect::<Vec<_>>()
            );
            assert_eq!(values(&other_host), vec![3; input.len()]);
            assert_eq!(nd.machine_shape().unwrap(), shape);
        }
        let a = NDArray::from_host(array(&[1; 6]), vec![2, 3]).unwrap();
        let b = NDArray::from_host(array(&[2; 6]), vec![3, 2]).unwrap();
        let before = program.calls();
        assert_eq!(
            program.invoke(1, &[b, a, host_int(0)]).unwrap_err(),
            RuntimeError::NDArrayValue
        );
        assert_eq!(program.calls(), before);
    }

    #[test]
    fn actual_ndarray_elementwise_plan_type_change_and_named_callbacks() {
        use super::ndarrays::{Element, Op};
        use crate::runtime::NDArray;
        let a = Name::new("a", 1);
        let b = Name::new("b", 2);
        let x = Name::new("x", 3);
        let y = Name::new("y", 4);
        let map = Name::new("NDArray_map", 5);
        let zip = Name::new("NDArray_zipWith", 6);
        let ops = HashMap::from([
            (map.clone(), ArrayOp::ND(Op::Map)),
            (zip.clone(), ArrayOp::ND(Op::ZipWith)),
        ]);
        let input = Scalar::NDArray(Element::Int, 1);
        let out = Scalar::NDArray(Element::Bool, 1);
        let helper = def(
            "positive",
            7,
            vec![x.clone()],
            vec![Scalar::I32],
            Scalar::Bool,
            app(&Name::new(">", 0), vec![var(&x), int(2)]),
        );
        let Some(program) = machine(
            vec![
                helper.clone(),
                def(
                    "map_it",
                    8,
                    vec![a.clone()],
                    vec![input],
                    out,
                    app(&map, vec![var(&a), var(&helper.name)]),
                ),
                def(
                    "zip_it",
                    9,
                    vec![a.clone(), b.clone()],
                    vec![input, input],
                    out,
                    app(
                        &zip,
                        vec![
                            var(&a),
                            var(&b),
                            lambda(
                                &x,
                                lambda(&y, app(&Name::new(">", 0), vec![var(&x), var(&y)])),
                            ),
                        ],
                    ),
                ),
            ],
            &ops,
        ) else {
            return;
        };
        let host = array(&[4, 1, 6, 2]);
        let first = NDArray::from_host(host.clone(), vec![4]).unwrap();
        let other = NDArray::from_host(array(&[3, 3, 3, 3]), vec![4]).unwrap();
        for (index, args) in [(1, vec![first.clone()]), (2, vec![first.clone(), other])] {
            let result = program.invoke(index, &args).unwrap();
            assert!(!Rc::ptr_eq(&first, &result));
            let RuntimeValue::NDArray(nd) = &*result else {
                panic!()
            };
            assert!(nd.is_managed());
            assert_eq!(nd.machine_shape().unwrap(), vec![4]);
            let (_, _, cells) = nd.machine_stage().unwrap();
            assert_eq!(
                cells
                    .iter()
                    .map(|v| slot(v, Scalar::Bool).unwrap())
                    .collect::<Vec<_>>(),
                vec![1, 0, 1, 0]
            );
            assert_eq!(values(&host), vec![4, 1, 6, 2]);
        }
    }

    #[test]
    fn actual_ndarray_elementwise_plan_all_widths_and_mixed_zip() {
        use super::ndarrays::{Element, Op};
        use crate::runtime::NDArray;
        let a = Name::new("a", 1);
        let b = Name::new("b", 2);
        let x = Name::new("x", 3);
        let y = Name::new("y", 4);
        let map = Name::new("NDArray_map", 5);
        let zip = Name::new("NDArray_zipWith", 6);
        let ops = HashMap::from([
            (map.clone(), ArrayOp::ND(Op::Map)),
            (zip.clone(), ArrayOp::ND(Op::ZipWith)),
        ]);
        let int_ty = Scalar::NDArray(Element::Int, 3);
        for (element, scalar, value) in [
            (Element::Int, Scalar::I32, host_int(42)),
            (Element::Long, Scalar::I64, host_int(1 << 40)),
            (
                Element::Float,
                Scalar::F32,
                Rc::new(RuntimeValue::Float(1.25)),
            ),
            (
                Element::Double,
                Scalar::F64,
                Rc::new(RuntimeValue::Float(1e100)),
            ),
            (
                Element::Bool,
                Scalar::Bool,
                Rc::new(RuntimeValue::Bool(true)),
            ),
        ] {
            let ty = Scalar::NDArray(element, 3);
            let Some(program) = machine(
                vec![
                    def(
                        "map_it",
                        10,
                        vec![a.clone()],
                        vec![ty],
                        ty,
                        app(&map, vec![var(&a), lambda(&x, var(&x))]),
                    ),
                    def(
                        "zip_it",
                        11,
                        vec![a.clone(), b.clone()],
                        vec![int_ty, ty],
                        ty,
                        app(
                            &zip,
                            vec![var(&a), var(&b), lambda(&x, lambda(&y, var(&y)))],
                        ),
                    ),
                ],
                &ops,
            ) else {
                return;
            };
            let storage = Rc::new(RuntimeValue::Array(RefCell::new(vec![value.clone(); 4])));
            let original = NDArray::from_host(storage, vec![2, 1, 2]).unwrap();
            let result = program.invoke(0, std::slice::from_ref(&original)).unwrap();
            assert!(Rc::ptr_eq(&original, &result));
            let first = NDArray::from_host(array(&[0; 4]), vec![2, 1, 2]).unwrap();
            let result = program
                .invoke(1, &[first.clone(), original.clone()])
                .unwrap();
            assert_eq!(Rc::ptr_eq(&first, &result), element == Element::Int);
            let RuntimeValue::NDArray(nd) = &*result else {
                panic!()
            };
            let (_, _, data) = nd.machine_stage().unwrap();
            assert!(
                data.iter()
                    .all(|v| slot(v, scalar).unwrap() == slot(&value, scalar).unwrap())
            );
        }
    }

    #[test]
    fn actual_ndarray_fusion_one_launch_owner_and_intermediate_width() {
        use super::ndarrays::{Element, Op};
        use crate::runtime::{ManagedArray, NDArray};
        let a = Name::new("a", 1);
        let b = Name::new("b", 2);
        let x = Name::new("x", 3);
        let y = Name::new("y", 4);
        let z = Name::new("x", 5); // same spelling, different lexical binder
        let mid = Name::new("mid", 6);
        let map = Name::new("NDArray_map", 7);
        let zip = Name::new("NDArray_zipWith", 8);
        let ops = HashMap::from([
            (map.clone(), ArrayOp::ND(Op::Map)),
            (zip.clone(), ArrayOp::ND(Op::ZipWith)),
        ]);
        let ty = Scalar::NDArray(Element::Int, 1);
        let flo = Scalar::NDArray(Element::Float, 1);
        let bool_ty = Scalar::NDArray(Element::Bool, 1);
        let float = |f: f64| {
            Term::new(
                TermNode::Literal {
                    literal: CoreValue::Float(f.to_bits()),
                    ty: Type::builtin("Float"),
                },
                default_location(),
            )
        };
        let binary = |op: &str, lhs: Term, rhs: Term| app(&Name::new(op, 0), vec![lhs, rhs]);
        let map_it = |source, callback| app(&map, vec![source, callback]);
        let bool_from_int = map_it(var(&a), lambda(&x, binary(">", var(&x), int(2))));
        let from_bool = map_it(
            var(&mid),
            lambda(
                &z,
                Term::new(
                    TermNode::If {
                        cond: var(&z),
                        then: int(1),
                        otherwise: int(0),
                    },
                    default_location(),
                ),
            ),
        );
        let let_bool = Term::new(
            TermNode::Let {
                var_name: mid.clone(),
                var_value: bool_from_int.clone(),
                body: from_bool,
                multiplicity: Multiplicity::One,
            },
            default_location(),
        );
        let Some(program) = machine(
            vec![
                def(
                    "fused_zip",
                    10,
                    vec![b.clone(), a.clone()],
                    vec![ty, ty],
                    ty,
                    map_it(
                        app(
                            &zip,
                            vec![
                                var(&a),
                                var(&b),
                                lambda(&x, lambda(&y, binary("-", var(&x), var(&y)))),
                            ],
                        ),
                        lambda(&z, binary("*", var(&z), int(2))),
                    ),
                ),
                def("fused_bool", 11, vec![a.clone()], vec![ty], ty, let_bool),
                def(
                    "fresh_bool",
                    12,
                    vec![a.clone()],
                    vec![ty],
                    bool_ty,
                    map_it(
                        bool_from_int,
                        lambda(&z, app(&Name::new("!", 0), vec![var(&z)])),
                    ),
                ),
                def(
                    "round_float",
                    13,
                    vec![a.clone()],
                    vec![flo],
                    flo,
                    map_it(
                        map_it(var(&a), lambda(&x, binary("+", var(&x), float(1.0)))),
                        lambda(&z, binary("-", var(&z), float(16777216.0))),
                    ),
                ),
                def(
                    "wrap_int",
                    14,
                    vec![a.clone()],
                    vec![ty],
                    ty,
                    map_it(
                        map_it(var(&a), lambda(&x, binary("+", var(&x), int(2147483647)))),
                        lambda(
                            &z,
                            Term::new(
                                TermNode::If {
                                    cond: binary("<", var(&z), int(0)),
                                    then: int(99),
                                    otherwise: int(48),
                                },
                                default_location(),
                            ),
                        ),
                    ),
                ),
            ],
            &ops,
        ) else {
            return;
        };
        for shape in [vec![4], vec![0]] {
            let input = if shape[0] == 0 {
                vec![]
            } else {
                vec![4, 1, 6, 2]
            };
            let storage = Rc::new(RuntimeValue::ManagedArray(ManagedArray::new(
                input.iter().map(|&v| host_int(v)).collect(),
            )));
            let first = NDArray::from_host(storage.clone(), shape.clone()).unwrap();
            let other_host = array(&vec![3; input.len()]);
            let other = NDArray::from_host(other_host.clone(), shape.clone()).unwrap();
            let RuntimeValue::ManagedArray(host) = &*storage else {
                panic!()
            };
            let version = host.version();
            let calls = program.calls();
            let result = program.invoke(0, &[other, first.clone()]).unwrap();
            assert!(Rc::ptr_eq(&first, &result));
            assert_eq!(program.calls(), calls + 1);
            assert_eq!(host.version(), version + u64::from(!input.is_empty()));
            assert_eq!(
                values(&storage),
                input.iter().map(|x| (x - 3) * 2).collect::<Vec<_>>()
            );
            assert_eq!(values(&other_host), vec![3; input.len()]);
        }
        let first = NDArray::from_host(array(&[4, 1, 6, 2]), vec![4]).unwrap();
        let calls = program.calls();
        let result = program.invoke(2, std::slice::from_ref(&first)).unwrap();
        assert!(!Rc::ptr_eq(&first, &result));
        assert_eq!(program.calls(), calls + 1);
        let RuntimeValue::NDArray(out) = &*result else {
            panic!()
        };
        assert!(out.is_managed());
        let (_, _, cells) = out.machine_stage().unwrap();
        assert_eq!(
            cells
                .iter()
                .map(|v| slot(v, Scalar::Bool).unwrap())
                .collect::<Vec<_>>(),
            vec![0, 1, 0, 1]
        );
        let RuntimeValue::NDArray(source) = &*first else {
            panic!()
        };
        let (_, _, data) = source.machine_stage().unwrap();
        assert_eq!(
            data.iter()
                .map(|v| slot(v, Scalar::I32).unwrap())
                .collect::<Vec<_>>(),
            vec![4, 1, 6, 2]
        );
        let calls = program.calls();
        let result = program.invoke(1, std::slice::from_ref(&first)).unwrap();
        assert!(Rc::ptr_eq(&first, &result));
        assert_eq!(program.calls(), calls + 1);
        let (_, _, data) = source.machine_stage().unwrap();
        assert_eq!(
            data.iter()
                .map(|v| slot(v, Scalar::I32).unwrap())
                .collect::<Vec<_>>(),
            vec![1, 0, 1, 0]
        );

        let sample = Rc::new(RuntimeValue::Float(16777216.0));
        let host = Rc::new(RuntimeValue::Array(RefCell::new(vec![sample; 257])));
        let floats = NDArray::from_host(host.clone(), vec![257]).unwrap();
        let calls = program.calls();
        assert!(Rc::ptr_eq(
            &floats,
            &program.invoke(3, std::slice::from_ref(&floats)).unwrap()
        ));
        assert_eq!(program.calls(), calls + 1);
        assert!(
            host.array_cells()
                .unwrap()
                .borrow()
                .iter()
                .all(|v| slot(v, Scalar::F32).unwrap() == 0)
        );
        let host = array(&[4, 1, 6, 2]);
        let ints = NDArray::from_host(host.clone(), vec![4]).unwrap();
        assert!(Rc::ptr_eq(
            &ints,
            &program.invoke(4, std::slice::from_ref(&ints)).unwrap()
        ));
        assert_eq!(values(&host), vec![99; 4]);
    }

    #[test]
    fn fusion_selector_rejects_unscheduled_bindings_and_noninline_callbacks() {
        use super::ndarrays::{Element, Op};
        let a = Name::new("a", 1);
        let x = Name::new("x", 2);
        let mid = Name::new("mid", 3);
        let map = Name::new("NDArray_map", 4);
        let named = Name::new("named", 5);
        let ops = HashMap::from([(map.clone(), ArrayOp::ND(Op::Map))]);
        let ty = Scalar::NDArray(Element::Int, 1);
        let mapped = app(&map, vec![var(&a), lambda(&x, var(&x))]);
        let let_body = |body| {
            Term::new(
                TermNode::Let {
                    var_name: mid.clone(),
                    var_value: mapped.clone(),
                    body,
                    multiplicity: Multiplicity::One,
                },
                default_location(),
            )
        };
        // Unused binding would omit a whole operation; capturing the
        // intermediate would make it live after the planned elimination.
        for body in [
            let_body(mapped.clone()),
            let_body(app(&map, vec![var(&mid), lambda(&x, var(&mid))])),
            app(&map, vec![mapped.clone(), var(&named)]),
            app(
                &map,
                vec![app(&map, vec![var(&a), var(&named)]), lambda(&x, var(&x))],
            ),
        ] {
            let d = def("not_fused", 9, vec![a.clone()], vec![ty], ty, body);
            assert!(ndarrays::PlanEntry::select(&d, &ops).is_none());
        }
    }

    #[test]
    fn planned_calls_without_normalization_are_rejected() {
        use super::ndarrays::{Element, Op};
        let a = Name::new("a", 1);
        let x = Name::new("x", 2);
        let map = Name::new("NDArray_map", 3);
        let ops = HashMap::from([(map.clone(), ArrayOp::ND(Op::Map))]);
        let ty = Scalar::NDArray(Element::Int, 1);
        let planned = def(
            "map_it",
            4,
            vec![a.clone()],
            vec![ty],
            ty,
            app(&map, vec![var(&a), lambda(&x, var(&x))]),
        );
        let caller = def(
            "caller",
            5,
            vec![a.clone()],
            vec![ty],
            ty,
            app(&planned.name, vec![var(&a)]),
        );
        assert!(module_ir_with_arrays(&[planned, caller], &ops).is_err());
    }

    #[test]
    fn actual_ndarray_scan_prefix_order_seed_and_owner() {
        use super::ndarrays::{Element, Op};
        use crate::runtime::{ManagedArray, NDArray};
        let a = Name::new("a", 1);
        let seed = Name::new("seed", 2);
        let x = Name::new("x", 3);
        let y = Name::new("y", 4);
        let scan = Name::new("NDArray_scan", 5);
        let exclusive = Name::new("NDArray_scan_exclusive", 6);
        let ops = HashMap::from([
            (scan.clone(), ArrayOp::ND(Op::Scan(false))),
            (exclusive.clone(), ArrayOp::ND(Op::Scan(true))),
        ]);
        let combine = lambda(
            &x,
            lambda(&y, app(&Name::new("-", 0), vec![var(&x), var(&y)])),
        );
        for (rank, shapes) in [
            (1, vec![vec![6], vec![0]]),
            (2, vec![vec![2, 3], vec![0, 7], vec![5, 0]]),
            (3, vec![vec![1, 2, 3], vec![2, 0, 3]]),
        ] {
            let ty = Scalar::NDArray(Element::Int, rank);
            let Some(program) = machine(
                [&scan, &exclusive]
                    .iter()
                    .enumerate()
                    .map(|(i, op)| {
                        def(
                            "prefix",
                            10 + i as u32,
                            vec![seed.clone(), a.clone()],
                            vec![Scalar::I32, ty],
                            ty,
                            app(op, vec![var(&a), combine.clone(), var(&seed)]),
                        )
                    })
                    .collect(),
                &ops,
            ) else {
                return;
            };
            for shape in shapes {
                let input = if shape.contains(&0) {
                    vec![]
                } else {
                    vec![1, 2, 3, 4, 5, 6]
                };
                for index in 0..2 {
                    let host = Rc::new(RuntimeValue::ManagedArray(ManagedArray::new(
                        input.iter().map(|&v| host_int(v)).collect(),
                    )));
                    let RuntimeValue::ManagedArray(managed) = &*host else {
                        panic!()
                    };
                    let owner = NDArray::from_host(host.clone(), shape.clone()).unwrap();
                    let version = managed.version();
                    let result = program
                        .invoke(index, &[host_int(100), owner.clone()])
                        .unwrap();
                    assert!(Rc::ptr_eq(&result, &owner));
                    let mut acc = 100;
                    let want = input
                        .iter()
                        .map(|n| {
                            let before = acc;
                            acc -= n;
                            if index == 1 { before } else { acc }
                        })
                        .collect::<Vec<_>>();
                    assert_eq!(values(&host), want);
                    assert_eq!(managed.version(), version + u64::from(!input.is_empty()));
                    let RuntimeValue::NDArray(nd) = &*result else {
                        panic!()
                    };
                    assert_eq!(nd.machine_shape().unwrap(), shape);
                }
            }
        }
    }

    #[test]
    fn actual_ndarray_reduce_axis_shape_order_empty_seed_and_guard() {
        use super::ndarrays::{Element, Op};
        use crate::runtime::NDArray;
        let a = Name::new("a", 1);
        let axis = Name::new("axis", 2);
        let seed = Name::new("seed", 3);
        let x = Name::new("x", 4);
        let y = Name::new("y", 5);
        let reduce = Name::new("NDArray_reduce_axis", 6);
        let ops = HashMap::from([(reduce.clone(), ArrayOp::ND(Op::ReduceAxis))]);
        let combine = lambda(
            &x,
            lambda(&y, app(&Name::new("-", 0), vec![var(&x), var(&y)])),
        );
        for (rank, shapes) in [
            (1, vec![vec![6], vec![0], vec![1]]),
            (2, vec![vec![2, 3], vec![0, 3], vec![3, 0], vec![1, 3]]),
            (
                3,
                vec![vec![2, 3, 4], vec![2, 0, 3], vec![0, 3, 2], vec![2, 3, 0]],
            ),
        ] {
            let ty = Scalar::NDArray(Element::Int, rank);
            let Some(program) = machine(
                vec![def(
                    "axis_fold",
                    10,
                    vec![seed.clone(), axis.clone(), a.clone()],
                    vec![Scalar::I32, Scalar::I32, ty],
                    ty,
                    app(
                        &reduce,
                        vec![var(&a), var(&axis), combine.clone(), var(&seed)],
                    ),
                )],
                &ops,
            ) else {
                return;
            };
            for shape in shapes {
                let count = shape.iter().product::<u64>() as usize;
                let data = (1..=count as i64).collect::<Vec<_>>();
                let host = array(&data);
                let owner = NDArray::from_host(host.clone(), shape.clone()).unwrap();
                for ax in 0..usize::from(rank) {
                    let result = program
                        .invoke(0, &[host_int(100), host_int(ax as i64), owner.clone()])
                        .unwrap();
                    assert!(!Rc::ptr_eq(&result, &owner));
                    let RuntimeValue::NDArray(nd) = &*result else {
                        panic!()
                    };
                    assert!(nd.is_managed());
                    let mut out_shape = shape.clone();
                    out_shape[ax] = 1;
                    assert_eq!(nd.machine_shape().unwrap(), out_shape);
                    let nout = out_shape.iter().product::<u64>() as usize;
                    let stride = shape[ax + 1..].iter().product::<u64>() as usize;
                    let length = shape[ax] as usize;
                    let expected = (0..nout)
                        .map(|i| {
                            let start = (i / stride) * length * stride + i % stride;
                            (0..length).fold(100, |acc, j| acc - data[start + j * stride])
                        })
                        .collect::<Vec<_>>();
                    let (_, _, cells) = nd.machine_stage().unwrap();
                    let actual = cells
                        .iter()
                        .map(|v| match &**v {
                            RuntimeValue::Int(n) => i64::try_from(n).unwrap(),
                            _ => panic!(),
                        })
                        .collect::<Vec<_>>();
                    assert_eq!(actual, expected);
                    assert_eq!(values(&host), data);
                }
                let calls = program.calls();
                for invalid in [
                    host_int(-1),
                    host_int(rank.into()),
                    host_int(1 << 32),
                    Rc::new(RuntimeValue::Bool(false)),
                    Rc::new(RuntimeValue::Float(0.0)),
                ] {
                    assert_eq!(
                        program
                            .invoke(0, &[host_int(100), invalid, owner.clone()])
                            .unwrap_err(),
                        RuntimeError::Index
                    );
                    assert_eq!(program.calls(), calls);
                }
            }
        }
    }

    #[test]
    fn actual_ndarray_prefix_and_axis_all_widths_named_combiner() {
        use super::ndarrays::{Element, Op};
        use crate::runtime::NDArray;
        let a = Name::new("a", 1);
        let seed = Name::new("seed", 2);
        let x = Name::new("x", 3);
        let y = Name::new("y", 4);
        let scan = Name::new("NDArray_scan", 5);
        let exclusive = Name::new("NDArray_scan_exclusive", 6);
        let axis = Name::new("NDArray_reduce_axis", 7);
        let ops = HashMap::from([
            (scan.clone(), ArrayOp::ND(Op::Scan(false))),
            (exclusive.clone(), ArrayOp::ND(Op::Scan(true))),
            (axis.clone(), ArrayOp::ND(Op::ReduceAxis)),
        ]);
        for (element, scalar, value, initial) in [
            (Element::Int, Scalar::I32, host_int(42), host_int(11)),
            (
                Element::Long,
                Scalar::I64,
                host_int(1 << 40),
                host_int(1 << 35),
            ),
            (
                Element::Float,
                Scalar::F32,
                Rc::new(RuntimeValue::Float(1.25)),
                Rc::new(RuntimeValue::Float(-0.0)),
            ),
            (
                Element::Double,
                Scalar::F64,
                Rc::new(RuntimeValue::Float(1e100)),
                Rc::new(RuntimeValue::Float(-0.0)),
            ),
            (
                Element::Bool,
                Scalar::Bool,
                Rc::new(RuntimeValue::Bool(true)),
                Rc::new(RuntimeValue::Bool(false)),
            ),
        ] {
            let ty = Scalar::NDArray(element, 2);
            let helper = def(
                "right",
                8,
                vec![x.clone(), y.clone()],
                vec![scalar, scalar],
                scalar,
                var(&y),
            );
            let Some(program) = machine(
                vec![
                    helper.clone(),
                    def(
                        "scan",
                        10,
                        vec![a.clone(), seed.clone()],
                        vec![ty, scalar],
                        ty,
                        app(&scan, vec![var(&a), var(&helper.name), var(&seed)]),
                    ),
                    def(
                        "exclusive",
                        11,
                        vec![a.clone(), seed.clone()],
                        vec![ty, scalar],
                        ty,
                        app(&exclusive, vec![var(&a), var(&helper.name), var(&seed)]),
                    ),
                    def(
                        "axis",
                        12,
                        vec![a.clone(), seed.clone()],
                        vec![ty, scalar],
                        ty,
                        app(&axis, vec![var(&a), int(1), var(&helper.name), var(&seed)]),
                    ),
                ],
                &ops,
            ) else {
                return;
            };
            for index in 1..=3 {
                let host = Rc::new(RuntimeValue::Array(RefCell::new(vec![value.clone(); 4])));
                let owner = NDArray::from_host(host, vec![2, 2]).unwrap();
                let result = program
                    .invoke(index, &[owner.clone(), initial.clone()])
                    .unwrap();
                assert_eq!(Rc::ptr_eq(&result, &owner), index != 3);
                let RuntimeValue::NDArray(nd) = &*result else {
                    panic!()
                };
                let (_, _, data) = nd.machine_stage().unwrap();
                let slots = data
                    .iter()
                    .map(|v| slot(v, scalar).unwrap())
                    .collect::<Vec<_>>();
                let expect = if index == 3 {
                    vec![slot(&value, scalar).unwrap(); 2]
                } else {
                    let mut v = vec![slot(&value, scalar).unwrap(); 4];
                    if index == 2 {
                        v[0] = slot(&initial, scalar).unwrap();
                    }
                    v
                };
                // Source host equality can retain positive zero on a
                // zero-only rewrite; here the nonzero input changes.
                assert_eq!(slots, expect);
            }
        }
    }

    #[test]
    fn actual_ndarray_axis_destination_allocation_bound_and_nonleaf_guard() {
        use super::ndarrays::{Element, Op};
        use crate::runtime::NDArray;
        let a = Name::new("a", 1);
        let axis = Name::new("axis", 2);
        let seed = Name::new("seed", 3);
        let x = Name::new("x", 4);
        let y = Name::new("y", 5);
        let reduce = Name::new("NDArray_reduce_axis", 6);
        let scan = Name::new("NDArray_scan", 7);
        let ops = HashMap::from([
            (reduce.clone(), ArrayOp::ND(Op::ReduceAxis)),
            (scan.clone(), ArrayOp::ND(Op::Scan(false))),
        ]);
        let ty = Scalar::NDArray(Element::Int, 2);
        let combine = lambda(&x, lambda(&y, var(&x)));
        let Some(program) = machine(
            vec![
                def(
                    "axis_fold",
                    10,
                    vec![a.clone(), axis.clone()],
                    vec![ty, Scalar::I32],
                    ty,
                    app(&reduce, vec![var(&a), var(&axis), combine.clone(), int(7)]),
                ),
                def(
                    "prefix",
                    11,
                    vec![a.clone()],
                    vec![ty],
                    ty,
                    app(&scan, vec![var(&a), combine.clone(), int(7)]),
                ),
            ],
            &ops,
        ) else {
            return;
        };
        let original = NDArray::from_host(array(&[]), vec![0, i32::MAX as u64]).unwrap();
        let calls = program.calls();
        assert_eq!(
            program
                .invoke(0, &[original.clone(), host_int(0)])
                .unwrap_err(),
            RuntimeError::ResourceLimit
        );
        assert_eq!(program.calls(), calls);
        let result = program.invoke(0, &[original.clone(), host_int(1)]).unwrap();
        let RuntimeValue::NDArray(nd) = &*result else {
            panic!()
        };
        assert_eq!(nd.machine_shape().unwrap(), vec![0, 1]);
        assert!(Rc::ptr_eq(
            &original,
            &program.invoke(1, std::slice::from_ref(&original)).unwrap()
        ));
        // The source planner schedules a computed seed as a distinct
        // scalar stage. Do not silently report one fused machine call.
        let computed = app(&Name::new("+", 0), vec![var(&seed), int(1)]);
        let nonleaf = def(
            "unsupported",
            12,
            vec![a.clone(), seed.clone()],
            vec![ty, Scalar::I32],
            ty,
            app(&scan, vec![var(&a), combine, computed]),
        );
        assert!(module_ir_with_arrays(&[nonleaf], &ops).is_err());
    }

    #[test]
    fn actual_ndarray_direct_filter_identity_compaction_and_version() {
        use super::ndarrays::{Element, Op};
        use crate::runtime::{ManagedArray, NDArray};
        let a = Name::new("matrix", 1);
        let bound = Name::new("bound", 2);
        let x = Name::new("x", 3);
        let unrelated = Name::new("unrelated", 4);
        let filter = Name::new("NDArray_filter", 5);
        let ops = HashMap::from([(filter.clone(), ArrayOp::ND(Op::Filter))]);
        let two = Scalar::NDArray(Element::Int, 2);
        let one = Scalar::NDArray(Element::Int, 1);
        let callback = lambda(&x, app(&Name::new(">", 0), vec![var(&x), var(&bound)]));
        let body = app(&filter, vec![var(&a), callback]);
        let d = def(
            "select",
            10,
            vec![a.clone(), bound.clone(), unrelated.clone()],
            vec![two, Scalar::I32, Scalar::I32],
            one,
            body,
        );
        let Some(program) = machine(vec![d], &ops) else {
            return;
        };
        for (cutoff, expected, version) in [
            (2, vec![4, 6, 3, 7], 2),
            (-10, vec![4, 1, 6, 3, 2, 7], 1),
            (10, vec![], 1),
        ] {
            let host = Rc::new(RuntimeValue::ManagedArray(ManagedArray::new(
                [4, 1, 6, 3, 2, 7].into_iter().map(host_int).collect(),
            )));
            let owner = NDArray::from_host(host.clone(), vec![2, 3]).unwrap();
            let result = program
                .invoke(0, &[owner.clone(), host_int(cutoff), host_int(999)])
                .unwrap();
            assert!(Rc::ptr_eq(&owner, &result));
            let RuntimeValue::NDArray(a) = &*result else {
                panic!()
            };
            assert_eq!(a.machine_shape().unwrap(), vec![expected.len() as u64]);
            assert_eq!(values(&host), expected);
            let RuntimeValue::ManagedArray(m) = &*host else {
                panic!()
            };
            assert_eq!(m.version(), version);
        }
        let empty = Rc::new(RuntimeValue::ManagedArray(ManagedArray::new(vec![])));
        let owner = NDArray::from_host(empty.clone(), vec![0, 5]).unwrap();
        let result = program
            .invoke(0, &[owner.clone(), host_int(0), host_int(999)])
            .unwrap();
        assert!(Rc::ptr_eq(&owner, &result));
        let RuntimeValue::NDArray(a) = &*result else {
            panic!()
        };
        assert_eq!(a.machine_shape().unwrap(), vec![0]);
        let RuntimeValue::ManagedArray(m) = &*empty else {
            panic!()
        };
        assert_eq!(m.version(), 1);
    }

    #[test]
    fn ndarray_filter_host_guard_rejects_other_descriptor_and_excess_count() {
        use super::ndarrays::Element;
        use crate::runtime::NDArray;
        let first = NDArray::from_host(array(&[1, 2]), vec![1, 2]).unwrap();
        let other = NDArray::from_host(array(&[3, 4]), vec![1, 2]).unwrap();
        let mut descriptors = vec![
            ndarrays::Staged::new(&first, Element::Int, 2).unwrap(),
            ndarrays::Staged::new(&other, Element::Int, 2).unwrap(),
        ];
        let a = descriptors[0].address();
        let b = descriptors[1].address();
        let sig = Signature {
            args: vec![Scalar::NDArray(Element::Int, 2); 2],
            result: Scalar::NDArray(Element::Int, 1),
        };
        let launch = FilterLaunch {
            array_index: 0,
            count: FilterCount::Elements,
        };
        for output in [[b, 1, 0], [a, 3, 0], [0, 0, 0]] {
            assert!(
                launch
                    .finish(
                        output,
                        2,
                        &sig,
                        &[first.clone(), other.clone()],
                        &[],
                        &mut descriptors
                    )
                    .is_err()
            );
        }
        let RuntimeValue::NDArray(owned) = &*first else {
            panic!()
        };
        assert_eq!(owned.machine_shape().unwrap(), vec![1, 2]);
    }

    #[test]
    fn actual_ndarray_descriptor_identity_reshape_and_bounds() {
        use super::ndarrays::{Element, Op};
        use crate::runtime::NDArray;
        let a = Name::new("a", 1);
        let x = Name::new("x", 2);
        let y = Name::new("y", 3);
        let reshape = Name::new("NDArray_from_1d2", 4);
        let fill = Name::new("NDArray_fill", 5);
        let get = Name::new("NDArray_get2", 6);
        let ops = HashMap::from([
            (reshape.clone(), ArrayOp::ND(Op::Reshape(2))),
            (fill.clone(), ArrayOp::ND(Op::Fill)),
            (get.clone(), ArrayOp::ND(Op::Get(2, false))),
        ]);
        let one = Scalar::NDArray(Element::Int, 1);
        let two = Scalar::NDArray(Element::Int, 2);
        let Some(program) = machine(
            vec![
                def(
                    "reshape",
                    10,
                    vec![a.clone(), x.clone(), y.clone()],
                    vec![one, Scalar::I32, Scalar::I32],
                    two,
                    app(&reshape, vec![var(&a), var(&x), var(&y)]),
                ),
                def(
                    "fill",
                    11,
                    vec![a.clone()],
                    vec![two],
                    two,
                    app(&fill, vec![var(&a), int(42)]),
                ),
                def(
                    "read",
                    12,
                    vec![a.clone(), x.clone(), y.clone()],
                    vec![two, Scalar::I32, Scalar::I32],
                    Scalar::I32,
                    app(&get, vec![var(&a), var(&x), var(&y)]),
                ),
            ],
            &ops,
        ) else {
            return;
        };
        let storage = array(&[1, 2, 3, 4, 5, 6]);
        let original = NDArray::from_host(storage.clone(), vec![6]).unwrap();
        let err = program.invoke(0, &[original.clone(), host_int(4), host_int(2)]);
        assert!(matches!(err, Err(RuntimeError::NDArrayValue)));
        let matrix = program
            .invoke(0, &[original.clone(), host_int(2), host_int(3)])
            .unwrap();
        let RuntimeValue::NDArray(old) = &*original else {
            panic!()
        };
        assert!(old.machine_shape().is_err());
        let RuntimeValue::NDArray(new) = &*matrix else {
            panic!()
        };
        assert_eq!(new.machine_shape().unwrap(), vec![2, 3]);
        assert!(Rc::ptr_eq(
            &matrix,
            &program.invoke(1, std::slice::from_ref(&matrix)).unwrap()
        ));
        assert_eq!(values(&storage), vec![42; 6]);
        assert!(
            matches!(&*program.invoke(2,&[matrix.clone(),host_int(1),host_int(2)]).unwrap(),RuntimeValue::Int(n) if *n==42.into())
        );
        assert!(matches!(
            program.invoke(2, &[matrix.clone(), host_int(0), host_int(3)]),
            Err(RuntimeError::Index)
        ));
        assert!(matches!(
            program.invoke(2, &[matrix, host_int(-1), host_int(0)]),
            Err(RuntimeError::Index)
        ));
        assert_eq!(values(&storage), vec![42; 6]);
        assert_eq!(program.calls(), 6);
    }

    #[test]
    fn actual_ndarray_count_dimension_width_and_empty_reshape() {
        use super::ndarrays::{Element, Op};
        use crate::runtime::NDArray;
        let a = Name::new("a", 1);
        let x = Name::new("x", 2);
        let y = Name::new("y", 3);
        let z = Name::new("z", 4);
        let reshape = Name::new("NDArray_from_1d3", 5);
        let count = Name::new("NDArray_count", 6);
        let dimension = Name::new("NDArray_dimension", 7);
        let ops = HashMap::from([
            (reshape.clone(), ArrayOp::ND(Op::Reshape(3))),
            (count.clone(), ArrayOp::ND(Op::Count)),
            (dimension.clone(), ArrayOp::ND(Op::Dimension)),
        ]);
        let one = Scalar::NDArray(Element::Int, 1);
        let three = Scalar::NDArray(Element::Int, 3);
        let Some(program) = machine(
            vec![
                def(
                    "reshape",
                    10,
                    vec![a.clone(), x.clone(), y.clone(), z.clone()],
                    vec![one, Scalar::I32, Scalar::I32, Scalar::I32],
                    three,
                    app(&reshape, vec![var(&a), var(&x), var(&y), var(&z)]),
                ),
                def(
                    "count",
                    11,
                    vec![a.clone()],
                    vec![three],
                    Scalar::I32,
                    app(&count, vec![var(&a)]),
                ),
                def(
                    "dimension",
                    12,
                    vec![a.clone(), x.clone()],
                    vec![three, Scalar::I32],
                    Scalar::I32,
                    app(&dimension, vec![var(&a), var(&x)]),
                ),
            ],
            &ops,
        ) else {
            return;
        };
        let owner = NDArray::from_host(array(&[]), vec![0]).unwrap();
        assert!(matches!(
            program.invoke(
                0,
                &[
                    owner.clone(),
                    host_int(1073741824),
                    host_int(1073741824),
                    host_int(16)
                ]
            ),
            Err(RuntimeError::NDArrayValue)
        ));
        let volume = program
            .invoke(
                0,
                &[
                    owner,
                    host_int(0),
                    host_int(i32::MAX.into()),
                    host_int(i32::MAX.into()),
                ],
            )
            .unwrap();
        let RuntimeValue::NDArray(a) = &*volume else {
            panic!()
        };
        assert_eq!(
            a.machine_shape().unwrap(),
            vec![0, i32::MAX as u64, i32::MAX as u64]
        );
        assert!(
            matches!(&*program.invoke(1,std::slice::from_ref(&volume)).unwrap(),RuntimeValue::Int(n) if *n==0.into())
        );
        assert!(
            matches!(&*program.invoke(2,&[volume.clone(),host_int(2)]).unwrap(),RuntimeValue::Int(n) if *n==i32::MAX.into())
        );
        assert!(matches!(
            program.invoke(2, &[volume, host_int(3)]),
            Err(RuntimeError::Index)
        ));
    }

    #[test]
    fn actual_ndarray_fill_and_get_all_scalar_storage_widths() {
        use super::ndarrays::{Element, Op};
        use crate::runtime::NDArray;
        let a = Name::new("a", 1);
        let v = Name::new("v", 2);
        let fill = Name::new("NDArray_fill", 3);
        let get = Name::new("NDArray_get1", 4);
        let ops = HashMap::from([
            (fill.clone(), ArrayOp::ND(Op::Fill)),
            (get.clone(), ArrayOp::ND(Op::Get(1, false))),
        ]);
        for (element, scalar, value) in [
            (Element::Int, Scalar::I32, host_int(42)),
            (Element::Long, Scalar::I64, host_int(1 << 40)),
            (
                Element::Float,
                Scalar::F32,
                Rc::new(RuntimeValue::Float(1.5)),
            ),
            (
                Element::Double,
                Scalar::F64,
                Rc::new(RuntimeValue::Float(1e100)),
            ),
            (
                Element::Bool,
                Scalar::Bool,
                Rc::new(RuntimeValue::Bool(true)),
            ),
        ] {
            let nd = Scalar::NDArray(element, 1);
            let Some(program) = machine(
                vec![
                    def(
                        "fill",
                        10,
                        vec![a.clone(), v.clone()],
                        vec![nd, scalar],
                        nd,
                        app(&fill, vec![var(&a), var(&v)]),
                    ),
                    def(
                        "read",
                        11,
                        vec![a.clone()],
                        vec![nd],
                        scalar,
                        app(&get, vec![var(&a), int(2)]),
                    ),
                ],
                &ops,
            ) else {
                return;
            };
            let owner = NDArray::from_host(array(&[0, 0, 0]), vec![3]).unwrap();
            let result = program.invoke(0, &[owner.clone(), value.clone()]).unwrap();
            assert!(Rc::ptr_eq(&owner, &result));
            let got = program.invoke(1, &[result]).unwrap();
            assert_eq!(slot(&got, scalar).unwrap(), slot(&value, scalar).unwrap());
        }
    }

    #[test]
    fn actual_ndarray_scalar_and_ordered_partial_writeback() {
        use super::ndarrays::{Element, Op};
        use crate::runtime::NDArray;
        let a = Name::new("a", 1);
        let b = Name::new("b", 2);
        let tmp = Name::new("tmp", 3);
        let fill = Name::new("NDArray_fill", 4);
        let get = Name::new("NDArray_get1", 5);
        let reshape = Name::new("NDArray_from_1d2", 6);
        let count = Name::new("NDArray_count", 7);
        let ops = HashMap::from([
            (fill.clone(), ArrayOp::ND(Op::Fill)),
            (get.clone(), ArrayOp::ND(Op::Get(1, false))),
            (reshape.clone(), ArrayOp::ND(Op::Reshape(2))),
            (count.clone(), ArrayOp::ND(Op::Count)),
        ]);
        let one = Scalar::NDArray(Element::Int, 1);
        let body = Term::new(
            TermNode::Let {
                var_name: tmp,
                var_value: app(&fill, vec![var(&a), int(42)]),
                body: app(&get, vec![var(&b), int(3)]),
                multiplicity: Multiplicity::One,
            },
            default_location(),
        );
        let Some(program) = machine(
            vec![
                def(
                    "partial",
                    10,
                    vec![a.clone(), b],
                    vec![one, one],
                    Scalar::I32,
                    body,
                ),
                def(
                    "reshape_count",
                    11,
                    vec![a.clone()],
                    vec![one],
                    Scalar::I32,
                    app(&count, vec![app(&reshape, vec![var(&a), int(2), int(2)])]),
                ),
            ],
            &ops,
        ) else {
            return;
        };
        let raw = array(&[0, 0, 0, 0]);
        let first = NDArray::from_host(raw.clone(), vec![4]).unwrap();
        let other_raw = array(&[7]);
        let second = NDArray::from_host(other_raw.clone(), vec![1]).unwrap();
        assert!(matches!(
            program.invoke(0, &[first.clone(), second]),
            Err(RuntimeError::Index)
        ));
        assert_eq!(values(&raw), vec![42; 4]);
        assert_eq!(values(&other_raw), vec![7]);
        let RuntimeValue::NDArray(owner) = &*first else {
            panic!()
        };
        assert!(
            matches!(&*program.invoke(1,std::slice::from_ref(&first)).unwrap(),RuntimeValue::Int(n) if *n==4.into())
        );
        assert_eq!(owner.machine_shape().unwrap(), vec![4]); // no return of descriptor => keep owner shape
    }

    #[test]
    fn actual_managed_stage_identity_scalar_writeback_and_snapshot_read() {
        let arr = Name::new("arr", 1);
        let n = Name::new("n", 2);
        let set = Name::new("Array_set", 3);
        let get = Name::new("Array_get", 4);
        let ops = HashMap::from([(set.clone(), ArrayOp::Set), (get.clone(), ArrayOp::Get)]);
        let write = def(
            "write",
            5,
            vec![arr.clone(), n.clone()],
            vec![Scalar::ArrayI32, Scalar::I32],
            Scalar::ArrayI32,
            app(&set, vec![var(&arr), int(1), int(42)]),
        );
        let scalar = def(
            "scalar",
            6,
            vec![arr.clone()],
            vec![Scalar::ArrayI32],
            Scalar::I32,
            app(
                &get,
                vec![app(&set, vec![var(&arr), int(0), int(99)]), int(1)],
            ),
        );
        let read = def(
            "read",
            7,
            vec![arr.clone()],
            vec![Scalar::ArrayI32],
            Scalar::I32,
            app(&get, vec![var(&arr), int(0)]),
        );
        let Some(program) = machine(vec![write, scalar, read], &ops) else {
            return;
        };
        let host = Rc::new(RuntimeValue::ManagedArray(
            crate::runtime::ManagedArray::new(vec![host_int(1), host_int(2), host_int(3)]),
        ));
        let RuntimeValue::ManagedArray(m) = &*host else {
            unreachable!()
        };
        let result = program.invoke(0, &[host.clone(), host_int(0)]).unwrap();
        assert!(Rc::ptr_eq(&result, &host));
        assert_eq!(values(&host), [1, 42, 3]);
        assert_eq!(m.version(), 1);
        let result = program.invoke(0, &[host.clone(), host_int(99)]).unwrap();
        assert!(Rc::ptr_eq(&result, &host));
        assert_eq!(m.version(), 1);
        let scalar = program.invoke(1, std::slice::from_ref(&host)).unwrap();
        assert!(matches!(&*scalar,RuntimeValue::Int(n) if *n==42.into()));
        assert_eq!(values(&host), [99, 42, 3]);
        assert_eq!(m.version(), 2);
        // ReadOnlyBuffer is staged as an ordinary list copy, not owned
        // managed storage; no writeback even when an unchecked caller
        // supplies a view to a writing machine target.
        let fresh = Rc::new(RuntimeValue::ManagedArray(
            crate::runtime::ManagedArray::new(vec![host_int(1), host_int(2), host_int(3)]),
        ));
        let RuntimeValue::ManagedArray(fresh_meta) = &*fresh else {
            unreachable!()
        };
        let nd = crate::runtime::NDArray::from_host(fresh.clone(), vec![3]).unwrap();
        let RuntimeValue::NDArray(nd) = &*nd else {
            unreachable!()
        };
        let view = nd.snapshot().unwrap();
        let result = program.invoke(2, std::slice::from_ref(&view)).unwrap();
        assert!(matches!(&*result,RuntimeValue::Int(n) if *n==1.into()));
        let _ = program.invoke(1, std::slice::from_ref(&view)).unwrap();
        assert_eq!(values(&fresh), [1, 2, 3]);
        assert_eq!(fresh_meta.version(), 0);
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
        let mut arena = [0u32; 9];
        // SAFETY: staged live buffer and exclusive arena remain valid
        // for the complete invocation. Two 3-element maps need 10 slots.
        let (status, _) = unsafe { program.engine.call(4, &[ptr, len, 3], &mut arena) }.unwrap();
        assert_eq!(status, 3);
        assert_eq!(staged.copy(3).map(|v| values(&v)).unwrap(), [1, 0, 3]);
        let mut arena = [0u32; 10];
        // SAFETY: same staging contract; this arena fits exactly.
        let (status, out) = unsafe { program.engine.call(4, &[ptr, len, 3], &mut arena) }.unwrap();
        assert_eq!(status, 0);
        assert_eq!(out[2], 10);
        assert_eq!(arena_result(&arena, out[0], 3, out[2]).unwrap(), &[3, 2, 5]);
    }

    #[test]
    fn actual_filter_selected_owner_prefix_and_nested_allocation() {
        let arr = Name::new("arr", 1);
        let n = Name::new("n", 2);
        let extent = Name::new("extent", 3);
        let x = Name::new("x", 4);
        let filter = Name::new("filter", 5);
        let ops = HashMap::from([(filter.clone(), ArrayOp::Filter(Scalar::I32))]);
        let positive = def(
            "positive",
            6,
            vec![x.clone()],
            vec![Scalar::I32],
            Scalar::Bool,
            app(&Name::new(">", 0), vec![var(&x), int(0)]),
        );
        let bad = def(
            "bad",
            7,
            vec![x.clone()],
            vec![Scalar::I32],
            Scalar::Bool,
            app(
                &Name::new(">", 0),
                vec![app(&Name::new("/", 0), vec![int(10), var(&x)]), int(0)],
            ),
        );
        let direct = def(
            "direct",
            8,
            vec![arr.clone(), n.clone()],
            vec![Scalar::ArrayI32, Scalar::I32],
            Scalar::ArrayI32,
            app(&filter, vec![var(&positive.name), var(&arr), var(&n)]),
        );
        let nested = def(
            "nested",
            9,
            vec![arr.clone(), n.clone(), extent.clone()],
            vec![Scalar::ArrayI32, Scalar::I32, Scalar::I32],
            Scalar::ArrayI32,
            app(&direct.name, vec![var(&arr), var(&n)]),
        );
        let literal = def(
            "literal",
            10,
            vec![arr.clone()],
            vec![Scalar::ArrayI32],
            Scalar::ArrayI32,
            app(&filter, vec![var(&positive.name), var(&arr), int(3)]),
        );
        let failing = def(
            "failing",
            11,
            vec![arr.clone(), n.clone()],
            vec![Scalar::ArrayI32, Scalar::I32],
            Scalar::ArrayI32,
            app(&filter, vec![var(&bad.name), var(&arr), var(&n)]),
        );
        let Some(program) = machine(vec![positive, bad, direct, nested, literal, failing], &ops)
        else {
            return;
        };
        assert!(program.filters[2].is_some());
        assert!(program.filters[3].is_none());
        assert!(program.filters[4].is_some());
        let xs = array(&[5, -2, 3, 7]);
        let result = program.invoke(2, &[xs.clone(), host_int(3)]).unwrap();
        assert!(Rc::ptr_eq(&xs, &result));
        assert_eq!(values(&xs), [5, 3]);
        let managed = Rc::new(RuntimeValue::ManagedArray(
            crate::runtime::ManagedArray::new(vec![
                host_int(5),
                host_int(-2),
                host_int(3),
                host_int(7),
            ]),
        ));
        let RuntimeValue::ManagedArray(m) = &*managed else {
            unreachable!()
        };
        let result = program.invoke(2, &[managed.clone(), host_int(3)]).unwrap();
        assert!(Rc::ptr_eq(&managed, &result));
        assert_eq!(values(&managed), [5, 3]);
        // Source writes staged full extent, then finish_filter truncates.
        assert_eq!(m.version(), 2);
        let result = program.invoke(2, &[managed.clone(), host_int(2)]).unwrap();
        assert!(Rc::ptr_eq(&managed, &result));
        assert_eq!(m.version(), 3);
        for (initial, expected) in [
            (&[1, 2][..], &[1, 2][..]),
            (&[-1, -2][..], &[][..]),
            (&[][..], &[][..]),
        ] {
            let input = array(initial);
            let result = program
                .invoke(2, &[input.clone(), host_int(initial.len() as i64)])
                .unwrap();
            assert!(Rc::ptr_eq(&input, &result));
            assert_eq!(values(&result), expected);
        }
        let xs = array(&[5, -2, 3, 7]);
        let result = program.invoke(4, std::slice::from_ref(&xs)).unwrap();
        assert!(Rc::ptr_eq(&xs, &result));
        assert_eq!(values(&xs), [5, 3]);
        let input = array(&[-1, 2, 3, -4]);
        let result = program
            .invoke(3, &[input.clone(), host_int(4), host_int(2)])
            .unwrap();
        assert!(!Rc::ptr_eq(&input, &result));
        assert_eq!(values(&input), [-1, 2, 3, -4]);
        assert_eq!(values(&result), [2, 3]);
        assert!(matches!(
            program.invoke(3, &[input.clone(), host_int(4), host_int(3)]),
            Err(RuntimeError::Index)
        ));
        for n in [
            host_int(-1),
            host_int(5),
            host_int(4294967296),
            Rc::new(RuntimeValue::Bool(true)),
        ] {
            assert_eq!(
                program.invoke(2, &[input.clone(), n]).unwrap_err(),
                RuntimeError::FilterLength
            );
        }
        assert_eq!(values(&input), [-1, 2, 3, -4]);
        let failure = array(&[2, 0, 3]);
        assert_eq!(
            program
                .invoke(5, &[failure.clone(), host_int(3)])
                .unwrap_err(),
            RuntimeError::ZeroDivision
        );
        assert_eq!(values(&failure), [2, 0, 3]);
        // A selected filter must publish neither an unowned/other input
        // pointer nor a count above requested prefix, even if capacity fits.
        let launch = &program.filters[2].as_ref().unwrap().launch;
        let sig = &program.signatures[2];
        let args = [input.clone(), host_int(3)];
        let mut staged = Buffer::stage(&input, Scalar::I32).unwrap();
        let [ptr, _] = staged.slots();
        for out in [[ptr, 4, 0], [ptr + 4, 2, 0], [0, 2, 0]] {
            assert!(matches!(
                launch.finish(out, 3, sig, &args, std::slice::from_ref(&staged), &mut []),
                Err(RuntimeError::BackendRuntime(_))
            ));
        }
        assert_eq!(values(&input), [-1, 2, 3, -4]);
    }

    #[test]
    fn actual_filter_host_branch_selects_only_taken_stage() {
        let arr = Name::new("arr", 1);
        let n = Name::new("n", 2);
        let extent = Name::new("extent", 3);
        let b = Name::new("b", 4);
        let x = Name::new("x", 5);
        let filter = Name::new("filter", 6);
        let ops = HashMap::from([(filter.clone(), ArrayOp::Filter(Scalar::I32))]);
        let pred = def(
            "positive",
            7,
            vec![x.clone()],
            vec![Scalar::I32],
            Scalar::Bool,
            app(&Name::new(">", 0), vec![var(&x), int(0)]),
        );
        let filtered = app(&filter, vec![var(&pred.name), var(&arr), var(&n)]);
        let branch = |name, id, then, otherwise| {
            def(
                name,
                id,
                vec![arr.clone(), n.clone(), extent.clone(), b.clone()],
                vec![Scalar::ArrayI32, Scalar::I32, Scalar::I32, Scalar::Bool],
                Scalar::ArrayI32,
                Term::new(
                    TermNode::If {
                        cond: var(&b),
                        then,
                        otherwise,
                    },
                    default_location(),
                ),
            )
        };
        let forward = branch("forward", 8, filtered.clone(), var(&arr));
        let reverse = branch("reverse", 9, var(&arr), filtered);
        let Some(program) = machine(vec![pred, forward, reverse], &ops) else {
            return;
        };
        let input = array(&[-1, 2, 3, -4]);
        let call = |i, n, flag| {
            program.invoke(
                i,
                &[
                    input.clone(),
                    host_int(n),
                    host_int(1),
                    Rc::new(RuntimeValue::Bool(flag)),
                ],
            )
        };
        // A bad filter count on an untaken branch must not be validated.
        let unchanged = call(1, -1, false).unwrap();
        assert!(Rc::ptr_eq(&input, &unchanged));
        assert_eq!(values(&input), [-1, 2, 3, -4]);
        assert_eq!(program.calls(), 0);
        let unchanged = call(2, -1, true).unwrap();
        assert!(Rc::ptr_eq(&input, &unchanged));
        assert_eq!(program.calls(), 0);
        // Unrelated last host Int=1 does not truncate selected count=2.
        let result = call(1, 4, true).unwrap();
        assert!(Rc::ptr_eq(&input, &result));
        assert_eq!(values(&input), [2, 3]);
        assert_eq!(program.calls(), 1);
        let result = call(2, 2, false).unwrap();
        assert!(Rc::ptr_eq(&input, &result));
        assert_eq!(values(&input), [2, 3]);
        assert_eq!(program.calls(), 2);
    }

    #[test]
    fn arena_result_is_exact_owned_start_not_arbitrary_pointer() {
        let arena = [0u32, 0, 0, 3, 3, 11, 12, 13];
        let first = arena[2..].as_ptr() as usize as u64;
        let second = arena[5..].as_ptr() as usize as u64;
        assert_ne!(first, second);
        assert!(arena_result(&arena, first, 0, 8).unwrap().is_empty());
        assert_eq!(arena_result(&arena, second, 3, 8).unwrap(), &[11, 12, 13]);
        // Filter reserves capacity but initializes only selected values.
        // Walk the next header by capacity, never by selected count.
        let filtered_then_map = [4u32, 2, 5, 3, 0, 0, 2, 2, 6, 4];
        let filtered = filtered_then_map[2..].as_ptr() as usize as u64;
        let mapped = filtered_then_map[8..].as_ptr() as usize as u64;
        assert_eq!(
            arena_result(&filtered_then_map, filtered, 2, 10).unwrap(),
            &[5, 3]
        );
        assert_eq!(
            arena_result(&filtered_then_map, mapped, 2, 10).unwrap(),
            &[6, 4]
        );
        assert!(arena_result(&filtered_then_map, filtered, 4, 10).is_err());
        for (addr, len, used) in [
            (0, 3, 8),
            (second + 4, 2, 8),
            (second, 2, 8),
            (second, 3, 7),
            (second, 3, 9),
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
