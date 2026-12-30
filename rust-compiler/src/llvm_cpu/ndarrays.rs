//! CPU NDArray descriptor ABI, staged against owned host storage. The
//! LLVM engine can access only live, aligned Rust allocations.
use super::*;
use crate::runtime::{NDArray, ndarray_shape_info as shape_info};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Element {
    Int,
    Float,
    Long,
    Double,
    Bool,
}
impl Element {
    pub(super) fn scalar(self) -> Scalar {
        match self {
            Self::Int => Scalar::I32,
            Self::Float => Scalar::F32,
            Self::Long => Scalar::I64,
            Self::Double => Scalar::F64,
            Self::Bool => Scalar::Bool,
        }
    }
    fn storage_ir(self) -> &'static str {
        if self == Self::Bool {
            "i8"
        } else {
            self.scalar().ir()
        }
    }
}
pub(super) fn nd_type(args: &[Type]) -> Result<Scalar, String> {
    let element = match arrays::element_type(&args[0])? {
        Scalar::I32 => Element::Int,
        Scalar::F32 => Element::Float,
        Scalar::I64 => Element::Long,
        Scalar::F64 => Element::Double,
        Scalar::Bool => Element::Bool,
        _ => return Err("LLVM NDArray scalar element required".into()),
    };
    let TypeNode::Constructor { name, args, .. } = &*args[1].node else {
        return Err("LLVM NDArray concrete rank required".into());
    };
    let rank = match (name.pretty(), args.is_empty()) {
        ("Rank1" | "NDArray_Rank1", true) => 1,
        ("Rank2" | "NDArray_Rank2", true) => 2,
        ("Rank3" | "NDArray_Rank3", true) => 3,
        _ => return Err("LLVM NDArray concrete rank required".into()),
    };
    Ok(Scalar::NDArray(element, rank))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Op {
    Get(u8, bool),
    Set(u8),
    Count,
    Dimension,
    Fill,
    MapRows,
    Map,
    ZipWith,
    Scan(bool),
    ReduceAxis,
    Reduce,
    Discard,
    Filter,
    Reshape(u8),
}
pub(super) fn pattern(name: &str) -> Option<(Op, &'static str, &'static [&'static str])> {
    Some(match name {
        "NDArray_get1" => (Op::Get(1, true), "arr.get(i)", &["_evidence", "arr", "i"]),
        "NDArray_get2" => (
            Op::Get(2, true),
            "arr.get(row, col)",
            &["_evidence", "arr", "row", "col"],
        ),
        "NDArray_get3" => (
            Op::Get(3, true),
            "arr.get(depth, row, col)",
            &["_evidence", "arr", "depth", "row", "col"],
        ),
        "NDArray_take1" => (Op::Get(1, false), "arr.get(i)", &["arr", "i"]),
        "NDArray_take2" => (
            Op::Get(2, false),
            "arr.get(row, col)",
            &["arr", "row", "col"],
        ),
        "NDArray_take3" => (
            Op::Get(3, false),
            "arr.get(depth, row, col)",
            &["arr", "depth", "row", "col"],
        ),
        "NDArray_set1" => (Op::Set(1), "arr.set(i, value)", &["arr", "i", "value"]),
        "NDArray_set2" => (
            Op::Set(2),
            "arr.set(row, col, value)",
            &["arr", "row", "col", "value"],
        ),
        "NDArray_set3" => (
            Op::Set(3),
            "arr.set(depth, row, col, value)",
            &["arr", "depth", "row", "col", "value"],
        ),
        "NDArray_discard" => (Op::Discard, "arr.discard()", &["arr"]),
        "NDArray_count" => (Op::Count, "arr.elements", &["arr"]),
        "NDArray_dimension" => (Op::Dimension, "arr.dimension(axis)", &["arr", "axis"]),
        "NDArray_reduce" => (
            Op::Reduce,
            "arr.reduce(f, z)",
            &["_evidence", "arr", "f", "z"],
        ),
        "NDArray_filter" => (Op::Filter, "arr.filter(f)", &["_evidence", "arr", "f"]),
        "NDArray_map" => (Op::Map, "arr.map(f)", &["_evidence", "arr", "f"]),
        "NDArray_zipWith" => (
            Op::ZipWith,
            "arr.zipWith(other, f)",
            &["_evidence", "_evidence", "arr", "other", "f"],
        ),
        "NDArray_scan" => (
            Op::Scan(false),
            "arr.scan(f, z)",
            &["_evidence", "arr", "f", "z"],
        ),
        "NDArray_scan_exclusive" => (
            Op::Scan(true),
            "arr.scan(f, z, exclusive=True)",
            &["_evidence", "arr", "f", "z"],
        ),
        "NDArray_reduce_axis" => (
            Op::ReduceAxis,
            "arr.reduce_axis(axis, f, z)",
            &["_evidence", "arr", "axis", "f", "z"],
        ),
        "NDArray_map_rows" => (Op::MapRows, "arr.map_rows(f)", &["_evidence", "arr", "f"]),
        "NDArray_fill" => (Op::Fill, "arr.fill(value)", &["arr", "value"]),
        "NDArray_to_1d" => (Op::Reshape(1), "arr.to_1d()", &["arr"]),
        "NDArray_from_1d2" => (
            Op::Reshape(2),
            "arr.from_1d2(rows, cols)",
            &["arr", "rows", "cols"],
        ),
        "NDArray_from_1d3" => (
            Op::Reshape(3),
            "arr.from_1d3(depth, rows, cols)",
            &["arr", "depth", "rows", "cols"],
        ),
        _ => return None,
    })
}

#[derive(Clone, Debug)]
enum AxisOperand {
    Parameter(usize, Name),
    Literal(BigInt),
}
impl AxisOperand {
    fn host(&self, args: &[Rc<RuntimeValue>], rank: usize) -> Result<usize, RuntimeError> {
        let n = match self {
            Self::Parameter(i, _) => match &*args[*i] {
                RuntimeValue::Int(n) => n,
                _ => return Err(RuntimeError::Index),
            },
            Self::Literal(n) => n,
        };
        usize::try_from(n)
            .ok()
            .filter(|&x| x < rank)
            .ok_or(RuntimeError::Index)
    }
}
#[derive(Clone, Debug)]
enum PlanKind {
    Map,
    ZipWith,
    Scan { exclusive: bool, initial: Term },
    ReduceAxis { axis: AxisOperand, initial: Term },
}

/// Extract an exact linked collective application, with optional erased
/// Copy evidence. This does not infer a type from an intrinsic's spelling.
fn plan_application<'a>(
    t: &'a Term,
    ops: &HashMap<Name, arrays::ArrayOp>,
) -> Option<(Op, Vec<&'a Term>)> {
    let mut term = peel(t).ok()?;
    let mut args = vec![];
    while let TermNode::Application { fun, arg } = &*term.node {
        args.push(arg);
        if args.len() > 5 {
            return None;
        }
        term = peel(fun).ok()?;
    }
    let TermNode::Var { name } = &*term.node else {
        return None;
    };
    let arrays::ArrayOp::ND(op) = ops.get(name)? else {
        return None;
    };
    let (arity, evidence) = match op {
        Op::Map => (2, 1),
        Op::ZipWith => (3, 2),
        Op::Scan(_) => (3, 1),
        Op::ReduceAxis => (4, 1),
        _ => return None,
    };
    args.reverse();
    if args.len() == arity + evidence {
        if !args[..evidence]
            .iter()
            .all(|t| matches!(peel(t).ok().map(|t| &*t.node), Some(TermNode::Var { .. })))
        {
            return None;
        }
        args.drain(..evidence);
    }
    (args.len() == arity).then_some((*op, args))
}

/// ArrayPlan destination stage. Only exact linked applications are
/// admitted here. The ordinary checked signature and machine stage
/// signature are deliberately separate. Fused callbacks execute in
/// source dependency order in one destination loop, not separate calls.
#[derive(Clone, Debug)]
pub(super) struct PlanEntry {
    indices: Vec<usize>,
    input_count: usize,
    /// Intermediate inline callbacks, innermost first.
    prefix: Vec<Term>,
    callback: Term,
    kind: PlanKind,
}
impl PlanEntry {
    pub(super) fn select(def: &Definition, ops: &HashMap<Name, arrays::ArrayOp>) -> Option<Self> {
        // A straight-line chain may use linear lets instead of nested
        // maps. Consume aliases in reverse lexical order, only in the
        // array operand of a map; no substitution across scalar binders.
        let mut term = peel(&def.body).ok()?;
        let mut aliases = vec![];
        while let TermNode::Let {
            var_name,
            var_value,
            body,
            multiplicity,
        } = &*term.node
        {
            if *multiplicity != Multiplicity::One || aliases.len() >= MAX_DEPTH {
                return None;
            }
            if !matches!(plan_application(var_value, ops)?.0, Op::Map | Op::ZipWith) {
                return None;
            }
            aliases.push((var_name, var_value));
            term = peel(body).ok()?;
        }
        let eliminated = aliases
            .iter()
            .map(|(name, _)| (*name).clone())
            .collect::<Vec<_>>();
        let mut outer = vec![];
        let (op, args) = loop {
            let (op, args) = plan_application(term, ops)?;
            if matches!(op, Op::Map) {
                let mut source = args[0];
                if let Some((name, value)) = aliases.last()
                    && matches!(&*peel(source).ok()?.node, TermNode::Var { name: n } if n == *name)
                {
                    source = value;
                    aliases.pop();
                }
                if let Some((Op::Map | Op::ZipWith, _)) = plan_application(source, ops) {
                    if outer.len() >= MAX_DEPTH
                        || !matches!(&*peel(args[1]).ok()?.node, TermNode::Abstraction { .. })
                    {
                        return None;
                    }
                    outer.push(args[1].clone());
                    term = peel(source).ok()?;
                    continue;
                }
            }
            break (op, args);
        };
        // Any unscheduled binding or non-inline callback would require a
        // different stage schedule. Never pretend that it was fused.
        if !aliases.is_empty() || (!outer.is_empty() && !matches!(op, Op::Map | Op::ZipWith)) {
            return None;
        }
        let count = if matches!(op, Op::ZipWith) { 2 } else { 1 };
        let arity = args.len();
        let Scalar::NDArray(_, rank) = def.sig.result else {
            return None;
        };
        let mut indices = vec![];
        for arg in &args[..count] {
            let TermNode::Var { name } = &*peel(arg).ok()?.node else {
                return None;
            };
            let index = def.params.iter().position(|p| p == name)?;
            if !matches!(def.sig.args[index], Scalar::NDArray(_, r) if r == rank) {
                return None;
            }
            // Source variable traversal deduplicates the same input.
            // Checked linear code cannot pass the same owner twice.
            if indices.contains(&index) {
                return None;
            }
            indices.push(index);
        }
        let callback_index = if matches!(op, Op::ReduceAxis) {
            2
        } else {
            count
        };
        let mut callback = args[callback_index].clone();
        let mut prefix = vec![];
        if !outer.is_empty() {
            if !matches!(&*peel(&callback).ok()?.node, TermNode::Abstraction { .. }) {
                return None;
            }
            prefix.push(callback);
            outer.reverse();
            callback = outer.pop()?;
            prefix.extend(outer);
        }
        // Non-leaf scalar operands in the reference become distinct
        // stages. Do not silently fuse them here.
        let initial = || -> Option<Term> {
            let t = peel(args[arity - 1]).ok()?;
            matches!(&*t.node, TermNode::Var { .. } | TermNode::Literal { .. }).then(|| t.clone())
        };
        let kind = match op {
            Op::Map => PlanKind::Map,
            Op::ZipWith => PlanKind::ZipWith,
            Op::Scan(exclusive) if def.sig.args[indices[0]] == def.sig.result => PlanKind::Scan {
                exclusive,
                initial: initial()?,
            },
            Op::ReduceAxis if def.sig.args[indices[0]] == def.sig.result => {
                let t = peel(args[1]).ok()?;
                let axis = match &*t.node {
                    TermNode::Var { name } => {
                        let i = def.params.iter().position(|p| p == name)?;
                        if def.sig.args[i] != Scalar::I32 {
                            return None;
                        }
                        indices.push(i);
                        AxisOperand::Parameter(i, name.clone())
                    }
                    TermNode::Literal {
                        literal: CoreValue::Int(n),
                        ..
                    } => AxisOperand::Literal(n.0.clone()),
                    _ => return None,
                };
                PlanKind::ReduceAxis {
                    axis,
                    initial: initial()?,
                }
            }
            _ => return None,
        };
        // Scalar captures follow the inputs. The source lowerer does not
        // allow a callback to capture an owned NDArray.
        fn collect(
            t: &Term,
            def: &Definition,
            bound: &mut Vec<Name>,
            eliminated: &[Name],
            out: &mut Vec<usize>,
            depth: usize,
        ) -> Option<()> {
            if depth > MAX_DEPTH {
                return None;
            }
            match &*peel(t).ok()?.node {
                TermNode::Var { name } if !bound.contains(name) => {
                    if eliminated.contains(name) {
                        return None;
                    }
                    if let Some(i) = def.params.iter().position(|p| p == name) {
                        if !matches!(
                            def.sig.args[i],
                            Scalar::I32 | Scalar::I64 | Scalar::F32 | Scalar::F64 | Scalar::Bool
                        ) {
                            return None;
                        }
                        if !out.contains(&i) {
                            out.push(i);
                        }
                    }
                }
                TermNode::Application { fun, arg } => {
                    collect(fun, def, bound, eliminated, out, depth + 1)?;
                    collect(arg, def, bound, eliminated, out, depth + 1)?;
                }
                TermNode::Abstraction { var_name, body } => {
                    bound.push(var_name.clone());
                    collect(body, def, bound, eliminated, out, depth + 1)?;
                    bound.pop();
                }
                TermNode::Let {
                    var_name,
                    var_value,
                    body,
                    ..
                } => {
                    collect(var_value, def, bound, eliminated, out, depth + 1)?;
                    bound.push(var_name.clone());
                    collect(body, def, bound, eliminated, out, depth + 1)?;
                    bound.pop();
                }
                TermNode::If {
                    cond,
                    then,
                    otherwise,
                } => {
                    collect(cond, def, bound, eliminated, out, depth + 1)?;
                    collect(then, def, bound, eliminated, out, depth + 1)?;
                    collect(otherwise, def, bound, eliminated, out, depth + 1)?;
                }
                TermNode::Literal { .. } | TermNode::Var { .. } => (),
                _ => return None,
            }
            Some(())
        }
        for t in prefix.iter().chain(std::iter::once(&callback)) {
            collect(t, def, &mut vec![], &eliminated, &mut indices, 0)?;
        }
        if let PlanKind::Scan { initial, .. } | PlanKind::ReduceAxis { initial, .. } = &kind {
            collect(initial, def, &mut vec![], &eliminated, &mut indices, 0)?;
        }
        Some(Self {
            indices,
            input_count: count,
            prefix,
            callback,
            kind,
        })
    }
    pub(super) fn signature(&self, sig: &Signature) -> Signature {
        let mut args = self
            .indices
            .iter()
            .map(|&i| sig.args[i])
            .collect::<Vec<_>>();
        args.push(sig.result);
        Signature {
            args,
            result: sig.result,
        }
    }
    pub(super) fn stage(&self, def: &Definition) -> Definition {
        let mut stage = def.clone();
        stage.sig = self.signature(&def.sig);
        stage.params = self
            .indices
            .iter()
            .map(|&i| def.params[i].clone())
            .collect();
        stage
    }
    pub(super) fn arguments(
        &self,
        sig: &Signature,
        args: &[Rc<RuntimeValue>],
    ) -> Result<Vec<Rc<RuntimeValue>>, RuntimeError> {
        let mut values = self
            .indices
            .iter()
            .map(|&i| args[i].clone())
            .collect::<Vec<_>>();
        let RuntimeValue::NDArray(source) = &*values[0] else {
            return Err(RuntimeError::NDArrayValue);
        };
        let mut shape = source.machine_shape()?;
        if self.input_count == 2 {
            let RuntimeValue::NDArray(other) = &*values[1] else {
                return Err(RuntimeError::NDArrayValue);
            };
            if other.machine_shape()? != shape {
                return Err(RuntimeError::NDArrayValue);
            }
        }
        let destination = if let PlanKind::ReduceAxis { axis, .. } = &self.kind {
            // Validate actual host Int before narrowing or allocating.
            let axis = axis.host(args, shape.len())?;
            shape[axis] = 1;
            NDArray::machine_destination(shape)?
        } else if sig.args[self.indices[0]] == sig.result {
            values[0].clone()
        } else {
            NDArray::machine_destination(shape)?
        };
        values.push(destination);
        Ok(values)
    }
}

#[repr(C)]
struct Descriptor {
    data: *mut u8,
    offset: i64,
    rank: i64,
    shape: [i64; 3],
    strides: [i64; 3],
    error: i64,
}
enum Data {
    Byte(Vec<u8>),
    Word(Vec<u32>),
    Wide(Vec<u64>),
}
impl Data {
    fn address(&mut self) -> *mut u8 {
        match self {
            Self::Byte(v) => v.as_mut_ptr(),
            Self::Word(v) => v.as_mut_ptr().cast(),
            Self::Wide(v) => v.as_mut_ptr().cast(),
        }
    }
    fn slots(&self) -> Vec<u64> {
        match self {
            Self::Byte(v) => v.iter().map(|&x| u64::from(x)).collect(),
            Self::Word(v) => v.iter().map(|&x| u64::from(x)).collect(),
            Self::Wide(v) => v.clone(),
        }
    }
}
pub(super) struct Staged {
    descriptor: Box<Descriptor>,
    data: Data,
    owner: Rc<RuntimeValue>,
    element: Element,
    count: usize,
    shape: Vec<u64>,
}
impl Staged {
    pub(super) fn new(
        owner: &Rc<RuntimeValue>,
        element: Element,
        rank: u8,
    ) -> Result<Self, RuntimeError> {
        let RuntimeValue::NDArray(array) = &**owner else {
            return Err(RuntimeError::NDArrayValue);
        };
        let (shape, strides, values) = array.machine_stage()?;
        if shape.len() != usize::from(rank) {
            return Err(RuntimeError::NDArrayValue);
        }
        let count = values.len();
        let slots = values
            .iter()
            .map(|v| {
                if matches!(element, Element::Int | Element::Long)
                    && !matches!(&**v, RuntimeValue::Int(_) | RuntimeValue::Bool(_))
                {
                    return Err(RuntimeError::TypeError);
                }
                slot(v, element.scalar())
            })
            .collect::<Result<Vec<_>, _>>()?;
        let mut data = match element {
            Element::Bool => {
                let mut d = Vec::with_capacity(count.max(1));
                d.extend(slots.iter().map(|&n| n as u8));
                Data::Byte(d)
            }
            Element::Int | Element::Float => {
                let mut d = Vec::with_capacity(count.max(1));
                d.extend(slots.iter().map(|&n| n as u32));
                Data::Word(d)
            }
            Element::Long | Element::Double => {
                let mut d = Vec::with_capacity(count.max(1));
                d.extend(slots);
                Data::Wide(d)
            }
        };
        let mut descriptor = Box::new(Descriptor {
            data: data.address(),
            offset: 0,
            rank: i64::from(rank),
            shape: [1; 3],
            strides: [1; 3],
            error: 0,
        });
        for (i, (&dimension, &stride)) in shape.iter().zip(&strides).enumerate() {
            descriptor.shape[i] = dimension as i64;
            descriptor.strides[i] = stride as i64;
        }
        Ok(Self {
            descriptor,
            data,
            owner: owner.clone(),
            element,
            count,
            shape,
        })
    }
    pub(super) fn address(&mut self) -> u64 {
        (&mut *self.descriptor as *mut Descriptor) as usize as u64
    }
    pub(super) fn matches(&self, address: u64, element: Element) -> bool {
        address == (&*self.descriptor as *const Descriptor) as usize as u64
            && element == self.element
    }
    fn array(&self) -> &NDArray {
        let RuntimeValue::NDArray(a) = &*self.owner else {
            unreachable!()
        };
        a
    }
    pub(super) fn writeback(&mut self) -> Result<(), RuntimeError> {
        let d = &*self.descriptor;
        if d.error == 1 {
            return Err(RuntimeError::Index);
        }
        if d.error != 0
            || d.offset != 0
            || d.data != self.data.address()
            || !(1..=3).contains(&d.rank)
        {
            return Err(RuntimeError::NDArrayValue);
        }
        let shape = d.shape[..d.rank as usize]
            .iter()
            .map(|&n| u64::try_from(n).map_err(|_| RuntimeError::NDArrayValue))
            .collect::<Result<Vec<_>, _>>()?;
        let (strides, count) = shape_info(&shape)?;
        if count != self.count || strides.iter().zip(&d.strides).any(|(&s, &v)| s as i64 != v) {
            return Err(RuntimeError::NDArrayValue);
        }
        let values = self
            .data
            .slots()
            .into_iter()
            .map(|n| {
                Rc::new(match self.element {
                    Element::Bool => RuntimeValue::Bool(n != 0),
                    Element::Int => RuntimeValue::Int((n as u32 as i32).into()),
                    Element::Float => RuntimeValue::Float(f64::from(f32::from_bits(n as u32))),
                    Element::Long => RuntimeValue::Int((n as i64).into()),
                    Element::Double => RuntimeValue::Float(f64::from_bits(n)),
                })
            })
            .collect();
        self.array().machine_write(values)?;
        self.shape = shape;
        Ok(())
    }
    pub(super) fn finish(self, rank: u8) -> Result<Rc<RuntimeValue>, RuntimeError> {
        if self.shape.len() != usize::from(rank) {
            return Err(RuntimeError::NDArrayValue);
        }
        if self.array().machine_shape()? == self.shape {
            Ok(self.owner)
        } else {
            self.array().reshape(self.shape.clone())
        }
    }
}

impl Emitter<'_> {
    fn nd_field(&mut self, a: &Value, field: u8, axis: Option<&Value>) -> Value {
        let suffix = axis
            .map(|idx| format!(", i64 {}", idx.text))
            .unwrap_or_default();
        self.reg(Scalar::Ptr, format!("getelementptr {{ ptr, i64, i64, [3 x i64], [3 x i64], i64 }}, ptr {}, i32 0, i32 {field}{suffix}",a.text))
    }
    fn nd_load(&mut self, a: &Value, field: u8, axis: Option<&Value>) -> Value {
        let ptr = self.nd_field(a, field, axis);
        let ty = if field == 0 { Scalar::Ptr } else { Scalar::I64 };
        self.reg(ty, format!("load {}, ptr {}, align 8", ty.ir(), ptr.text))
    }
    fn nd_store(&mut self, a: &Value, field: u8, axis: Option<&Value>, v: &Value) {
        let ptr = self.nd_field(a, field, axis);
        self.line(format!("store {}, ptr {}, align 8", v.typed(), ptr.text));
    }
    fn nd_count(&mut self, a: &Value, rank: u8) -> Value {
        let mut count = Value::new(Scalar::I64, "1");
        for i in 0..rank {
            let size = self.nd_load(a, 3, Some(&Value::new(Scalar::I64, i.to_string())));
            count = self.op("mul", &count, &size, Scalar::I64);
        }
        count
    }
    fn nd_element_ptr(&mut self, a: &Value, element: Element, offset: &Value) -> Value {
        let data = self.nd_load(a, 0, None);
        self.reg(
            Scalar::Ptr,
            format!(
                "getelementptr {}, ptr {}, i64 {}",
                element.storage_ir(),
                data.text,
                offset.text
            ),
        )
    }
    fn nd_read(&mut self, p: &Value, element: Element) -> Value {
        if element == Element::Bool {
            let v = self.raw_reg(format!("load i8, ptr {}, align 1", p.text));
            self.reg(Scalar::Bool, format!("trunc i8 {v} to i1"))
        } else {
            self.reg(
                element.scalar(),
                format!(
                    "load {}, ptr {}, align {}",
                    element.storage_ir(),
                    p.text,
                    if matches!(element, Element::Long | Element::Double) {
                        8
                    } else {
                        4
                    }
                ),
            )
        }
    }
    fn nd_write(&mut self, p: &Value, element: Element, v: &Value) {
        let (typed, align) = if element == Element::Bool {
            let byte = self.raw_reg(format!("zext i1 {} to i8", v.text));
            (format!("i8 {byte}"), 1)
        } else {
            (
                v.typed(),
                if matches!(element, Element::Long | Element::Double) {
                    8
                } else {
                    4
                },
            )
        };
        self.line(format!("store {typed}, ptr {}, align {align}", p.text));
    }

    /// Inline a sequential row callback using a private, non-escaping
    /// descriptor. Its allocation is hoisted to the function entry so an
    /// inline nested map_rows cannot grow the machine stack on each row.
    fn nd_map_rows(
        &mut self,
        a: &Value,
        element: Element,
        callback: &Term,
        env: &HashMap<Name, Value>,
        depth: usize,
    ) -> Result<Value, String> {
        let TermNode::Abstraction {
            var_name: index_name,
            body,
        } = &*peel(callback)?.node
        else {
            return Err("LLVM NDArray map_rows requires inline two-argument lambda".into());
        };
        let TermNode::Abstraction {
            var_name: row_name,
            body,
        } = &*peel(body)?.node
        else {
            return Err("LLVM NDArray map_rows requires inline two-argument lambda".into());
        };
        // Remove all outer owned descriptors from the callback's lexical
        // environment. Its locally bound row and any derived local value
        // remain available, including during nested inline callbacks.
        let mut row_env = env.clone();
        row_env.retain(|_, v| !matches!(v.logical, Scalar::NDArray(..)));
        let name = format!("%v{}", self.next);
        self.next += 1;
        let entry = self
            .code
            .rfind("entry:\n")
            .ok_or("LLVM map_rows missing function entry")?
            + "entry:\n".len();
        self.code.insert_str(
            entry,
            &format!("  {name} = alloca {{ ptr, i64, i64, [3 x i64], [3 x i64], i64 }}, align 8\n"),
        );
        let row = Value::new(Scalar::NDArray(element, 1), name);
        let zero = Value::new(Scalar::I64, "0");
        let one = Value::new(Scalar::I64, "1");
        let rows = self.nd_load(a, 3, Some(&zero));
        let cols = self.nd_load(a, 3, Some(&one));
        let base = self.nd_load(a, 1, None);
        let data = self.nd_load(a, 0, None);
        let fuel_ptr = self.reg(Scalar::Ptr, "getelementptr i64, ptr %state, i64 1");
        let from = self.block.clone();
        let test = self.label_name();
        let check_fuel = self.label_name();
        let body_label = self.label_name();
        let exhausted = self.label_name();
        let latch = self.label_name();
        let failed = self.label_name();
        let done = self.label_name();
        self.branch(&test);
        self.start(&test);
        let next = format!("%row_next{}", self.next);
        let idx = self.reg(
            Scalar::I64,
            format!("phi i64 [ 0, %{from} ], [ {next}, %{latch} ]"),
        );
        let within = self.op("icmp ult", &idx, &rows, Scalar::Bool);
        self.cond(&within, &check_fuel, &done);
        self.start(check_fuel);
        let fuel = self.reg(
            Scalar::I64,
            format!("load i64, ptr {}, align 8", fuel_ptr.text),
        );
        let has_fuel = self.op("icmp ne", &fuel, &zero, Scalar::Bool);
        self.cond(&has_fuel, &body_label, &exhausted);
        self.start(exhausted);
        self.line("store i64 3, ptr %state, align 8");
        self.branch(&done);
        self.start(body_label);
        let remaining = self.op("sub", &fuel, &one, Scalar::I64);
        self.line(format!(
            "store {}, ptr {}, align 8",
            remaining.typed(),
            fuel_ptr.text
        ));
        let delta = self.op("mul", &idx, &cols, Scalar::I64);
        let offset = self.op("add", &base, &delta, Scalar::I64);
        self.nd_store(&row, 0, None, &data);
        self.nd_store(&row, 1, None, &offset);
        self.nd_store(&row, 2, None, &one);
        self.nd_store(&row, 5, None, &zero);
        for axis in 0..3 {
            let at = Value::new(Scalar::I64, axis.to_string());
            self.nd_store(&row, 3, Some(&at), if axis == 0 { &cols } else { &one });
            self.nd_store(&row, 4, Some(&at), &one);
        }
        let idx32 = self.cast(idx.clone(), Scalar::I32)?;
        row_env.insert(index_name.clone(), idx32);
        row_env.insert(row_name.clone(), row.clone());
        let result = self.expr(body, &mut row_env, depth + 1)?;
        if result.logical != row.logical {
            return Err("LLVM NDArray map_rows callback must return its rank-one row".into());
        }
        let mut valid = self.op("icmp eq", &result, &row, Scalar::Bool);
        for (field, axis, expected) in [
            (0, None, &data),
            (1, None, &offset),
            (2, None, &one),
            (3, Some(&zero), &cols),
            (4, Some(&zero), &one),
        ] {
            let actual = self.nd_load(&row, field, axis);
            let equal = self.op("icmp eq", &actual, expected, Scalar::Bool);
            valid = self.op("and", &valid, &equal, Scalar::Bool);
        }
        // Never dereference the callback result. Only the known local
        // descriptor is inspected. Preserve a local bounds error even
        // if first-error guarding returned a null result.
        let local = self.nd_load(&row, 5, None);
        let state = self.reg(Scalar::I64, "load i64, ptr %state, align 8");
        let clean = self.op("icmp eq", &state, &zero, Scalar::Bool);
        let local_ok = self.op("icmp eq", &local, &zero, Scalar::Bool);
        let valid = self.op("and", &valid, &local_ok, Scalar::Bool);
        let good = self.op("and", &clean, &valid, Scalar::Bool);
        self.cond(&good, &latch, &failed);
        self.start(failed);
        let error = self.reg(
            Scalar::I64,
            format!("select i1 {}, i64 2, i64 {}", local_ok.text, local.text),
        );
        self.nd_store(a, 5, None, &error);
        let new_state = self.reg(
            Scalar::I64,
            format!("select i1 {}, i64 6, i64 {}", clean.text, state.text),
        );
        self.line(format!("store {}, ptr %state, align 8", new_state.typed()));
        self.branch(&done);
        self.start(&latch);
        self.line(format!("{next} = add i64 {}, 1", idx.text));
        self.branch(&test);
        self.start(done);
        Ok(a.clone())
    }

    pub(super) fn nd_destination_plan(
        &mut self,
        plan: &PlanEntry,
        def: &Definition,
        env: &HashMap<Name, Value>,
    ) -> Result<Value, String> {
        let Scalar::NDArray(output, rank) = def.sig.result else {
            return Err("LLVM plan output type".into());
        };
        let dst = Value::new(def.sig.result, format!("%arg{}", def.params.len()));
        let inputs = def.params[..plan.input_count]
            .iter()
            .map(|n| env[n].clone())
            .collect::<Vec<_>>();
        let zero = Value::new(Scalar::I64, "0");
        let one = Value::new(Scalar::I64, "1");
        // Host stages only validated live descriptors; additionally
        // verify rank and matching extents before accessing any cells.
        let mut valid = Value::new(Scalar::Bool, "true");
        for a in inputs.iter().chain(std::iter::once(&dst)) {
            let nonnull = self.reg(Scalar::Bool, format!("icmp ne ptr {}, null", a.text));
            valid = self.op("and", &valid, &nonnull, Scalar::Bool);
        }
        let check = self.label_name();
        let active = self.label_name();
        let invalid = self.label_name();
        let failed = self.label_name();
        let exit = self.label_name();
        self.cond(&valid, &check, &invalid);
        self.start(&check);
        let mut valid = Value::new(Scalar::Bool, "true");
        let rank_value = Value::new(Scalar::I64, rank.to_string());
        let selected_axis = if let PlanKind::ReduceAxis { axis, .. } = &plan.kind {
            let value = match axis {
                AxisOperand::Parameter(_, name) => self.cast(env[name].clone(), Scalar::I64)?,
                AxisOperand::Literal(n) => Value::new(Scalar::I64, bits(n, 64).to_string()),
            };
            let within = self.op("icmp ult", &value, &rank_value, Scalar::Bool);
            valid = self.op("and", &valid, &within, Scalar::Bool);
            Some(value)
        } else {
            None
        };
        for a in inputs.iter().chain(std::iter::once(&dst)) {
            let actual_rank = self.nd_load(a, 2, None);
            let same = self.op("icmp eq", &actual_rank, &rank_value, Scalar::Bool);
            valid = self.op("and", &valid, &same, Scalar::Bool);
            for axis in 0..rank {
                let axis = Value::new(Scalar::I64, axis.to_string());
                let size = self.nd_load(a, 3, Some(&axis));
                let expected = self.nd_load(&dst, 3, Some(&axis));
                let size = if let Some(selected_axis) = &selected_axis {
                    let selected = self.op("icmp eq", &axis, selected_axis, Scalar::Bool);
                    self.reg(
                        Scalar::I64,
                        format!("select i1 {}, i64 1, {}", selected.text, size.typed()),
                    )
                } else {
                    size
                };
                let same = self.op("icmp eq", &size, &expected, Scalar::Bool);
                valid = self.op("and", &valid, &same, Scalar::Bool);
            }
        }
        self.cond(&valid, &active, &invalid);
        self.start(&invalid);
        self.line("store i64 6, ptr %state, align 8");
        self.branch(&failed);
        self.start(&active);
        let count = self.nd_count(&dst, rank);
        let scalar = output.scalar();
        let initial = match &plan.kind {
            PlanKind::Scan { initial, .. } | PlanKind::ReduceAxis { initial, .. } => {
                let value = self.expr(initial, &mut env.clone(), 0)?;
                Some(self.cast(value, scalar)?)
            }
            _ => None,
        };
        let accumulator = initial.as_ref().map(|seed| {
            let ptr = self.reg(Scalar::Ptr, format!("alloca {}", scalar.ir()));
            self.line(format!("store {}, ptr {}", seed.typed(), ptr.text));
            ptr
        });
        let axis_info = selected_axis.as_ref().map(|axis| {
            (
                self.nd_load(&inputs[0], 3, Some(axis)),
                self.nd_load(&inputs[0], 4, Some(axis)),
            )
        });
        let dst_offset = self.nd_load(&dst, 1, None);
        let offsets = inputs
            .iter()
            .map(|a| self.nd_load(a, 1, None))
            .collect::<Vec<_>>();
        let fuel_ptr = self.reg(Scalar::Ptr, "getelementptr i64, ptr %state, i64 1");
        let test = self.label_name();
        let fuel_check = self.label_name();
        let spent = self.label_name();
        let body = self.label_name();
        let write = self.label_name();
        let done = self.label_name();
        self.branch(&test);
        self.start(&test);
        let next = format!("%plan_next{}", self.next);
        let idx = self.reg(
            Scalar::I64,
            format!("phi i64 [0, %{active}], [{next}, %{write}]"),
        );
        let within = self.op("icmp ult", &idx, &count, Scalar::Bool);
        self.cond(&within, &fuel_check, &done);
        self.start(&fuel_check);
        let fuel = self.reg(
            Scalar::I64,
            format!("load i64, ptr {}, align 8", fuel_ptr.text),
        );
        let has = self.op("icmp ne", &fuel, &zero, Scalar::Bool);
        self.cond(&has, &body, &spent);
        self.start(&spent);
        self.line("store i64 3, ptr %state, align 8");
        self.branch(&failed);
        self.start(&body);
        let remaining = self.op("sub", &fuel, &one, Scalar::I64);
        self.line(format!(
            "store {}, ptr {}, align 8",
            remaining.typed(),
            fuel_ptr.text
        ));
        let mut captures = env.clone();
        captures.retain(|_, v| !matches!(v.logical, Scalar::NDArray(..)));
        let v = if let Some((length, stride)) = axis_info {
            let acc = accumulator.as_ref().ok_or("axis accumulator missing")?;
            let seed = initial.as_ref().ok_or("axis initial missing")?;
            self.line(format!("store {}, ptr {}", seed.typed(), acc.text));
            // A nonempty output has positive suffix stride, including
            // when the reduced dimension has length zero.
            let valid_stride = self.op("icmp ne", &stride, &zero, Scalar::Bool);
            let start_block = self.label_name();
            self.cond(&valid_stride, &start_block, &invalid);
            self.start(&start_block);
            let quotient = self.op("udiv", &idx, &stride, Scalar::I64);
            let suffix = self.op("urem", &idx, &stride, Scalar::I64);
            let span = self.op("mul", &length, &stride, Scalar::I64);
            let group = self.op("mul", &quotient, &span, Scalar::I64);
            let base = self.op("add", &group, &suffix, Scalar::I64);
            let base = self.op("add", &base, &offsets[0], Scalar::I64);
            let inner = self.label_name();
            let inner_fuel = self.label_name();
            let inner_body = self.label_name();
            let inner_write = self.label_name();
            let inner_done = self.label_name();
            self.branch(&inner);
            self.start(&inner);
            let next_inner = format!("%axis_next{}", self.next);
            let j = self.reg(
                Scalar::I64,
                format!("phi i64 [0, %{start_block}], [{next_inner}, %{inner_write}]"),
            );
            let within = self.op("icmp ult", &j, &length, Scalar::Bool);
            self.cond(&within, &inner_fuel, &inner_done);
            self.start(&inner_fuel);
            let fuel = self.reg(
                Scalar::I64,
                format!("load i64, ptr {}, align 8", fuel_ptr.text),
            );
            let has = self.op("icmp ne", &fuel, &zero, Scalar::Bool);
            self.cond(&has, &inner_body, &spent);
            self.start(&inner_body);
            let remaining = self.op("sub", &fuel, &one, Scalar::I64);
            self.line(format!(
                "store {}, ptr {}, align 8",
                remaining.typed(),
                fuel_ptr.text
            ));
            let displacement = self.op("mul", &j, &stride, Scalar::I64);
            let pos = self.op("add", &base, &displacement, Scalar::I64);
            let ptr = self.nd_element_ptr(&inputs[0], output, &pos);
            let value = self.nd_read(&ptr, output);
            let before = self.reg(scalar, format!("load {}, ptr {}", scalar.ir(), acc.text));
            let after = self.nd_callback(&plan.callback, &[before, value], scalar, &captures, 0)?;
            let state = self.reg(Scalar::I64, "load i64, ptr %state, align 8");
            let clean = self.op("icmp eq", &state, &zero, Scalar::Bool);
            self.cond(&clean, &inner_write, &failed);
            self.start(&inner_write);
            self.line(format!("store {}, ptr {}", after.typed(), acc.text));
            self.line(format!("{next_inner} = add i64 {}, 1", j.text));
            self.branch(&inner);
            self.start(&inner_done);
            self.reg(scalar, format!("load {}, ptr {}", scalar.ir(), acc.text))
        } else {
            let mut values = vec![];
            for (a, offset) in inputs.iter().zip(&offsets) {
                let Scalar::NDArray(element, _) = a.logical else {
                    return Err("LLVM plan input type".into());
                };
                let pos = self.op("add", offset, &idx, Scalar::I64);
                let ptr = self.nd_element_ptr(a, element, &pos);
                values.push(self.nd_read(&ptr, element));
            }
            if let PlanKind::Scan { exclusive, .. } = &plan.kind {
                let acc = accumulator.as_ref().ok_or("scan accumulator missing")?;
                let before = self.reg(scalar, format!("load {}, ptr {}", scalar.ir(), acc.text));
                let after = self.nd_callback(
                    &plan.callback,
                    &[before.clone(), values.remove(0)],
                    scalar,
                    &captures,
                    0,
                )?;
                self.line(format!("store {}, ptr {}", after.typed(), acc.text));
                if *exclusive { before } else { after }
            } else {
                // In the reference lowerer, an intermediate unannotated
                // map/zip's callback return type is its lowered body type.
                // Preserve that logical element width at each eliminated
                // boundary, not the final destination type. In particular
                // Int arithmetic may be widened internally and Float must
                // round before the following callback.
                for callback in &plan.prefix {
                    let value = self.nd_inline_callback(callback, &values, &captures, 0)?;
                    let ty = value.logical;
                    if !matches!(
                        ty,
                        Scalar::I32 | Scalar::I64 | Scalar::F32 | Scalar::F64 | Scalar::Bool
                    ) {
                        return Err("LLVM NDArray fused callback requires scalar result".into());
                    }
                    let value = self.cast(value, ty)?;
                    let state = self.reg(Scalar::I64, "load i64, ptr %state, align 8");
                    let clean = self.op("icmp eq", &state, &zero, Scalar::Bool);
                    let following = self.label_name();
                    self.cond(&clean, &following, &failed);
                    self.start(following);
                    values = vec![value];
                }
                self.nd_callback(&plan.callback, &values, scalar, &captures, 0)?
            }
        };
        let state = self.reg(Scalar::I64, "load i64, ptr %state, align 8");
        let clean = self.op("icmp eq", &state, &zero, Scalar::Bool);
        self.cond(&clean, &write, &failed);
        self.start(&write);
        let pos = self.op("add", &dst_offset, &idx, Scalar::I64);
        let ptr = self.nd_element_ptr(&dst, output, &pos);
        self.nd_write(&ptr, output, &v);
        self.line(format!("{next} = add i64 {}, 1", idx.text));
        self.branch(&test);
        self.start(&done);
        self.branch(&exit);
        self.start(&failed);
        self.branch(&exit);
        self.start(exit);
        Ok(self.reg(
            def.sig.result,
            format!("phi ptr [{}, %{done}], [null, %{failed}]", dst.text),
        ))
    }

    /// Scalar callback ABI is shared by the two sequential collectives.
    /// Inline lambda bodies retain their lexical environment, as in the
    /// source callback visitor. A named callback is a selected machine
    /// function with exactly the expected concrete scalar signature.
    fn nd_callback(
        &mut self,
        callback: &Term,
        values: &[Value],
        result: Scalar,
        env: &HashMap<Name, Value>,
        depth: usize,
    ) -> Result<Value, String> {
        let term = peel(callback)?;
        if let TermNode::Var { name } = &*term.node {
            let id = *self
                .functions
                .get(name)
                .ok_or("LLVM NDArray scalar callback is not selected")?;
            let sig = &self.defs[id].sig;
            if sig.result != result
                || sig.args != values.iter().map(|v| v.logical).collect::<Vec<_>>()
            {
                return Err("LLVM NDArray scalar callback signature mismatch".into());
            }
            let mut args = vec!["ptr %state".to_owned()];
            args.extend(values.iter().map(Value::typed));
            return Ok(self.reg(
                result,
                format!("call {} @aeon_fn_{id}({})", result.ir(), args.join(", ")),
            ));
        }
        let value = self.nd_inline_callback(term, values, env, depth)?;
        if value.logical != result {
            return Err("LLVM NDArray scalar callback result type mismatch".into());
        }
        self.cast(value, result)
    }

    fn nd_inline_callback(
        &mut self,
        callback: &Term,
        values: &[Value],
        env: &HashMap<Name, Value>,
        depth: usize,
    ) -> Result<Value, String> {
        let mut local = env.clone();
        let mut body = callback;
        for value in values {
            let TermNode::Abstraction {
                var_name,
                body: next,
            } = &*peel(body)?.node
            else {
                return Err("LLVM NDArray scalar callback arity mismatch".into());
            };
            local.insert(var_name.clone(), value.clone());
            body = next;
        }
        self.expr(body, &mut local, depth + 1)
    }

    /// The reference CPU reduction is a left fold, and its filter
    /// compacts in stable row-major order. Both use a fixed validated
    /// descriptor extent and offset, with a guarded latch independent
    /// of the inline callback's control flow.
    fn nd_collective(
        &mut self,
        a: &Value,
        callback: &Term,
        initial: Option<Value>,
        env: &HashMap<Name, Value>,
        depth: usize,
    ) -> Result<Value, String> {
        let Scalar::NDArray(element, rank) = a.logical else {
            return Err("LLVM NDArray collective concrete argument required".into());
        };
        let filtering = initial.is_none();
        let direct = filtering && self.direct_filter;
        // A selected filter's count output belongs to this call only,
        // never any nested operation lowered inside its callback.
        let prior_direct = self.direct_filter;
        self.direct_filter = false;
        let acc = initial.unwrap_or_else(|| Value::new(Scalar::I64, "0"));
        let acc_ty = acc.logical;
        let count = self.nd_count(a, rank);
        let offset = self.nd_load(a, 1, None);
        let zero = Value::new(Scalar::I64, "0");
        let one = Value::new(Scalar::I64, "1");
        let fuel_ptr = self.reg(Scalar::Ptr, "getelementptr i64, ptr %state, i64 1");
        let from = self.block.clone();
        let test = self.label_name();
        let fuel_check = self.label_name();
        let spent = self.label_name();
        let body = self.label_name();
        let success = self.label_name();
        let keep = self.label_name();
        let latch = self.label_name();
        let done = self.label_name();
        let failed = self.label_name();
        self.branch(&test);
        self.start(&test);
        let next = format!("%collect_next{}", self.next);
        let updated = format!("%collect_acc{}", self.next);
        let idx = self.reg(
            Scalar::I64,
            format!("phi i64 [ 0, %{from} ], [ {next}, %{latch} ]"),
        );
        let accum = self.reg(
            acc_ty,
            format!(
                "phi {} [ {}, %{from} ], [ {updated}, %{latch} ]",
                acc_ty.ir(),
                acc.text
            ),
        );
        let within = self.op("icmp ult", &idx, &count, Scalar::Bool);
        self.cond(&within, &fuel_check, &done);
        self.start(fuel_check);
        let fuel = self.reg(
            Scalar::I64,
            format!("load i64, ptr {}, align 8", fuel_ptr.text),
        );
        let has = self.op("icmp ne", &fuel, &zero, Scalar::Bool);
        self.cond(&has, &body, &spent);
        self.start(&spent);
        self.line("store i64 3, ptr %state, align 8");
        self.branch(&failed);
        self.start(&body);
        let remaining = self.op("sub", &fuel, &one, Scalar::I64);
        self.line(format!(
            "store {}, ptr {}, align 8",
            remaining.typed(),
            fuel_ptr.text
        ));
        let pos = self.op("add", &offset, &idx, Scalar::I64);
        let p = self.nd_element_ptr(a, element, &pos);
        let value = self.nd_read(&p, element);
        let args = if filtering {
            vec![value.clone()]
        } else {
            vec![accum.clone(), value.clone()]
        };
        let result = self.nd_callback(
            callback,
            &args,
            if filtering { Scalar::Bool } else { acc_ty },
            env,
            depth + 1,
        )?;
        self.direct_filter = prior_direct;
        let state = self.reg(Scalar::I64, "load i64, ptr %state, align 8");
        let clean = self.op("icmp eq", &state, &zero, Scalar::Bool);
        self.cond(&clean, &success, &failed);
        self.start(&success);
        if filtering {
            self.cond(&result, &keep, &latch);
            self.start(&keep);
            // Number selected is at most the number examined, so this
            // write cannot overtake the current validated input index.
            let dst = self.op("add", &offset, &accum, Scalar::I64);
            let ptr = self.nd_element_ptr(a, element, &dst);
            self.nd_write(&ptr, element, &value);
            let inc = self.op("add", &accum, &one, Scalar::I64);
            self.branch(&latch);
            self.start(&latch);
            self.line(format!(
                "{updated} = phi i64 [ {}, %{success} ], [ {}, %{keep} ]",
                accum.text, inc.text
            ));
        } else {
            self.branch(&latch);
            self.start(&latch);
            // Use a phi rather than an arithmetic copy, preserving
            // floating-point signed zero and NaN bit patterns.
            self.line(format!(
                "{updated} = phi {} [ {}, %{success} ]",
                acc_ty.ir(),
                result.text
            ));
        }
        self.line(format!("{next} = add i64 {}, 1", idx.text));
        self.branch(&test);
        self.start(&done);
        let ty = if filtering {
            Scalar::NDArray(element, 1)
        } else {
            acc_ty
        };
        let answer = if filtering {
            if direct {
                // Trampoline captures this dedicated count slot. The
                // descriptor keeps its full input shape for writeback.
                let count_ptr = self.reg(Scalar::Ptr, "getelementptr i64, ptr %state, i64 6");
                self.line(format!(
                    "store {}, ptr {}, align 8",
                    accum.typed(),
                    count_ptr.text
                ));
            } else {
                self.nd_store(a, 2, None, &one);
                for axis in 0..3 {
                    let at = Value::new(Scalar::I64, axis.to_string());
                    self.nd_store(a, 3, Some(&at), if axis == 0 { &accum } else { &one });
                    self.nd_store(a, 4, Some(&at), &one);
                }
            }
            Value::new(ty, a.text.clone())
        } else {
            accum
        };
        let exit = self.label_name();
        self.branch(&exit);
        self.start(&failed);
        self.branch(&exit);
        self.start(exit);
        Ok(self.reg(
            ty,
            format!(
                "phi {} [ {}, %{done} ], [ {}, %{failed} ]",
                ty.ir(),
                answer.text,
                ty.zero()
            ),
        ))
    }

    pub(super) fn ndarray_access(
        &mut self,
        op: Op,
        raw: &[&Term],
        env: &mut HashMap<Name, Value>,
        depth: usize,
    ) -> Result<Value, String> {
        if matches!(op, Op::Map | Op::ZipWith | Op::Scan(_) | Op::ReduceAxis) {
            return Err("LLVM NDArray collective requires a selected ArrayPlan stage".into());
        }
        let raw = if matches!(op, Op::MapRows | Op::Reduce | Op::Filter) {
            let arity = if matches!(op, Op::Reduce) { 3 } else { 2 };
            if raw.len() == arity + 1 {
                if !matches!(&*peel(raw[0])?.node, TermNode::Var { .. }) {
                    return Err("LLVM NDArray collective requires static Copy evidence".into());
                }
                &raw[1..]
            } else {
                raw
            }
        } else if let Op::Get(rank, true) = op {
            if raw.len() == usize::from(rank) + 2 {
                if !matches!(&*peel(raw[0])?.node, TermNode::Var { .. }) {
                    return Err("LLVM NDArray get requires static Copy evidence".into());
                }
                &raw[1..]
            } else {
                raw
            }
        } else {
            raw
        };
        let (raw, callback, initial) = match op {
            Op::MapRows | Op::Filter => match raw {
                [_, cb] => (&raw[..1], Some(*cb), None),
                _ => return Err("LLVM NDArray operation arity mismatch".into()),
            },
            Op::Reduce => match raw {
                [_, cb, z] => (&raw[..1], Some(*cb), Some(self.expr(z, env, depth + 1)?)),
                _ => return Err("LLVM NDArray reduce arity mismatch".into()),
            },
            _ => (raw, None, None),
        };
        let args = raw
            .iter()
            .map(|t| self.expr(t, env, depth + 1))
            .collect::<Result<Vec<_>, _>>()?;
        let a = args.first().ok_or("LLVM NDArray operation arity")?.clone();
        let Scalar::NDArray(element, rank) = a.logical else {
            return Err("LLVM NDArray concrete argument required".into());
        };
        let rest = &args[1..];
        // Source discard lowers to a void no-op after evaluating the
        // array operand. The host still stages and publishes the
        // descriptor as for other borrowed machine inputs.
        if op == Op::Discard {
            if !rest.is_empty() {
                return Err("LLVM NDArray discard arity mismatch".into());
            }
            return Ok(Value::new(Scalar::Unit, "0"));
        }
        let (expected, result) = match op {
            Op::Get(r, _) if r == rank => (usize::from(rank), element.scalar()),
            Op::Set(r) if r == rank => (usize::from(rank) + 1, a.logical),
            Op::Dimension => (1, Scalar::I32),
            Op::Count => (0, Scalar::I32),
            Op::Fill => (1, a.logical),
            Op::MapRows if rank == 2 => (0, a.logical),
            Op::Reduce => (0, element.scalar()),
            Op::Filter => (0, Scalar::NDArray(element, 1)),
            Op::Reshape(1) => (0, Scalar::NDArray(element, 1)),
            Op::Reshape(r) if rank == 1 => (usize::from(r), Scalar::NDArray(element, r)),
            _ => return Err("LLVM NDArray operation rank mismatch".into()),
        };
        if rest.len() != expected {
            return Err("LLVM NDArray operation arity mismatch".into());
        }
        // Never load even a descriptor from a blocked/null call result.
        let state = self.reg(Scalar::I64, "load i64, ptr %state, align 8");
        let ok = self.reg(Scalar::Bool, format!("icmp eq i64 {}, 0", state.text));
        let nonnull = self.reg(Scalar::Bool, format!("icmp ne ptr {}, null", a.text));
        let safe = self.op("and", &ok, &nonnull, Scalar::Bool);
        let check = self.label_name();
        let blocked = self.label_name();
        let active = self.label_name();
        let badrank = self.label_name();
        let join = self.label_name();
        self.cond(&safe, &check, &blocked);
        self.start(blocked);
        let err = self.reg(
            Scalar::I64,
            format!("select i1 {}, i64 6, i64 {}", ok.text, state.text),
        );
        self.line(format!("store {}, ptr %state, align 8", err.typed()));
        let blocked_from = self.block.clone();
        self.branch(&join);
        self.start(check);
        let actual = self.nd_load(&a, 2, None);
        let rank_ok = self.reg(Scalar::Bool, format!("icmp eq i64 {}, {rank}", actual.text));
        self.cond(&rank_ok, &active, &badrank);
        self.start(badrank);
        self.nd_store(&a, 5, None, &Value::new(Scalar::I64, "2"));
        self.line("store i64 6, ptr %state, align 8");
        let rank_from = self.block.clone();
        self.branch(&join);
        self.start(active);
        let value = match op {
            Op::Map | Op::ZipWith | Op::Scan(_) | Op::ReduceAxis => {
                return Err("LLVM NDArray collective requires a selected ArrayPlan stage".into());
            }
            Op::Discard => unreachable!("discard handled before descriptor access"),
            Op::Count => {
                let count = self.nd_count(&a, rank);
                self.cast(count, Scalar::I32)?
            }
            Op::Fill => {
                let v = self.cast(rest[0].clone(), element.scalar())?;
                let count = self.nd_count(&a, rank);
                let offset = self.nd_load(&a, 1, None);
                let from = self.block.clone();
                let loop_label = self.label_name();
                let body = self.label_name();
                let end = self.label_name();
                self.branch(&loop_label);
                self.start(&loop_label);
                let next_name = format!("%fill_next{}", self.next);
                let idx = self.reg(
                    Scalar::I64,
                    format!("phi i64 [ 0, %{from} ], [ {next_name}, %{body} ]"),
                );
                let within = self.op("icmp ult", &idx, &count, Scalar::Bool);
                self.cond(&within, &body, &end);
                self.start(body);
                let position = self.op("add", &offset, &idx, Scalar::I64);
                let ptr = self.nd_element_ptr(&a, element, &position);
                self.nd_write(&ptr, element, &v);
                self.line(format!("{next_name} = add i64 {}, 1", idx.text));
                self.branch(&loop_label);
                self.start(end);
                a.clone()
            }
            Op::Reduce | Op::Filter => {
                let initial = initial
                    .map(|v| self.cast(v, element.scalar()))
                    .transpose()?;
                self.nd_collective(
                    &a,
                    callback.ok_or("LLVM NDArray collective callback missing")?,
                    initial,
                    env,
                    depth + 1,
                )?
            }
            Op::MapRows => self.nd_map_rows(
                &a,
                element,
                callback.ok_or("LLVM NDArray map_rows callback missing")?,
                env,
                depth + 1,
            )?,
            Op::Get(..) | Op::Set(..) | Op::Dimension => {
                let dimension = matches!(op, Op::Dimension);
                let n = if dimension { 1 } else { usize::from(rank) };
                let mut valid = Value::new(Scalar::Bool, "1");
                let mut indices = vec![];
                for (i, arg) in rest[..n].iter().enumerate() {
                    if arg.logical != Scalar::I32 {
                        return Err("LLVM NDArray coordinate must be Int".into());
                    }
                    let idx = self.cast(arg.clone(), Scalar::I64)?;
                    let limit = if dimension {
                        Value::new(Scalar::I64, rank.to_string())
                    } else {
                        self.nd_load(&a, 3, Some(&Value::new(Scalar::I64, i.to_string())))
                    };
                    let bound = self.op("icmp ult", &idx, &limit, Scalar::Bool);
                    valid = self.op("and", &valid, &bound, Scalar::Bool);
                    indices.push(idx);
                }
                let yes = self.label_name();
                let no = self.label_name();
                let done = self.label_name();
                self.cond(&valid, &yes, &no);
                self.start(yes);
                let v = if dimension {
                    let size = self.nd_load(&a, 3, Some(&indices[0]));
                    self.cast(size, Scalar::I32)?
                } else {
                    let mut offset = self.nd_load(&a, 1, None);
                    for (i, idx) in indices.iter().enumerate() {
                        let stride =
                            self.nd_load(&a, 4, Some(&Value::new(Scalar::I64, i.to_string())));
                        let delta = self.op("mul", idx, &stride, Scalar::I64);
                        offset = self.op("add", &offset, &delta, Scalar::I64);
                    }
                    let ptr = self.nd_element_ptr(&a, element, &offset);
                    if matches!(op, Op::Set(..)) {
                        let v = self.cast(rest[n].clone(), element.scalar())?;
                        self.nd_write(&ptr, element, &v);
                        a.clone()
                    } else {
                        self.nd_read(&ptr, element)
                    }
                };
                let good = self.block.clone();
                self.branch(&done);
                self.start(no);
                self.nd_store(&a, 5, None, &Value::new(Scalar::I64, "1"));
                self.line("store i64 5, ptr %state, align 8");
                let bad = self.block.clone();
                self.branch(&done);
                self.start(done);
                self.reg(
                    result,
                    format!(
                        "phi {} [ {}, %{good} ], [ {}, %{bad} ]",
                        result.ir(),
                        v.text,
                        result.zero()
                    ),
                )
            }
            Op::Reshape(r) => {
                let old = self.nd_count(&a, rank);
                let mut shape = vec![];
                let mut valid = Value::new(Scalar::Bool, "1");
                if r == 1 {
                    shape.push(old.clone())
                } else {
                    for arg in rest {
                        if arg.logical != Scalar::I32 {
                            return Err("LLVM NDArray dimension must be Int".into());
                        }
                        let size = self.cast(arg.clone(), Scalar::I64)?;
                        // Unsigned comparison rejects negative and wider-than-Int dimensions.
                        let bound = self.reg(
                            Scalar::Bool,
                            format!("icmp ule i64 {}, 2147483647", size.text),
                        );
                        valid = self.op("and", &valid, &bound, Scalar::Bool);
                        shape.push(size);
                    }
                }
                // Invalid dimensions remain rejected; use
                // the source unsigned overflow intrinsic for each prefix.
                let mut count = Value::new(Scalar::I64, "1");
                for size in &shape {
                    let product = self.raw_reg(format!(
                        "call {{ i64, i1 }} @llvm.umul.with.overflow.i64(i64 {}, i64 {})",
                        count.text, size.text
                    ));
                    count = self.reg(
                        Scalar::I64,
                        format!("extractvalue {{ i64, i1 }} {product}, 0"),
                    );
                    let overflow = self.reg(
                        Scalar::Bool,
                        format!("extractvalue {{ i64, i1 }} {product}, 1"),
                    );
                    let no_overflow =
                        self.reg(Scalar::Bool, format!("xor i1 {}, true", overflow.text));
                    valid = self.op("and", &valid, &no_overflow, Scalar::Bool);
                }
                let equal = self.op("icmp eq", &count, &old, Scalar::Bool);
                valid = self.op("and", &valid, &equal, Scalar::Bool);
                let yes = self.label_name();
                let no = self.label_name();
                let done = self.label_name();
                self.cond(&valid, &yes, &no);
                self.start(yes);
                self.nd_store(&a, 2, None, &Value::new(Scalar::I64, r.to_string()));
                let mut stride = Value::new(Scalar::I64, "1");
                for i in (0..3).rev() {
                    let size = shape
                        .get(i)
                        .cloned()
                        .unwrap_or_else(|| Value::new(Scalar::I64, "1"));
                    let axis = Value::new(Scalar::I64, i.to_string());
                    self.nd_store(&a, 3, Some(&axis), &size);
                    self.nd_store(&a, 4, Some(&axis), &stride);
                    stride = self.op("mul", &stride, &size, Scalar::I64);
                }
                let good = self.block.clone();
                self.branch(&done);
                self.start(no);
                self.nd_store(&a, 5, None, &Value::new(Scalar::I64, "2"));
                self.line("store i64 6, ptr %state, align 8");
                let bad = self.block.clone();
                self.branch(&done);
                self.start(done);
                self.reg(
                    result,
                    format!("phi ptr [ {}, %{good} ], [ null, %{bad} ]", a.text),
                )
            }
        };
        let success = self.block.clone();
        self.branch(&join);
        self.start(join);
        Ok(self.reg(
            result,
            format!(
                "phi {} [ {}, %{success} ], [ {}, %{rank_from} ], [ {}, %{blocked_from} ]",
                result.ir(),
                value.text,
                result.zero(),
                result.zero()
            ),
        ))
    }
}

#[cfg(all(test, target_arch = "x86_64"))]
#[test]
fn descriptor_abi_matches_source_layout() {
    use std::mem::{offset_of, size_of};
    assert_eq!(size_of::<Descriptor>(), 80);
    assert_eq!(offset_of!(Descriptor, data), 0);
    assert_eq!(offset_of!(Descriptor, offset), 8);
    assert_eq!(offset_of!(Descriptor, rank), 16);
    assert_eq!(offset_of!(Descriptor, shape), 24);
    assert_eq!(offset_of!(Descriptor, strides), 48);
    assert_eq!(offset_of!(Descriptor, error), 72);
}
