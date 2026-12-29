//! Native host storage for NDArray.ae. The original Array is not copied on
//! ownership transfer; the NDArray handle alone becomes invalid.
use super::*;
use std::cell::Cell;

const MAX_ELEMENTS: usize = 100_000;
const LIMIT: u64 = i32::MAX as u64;

#[derive(Debug)]
struct Storage {
    host: Value,
    meta: Rc<StorageMeta>,
}
#[derive(Debug, Default)]
struct StorageMeta {
    version: Cell<u64>,
    exposed: Cell<bool>,
    zero_version: Cell<Option<u64>>,
}
impl StorageMeta {
    fn changed(&self) {
        self.version.set(self.version.get().wrapping_add(1));
    }
}

/// A host list with metadata shared independently of any owning NDArray.
/// The metadata never owns the list, avoiding the Python self-reference.
#[derive(Clone, Debug)]
pub struct ManagedArray {
    pub(crate) cells: RefCell<Vec<Value>>,
    meta: Rc<StorageMeta>,
}
impl ManagedArray {
    pub(crate) fn new(items: Vec<Value>) -> Self {
        Self {
            cells: RefCell::new(items),
            meta: Rc::new(StorageMeta::default()),
        }
    }
    #[cfg(test)]
    pub(crate) fn version(&self) -> u64 {
        self.meta.version.get()
    }
    pub(crate) fn changed(&self) {
        self.meta.changed();
    }
    pub(crate) fn replace(&self, values: Vec<Value>) -> Result<()> {
        write_cells(&self.cells, &self.meta, values)
    }
    pub(crate) fn truncate_filter(&self, count: usize) -> Result<()> {
        let mut cells = self.cells.borrow_mut();
        if count > cells.len() {
            return Err(RuntimeError::FilterLength);
        }
        cells.truncate(count);
        self.changed();
        Ok(())
    }
}

#[derive(Clone, Debug)]
pub struct ReadOnlyBuffer(Rc<Storage>);
impl ReadOnlyBuffer {
    pub fn values(&self) -> Result<Vec<Value>> {
        self.0.read()
    }
    pub(super) fn host_for_cycle(&self) -> Value {
        self.0.host.clone()
    }
    pub(super) fn managed_host(&self) -> bool {
        matches!(&*self.0.host, RuntimeValue::ManagedArray(_))
    }
    pub(super) fn is_nonempty(&self) -> Result<bool> {
        self.0.host.truth()
    }
}

pub(super) fn managed(items: Vec<Value>) -> Value {
    val(RuntimeValue::ManagedArray(ManagedArray::new(items)))
}

fn write_cells(cells: &RefCell<Vec<Value>>, meta: &StorageMeta, values: Vec<Value>) -> Result<()> {
    let mut target = cells.borrow_mut();
    if sequence_equal(&target, &values)? {
        return Ok(());
    }
    *target = values;
    meta.changed();
    Ok(())
}

#[derive(Clone, Debug)]
struct Owned {
    storage: Rc<Storage>,
    shape: Vec<u64>,
    strides: Vec<u64>,
    count: usize,
}

#[derive(Clone, Debug)]
pub struct NDArray(RefCell<Option<Owned>>);

#[derive(Clone, Debug)]
pub struct BorrowedBuffer(Rc<RefCell<Option<Rc<Storage>>>>);

fn dims(values: &[Value]) -> Result<Vec<u64>> {
    values
        .iter()
        .map(|v| match &**v {
            RuntimeValue::Int(n) => u64::try_from(n)
                .ok()
                .filter(|&n| n <= LIMIT)
                .ok_or(RuntimeError::NDArrayValue),
            _ => Err(RuntimeError::NDArrayValue),
        })
        .collect()
}

pub(crate) fn shape_info(shape: &[u64]) -> Result<(Vec<u64>, usize)> {
    if !(1..=3).contains(&shape.len()) || shape.iter().any(|&n| n > LIMIT) {
        return Err(RuntimeError::NDArrayValue);
    }
    // Zero-sized leading dimensions can still have a large stride.
    let mut product = 1u128;
    let mut strides = vec![0; shape.len()];
    for (i, &n) in shape.iter().enumerate().rev() {
        strides[i] = u64::try_from(product).map_err(|_| RuntimeError::NDArrayValue)?;
        product *= u128::from(n);
    }
    if product > u128::from(LIMIT) {
        return Err(RuntimeError::NDArrayValue);
    }
    Ok((strides, product as usize))
}

fn host_cells(value: &Value) -> Result<&RefCell<Vec<Value>>> {
    value.array_cells().ok_or(RuntimeError::NDArrayValue)
}

fn new_storage(host: Value) -> Rc<Storage> {
    let meta = match &*host {
        RuntimeValue::ManagedArray(a) => a.meta.clone(),
        _ => Rc::new(StorageMeta::default()),
    };
    Rc::new(Storage { host, meta })
}

impl Storage {
    fn read(&self) -> Result<Vec<Value>> {
        let v = host_cells(&self.host)?.borrow();
        if v.len() > MAX_ELEMENTS {
            return Err(RuntimeError::ResourceLimit);
        }
        Ok(v.clone())
    }
    fn changed(&self) {
        self.meta.changed();
    }
    fn write(&self, values: Vec<Value>) -> Result<()> {
        write_cells(host_cells(&self.host)?, &self.meta, values)
    }
    fn expose(&self) {
        if !matches!(&*self.host, RuntimeValue::ManagedArray(_)) {
            self.meta.exposed.set(true);
        }
    }
    fn same(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.meta, &other.meta)
    }
    fn mark_zero(&self, value: &Value) {
        if let Some(n) = value.number()
            && n.compare(&HostNumber::Int(0.into())) == Some(Ordering::Equal)
            && !matches!(&**value, RuntimeValue::Float(f) if f.is_sign_negative())
        {
            self.meta.zero_version.set(Some(self.meta.version.get()));
        }
    }
}

impl NDArray {
    pub(crate) fn from_host(host: Value, shape: Vec<u64>) -> Result<Value> {
        let (strides, count) = shape_info(&shape)?;
        if host_cells(&host)?.borrow().len() != count {
            return Err(RuntimeError::NDArrayValue);
        }
        if count > MAX_ELEMENTS {
            return Err(RuntimeError::ResourceLimit);
        }
        Ok(Self::wrap(Owned {
            storage: new_storage(host),
            shape,
            strides,
            count,
        }))
    }

    fn wrap(owned: Owned) -> Value {
        val(RuntimeValue::NDArray(Self(RefCell::new(Some(owned)))))
    }

    fn state(&self) -> Result<Owned> {
        self.0.borrow().clone().ok_or(RuntimeError::NDArrayValue)
    }

    /// ArrayPlan allocates a fresh managed zero-filled destination when
    /// the element representation changes. Check the bound before allocation.
    pub(crate) fn machine_destination(shape: Vec<u64>) -> Result<Value> {
        let (_, count) = shape_info(&shape)?;
        if count > MAX_ELEMENTS {
            return Err(RuntimeError::ResourceLimit);
        }
        Self::from_host(managed(vec![int(0); count]), shape)
    }

    pub(crate) fn machine_stage(&self) -> Result<(Vec<u64>, Vec<u64>, Vec<Value>)> {
        let state = self.state()?;
        let values = state.storage.read()?;
        if values.len() != state.count {
            return Err(RuntimeError::NDArrayValue);
        }
        Ok((state.shape, state.strides, values))
    }
    pub(crate) fn machine_shape(&self) -> Result<Vec<u64>> {
        Ok(self.state()?.shape)
    }
    pub(crate) fn machine_write(&self, values: Vec<Value>) -> Result<()> {
        let state = self.state()?;
        if values.len() != state.count {
            return Err(RuntimeError::NDArrayValue);
        }
        state.storage.write(values)
    }
    /// Publish packed length *after* normal full machine writeback,
    /// retaining the original NDArray owner and its backing storage.
    /// The reference finish_filter increments version even when no
    /// elements are removed (including an empty input).
    pub(crate) fn machine_finish_filter(&self, count: usize) -> Result<()> {
        let mut state = self.0.borrow_mut();
        let state = state.as_mut().ok_or(RuntimeError::NDArrayValue)?;
        let mut cells = host_cells(&state.storage.host)?.borrow_mut();
        if count > state.count || count > cells.len() || cells.len() != state.count {
            return Err(RuntimeError::FilterLength);
        }
        cells.truncate(count);
        state.storage.changed();
        state.shape = vec![count as u64];
        state.strides = vec![1];
        state.count = count;
        Ok(())
    }
    pub(crate) fn snapshot(&self) -> Result<Value> {
        Ok(val(RuntimeValue::ReadOnlyBuffer(ReadOnlyBuffer(
            self.consume()?.storage,
        ))))
    }
    fn consume(&self) -> Result<Owned> {
        self.0.borrow_mut().take().ok_or(RuntimeError::NDArrayValue)
    }

    pub(crate) fn reshape(&self, shape: Vec<u64>) -> Result<Value> {
        let current = self.state()?;
        let (strides, count) = shape_info(&shape)?;
        if current.count != count {
            return Err(RuntimeError::NDArrayValue);
        }
        let storage = self.consume()?.storage;
        Ok(Self::wrap(Owned {
            storage,
            shape,
            strides,
            count,
        }))
    }

    fn flat_index(&self, indices: &[Value]) -> Result<usize> {
        let a = self.state()?;
        if a.shape.len() != indices.len() {
            return Err(RuntimeError::Index);
        }
        let mut pos = 0u64;
        for ((i, &size), &stride) in indices.iter().zip(&a.shape).zip(&a.strides) {
            let RuntimeValue::Int(i) = &**i else {
                return Err(RuntimeError::Index);
            };
            let i = u64::try_from(i)
                .ok()
                .filter(|&i| i < size)
                .ok_or(RuntimeError::Index)?;
            pos += i * stride;
        }
        Ok(pos as usize)
    }

    fn as_nd(value: &Value) -> Result<&Self> {
        if let RuntimeValue::NDArray(a) = &**value {
            Ok(a)
        } else {
            Err(RuntimeError::TypeError)
        }
    }

    pub(super) fn host_for_cycle(&self) -> Option<Value> {
        self.state().ok().map(|a| a.storage.host.clone())
    }

    pub fn is_managed(&self) -> bool {
        self.state()
            .is_ok_and(|a| matches!(&*a.storage.host, RuntimeValue::ManagedArray(_)))
    }

    pub fn snapshot_values(&self) -> Option<(Vec<u64>, Vec<Value>)> {
        let a = self.state().ok()?;
        Some((a.shape, a.storage.read().ok()?))
    }
}

impl BorrowedBuffer {
    fn new(storage: Rc<Storage>) -> Self {
        Self(Rc::new(RefCell::new(Some(storage))))
    }
    fn expire(&self) {
        self.0.borrow_mut().take();
    }
    fn storage(&self) -> Result<Rc<Storage>> {
        self.0.borrow().clone().ok_or(RuntimeError::NDArrayValue)
    }
    pub(super) fn host_for_cycle(&self) -> Option<Value> {
        self.storage().ok().map(|s| s.host.clone())
    }
    pub(super) fn managed_host(&self) -> Result<bool> {
        Ok(matches!(
            &*self.storage()?.host,
            RuntimeValue::ManagedArray(_)
        ))
    }
    pub fn values(&self) -> Result<Vec<Value>> {
        self.storage()?.read()
    }
    pub(super) fn is_nonempty(&self) -> Result<bool> {
        self.storage()?.host.truth()
    }
}

fn full(shape: Vec<u64>, value: Value) -> Result<Value> {
    let (_, count) = shape_info(&shape)?;
    if count > MAX_ELEMENTS {
        return Err(RuntimeError::ResourceLimit);
    }
    let arr = NDArray::from_host(
        val(RuntimeValue::Array(RefCell::new(vec![
            value.clone();
            count
        ]))),
        shape,
    )?;
    NDArray::as_nd(&arr)?.state()?.storage.mark_zero(&value);
    Ok(arr)
}

impl Evaluator<'_> {
    pub(super) fn ndarray_native(
        &mut self,
        s: &str,
        env: Env,
        depth: usize,
    ) -> Option<Result<Value>> {
        const PATTERNS: &[&str] = &[
            "__import__('aeon.bindings.ndarray', fromlist=['full']).full((n,), value)",
            "__import__('aeon.bindings.ndarray', fromlist=['full']).full((rows, cols), value)",
            "__import__('aeon.bindings.ndarray', fromlist=['full']).full((depth, rows, cols), value)",
            "__import__('aeon.bindings.ndarray', fromlist=['from_array']).from_array(arr)",
            "__import__('aeon.bindings.ndarray', fromlist=['NDArray']).NDArray(list(range(n)), (n,))",
            "arr.to_array()",
            "arr.to_1d()",
            "arr.from_1d2(rows, cols)",
            "arr.from_1d3(depth, rows, cols)",
            "arr.dimension(axis)",
            "arr.elements",
            "arr.get(i)",
            "arr.get(row, col)",
            "arr.get(depth, row, col)",
            "arr.set(i, value)",
            "arr.set(row, col, value)",
            "arr.set(depth, row, col, value)",
            "arr.fill(value)",
            "arr.discard()",
            "arr.reduce(f, z)",
            "arr.map(f)",
            "arr.filter(f)",
            "arr.zipWith(other, f)",
            "arr.scan(f, z)",
            "arr.scan(f, z, exclusive=True)",
            "arr.iterate(steps, value, f)",
            "arr.map_rows(f)",
            "arr.reduce_axis(axis, f, z)",
            "arr.snapshot()",
            "xs[i]",
        ];
        PATTERNS
            .contains(&s)
            .then(|| self.run_ndarray_native(s, env, depth))
    }

    fn run_ndarray_native(&mut self, s: &str, env: Env, depth: usize) -> Result<Value> {
        self.tick(depth)?;
        let bare = |name: &str| self.bare(env, name);
        let shape_args =
            |names: &[&str]| dims(&names.iter().map(|n| bare(n)).collect::<Result<Vec<_>>>()?);
        // Exact bundled reduction/filter example constructor, not a
        // general Python import/evaluation escape. Bound before allocating.
        if s == "__import__('aeon.bindings.ndarray', fromlist=['NDArray']).NDArray(list(range(n)), (n,))"
        {
            let n = bare("n")?;
            if !matches!(&*n, RuntimeValue::Int(_) | RuntimeValue::Bool(_)) {
                return Err(RuntimeError::TypeError);
            }
            let shape = dims(&[n])?;
            let (_, count) = shape_info(&shape)?;
            if count > MAX_ELEMENTS {
                return Err(RuntimeError::ResourceLimit);
            }
            return NDArray::from_host(
                val(RuntimeValue::Array(RefCell::new(
                    (0..count).map(int).collect(),
                ))),
                shape,
            );
        }
        if s.contains("fromlist=['full']") {
            let names: &[&str] = if s.contains("depth,") {
                &["depth", "rows", "cols"]
            } else if s.contains("rows,") {
                &["rows", "cols"]
            } else {
                &["n"]
            };
            return full(shape_args(names)?, bare("value")?);
        }
        if s == "xs[i]" {
            let xs = bare("xs")?;
            let host = match &*xs {
                RuntimeValue::BorrowedBuffer(xs) => xs.storage()?.host.clone(),
                RuntimeValue::ReadOnlyBuffer(xs) => xs.0.host.clone(),
                _ => return Err(RuntimeError::TypeError),
            };
            let i = match bare("i")?.number() {
                Some(HostNumber::Int(i)) => i,
                _ => return Err(RuntimeError::TypeError),
            };
            let items = host_cells(&host)?.borrow();
            return Ok(items[index(i, items.len())?].clone());
        }
        let owner = bare("arr")?;
        if s.contains("fromlist=['from_array']") {
            let n = host_cells(&owner)?.borrow().len();
            return NDArray::from_host(owner, vec![n as u64]);
        }
        let a = NDArray::as_nd(&owner)?;
        let current = a.state()?;
        let storage = &current.storage;
        match s {
            "arr.to_array()" => {
                if current.shape.len() != 1 {
                    return Err(RuntimeError::NDArrayValue);
                }
                storage.expose();
                Ok(a.consume()?.storage.host.clone())
            }
            "arr.to_1d()" => a.reshape(vec![current.count as u64]),
            "arr.from_1d2(rows, cols)" | "arr.from_1d3(depth, rows, cols)" => {
                if current.shape.len() != 1 {
                    return Err(RuntimeError::NDArrayValue);
                }
                a.reshape(shape_args(if s.contains("1d3") {
                    &["depth", "rows", "cols"]
                } else {
                    &["rows", "cols"]
                })?)
            }
            "arr.elements" => Ok(int(current.count)),
            "arr.dimension(axis)" => {
                let RuntimeValue::Int(axis) = &*bare("axis")? else {
                    return Err(RuntimeError::Index);
                };
                let axis = usize::try_from(axis).map_err(|_| RuntimeError::Index)?;
                Ok(int(*current.shape.get(axis).ok_or(RuntimeError::Index)?))
            }
            "arr.snapshot()" => a.snapshot(),
            "arr.discard()" => {
                a.consume()?;
                Ok(unit())
            }
            "arr.fill(value)" => {
                let value = bare("value")?;
                runtime_array::reject_cycle(&storage.host, &value)?;
                storage.write(vec![value.clone(); current.count])?;
                storage.mark_zero(&value);
                Ok(owner)
            }
            s if s.starts_with("arr.get(") || s.starts_with("arr.set(") => {
                let names: &[&str] = if s.contains("depth,") {
                    &["depth", "row", "col"]
                } else if s.contains("row,") {
                    &["row", "col"]
                } else {
                    &["i"]
                };
                let indices = names.iter().map(|n| bare(n)).collect::<Result<Vec<_>>>()?;
                let pos = a.flat_index(&indices)?;
                let cells = host_cells(&storage.host)?;
                if s.starts_with("arr.get(") {
                    return cells.borrow().get(pos).cloned().ok_or(RuntimeError::Index);
                }
                let value = bare("value")?;
                runtime_array::reject_cycle(&storage.host, &value)?;
                *cells.borrow_mut().get_mut(pos).ok_or(RuntimeError::Index)? = value;
                storage.changed();
                Ok(owner)
            }
            "arr.map(f)"
            | "arr.filter(f)"
            | "arr.reduce(f, z)"
            | "arr.scan(f, z)"
            | "arr.scan(f, z, exclusive=True)"
            | "arr.zipWith(other, f)" => {
                let f = bare("f")?;
                let mut acc = if s.contains(", z") {
                    bare("z")?
                } else {
                    unit()
                };
                let other = if s == "arr.zipWith(other, f)" {
                    let other = NDArray::as_nd(&bare("other")?)?.state()?;
                    if current.shape != other.shape {
                        return Err(RuntimeError::NDArrayValue);
                    }
                    Some(other.storage.read()?)
                } else {
                    None
                };
                let mut out = vec![];
                for (i, x) in storage.read()?.into_iter().enumerate() {
                    self.tick(depth)?;
                    match s {
                        "arr.map(f)" => out.push(self.apply(f.clone(), x, env, depth + 1)?),
                        "arr.filter(f)" => {
                            if self.apply(f.clone(), x.clone(), env, depth + 1)?.truth()? {
                                out.push(x);
                            }
                        }
                        "arr.zipWith(other, f)" => {
                            let Some(y) = other.as_ref().and_then(|v| v.get(i)) else {
                                break;
                            };
                            let h = self.apply(f.clone(), x, env, depth + 1)?;
                            out.push(self.apply(h, y.clone(), env, depth + 1)?);
                        }
                        _ => {
                            if s.ends_with("exclusive=True)") {
                                out.push(acc.clone());
                            }
                            let h = self.apply(f.clone(), acc, env, depth + 1)?;
                            acc = self.apply(h, x, env, depth + 1)?;
                            if s == "arr.scan(f, z)" {
                                out.push(acc.clone());
                            }
                        }
                    }
                }
                if s == "arr.reduce(f, z)" {
                    return Ok(acc);
                }
                for v in &out {
                    runtime_array::reject_cycle(&storage.host, v)?;
                }
                let len = out.len();
                storage.write(out)?;
                if s == "arr.filter(f)" {
                    let mut state = a.0.borrow_mut();
                    let state = state.as_mut().ok_or(RuntimeError::NDArrayValue)?;
                    state.shape = vec![len as u64];
                    state.strides = vec![1];
                    state.count = len;
                }
                Ok(owner)
            }
            "arr.reduce_axis(axis, f, z)" => {
                let RuntimeValue::Int(axis) = &*bare("axis")? else {
                    return Err(RuntimeError::Index);
                };
                let axis = usize::try_from(axis).map_err(|_| RuntimeError::Index)?;
                let length = *current.shape.get(axis).ok_or(RuntimeError::Index)?;
                let stride = current.strides[axis];
                let mut shape = current.shape.clone();
                shape[axis] = 1;
                let (_, count) = shape_info(&shape)?;
                if count > MAX_ELEMENTS {
                    return Err(RuntimeError::ResourceLimit);
                }
                let data = storage.read()?;
                let f = bare("f")?;
                let initial = bare("z")?;
                let mut out = Vec::with_capacity(count);
                for i in 0..count {
                    self.tick(depth)?;
                    // When a suffix dimension is zero, count is zero as well.
                    if stride == 0 {
                        return Err(RuntimeError::NDArrayValue);
                    }
                    let i = i as u64;
                    let start = (i / stride) * length * stride + i % stride;
                    let mut acc = initial.clone();
                    for j in 0..length {
                        self.tick(depth)?;
                        let x = data
                            .get((start + j * stride) as usize)
                            .ok_or(RuntimeError::Index)?
                            .clone();
                        let h = self.apply(f.clone(), acc, env, depth + 1)?;
                        acc = self.apply(h, x, env, depth + 1)?;
                    }
                    out.push(acc);
                }
                NDArray::from_host(managed(out), shape)
            }
            "arr.map_rows(f)" => {
                if current.shape.len() != 2 {
                    return Err(RuntimeError::NDArrayValue);
                }
                let rows = current.shape[0] as usize;
                let cols = current.shape[1] as usize;
                let f = bare("f")?;
                storage.changed();
                for i in 0..rows {
                    self.tick(depth)?;
                    let start = i * cols;
                    // Read a fresh row immediately before its callback. The
                    // source commits earlier successful rows even if a later
                    // callback fails.
                    let cells = host_cells(&storage.host)?;
                    let row = cells
                        .borrow()
                        .get(start..start + cols)
                        .ok_or(RuntimeError::Index)?
                        .to_vec();
                    let row = NDArray::from_host(
                        if matches!(&*storage.host, RuntimeValue::ManagedArray(_)) {
                            managed(row)
                        } else {
                            val(RuntimeValue::Array(RefCell::new(row)))
                        },
                        vec![cols as u64],
                    )?;
                    let h = self.apply(f.clone(), int(i), env, depth + 1)?;
                    let result = self.apply(h, row, env, depth + 1)?;
                    let result = NDArray::as_nd(&result).map_err(|_| RuntimeError::NDArrayValue)?;
                    let state = result.state()?;
                    if state.shape != [cols as u64] {
                        return Err(RuntimeError::NDArrayValue);
                    }
                    state.storage.expose();
                    let values = result.consume()?.storage.read()?;
                    for value in &values {
                        runtime_array::reject_cycle(&storage.host, value)?;
                    }
                    let mut cells = cells.borrow_mut();
                    if start + cols > cells.len() {
                        return Err(RuntimeError::Index);
                    }
                    cells.splice(start..start + cols, values);
                    if let RuntimeValue::ManagedArray(a) = &*storage.host {
                        a.changed();
                    }
                }
                Ok(owner)
            }
            "arr.iterate(steps, value, f)" => {
                let steps = dims(&[bare("steps")?])?[0];
                if steps == 0 {
                    return Ok(owner);
                }
                // Validate step count before ownership transfer, as source.
                let initial = bare("value")?;
                let f = bare("f")?;
                let shape = current.shape;
                let mut source = a.reshape(shape.clone())?;
                let mut dest = full(shape.clone(), initial.clone())?;
                let result = (|| {
                    for i in 0..steps {
                        self.tick(depth)?;
                        let source_state = NDArray::as_nd(&source)?.state()?;
                        let dest_state = NDArray::as_nd(&dest)?.state()?;
                        if i != 0 {
                            runtime_array::reject_cycle(&dest_state.storage.host, &initial)?;
                            dest_state
                                .storage
                                .write(vec![initial.clone(); dest_state.count])?;
                            dest_state.storage.mark_zero(&initial);
                        }
                        let view = BorrowedBuffer::new(source_state.storage);
                        let result = (|| {
                            let h = self.apply(f.clone(), int(i), env, depth + 1)?;
                            let h = self.apply(
                                h,
                                val(RuntimeValue::BorrowedBuffer(view.clone())),
                                env,
                                depth + 1,
                            )?;
                            let result = self.apply(h, dest.clone(), env, depth + 1)?;
                            let state = NDArray::as_nd(&result)
                                .map_err(|_| RuntimeError::NDArrayValue)?
                                .state()?;
                            if state.shape != shape || !state.storage.same(&dest_state.storage) {
                                return Err(RuntimeError::NDArrayValue);
                            }
                            Ok(result)
                        })();
                        view.expire();
                        let result = result?;
                        dest = source.clone();
                        source = result;
                    }
                    NDArray::as_nd(&dest)?.consume()?;
                    Ok(source.clone())
                })();
                if result.is_err() {
                    for v in [&source, &dest] {
                        let _ = NDArray::as_nd(v)?.consume();
                    }
                }
                result
            }
            _ => Err(RuntimeError::UnsupportedNative(s.into())),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn array(xs: &[i32]) -> Value {
        val(RuntimeValue::Array(RefCell::new(
            xs.iter().map(|&x| int(x)).collect(),
        )))
    }

    #[test]
    fn exact_owner_transfer_and_failed_reshape() {
        let host = array(&[1, 2, 3, 4]);
        let x = NDArray::from_host(host.clone(), vec![4]).unwrap();
        let original = NDArray::as_nd(&x).unwrap();
        assert_eq!(
            original.reshape(vec![2, 3]).unwrap_err(),
            RuntimeError::NDArrayValue
        );
        assert!(Rc::ptr_eq(&original.state().unwrap().storage.host, &host));
        let matrix = original.reshape(vec![2, 2]).unwrap();
        assert_eq!(original.state().unwrap_err(), RuntimeError::NDArrayValue);
        let matrix = NDArray::as_nd(&matrix).unwrap();
        assert_eq!(matrix.state().unwrap().strides, vec![2, 1]);
        assert_eq!(matrix.flat_index(&[int(1), int(0)]).unwrap(), 2);
        assert_eq!(
            matrix.flat_index(&[int(0), boolean(false)]).unwrap_err(),
            RuntimeError::Index
        );
        let flat = matrix.reshape(vec![4]).unwrap();
        let flat = NDArray::as_nd(&flat).unwrap();
        assert!(Rc::ptr_eq(&flat.consume().unwrap().storage.host, &host));
        assert_eq!(matrix.state().unwrap_err(), RuntimeError::NDArrayValue);
        assert_eq!(flat.state().unwrap_err(), RuntimeError::NDArrayValue);
    }

    #[test]
    fn source_shape_validation_and_bounded_allocation() {
        assert_eq!(
            shape_info(&[0, LIMIT, LIMIT]).unwrap(),
            (vec![LIMIT * LIMIT, LIMIT, 1], 0)
        );
        for invalid in [vec![], vec![1, 1, 1, 1], vec![LIMIT + 1], vec![LIMIT, 2]] {
            assert_eq!(
                shape_info(&invalid).unwrap_err(),
                RuntimeError::NDArrayValue
            );
        }
        assert_eq!(
            full(vec![MAX_ELEMENTS as u64 + 1], int(0)).unwrap_err(),
            RuntimeError::ResourceLimit
        );
        assert_eq!(
            dims(&[boolean(false)]).unwrap_err(),
            RuntimeError::NDArrayValue
        );
    }

    #[test]
    fn storage_identity_versions_and_zero_marker() {
        let owner = full(vec![2], int(0)).unwrap();
        let state = NDArray::as_nd(&owner).unwrap().state().unwrap();
        let storage = state.storage;
        assert_eq!(storage.meta.zero_version.get(), Some(0));
        storage
            .write(vec![int(0), val(RuntimeValue::Float(-0.0))])
            .unwrap();
        assert_eq!(storage.meta.version.get(), 0);
        // Equal replacement preserves old objects, including positive zero.
        assert!(matches!(&*storage.read().unwrap()[1], RuntimeValue::Int(_)));
        storage.write(vec![int(2), int(3)]).unwrap();
        assert_eq!(storage.meta.version.get(), 1);
        assert_ne!(
            storage.meta.zero_version.get(),
            Some(storage.meta.version.get())
        );
        storage.write(vec![int(0), int(0)]).unwrap();
        storage.mark_zero(&int(0));
        assert_eq!(storage.meta.zero_version.get(), Some(2));
        let host = storage.host.clone();
        let nested = val(RuntimeValue::Array(RefCell::new(vec![owner])));
        assert!(runtime_array::reject_cycle(&host, &nested).is_err());
    }

    #[test]
    fn expiry_applies_to_every_alias_not_storage() {
        let owner = full(vec![2], int(7)).unwrap();
        let storage = NDArray::as_nd(&owner).unwrap().state().unwrap().storage;
        let view = BorrowedBuffer::new(storage.clone());
        let alias = view.clone();
        assert_eq!(view.values().unwrap().len(), 2);
        view.expire();
        assert_eq!(alias.values().unwrap_err(), RuntimeError::NDArrayValue);
        assert_eq!(storage.read().unwrap().len(), 2);
    }
}

#[cfg(test)]
mod managed_tests {
    use super::*;
    #[test]
    fn managed_metadata_shared_without_owner_cycle_and_snapshot_persists() {
        let host = managed(vec![int(1), int(2), int(3)]);
        let weak = Rc::downgrade(&host);
        let x = NDArray::from_host(host.clone(), vec![3]).unwrap();
        let other = NDArray::from_host(host.clone(), vec![1, 3]).unwrap();
        let a = NDArray::as_nd(&x).unwrap().state().unwrap().storage;
        let b = NDArray::as_nd(&other).unwrap().state().unwrap().storage;
        assert!(a.same(&b));
        assert!(!Rc::ptr_eq(&a, &b));
        let RuntimeValue::ManagedArray(m) = &*host else {
            unreachable!()
        };
        m.replace(vec![int(1), int(2), int(3)]).unwrap();
        assert_eq!(m.version(), 0);
        b.write(vec![int(7), int(2), int(3)]).unwrap();
        assert_eq!(m.version(), 1);
        assert!(equal(&a.read().unwrap()[0], &int(7)).unwrap());
        b.expose();
        assert!(!m.meta.exposed.get());
        let snapshot = NDArray::as_nd(&x).unwrap().snapshot().unwrap();
        assert!(NDArray::as_nd(&x).unwrap().state().is_err());
        let RuntimeValue::ReadOnlyBuffer(view) = &*snapshot else {
            unreachable!()
        };
        m.replace(vec![int(8), int(2), int(3)]).unwrap();
        assert_eq!(m.version(), 2);
        assert!(equal(&view.values().unwrap()[0], &int(8)).unwrap());
        assert!(equal(&snapshot, &host).unwrap());
        assert!(runtime_array::reject_cycle(&host, &snapshot).is_err());
        drop((a, b, other, x, snapshot, host));
        assert!(
            weak.upgrade().is_none(),
            "metadata must not retain its own host"
        );
    }

    #[test]
    fn managed_list_mutation_version_and_failed_index() {
        let registry = ConstructorRegistry::default();
        let e = &mut Evaluator::new(&registry);
        let owner =
            NDArray::from_host(managed(vec![int(1), int(2), int(3), int(4)]), vec![2, 2]).unwrap();
        let st = NDArray::as_nd(&owner).unwrap().state().unwrap();
        let RuntimeValue::ManagedArray(m) = &*st.storage.host else {
            unreachable!()
        };
        // Direct Array.set increments before indexing, even on invalid index.
        let env = e
            .child(0, Name::new("arr", 1), st.storage.host.clone())
            .unwrap();
        let env = e.child(env, Name::new("i", 2), int(9)).unwrap();
        let env = e.child(env, Name::new("x", 3), int(7)).unwrap();
        assert_eq!(
            e.generated("(arr.__setitem__(i, x), arr)[1]", env, 0)
                .unwrap_err(),
            RuntimeError::Index
        );
        assert_eq!(m.version(), 1);
        let index = e.child(env, Name::new("i", 4), int(0)).unwrap();
        let v = e
            .generated("(arr.__setitem__(i, x), arr)[1]", index, 0)
            .unwrap();
        assert!(Rc::ptr_eq(&v, &st.storage.host));
        assert_eq!(m.version(), 2);
        assert!(equal(&st.storage.read().unwrap()[0], &int(7)).unwrap());
    }
}
