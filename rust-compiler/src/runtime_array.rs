//! Native ABI for the exact operations in the bundled Array.ae. No host
//! language evaluator nor arbitrary expression/callback compilation.
use super::*;
use std::collections::HashSet;

const MAX_ARRAY: usize = 100_000;
fn array(items: Vec<Value>) -> Value {
    val(RuntimeValue::Array(RefCell::new(items)))
}
fn items(v: &Value) -> Result<Vec<Value>> {
    let items = v.array_values()?;
    if items.len() > MAX_ARRAY {
        return Err(RuntimeError::ResourceLimit);
    }
    Ok(items)
}
pub(super) fn concat_arrays(a: &Value, b: &Value) -> Result<Value> {
    let x = a.array_cells().ok_or(RuntimeError::TypeError)?;
    let y = b.array_cells().ok_or(RuntimeError::TypeError)?;
    let values = concat(&x.borrow(), &y.borrow())?;
    if matches!(&**a, RuntimeValue::ManagedArray(_))
        || matches!(&**b, RuntimeValue::ManagedArray(_))
    {
        Ok(runtime_ndarray::managed(values))
    } else {
        Ok(array(values))
    }
}
fn integer(v: &Value) -> Result<BigInt> {
    match v.number() {
        Some(HostNumber::Int(v)) => Ok(v),
        _ => Err(RuntimeError::TypeError),
    }
}
pub(super) fn array_at(v: &Value, i: BigInt) -> Result<Value> {
    if let Some(xs) = v.array_cells() {
        let xs = xs.borrow();
        return Ok(xs[index(i, xs.len())?].clone());
    }
    let xs = items(v)?;
    Ok(xs[index(i, xs.len())?].clone())
}
fn tuple_at(v: &Value, i: usize) -> Result<Value> {
    if let RuntimeValue::Tuple(xs) = &**v {
        return xs.get(i).cloned().ok_or(RuntimeError::Index);
    }
    Err(RuntimeError::TypeError)
}

// Array.set cannot construct a cyclic value in checked linear Aeon.
// A forged/trusted native alias can bypass that discipline, so reject
// a cyclic insertion explicitly rather than leak storage or recurse
// without bound in the Rust representation.
pub(super) fn reject_cycle(target: &Value, proposed: &Value) -> Result<()> {
    let mut pending = vec![proposed.clone()];
    let mut visited = HashSet::new();
    let mut work = 1_000_000usize;
    while let Some(v) = pending.pop() {
        work = work.checked_sub(1).ok_or(RuntimeError::ResourceLimit)?;
        if Rc::ptr_eq(target, &v) {
            return Err(RuntimeError::UnsupportedNative(
                "cyclic Array mutation".into(),
            ));
        }
        if !visited.insert(Rc::as_ptr(&v)) {
            continue;
        }
        match &*v {
            RuntimeValue::Array(xs) => pending.extend(xs.borrow().iter().cloned()),
            RuntimeValue::ManagedArray(xs) => pending.extend(xs.cells.borrow().iter().cloned()),
            RuntimeValue::ReadOnlyBuffer(xs) => pending.push(xs.host_for_cycle()),
            RuntimeValue::NDArray(a) => pending.extend(a.host_for_cycle()),
            RuntimeValue::BorrowedBuffer(b) => pending.extend(b.host_for_cycle()),
            RuntimeValue::Tuple(xs) | RuntimeValue::Set(xs) => pending.extend(xs.iter().cloned()),
            _ => {}
        }
        if pending.len() > 1_000_000 {
            return Err(RuntimeError::ResourceLimit);
        }
    }
    Ok(())
}

// The source's fixed constructors generate exactly x0..xN-1. Validate
// spelling, order, separators and supported arity rather than parsing a
// generic host list expression.
fn fixed_constructor(s: &str) -> Option<usize> {
    if !s.starts_with("[x0") || !s.ends_with(']') {
        return None;
    }
    let count = s.bytes().filter(|&b| b == b',').count() + 1;
    if ![1, 2, 4, 8, 16, 32].contains(&count) {
        return None;
    }
    let canonical = format!(
        "[{}]",
        (0..count)
            .map(|i| format!("x{i}"))
            .collect::<Vec<_>>()
            .join(", ")
    );
    (s == canonical).then_some(count)
}

impl Evaluator<'_> {
    pub(super) fn array_native(
        &mut self,
        s: &str,
        env: Env,
        depth: usize,
    ) -> Option<Result<Value>> {
        const PATTERNS: &[&str] = &[
            "None",
            "[]",
            "len(arr)",
            "[v] * n",
            "xs + ys",
            "(arr, list(arr))",
            "pr[0]",
            "pr[1]",
            "(arr[i], arr)",
            "g[0]",
            "g[1]",
            "consume(token[0])(token[1])",
            "arr[i]",
            "(arr.__setitem__(i, x), arr)[1]",
            "arr[0]",
            "arr[::-1]",
            "list(map(f, arr))",
            "list(filter(f, arr))",
            "functools.reduce(lambda acc, curr: f(curr)(acc), reversed(arr), z)",
            "sum(arr)",
            "(sum(arr) / len(arr)) if len(arr) else 0.0",
            "[f(i)(x) for i, x in enumerate(arr)]",
            "[f(x)(y) for x, y in zip(xs, ys)]",
            "sum(1 for x in arr if f(x))",
            "[k * x for x in arr]",
            "[a + b for a, b in zip(xs, ys)]",
            "observe(arr)",
        ];
        let count = fixed_constructor(s);
        if count.is_none() && !PATTERNS.contains(&s) {
            return None;
        }
        Some(self.run_array_native(s, env, depth, count))
    }

    fn run_array_native(
        &mut self,
        s: &str,
        env: Env,
        depth: usize,
        count: Option<usize>,
    ) -> Result<Value> {
        use RuntimeValue::*;
        self.tick(depth)?;
        if let Some(count) = count {
            let xs = (0..count)
                .map(|i| self.bare(env, &format!("x{i}")))
                .collect::<Result<Vec<_>>>()?;
            return Ok(array(xs));
        }
        match s {
            "None" => Ok(unit()),
            "[]" => Ok(array(vec![])),
            "len(arr)" => {
                let arr = self.bare(env, "arr")?;
                if let Some(xs) = arr.array_cells() {
                    return Ok(int(xs.borrow().len()));
                }
                Ok(int(items(&arr)?.len()))
            }
            "[v] * n" => {
                let v = self.bare(env, "v")?;
                let n = integer(&self.bare(env, "n")?)?;
                let n = if n.sign() == Sign::Minus {
                    0
                } else {
                    usize::try_from(n).map_err(|_| RuntimeError::ResourceLimit)?
                };
                if n > MAX_ARRAY {
                    return Err(RuntimeError::ResourceLimit);
                }
                Ok(array(vec![v; n]))
            }
            "xs + ys" => {
                let (x, y) = (self.bare(env, "xs")?, self.bare(env, "ys")?);
                concat_arrays(&x, &y)
            }
            "(arr, list(arr))" => {
                let arr = self.bare(env, "arr")?;
                let copied = array(items(&arr)?);
                Ok(val(Tuple(vec![arr, copied])))
            }
            "pr[0]" => tuple_at(&self.bare(env, "pr")?, 0),
            "pr[1]" => tuple_at(&self.bare(env, "pr")?, 1),
            "g[0]" => tuple_at(&self.bare(env, "g")?, 0),
            "g[1]" => tuple_at(&self.bare(env, "g")?, 1),
            "arr[i]" | "(arr[i], arr)" => {
                let arr = self.bare(env, "arr")?;
                let v = array_at(&arr, integer(&self.bare(env, "i")?)?)?;
                Ok(if s == "arr[i]" {
                    v
                } else {
                    val(Tuple(vec![v, arr]))
                })
            }
            "arr[0]" => array_at(&self.bare(env, "arr")?, 0.into()),
            "(arr.__setitem__(i, x), arr)[1]" => {
                let arr = self.bare(env, "arr")?;
                let i = integer(&self.bare(env, "i")?)?;
                let v = self.bare(env, "x")?;
                let xs = arr.array_cells().ok_or(RuntimeError::TypeError)?;
                if let ManagedArray(a) = &*arr {
                    a.changed();
                }
                let i = index(i, xs.borrow().len())?;
                reject_cycle(&arr, &v)?;
                xs.borrow_mut()[i] = v;
                Ok(arr)
            }
            "arr[::-1]" => {
                let arr = self.bare(env, "arr")?;
                let mut xs = items(&arr)?;
                xs.reverse();
                let managed = match &*arr {
                    ManagedArray(_) => true,
                    ReadOnlyBuffer(view) => view.managed_host(),
                    BorrowedBuffer(view) => view.managed_host()?,
                    _ => false,
                };
                Ok(if managed {
                    runtime_ndarray::managed(xs)
                } else {
                    array(xs)
                })
            }
            "consume(token[0])(token[1])" => {
                let f = self.bare(env, "consume")?;
                let token = self.bare(env, "token")?;
                let h = self.apply(f, tuple_at(&token, 0)?, env, depth + 1)?;
                self.apply(h, tuple_at(&token, 1)?, env, depth + 1)
            }
            "observe(arr)" => self.apply(
                self.bare(env, "observe")?,
                self.bare(env, "arr")?,
                env,
                depth + 1,
            ),
            "list(map(f, arr))"
            | "list(filter(f, arr))"
            | "sum(1 for x in arr if f(x))"
            | "[f(i)(x) for i, x in enumerate(arr)]" => {
                let f = self.bare(env, "f")?;
                let xs = items(&self.bare(env, "arr")?)?;
                let mut out = vec![];
                let mut n = 0usize;
                for (i, x) in xs.into_iter().enumerate() {
                    self.tick(depth)?;
                    let v = if s == "[f(i)(x) for i, x in enumerate(arr)]" {
                        let h = self.apply(f.clone(), int(i), env, depth + 1)?;
                        self.apply(h, x.clone(), env, depth + 1)?
                    } else {
                        self.apply(f.clone(), x.clone(), env, depth + 1)?
                    };
                    match s {
                        "list(filter(f, arr))" => {
                            if v.truth()? {
                                out.push(x);
                            }
                        }
                        "sum(1 for x in arr if f(x))" => {
                            if v.truth()? {
                                n += 1;
                            }
                        }
                        _ => out.push(v),
                    }
                }
                Ok(if s == "sum(1 for x in arr if f(x))" {
                    int(n)
                } else {
                    array(out)
                })
            }
            "functools.reduce(lambda acc, curr: f(curr)(acc), reversed(arr), z)" => {
                let valid = match self.bare(env, "functools") {
                    Ok(v) => matches!(&*v, NativeModule(NativeProvider::Functools)),
                    Err(RuntimeError::NativeName(_)) if self.functools_imported => true,
                    Err(e) => return Err(e),
                };
                if !valid {
                    return Err(RuntimeError::UnsupportedNative(s.into()));
                }
                let f = self.bare(env, "f")?;
                let mut acc = self.bare(env, "z")?;
                for x in items(&self.bare(env, "arr")?)?.into_iter().rev() {
                    self.tick(depth)?;
                    let h = self.apply(f.clone(), x, env, depth + 1)?;
                    acc = self.apply(h, acc, env, depth + 1)?;
                }
                Ok(acc)
            }
            "[f(x)(y) for x, y in zip(xs, ys)]" | "[a + b for a, b in zip(xs, ys)]" => {
                let f = if s.starts_with("[f(") {
                    Some(self.bare(env, "f")?)
                } else {
                    None
                };
                let xs = items(&self.bare(env, "xs")?)?;
                let ys = items(&self.bare(env, "ys")?)?;
                let mut out = vec![];
                for (x, y) in xs.into_iter().zip(ys) {
                    self.tick(depth)?;
                    let v = if let Some(f) = &f {
                        let h = self.apply(f.clone(), x, env, depth + 1)?;
                        self.apply(h, y, env, depth + 1)?
                    } else {
                        numeric("+", &x, &y)?
                    };
                    out.push(v);
                }
                Ok(array(out))
            }
            "[k * x for x in arr]" => {
                let k = self.bare(env, "k")?;
                let mut out = vec![];
                for x in items(&self.bare(env, "arr")?)? {
                    self.tick(depth)?;
                    out.push(numeric("*", &k, &x)?);
                }
                Ok(array(out))
            }
            "sum(arr)" => {
                // Array.sum has Int elements. The arbitrary integer sum
                // remains exact. A trusted foreign value outside this ABI
                // is not a silently approximated Python float sum.
                let mut total = int(0);
                for x in items(&self.bare(env, "arr")?)? {
                    self.tick(depth)?;
                    let n = integer(&x).map_err(|_| {
                        RuntimeError::UnsupportedNative("Array.sum requires Int elements".into())
                    })?;
                    total = numeric("+", &total, &int(n))?;
                }
                Ok(total)
            }
            "(sum(arr) / len(arr)) if len(arr) else 0.0" => {
                // Float Array.mean uses Python 3.12's compensated floating
                // summation, not an ordinary left-to-right f64 fold.
                let xs = items(&self.bare(env, "arr")?)?;
                if xs.is_empty() {
                    return Ok(val(Float(0.0)));
                }
                let n = xs.len();
                let mut hi = 0.0f64;
                let mut lo = 0.0f64;
                for x in xs {
                    self.tick(depth)?;
                    let Float(x) = &*x else {
                        return Err(RuntimeError::UnsupportedNative(
                            "Array.mean requires Float elements".into(),
                        ));
                    };
                    let t = hi + x;
                    lo += if hi.abs() >= x.abs() {
                        (hi - t) + x
                    } else {
                        (x - t) + hi
                    };
                    hi = t;
                }
                let total = if lo != 0.0 && lo.is_finite() {
                    hi + lo
                } else {
                    hi
                };
                Ok(val(Float(total / n as f64)))
            }
            _ => Err(RuntimeError::UnsupportedNative(s.into())),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exact_constructors_and_mutation_cycle_guard() {
        assert_eq!(fixed_constructor("[x0, x1]"), Some(2));
        assert_eq!(fixed_constructor("[x1, x0]"), None);
        assert_eq!(fixed_constructor("[x0, x1, x2]"), None);
        let a = array(vec![int(7)]);
        let alias = a.clone();
        let outside = array(vec![a.clone()]);
        assert!(matches!(
            reject_cycle(&a, &alias),
            Err(RuntimeError::UnsupportedNative(_))
        ));
        assert!(matches!(
            reject_cycle(&a, &outside),
            Err(RuntimeError::UnsupportedNative(_))
        ));
        assert!(reject_cycle(&a, &array(vec![int(2)])).is_ok());
        assert_eq!(
            array_at(&a, 0.into()).unwrap().scalar(),
            Some(CoreValue::Int(DecimalInt(7.into())))
        );
    }

    #[test]
    fn repeat_and_shared_representation_are_bounded() {
        let reg = ConstructorRegistry::default();
        let mut e = Evaluator::new(&reg);
        let env = e.child(0, Name::new("v", 1), int(7)).unwrap();
        let env = e.child(env, Name::new("n", 1), int(MAX_ARRAY + 1)).unwrap();
        assert_eq!(
            e.run_array_native("[v] * n", env, 0, None).unwrap_err(),
            RuntimeError::ResourceLimit
        );
        let mut x = int(1);
        for _ in 0..22 {
            x = array(vec![x.clone(), x]);
        }
        assert_eq!(x.repr(true).unwrap_err(), RuntimeError::ResourceLimit);
        assert!(e.output.is_empty());
    }
}
