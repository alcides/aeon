//! Restricted scalar and list/tuple-display native expression ABI. RustPython is used only
//! as a syntax parser: no Python evaluator, module runtime, attributes,
//! global/builtin lookup, dynamic imports, lambdas or comprehensions.
//! The whole supported grammar is validated before evaluation.
use super::*;
use rustpython_parser::{Parse, ast as py};

fn supported(expr: &py::Expr, depth: usize, work: &mut usize) -> bool {
    if depth > 64 || *work == 0 {
        return false;
    }
    *work -= 1;
    use py::Expr::*;
    match expr {
        Constant(c) => matches!(
            c.value,
            py::Constant::None
                | py::Constant::Bool(_)
                | py::Constant::Int(_)
                | py::Constant::Float(_)
                | py::Constant::Str(_)
        ),
        List(list) => list.elts.iter().all(|v| supported(v, depth + 1, work)),
        Tuple(tuple) => {
            // String-tagged tuples use the separate registry-checked ADT
            // ABI. Never admit a literal forged constructor through the
            // generic display grammar.
            !tuple.elts.first().is_some_and(
                |v| matches!(v, Constant(c) if matches!(c.value, py::Constant::Str(_))),
            ) && tuple.elts.iter().all(|v| supported(v, depth + 1, work))
        }
        Name(_) => true,
        UnaryOp(u) => {
            matches!(
                u.op,
                py::UnaryOp::Not | py::UnaryOp::UAdd | py::UnaryOp::USub
            ) && supported(&u.operand, depth + 1, work)
        }
        BinOp(b) => {
            matches!(
                b.op,
                py::Operator::Add
                    | py::Operator::Sub
                    | py::Operator::Mult
                    | py::Operator::Div
                    | py::Operator::FloorDiv
                    | py::Operator::Mod
                    | py::Operator::Pow
            ) && supported(&b.left, depth + 1, work)
                && supported(&b.right, depth + 1, work)
        }
        BoolOp(b) => !b.values.is_empty() && b.values.iter().all(|v| supported(v, depth + 1, work)),
        Compare(c) => {
            c.ops.len() == c.comparators.len()
                && supported(&c.left, depth + 1, work)
                && c.ops.iter().all(|op| {
                    matches!(
                        op,
                        py::CmpOp::Eq
                            | py::CmpOp::NotEq
                            | py::CmpOp::Lt
                            | py::CmpOp::LtE
                            | py::CmpOp::Gt
                            | py::CmpOp::GtE
                    )
                })
                && c.comparators.iter().all(|v| supported(v, depth + 1, work))
        }
        IfExp(c) => {
            supported(&c.test, depth + 1, work)
                && supported(&c.body, depth + 1, work)
                && supported(&c.orelse, depth + 1, work)
        }
        Call(c) => {
            c.args.len() == 1
                && c.keywords.is_empty()
                && matches!(&*c.func, Name(_) | Call(_))
                && supported(&c.func, depth + 1, work)
                && supported(&c.args[0], depth + 1, work)
        }
        _ => false,
    }
}

impl Evaluator<'_> {
    pub(super) fn scalar_native(
        &mut self,
        source: &str,
        env: Env,
        depth: usize,
    ) -> Option<Result<Value>> {
        // Bounds are conservative, before the general host-syntax parser.
        // This is not a workaround for arbitrary unported host snippets.
        if source.len() > 4096
            || source
                .bytes()
                .filter(|b| matches!(b, b'(' | b'[' | b'{'))
                .count()
                > 128
        {
            return None;
        }
        let expr = py::Expr::parse(source, "<native scalar>").ok()?;
        if !supported(&expr, 0, &mut 1024) {
            return None;
        }
        Some(self.scalar_expr(&expr, env, depth, source))
    }

    fn scalar_expr(
        &mut self,
        expr: &py::Expr,
        env: Env,
        depth: usize,
        source: &str,
    ) -> Result<Value> {
        self.tick(depth)?;
        let unsupported = || RuntimeError::UnsupportedNative(source.into());
        use py::Expr::*;
        match expr {
            Constant(c) => Ok(match &c.value {
                py::Constant::None => unit(),
                py::Constant::Bool(v) => boolean(*v),
                py::Constant::Int(v) => int(v.clone()),
                py::Constant::Float(v) => val(RuntimeValue::Float(*v)),
                py::Constant::Str(s) => val(RuntimeValue::String(s.clone())),
                _ => return Err(unsupported()),
            }),
            List(list) => {
                let values = list
                    .elts
                    .iter()
                    .map(|value| self.scalar_expr(value, env, depth + 1, source))
                    .collect::<Result<Vec<_>>>()?;
                Ok(val(RuntimeValue::Array(RefCell::new(values))))
            }
            Tuple(tuple) => {
                let mut values = Vec::with_capacity(tuple.elts.len());
                for expr in &tuple.elts {
                    let value = self.scalar_expr(expr, env, depth + 1, source)?;
                    // A computed string tag is also not a valid general
                    // tuple display. Preserve the checked constructor ABI.
                    if values.is_empty() && matches!(&*value, RuntimeValue::String(_)) {
                        return Err(unsupported());
                    }
                    values.push(value);
                }
                Ok(val(RuntimeValue::Tuple(values)))
            }
            Name(n) => self.bare(env, n.id.as_str()).map_err(|_| unsupported()),
            UnaryOp(u) => {
                let v = self.scalar_expr(&u.operand, env, depth + 1, source)?;
                if u.op == py::UnaryOp::Not {
                    return Ok(boolean(!v.truth()?));
                }
                Ok(match v.number().ok_or(RuntimeError::TypeError)? {
                    HostNumber::Int(v) => int(if u.op == py::UnaryOp::USub { -v } else { v }),
                    HostNumber::Float(v) => {
                        val(RuntimeValue::Float(if u.op == py::UnaryOp::USub {
                            -v
                        } else {
                            v
                        }))
                    }
                })
            }
            BinOp(b) => {
                let a = self.scalar_expr(&b.left, env, depth + 1, source)?;
                let b_value = self.scalar_expr(&b.right, env, depth + 1, source)?;
                use py::Operator::*;
                match b.op {
                    Add => self.primitive("+", &[a, b_value], env, depth + 1),
                    Sub => numeric("-", &a, &b_value),
                    Mult => {
                        if a.number().is_none() || b_value.number().is_none() {
                            return Err(unsupported());
                        }
                        numeric("*", &a, &b_value)
                    }
                    Mod => {
                        if a.number().is_none() || b_value.number().is_none() {
                            return Err(unsupported()); // Python string formatting is not a scalar operator here.
                        }
                        numeric("%", &a, &b_value)
                    }
                    FloorDiv => {
                        if !matches!(
                            (a.number(), b_value.number()),
                            (Some(HostNumber::Int(_)), Some(HostNumber::Int(_)))
                        ) {
                            return Err(unsupported());
                        }
                        numeric("/", &a, &b_value)
                    }
                    Div => {
                        let a = a.number().ok_or(RuntimeError::TypeError)?;
                        let b = b_value.number().ok_or(RuntimeError::TypeError)?;
                        let result = if let (HostNumber::Int(n), HostNumber::Int(d)) = (&a, &b) {
                            if d.sign() == Sign::NoSign {
                                return Err(RuntimeError::ZeroDivision);
                            }
                            if n.bits().max(d.bits()) > 1_000_000 {
                                return Err(RuntimeError::ResourceLimit);
                            }
                            if n.sign() == Sign::NoSign && d.sign() == Sign::Minus {
                                -0.0
                            } else {
                                crate::smt_model_values::rational_to_float(n.clone(), d.clone())
                                    .map_err(|_| RuntimeError::Overflow)?
                            }
                        } else {
                            let (a, b) = (float(&a)?, float(&b)?);
                            if b == 0.0 {
                                return Err(RuntimeError::ZeroDivision);
                            }
                            a / b
                        };
                        Ok(val(RuntimeValue::Float(result)))
                    }
                    Pow => {
                        let (Some(HostNumber::Int(n)), Some(HostNumber::Int(e))) =
                            (a.number(), b_value.number())
                        else {
                            return Err(unsupported());
                        };
                        if e.sign() == Sign::Minus {
                            return Err(unsupported());
                        }
                        let e = u32::try_from(e).map_err(|_| RuntimeError::ResourceLimit)?;
                        if n.bits().saturating_mul(e as u64) > 1_000_000 {
                            return Err(RuntimeError::ResourceLimit);
                        }
                        Ok(int(n.pow(e)))
                    }
                    _ => Err(unsupported()),
                }
            }
            BoolOp(b) => {
                let mut last = unit();
                for expr in &b.values {
                    last = self.scalar_expr(expr, env, depth + 1, source)?;
                    if (b.op == py::BoolOp::And && !last.truth()?)
                        || (b.op == py::BoolOp::Or && last.truth()?)
                    {
                        break;
                    }
                }
                Ok(last)
            }
            Compare(c) => {
                let mut a = self.scalar_expr(&c.left, env, depth + 1, source)?;
                for (cmp, expr) in c.ops.iter().zip(&c.comparators) {
                    let b = self.scalar_expr(expr, env, depth + 1, source)?;
                    let op = match cmp {
                        py::CmpOp::Eq => "==",
                        py::CmpOp::NotEq => "!=",
                        py::CmpOp::Lt => "<",
                        py::CmpOp::LtE => "<=",
                        py::CmpOp::Gt => ">",
                        py::CmpOp::GtE => ">=",
                        _ => return Err(unsupported()),
                    };
                    if !self
                        .primitive(op, &[a, b.clone()], env, depth + 1)?
                        .truth()?
                    {
                        return Ok(boolean(false));
                    }
                    a = b;
                }
                Ok(boolean(true))
            }
            IfExp(c) => {
                let cond = self.scalar_expr(&c.test, env, depth + 1, source)?;
                self.scalar_expr(
                    if cond.truth()? { &c.body } else { &c.orelse },
                    env,
                    depth + 1,
                    source,
                )
            }
            Call(c) => {
                let f = self.scalar_expr(&c.func, env, depth + 1, source)?;
                if matches!(
                    &*f,
                    RuntimeValue::Callable(Callable::Primitive {
                        op: "native" | "native_import",
                        ..
                    })
                ) {
                    return Err(unsupported());
                }
                let arg = self.scalar_expr(&c.args[0], env, depth + 1, source)?;
                self.apply(f, arg, env, depth + 1)
            }
            _ => Err(unsupported()),
        }
    }
}

/// Only the grammar that the actual scalar native ABI implements has an
/// exact lexical read inventory. Unsupported Python syntax must not cause
/// dependency slicing to silently discard a needed binding.
pub(super) fn scalar_native_names(source: &str) -> Option<Vec<String>> {
    if source.len() > 4096
        || source
            .bytes()
            .filter(|b| matches!(b, b'(' | b'[' | b'{'))
            .count()
            > 128
    {
        return None;
    }
    let expression = py::Expr::parse(source, "<native scalar dependencies>").ok()?;
    if !supported(&expression, 0, &mut 1024) {
        return None;
    }
    fn collect(e: &py::Expr, reads: &mut Vec<String>) {
        use py::Expr::*;
        match e {
            Constant(_) => {}
            List(list) => {
                for value in &list.elts {
                    collect(value, reads);
                }
            }
            Tuple(tuple) => {
                for value in &tuple.elts {
                    collect(value, reads);
                }
            }
            Name(n) => reads.push(n.id.to_string()),
            UnaryOp(u) => collect(&u.operand, reads),
            BinOp(b) => {
                collect(&b.left, reads);
                collect(&b.right, reads);
            }
            BoolOp(b) => {
                for v in &b.values {
                    collect(v, reads);
                }
            }
            Compare(c) => {
                collect(&c.left, reads);
                for v in &c.comparators {
                    collect(v, reads);
                }
            }
            IfExp(c) => {
                collect(&c.test, reads);
                collect(&c.body, reads);
                collect(&c.orelse, reads);
            }
            Call(c) => {
                collect(&c.func, reads);
                for v in &c.args {
                    collect(v, reads);
                }
            }
            _ => unreachable!("checked scalar native syntax"),
        }
    }
    let mut reads = vec![];
    collect(&expression, &mut reads);
    Some(reads)
}
