//! Concrete, nonescaping ordinary local/anonymous machine callees.
//! The array planner deliberately leaves a terminal direct reduction on
//! the original call ABI. Lift only capture-free fully applied terminal
//! calls whose bodies need no plan. Their actuals cross the regular
//! machine entry coercions; no host-stage or interpreter substitution.
use super::*;

const MAX_LIFTED: usize = 64;

fn abi_scalar(ty: Scalar) -> bool {
    matches!(
        ty,
        Scalar::Bool | Scalar::I32 | Scalar::I64 | Scalar::F32 | Scalar::F64
    )
}

struct Lifter<'a> {
    ops: &'a HashMap<Name, arrays::ArrayOp>,
    occupied: &'a HashSet<Name>,
    outer: &'a Definition,
    index: usize,
    locals: HashMap<Name, Definition>,
    lifted: Vec<Definition>,
    // All core allocations are bounded independently of execution.
    work: usize,
}

impl Lifter<'_> {
    fn callable(&mut self, ty: &Type, expr: &Term) -> Option<Definition> {
        let sig = Signature::of(ty).ok()?;
        if sig.args.is_empty()
            || !(abi_scalar(sig.result) || sig.result == Scalar::Unit)
            || !sig
                .args
                .iter()
                .all(|t| abi_scalar(*t) || matches!(t, Scalar::NDArray(..)))
            || self.lifted.len() >= MAX_LIFTED
        {
            return None;
        }
        let mut body = expr;
        let mut params = vec![];
        while let TermNode::Abstraction {
            var_name,
            body: next,
        } = &*peel(body).ok()?.node
        {
            self.work = self.work.checked_sub(1)?;
            if params.len() >= MAX_ARGS
                || params.contains(var_name)
                || self.outer.params.contains(var_name)
                || self.occupied.contains(var_name)
                || self.locals.contains_key(var_name)
                || self.ops.contains_key(var_name)
                || var_name.id() == &BigInt::from(0)
            {
                return None;
            }
            params.push(var_name.clone());
            body = next;
        }
        if params.len() != sig.args.len() || !schedule::ordinary_body(body, self.ops, &params, &sig)
        {
            return None;
        }
        // The helper has its own function environment, not the caller's
        // SSA locals. Unbound/captured runtime variables are rejected by
        // the actual ordinary emitter; no implicit closure parameters.
        let name = Name::new(
            &format!("$aeon_ordinary_{}_{}", self.index, self.lifted.len()),
            -3,
        );
        if self.occupied.contains(&name)
            || self.outer.params.contains(&name)
            || params.contains(&name)
            || self.locals.contains_key(&name)
            || self.ops.contains_key(&name)
        {
            return None;
        }
        Some(Definition {
            name,
            sig,
            facts: parameter_atoms(ty, &params),
            result_fact: None,
            params,
            body: body.clone(),
        })
    }

    fn terminal(&mut self, t: &Term, depth: usize) -> Option<Term> {
        self.work = self.work.checked_sub(1)?;
        if depth > MAX_DEPTH {
            return None;
        }
        let head = peel(t).ok()?;
        if let TermNode::Rec {
            var_name,
            var_type,
            var_value,
            body,
            multiplicity,
            mutual_group_id,
            companions,
            decreasing_by,
        } = &*head.node
        {
            // Only a lexical function declaration with immediate terminal
            // continuation; no escaping values or recursive environment.
            if *multiplicity != Multiplicity::Omega
                || mutual_group_id.is_some()
                || !companions.is_empty()
                || !decreasing_by.is_empty()
                || self.occupied.contains(var_name)
                || self.outer.params.contains(var_name)
                || self.locals.contains_key(var_name)
                || self.ops.contains_key(var_name)
            {
                return None;
            }
            let def = self.callable(var_type, var_value)?;
            self.locals.insert(var_name.clone(), def.clone());
            self.lifted.push(def);
            return self.terminal(body, depth + 1);
        }
        let mut target = t;
        let mut args = vec![];
        while let TermNode::Application { fun, arg } = &*peel(target).ok()?.node {
            self.work = self.work.checked_sub(1)?;
            if args.len() >= MAX_ARGS {
                return None;
            }
            args.push(arg);
            target = fun;
        }
        let target = match &*peel(target).ok()?.node {
            TermNode::Var { name } => self.locals.get(name)?.clone(),
            TermNode::Abstraction { .. } => {
                let TermNode::Annotation { expr, ty } = &*target.node else {
                    return None;
                };
                let def = self.callable(ty, expr)?;
                self.lifted.push(def.clone());
                def
            }
            _ => return None,
        };
        if target.sig.result != self.outer.sig.result
            || args.len() != target.sig.args.len()
            || args.iter().rev().zip(&target.sig.args).any(|(arg, ty)| {
                !schedule::ordinary_actual(arg, *ty, &self.outer.params, &self.outer.sig)
            })
        {
            return None;
        }
        // Keep each actual exactly once, in source order. The ordinary
        // machine call emitter applies the declared parameter widths.
        let mut rewritten = Term::new(TermNode::Var { name: target.name }, t.loc.clone());
        for arg in args.into_iter().rev() {
            rewritten = Term::new(
                TermNode::Application {
                    fun: rewritten,
                    arg: arg.clone(),
                },
                t.loc.clone(),
            );
        }
        Some(rewritten)
    }
}

/// Append internal functions after the original host entries. They
/// have no native trampoline or public lookup index. Planned private
/// stages are never rewritten as ordinary functions.
pub(super) fn lift(
    defs: &[Definition],
    ops: &HashMap<Name, arrays::ArrayOp>,
    private: &HashSet<usize>,
) -> Result<Vec<Definition>, String> {
    let occupied = defs.iter().map(|d| d.name.clone()).collect::<HashSet<_>>();
    let mut out = defs.to_vec();
    for (index, d) in defs.iter().enumerate() {
        if private.contains(&index) {
            continue;
        }
        let mut lifter = Lifter {
            ops,
            occupied: &occupied,
            outer: d,
            index,
            locals: HashMap::new(),
            lifted: vec![],
            work: MAX_NODES,
        };
        let Some(body) = lifter.terminal(&d.body, 0) else {
            continue;
        };
        if out.len() + lifter.lifted.len() > defs.len() + MAX_LIFTED {
            return Err("LLVM CPU ordinary internal function limit".into());
        }
        out[index].body = body;
        out.extend(lifter.lifted);
    }
    Ok(out)
}

#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
mod tests {
    use super::*;
    use crate::{
        ast::{DecimalInt, default_location},
        runtime::{ManagedArray, NDArray},
    };

    fn term(node: TermNode) -> Term {
        Term::new(node, default_location())
    }
    fn var(name: &Name) -> Term {
        term(TermNode::Var { name: name.clone() })
    }
    fn int(n: i64) -> Term {
        term(TermNode::Literal {
            literal: CoreValue::Int(DecimalInt(n.into())),
            ty: Type::builtin("Int"),
        })
    }
    fn app(fun: Term, arg: Term) -> Term {
        term(TermNode::Application { fun, arg })
    }
    fn bin(op: &str, a: Term, b: Term) -> Term {
        app(app(var(&Name::new(op, 0)), a), b)
    }
    fn lambda(name: &Name, body: Term) -> Term {
        term(TermNode::Abstraction {
            var_name: name.clone(),
            body,
        })
    }
    fn arrow(name: &Name, arg: Type, result: Type, multiplicity: Multiplicity) -> Type {
        Type::new(
            TypeNode::Abstraction {
                var_name: name.clone(),
                var_type: arg,
                result,
                multiplicity,
            },
            default_location(),
        )
    }
    fn value(n: i64) -> Rc<RuntimeValue> {
        Rc::new(RuntimeValue::Int(n.into()))
    }

    #[test]
    fn ordinary_private_machine_call_has_real_width_boundary_and_no_host_entry() {
        let reduce = Name::new("NDArray_reduce", 1);
        let a = Name::new("a", 2);
        let bias = Name::new("bias", 3);
        let n = Name::new("n", 4);
        let arr = Name::new("arr", 5);
        let x = Name::new("x", 6);
        let acc = Name::new("acc", 7);
        let helper = Name::new("helper", 8);
        let ty = Scalar::NDArray(ndarrays::Element::Int, 1);
        let array_type = Type::new(
            TypeNode::Constructor {
                name: Name::new("NDArray", 0),
                args: vec![Type::builtin("Int"), Type::builtin("Rank1")],
                refinements: vec![],
            },
            default_location(),
        );
        let sig = arrow(
            &n,
            Type::builtin("Int"),
            arrow(&arr, array_type, Type::builtin("Int"), Multiplicity::Borrow),
            Multiplicity::Omega,
        );
        let ops = HashMap::from([(reduce.clone(), arrays::ArrayOp::ND(ndarrays::Op::Reduce))]);
        let op = |callback| {
            let head = ["Int", "Rank1"].into_iter().fold(var(&reduce), |body, ty| {
                term(TermNode::TypeApplication {
                    body,
                    ty: Type::builtin(ty),
                })
            });
            [var(&arr), callback, int(0)].into_iter().fold(head, app)
        };
        let body = op(lambda(
            &acc,
            lambda(
                &x,
                bin("+", bin("+", var(&acc), var(&x)), bin("/", var(&n), int(2))),
            ),
        ));
        let function = lambda(&n, lambda(&arr, body.clone()));
        let target = term(TermNode::Annotation {
            expr: function.clone(),
            ty: sig.clone(),
        });
        let call = |target| app(app(target, bin("+", var(&bias), int(1))), var(&a));
        let local = term(TermNode::Rec {
            var_name: helper.clone(),
            var_type: sig.clone(),
            var_value: function.clone(),
            body: call(var(&helper)),
            multiplicity: Multiplicity::Omega,
            mutual_group_id: None,
            companions: vec![],
            decreasing_by: vec![],
        });
        let definition = |name: &str, id, body| Definition {
            name: Name::new(name, id),
            sig: Signature {
                args: vec![ty, Scalar::I32],
                result: Scalar::I32,
            },
            params: vec![a.clone(), bias.clone()],
            body,
            facts: vec![],
            result_fact: None,
        };
        let defs = [
            definition("anonymous", 9, call(target)),
            definition("local", 10, local),
        ];
        assert!(
            super::super::schedule::expand(&defs, &ops)
                .unwrap()
                .schedules
                .is_empty()
        );
        let actual = match CpuProgram::compile(&defs, &ops) {
            Ok(p) => p,
            Err(e)
                if std::env::var_os("AEON_REQUIRE_LLVM").is_none()
                    && e.contains("shared library not found") =>
            {
                return;
            }
            Err(e) => panic!("ordinary borrowed machine call: {e}"),
        };
        assert_eq!(actual.names.len(), 2);
        assert!(actual.ir().contains("call i32 @aeon_fn_2("));
        assert!(actual.ir().contains("call i32 @aeon_fn_3("));
        assert!(!actual.ir().contains("@aeon_entry_2("));
        assert!(!actual.ir().contains("@aeon_entry_3("));
        for index in 0..2 {
            let host = Rc::new(RuntimeValue::ManagedArray(ManagedArray::new(
                [1, 2, 3].into_iter().map(value).collect(),
            )));
            let array = NDArray::from_host(host.clone(), vec![3]).unwrap();
            let before = actual.calls();
            let result = actual
                .invoke(index, &[array.clone(), value(2147483647)])
                .unwrap();
            assert!(matches!(&*result,RuntimeValue::Int(v) if *v==BigInt::from(1073741830)));
            assert_eq!(actual.calls(), before + 1);
            let RuntimeValue::NDArray(array) = &*array else {
                panic!()
            };
            let (_, _, data) = array.machine_stage().unwrap();
            assert!(
                data.iter()
                    .zip([1, 2, 3])
                    .all(|(v, n)| matches!(&**v,RuntimeValue::Int(i) if *i==BigInt::from(n)))
            );
            let RuntimeValue::ManagedArray(host) = &*host else {
                panic!()
            };
            assert_eq!(host.version(), 0);
        }
        // No guessed signature, caller scalar capture, or invalid arity.
        let capture = lambda(
            &n,
            lambda(
                &arr,
                op(lambda(&acc, lambda(&x, bin("+", var(&acc), var(&bias))))),
            ),
        );
        for bad in [
            call(function),
            call(term(TermNode::Annotation {
                expr: capture,
                ty: sig.clone(),
            })),
            app(
                term(TermNode::Annotation {
                    expr: lambda(&n, lambda(&arr, body)),
                    ty: sig,
                }),
                int(0),
            ),
        ] {
            assert!(CpuProgram::compile(&[definition("bad", 11, bad)], &ops).is_err());
        }
    }
}
