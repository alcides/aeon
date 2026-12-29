//! Bounded straight-line host schedules for checked NDArray collectives.
//! The stage ABI is private; only the selected definition's original
//! signature is visible to the evaluator.
use super::{ndarrays::Op, *};

const MAX_STAGES: usize = 64;
const MAX_MACHINE_ENTRIES: usize = 256;

#[derive(Clone, Debug)]
pub(super) struct Step {
    pub(super) entry: usize,
    pub(super) inputs: Vec<usize>,
}

#[derive(Clone, Debug)]
pub(super) struct Schedule {
    pub(super) signature: Signature,
    pub(super) steps: Vec<Step>,
    pub(super) result: usize,
}

struct Pending {
    definition: Definition,
    inputs: Vec<usize>,
}

#[derive(Clone)]
struct Ref {
    name: Name,
    slot: usize,
    ty: Scalar,
    producer: Option<Op>,
}
impl Ref {
    fn term(&self, original: &Term) -> Term {
        Term::new(
            TermNode::Var {
                name: self.name.clone(),
            },
            original.loc.clone(),
        )
    }
}

/// Keep concrete type applications in order. The checked linked map
/// takes [input, output, rank], zipWith [left, right, output, rank],
/// scan/axis/filter [element, rank]. Never guess an intermediate element
/// from the public result type.
struct Application<'a> {
    op: Op,
    head: &'a Name,
    args: Vec<&'a Term>,
    types: Vec<&'a Type>,
}
fn application<'a>(
    term: &'a Term,
    ops: &HashMap<Name, arrays::ArrayOp>,
) -> Option<Application<'a>> {
    let mut t = term;
    let mut args = vec![];
    let mut types = vec![];
    for _ in 0..MAX_DEPTH {
        match &*t.node {
            TermNode::Application { fun, arg } => {
                if args.len() >= 5 {
                    return None;
                }
                args.push(arg);
                t = fun;
            }
            TermNode::TypeApplication { body, ty } => {
                if types.len() >= 4 {
                    return None;
                }
                types.push(ty);
                t = body;
            }
            TermNode::Annotation { expr: body, .. }
            | TermNode::RefinementApplication { body, .. } => t = body,
            TermNode::Var { name } => {
                let arrays::ArrayOp::ND(op) = ops.get(name)? else {
                    return None;
                };
                let (arity, evidence) = match op {
                    Op::Map | Op::Filter => (2, 1),
                    Op::ZipWith => (3, 2),
                    Op::Scan(_) => (3, 1),
                    Op::ReduceAxis => (4, 1),
                    _ => return None,
                };
                args.reverse();
                types.reverse();
                if args.len() == arity + evidence {
                    if !args[..evidence].iter().all(|a| {
                        matches!(peel(a).ok().map(|x| &*x.node), Some(TermNode::Var { .. }))
                    }) {
                        return None;
                    }
                    args.drain(..evidence);
                }
                return (args.len() == arity).then_some(Application {
                    op: *op,
                    head: name,
                    args,
                    types,
                });
            }
            _ => return None,
        }
    }
    None
}

fn scalar(t: Scalar) -> bool {
    matches!(
        t,
        Scalar::Bool | Scalar::I32 | Scalar::I64 | Scalar::F32 | Scalar::F64
    )
}

/// Only runtime free variables are stage arguments. Exact lexical
/// names distinguish same-spelling binders. Erased annotations and
/// refinement applications do not create runtime parameters.
fn used(
    term: &Term,
    scope: &HashMap<Name, Ref>,
    bound: &mut Vec<Name>,
    out: &mut Vec<Ref>,
    work: &mut usize,
    depth: usize,
) -> Option<()> {
    *work = work.checked_sub(1)?;
    if depth > MAX_DEPTH {
        return None;
    }
    match &*peel(term).ok()?.node {
        TermNode::Var { name } if !bound.contains(name) => {
            if let Some(value) = scope.get(name)
                && !out.iter().any(|r| r.name == *name)
            {
                out.push(value.clone());
            }
        }
        TermNode::Application { fun, arg } => {
            used(fun, scope, bound, out, work, depth + 1)?;
            used(arg, scope, bound, out, work, depth + 1)?;
        }
        TermNode::Abstraction { var_name, body } => {
            bound.push(var_name.clone());
            used(body, scope, bound, out, work, depth + 1)?;
            bound.pop();
        }
        TermNode::Let {
            var_name,
            var_value,
            body,
            ..
        } => {
            used(var_value, scope, bound, out, work, depth + 1)?;
            bound.push(var_name.clone());
            used(body, scope, bound, out, work, depth + 1)?;
            bound.pop();
        }
        TermNode::If {
            cond,
            then,
            otherwise,
        } => {
            for t in [cond, then, otherwise] {
                used(t, scope, bound, out, work, depth + 1)?;
            }
        }
        TermNode::Var { .. } | TermNode::Literal { .. } => (),
        _ => return None,
    }
    Some(())
}

struct Builder<'a> {
    ops: &'a HashMap<Name, arrays::ArrayOp>,
    scope: HashMap<Name, Ref>,
    stages: Vec<Pending>,
    params: usize,
    public_index: usize,
    // The first scheduler only admits a single dependency chain.
    // Independent linear bindings can be reordered by source normalization.
    last_array: Option<usize>,
    budget: usize,
}
impl Builder<'_> {
    fn allocate(&mut self, body: Term, result: Scalar, producer: Option<Op>) -> Option<Ref> {
        if self.stages.len() >= MAX_STAGES {
            return None;
        }
        let mut refs = vec![];
        used(
            &body,
            &self.scope,
            &mut vec![],
            &mut refs,
            &mut self.budget,
            0,
        )?;
        if refs.len() > MAX_ARGS || (producer.is_none() && refs.iter().any(|r| !scalar(r.ty))) {
            return None;
        }
        let n = self.stages.len();
        let name = Name::new(&format!("$aeon_stage_{}_{n}", self.public_index), -2);
        let definition = Definition {
            name: name.clone(),
            sig: Signature {
                args: refs.iter().map(|r| r.ty).collect(),
                result,
            },
            params: refs.iter().map(|r| r.name.clone()).collect(),
            body,
            facts: vec![],
            result_fact: None,
        };
        // Every collective stage must have the proper owner-aware host
        // wrapper. A plain nested machine operation is not a substitute.
        if let Some(op) = producer {
            let valid = if matches!(op, Op::Filter) {
                arrays::FilterEntry::select(&definition, self.ops).is_some()
            } else {
                ndarrays::PlanEntry::select(&definition, self.ops).is_some()
            };
            if !valid {
                return None;
            }
        }
        let reference = Ref {
            name,
            slot: self.params + n,
            ty: result,
            producer,
        };
        if producer.is_some() {
            self.last_array = Some(reference.slot);
        }
        self.stages.push(Pending {
            definition,
            inputs: refs.into_iter().map(|r| r.slot).collect(),
        });
        self.scope.insert(reference.name.clone(), reference.clone());
        Some(reference)
    }

    fn scalar_operand(&mut self, t: &Term, expected: Scalar) -> Option<Term> {
        if !scalar(expected) {
            return None;
        }
        match &*peel(t).ok()?.node {
            TermNode::Var { name } => {
                let value = self.scope.get(name)?;
                (value.ty == expected).then(|| value.term(t))
            }
            TermNode::Literal { ty, .. } => (Scalar::of(ty).ok()? == expected).then(|| t.clone()),
            _ => {
                // Source scalar expressions in operand position are
                // distinct machine launches. The stage must not capture
                // an array or invoke an unrecognized collective.
                let v = self.allocate(t.clone(), expected, None)?;
                Some(v.term(t))
            }
        }
    }

    fn lower(&mut self, t: &Term, depth: usize) -> Option<Ref> {
        self.budget = self.budget.checked_sub(1)?;
        if depth > MAX_DEPTH {
            return None;
        }
        match &*peel(t).ok()?.node {
            TermNode::Var { name } => return self.scope.get(name).cloned(),
            TermNode::Let {
                var_name,
                var_value,
                body,
                multiplicity,
            } => {
                if *multiplicity != Multiplicity::One {
                    return None;
                }
                let mut value = self.lower(var_value, depth + 1)?;
                value.name = var_name.clone();
                let previous = self.scope.insert(var_name.clone(), value);
                let result = self.lower(body, depth + 1);
                if let Some(v) = previous {
                    self.scope.insert(var_name.clone(), v);
                } else {
                    self.scope.remove(var_name);
                }
                return result;
            }
            _ => (),
        }
        let a = application(t, self.ops)?;
        let source = self.lower(a.args[0], depth + 1)?;
        let Scalar::NDArray(element, rank) = source.ty else {
            return None;
        };
        // This slice does not yet fuse within a non-fused schedule.
        // Never split an inline-map chain into incorrect extra launches.
        if matches!(a.op, Op::Map)
            && source
                .producer
                .is_some_and(|p| matches!(p, Op::Map | Op::ZipWith))
        {
            return None;
        }
        let (expected_types, output_index, rank_index) = match a.op {
            Op::Map => (3, 1, 2),
            Op::ZipWith => (4, 2, 3),
            _ => (2, 0, 1),
        };
        if a.types.len() != expected_types {
            return None;
        }
        let concrete = |at: usize| -> Option<Scalar> {
            ndarrays::nd_type(&[
                (*a.types.get(at)?).clone(),
                (*a.types.get(rank_index)?).clone(),
            ])
            .ok()
        };
        if concrete(0)? != source.ty {
            return None;
        }
        let mut result = concrete(output_index)?;
        let (other, callback_index) = if matches!(a.op, Op::ZipWith) {
            let rhs = self.lower(a.args[1], depth + 1)?;
            if concrete(1)? != rhs.ty {
                return None;
            }
            (Some(rhs), 2)
        } else {
            (None, if matches!(a.op, Op::ReduceAxis) { 2 } else { 1 })
        };
        // A producer on an independent chain would be scheduled in
        // source operand order after linear-let substitution, which is
        // not necessarily lexical order. Refuse that case until the
        // general normalizer is available.
        if self.last_array.is_some_and(|last| {
            last != source.slot && other.as_ref().is_none_or(|rhs| rhs.slot != last)
        }) {
            return None;
        }
        let callback = a.args[callback_index];
        if !matches!(&*peel(callback).ok()?.node, TermNode::Abstraction { .. }) {
            return None;
        }
        let mut args = vec![source.term(t)];
        if let Some(rhs) = other {
            args.push(rhs.term(t));
        }
        if matches!(a.op, Op::ReduceAxis) {
            args.push(self.scalar_operand(a.args[1], Scalar::I32)?);
        }
        args.push(callback.clone());
        if matches!(a.op, Op::Scan(_) | Op::ReduceAxis) {
            args.push(self.scalar_operand(a.args[a.args.len() - 1], element.scalar())?);
        }
        if matches!(a.op, Op::Filter) {
            result = Scalar::NDArray(element, 1);
        }
        if !matches!(result,Scalar::NDArray(_,r) if r == rank || matches!(a.op,Op::Filter)) {
            return None;
        }
        // Copy evidence and type applications are erased here only
        // after checking the exact linked operation and concrete types.
        let body = args.into_iter().fold(
            Term::new(
                TermNode::Var {
                    name: a.head.clone(),
                },
                t.loc.clone(),
            ),
            |fun, arg| Term::new(TermNode::Application { fun, arg }, t.loc.clone()),
        );
        self.allocate(body, result, Some(a.op))
    }
}

/// Expand public entries deterministically. Keep the original public
/// index for the first stage and append the remaining private entries;
/// all stages are excluded from direct machine-call name lookup.
pub(super) struct Expanded {
    pub(super) definitions: Vec<Definition>,
    pub(super) schedules: HashMap<usize, Schedule>,
    pub(super) private: HashSet<usize>,
}
pub(super) fn expand(
    defs: &[Definition],
    ops: &HashMap<Name, arrays::ArrayOp>,
) -> Result<Expanded, String> {
    let mut out = Expanded {
        definitions: defs.to_vec(),
        schedules: HashMap::new(),
        private: HashSet::new(),
    };
    for (index, d) in defs.iter().enumerate() {
        if !matches!(d.sig.result, Scalar::NDArray(..))
            || ndarrays::PlanEntry::select(d, ops).is_some()
            || arrays::FilterEntry::select(d, ops).is_some()
        {
            continue;
        }
        let mut builder = Builder {
            ops,
            scope: d
                .params
                .iter()
                .zip(&d.sig.args)
                .enumerate()
                .map(|(slot, (name, ty))| {
                    (
                        name.clone(),
                        Ref {
                            name: name.clone(),
                            slot,
                            ty: *ty,
                            producer: None,
                        },
                    )
                })
                .collect(),
            stages: vec![],
            params: d.params.len(),
            public_index: index,
            last_array: None,
            budget: MAX_NODES,
        };
        let Some(result) = builder.lower(&d.body, 0) else {
            continue;
        };
        if result.ty != d.sig.result || builder.stages.len() < 2 {
            continue;
        }
        if out.definitions.len() + builder.stages.len() - 1 > MAX_MACHINE_ENTRIES {
            return Err("LLVM CPU private stage limit".into());
        }
        let mut steps = vec![];
        for (i, p) in builder.stages.into_iter().enumerate() {
            let entry = if i == 0 {
                out.definitions[index] = p.definition;
                index
            } else {
                let n = out.definitions.len();
                out.definitions.push(p.definition);
                n
            };
            out.private.insert(entry);
            steps.push(Step {
                entry,
                inputs: p.inputs,
            });
        }
        out.schedules.insert(
            index,
            Schedule {
                signature: d.sig.clone(),
                steps,
                result: result.slot,
            },
        );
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
    fn var(n: &Name) -> Term {
        term(TermNode::Var { name: n.clone() })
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
    fn lambda(n: &Name, body: Term) -> Term {
        term(TermNode::Abstraction {
            var_name: n.clone(),
            body,
        })
    }
    fn operation(name: &Name, types: &[&str], args: Vec<Term>) -> Term {
        let head = types.iter().fold(var(name), |body, ty| {
            term(TermNode::TypeApplication {
                body,
                ty: Type::builtin(ty),
            })
        });
        args.into_iter().fold(head, app)
    }
    fn value(n: i64) -> Rc<RuntimeValue> {
        Rc::new(RuntimeValue::Int(n.into()))
    }
    fn cells(a: &Rc<RuntimeValue>) -> Vec<i64> {
        let RuntimeValue::NDArray(a) = &**a else {
            panic!("expected NDArray")
        };
        let (_, _, data) = a.machine_stage().unwrap();
        data.iter()
            .map(|x| slot(x, Scalar::I32).unwrap() as u32 as i32 as i64)
            .collect()
    }
    fn definition(
        name: &str,
        id: usize,
        args: Vec<(Name, Scalar)>,
        result: Scalar,
        body: Term,
    ) -> Definition {
        let (params, args) = args.into_iter().unzip();
        Definition {
            name: Name::new(name, id),
            sig: Signature { args, result },
            params,
            body,
            facts: vec![],
            result_fact: None,
        }
    }

    #[test]
    fn actual_schedule_private_entries_and_compaction() {
        let map = Name::new("NDArray_map", 1);
        let scan = Name::new("NDArray_scan", 2);
        let filter = Name::new("NDArray_filter", 3);
        let axis = Name::new("NDArray_reduce_axis", 4);
        let ops = HashMap::from([
            (map.clone(), arrays::ArrayOp::ND(Op::Map)),
            (scan.clone(), arrays::ArrayOp::ND(Op::Scan(false))),
            (filter.clone(), arrays::ArrayOp::ND(Op::Filter)),
            (axis.clone(), arrays::ArrayOp::ND(Op::ReduceAxis)),
        ]);
        let a = Name::new("a", 5);
        let b = Name::new("b", 6);
        let x = Name::new("x", 7);
        let y = Name::new("y", 8);
        let cutoff = Name::new("cutoff", 9);
        let one = Scalar::NDArray(ndarrays::Element::Int, 1);
        let two = Scalar::NDArray(ndarrays::Element::Int, 2);
        let plus = lambda(&x, lambda(&y, bin("+", var(&x), var(&y))));
        let mapped = operation(
            &map,
            &["Int", "Int", "Rank2"],
            vec![var(&a), lambda(&x, bin("+", var(&x), int(3)))],
        );
        let scanned = operation(
            &scan,
            &["Int", "Rank2"],
            vec![mapped.clone(), plus.clone(), bin("+", int(6), int(1))],
        );
        let filtered = operation(
            &filter,
            &["Int", "Rank2"],
            vec![var(&b), lambda(&x, bin(">", var(&x), var(&cutoff)))],
        );
        let pipeline = term(TermNode::Let {
            var_name: b.clone(),
            var_value: scanned,
            body: filtered,
            multiplicity: Multiplicity::One,
        });
        let bad_axis = operation(
            &axis,
            &["Int", "Rank2"],
            vec![mapped, var(&cutoff), plus, int(1)],
        );
        let defs = [
            definition(
                "scheduled",
                10,
                vec![(a.clone(), two), (cutoff.clone(), Scalar::I32)],
                one,
                pipeline,
            ),
            definition(
                "ordinary",
                11,
                vec![(x.clone(), Scalar::I32)],
                Scalar::I32,
                bin("+", var(&x), int(1)),
            ),
            definition(
                "axis_after_map",
                12,
                vec![(a, two), (cutoff, Scalar::I32)],
                two,
                bad_axis,
            ),
        ];
        let program = match CpuProgram::compile(&defs, &ops) {
            Ok(p) => p,
            Err(e)
                if std::env::var_os("AEON_REQUIRE_LLVM").is_none()
                    && e.contains("shared library not found") =>
            {
                return;
            }
            Err(e) => panic!("actual multi-stage backend: {e}"),
        };
        assert_eq!(program.lookup(&defs[0].name), Some((0, 2)));
        assert_eq!(program.lookup(&defs[1].name), Some((1, 1)));
        assert_eq!(program.schedules[&0].steps.len(), 4); // map, scalar seed, scan, filter
        assert_eq!(program.schedules[&2].steps.len(), 2);
        let host = Rc::new(RuntimeValue::ManagedArray(ManagedArray::new(
            [1, 2, 3, 4, 5, 6].into_iter().map(value).collect(),
        )));
        let a = NDArray::from_host(host.clone(), vec![2, 3]).unwrap();
        let calls = program.calls();
        let result = program.invoke(0, &[a.clone(), value(16)]).unwrap();
        assert_eq!(program.calls(), calls + 4);
        assert!(Rc::ptr_eq(&a, &result));
        assert_eq!(cells(&a), vec![22, 29, 37, 46]);
        let RuntimeValue::NDArray(nd) = &*a else {
            panic!()
        };
        assert_eq!(nd.machine_shape().unwrap(), vec![4]);
        let RuntimeValue::ManagedArray(host) = &*host else {
            panic!()
        };
        assert_eq!(host.version(), 4); // map + scan + compaction + trim
        assert_eq!(
            slot(&program.invoke(1, &[value(8)]).unwrap(), Scalar::I32).unwrap(),
            9
        );
        // A private entry index is never callable through the public API.
        assert!(matches!(
            program.invoke(3, &[]),
            Err(RuntimeError::BackendRuntime(_))
        ));
        let a = NDArray::from_host(
            Rc::new(RuntimeValue::ManagedArray(ManagedArray::new(vec![
                value(2);
                6
            ]))),
            vec![2, 3],
        )
        .unwrap();
        let calls = program.calls();
        assert_eq!(
            program.invoke(2, &[a.clone(), value(2)]).unwrap_err(),
            RuntimeError::Index
        );
        assert_eq!(program.calls(), calls + 1);
        assert_eq!(cells(&a), vec![5; 6]); // already-published upstream stage
    }

    #[test]
    fn no_extra_launch_for_unhandled_intermediate_fusion() {
        let map = Name::new("NDArray_map", 1);
        let scan = Name::new("NDArray_scan", 2);
        let a = Name::new("a", 3);
        let x = Name::new("x", 4);
        let y = Name::new("y", 5);
        let ty = Scalar::NDArray(ndarrays::Element::Int, 1);
        let ops = HashMap::from([
            (map.clone(), arrays::ArrayOp::ND(Op::Map)),
            (scan.clone(), arrays::ArrayOp::ND(Op::Scan(false))),
        ]);
        let first = operation(
            &map,
            &["Int", "Int", "Rank1"],
            vec![var(&a), lambda(&x, var(&x))],
        );
        let second = operation(
            &map,
            &["Int", "Int", "Rank1"],
            vec![first, lambda(&x, var(&x))],
        );
        let t = operation(
            &scan,
            &["Int", "Rank1"],
            vec![
                second,
                lambda(&x, lambda(&y, bin("+", var(&x), var(&y)))),
                int(0),
            ],
        );
        let d = definition("needs_fusion", 9, vec![(a, ty)], ty, t);
        assert!(
            expand(std::slice::from_ref(&d), &ops)
                .unwrap()
                .schedules
                .is_empty()
        );
        assert!(CpuProgram::compile(&[d], &ops).is_err());
    }
    #[test]
    fn rejects_independent_let_chains_until_source_dependency_normalization() {
        let scan = Name::new("NDArray_scan", 1);
        let zip = Name::new("NDArray_zipWith", 2);
        let a = Name::new("a", 3);
        let b = Name::new("b", 4);
        let left = Name::new("left", 5);
        let right = Name::new("right", 6);
        let x = Name::new("x", 7);
        let y = Name::new("y", 8);
        let ty = Scalar::NDArray(ndarrays::Element::Int, 1);
        let ops = HashMap::from([
            (scan.clone(), arrays::ArrayOp::ND(Op::Scan(false))),
            (zip.clone(), arrays::ArrayOp::ND(Op::ZipWith)),
        ]);
        let plus = lambda(&x, lambda(&y, bin("+", var(&x), var(&y))));
        let scanned =
            |n: &Name| operation(&scan, &["Int", "Rank1"], vec![var(n), plus.clone(), int(1)]);
        let zipped = operation(
            &zip,
            &["Int", "Int", "Int", "Rank1"],
            vec![var(&right), var(&left), plus.clone()],
        );
        let body = term(TermNode::Let {
            var_name: left,
            var_value: scanned(&a),
            multiplicity: Multiplicity::One,
            body: term(TermNode::Let {
                var_name: right,
                var_value: scanned(&b),
                multiplicity: Multiplicity::One,
                body: zipped,
            }),
        });
        let d = definition("independent", 9, vec![(a, ty), (b, ty)], ty, body);
        assert!(
            expand(std::slice::from_ref(&d), &ops)
                .unwrap()
                .schedules
                .is_empty()
        );
    }
}
