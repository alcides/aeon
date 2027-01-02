//! Bounded conditional host schedules for checked NDArray collectives.
//! The stage ABI is private; only the selected definition's original
//! signature is visible to the evaluator.
use super::{ndarrays::Op, *};

const MAX_STAGES: usize = 64;
const MAX_MACHINE_ENTRIES: usize = 256;
const MAX_BRANCHES: usize = 64;

#[derive(Clone, Debug)]
pub(super) enum Condition {
    Literal(bool),
    Slot(usize),
}

#[derive(Clone, Debug)]
pub(super) enum Step {
    // Host plan results can be literals without an artificial launch.
    Constant {
        output: usize,
        value: CoreValue,
    },
    Launch {
        entry: usize,
        inputs: Vec<usize>,
        output: usize,
    },
    Branch {
        condition: Condition,
        yes: Vec<Step>,
        no: Vec<Step>,
        yes_result: usize,
        no_result: usize,
        output: usize,
    },
}
impl Step {
    fn resolve_entries(&mut self, entries: &[usize]) -> Option<()> {
        match self {
            Self::Constant { .. } => (),
            Self::Launch { entry, .. } => *entry = *entries.get(*entry)?,
            Self::Branch { yes, no, .. } => {
                for step in yes.iter_mut().chain(no) {
                    step.resolve_entries(entries)?;
                }
            }
        }
        Some(())
    }
}

#[derive(Clone, Debug)]
pub(super) struct Schedule {
    pub(super) signature: Signature,
    pub(super) steps: Vec<Step>,
    pub(super) result: usize,
    pub(super) slots: usize,
}

#[derive(Clone)]
struct Ref {
    name: Name,
    slot: usize,
    ty: Scalar,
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
                    Op::Scan(_) | Op::Reduce => (3, 1),
                    Op::Discard => (1, 0),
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

fn value_scalar(t: Scalar) -> bool {
    scalar(t) || t == Scalar::Unit
}

/// Pure scalar operands may be substituted into the callee body.
/// Carry the source logical type, not a new scalar ABI boundary:
/// Int arithmetic can leave a widened i64 SSA value until the
/// eventual callback/operand return. No eager evaluation takes place.
fn scalar_primitive(name: &Name) -> bool {
    name.id() == &BigInt::from(0)
        && matches!(
            name.pretty(),
            "+" | "-" | "*" | "/" | "%" | "==" | "!=" | "<" | "<=" | ">" | ">=" | "&&" | "||" | "!"
        )
}

/// The source LLVMCall stores its arguments in source order. Curried
/// core applications must be flattened before creating stage boundaries.
fn primitive_parts<'a>(t: &'a Term, budget: &mut usize) -> Option<(&'a Term, Vec<&'a Term>)> {
    let mut head = peel(t).ok()?;
    let mut args = vec![];
    while let TermNode::Application { fun, arg } = &*head.node {
        *budget = budget.checked_sub(1)?;
        if args.len() == 2 {
            return None;
        }
        args.push(arg);
        head = peel(fun).ok()?;
    }
    let TermNode::Var { name } = &*head.node else {
        return None;
    };
    if !scalar_primitive(name) || args.is_empty() {
        return None;
    }
    args.reverse();
    Some((head, args))
}

fn primitive_result(op: &str, types: &[Scalar]) -> Option<Scalar> {
    let first = *types.first()?;
    if !scalar(first) || types.iter().any(|t| *t != first) {
        return None;
    }
    let numeric = first != Scalar::Bool;
    match (op, types.len()) {
        ("!", 1) if !numeric => Some(Scalar::Bool),
        ("-", 1) if numeric => Some(first),
        ("+" | "-" | "*" | "/" | "%", 2) if numeric => Some(first),
        ("<" | "<=" | ">" | ">=", 2) if numeric => Some(Scalar::Bool),
        ("==" | "!=", 2) => Some(Scalar::Bool),
        ("&&" | "||", 2) if !numeric => Some(Scalar::Bool),
        _ => None,
    }
}

fn primitive_term(head: &Term, args: Vec<Term>, original: &Term) -> Term {
    args.into_iter().fold(head.clone(), |fun, arg| {
        Term::new(TermNode::Application { fun, arg }, original.loc.clone())
    })
}

fn scalar_actual_type(
    t: &Term,
    scope: &HashMap<Name, Ref>,
    budget: &mut usize,
    depth: usize,
) -> Option<Scalar> {
    *budget = budget.checked_sub(1)?;
    if depth > MAX_DEPTH {
        return None;
    }
    let t = peel(t).ok()?;
    match &*t.node {
        TermNode::Var { name } => {
            let ty = scope.get(name)?.ty;
            scalar(ty).then_some(ty)
        }
        TermNode::Literal { ty, .. } => {
            let ty = Scalar::of(ty).ok()?;
            scalar(ty).then_some(ty)
        }
        TermNode::If {
            cond,
            then,
            otherwise,
        } => {
            if scalar_actual_type(cond, scope, budget, depth + 1)? != Scalar::Bool {
                return None;
            }
            let left = scalar_actual_type(then, scope, budget, depth + 1)?;
            let right = scalar_actual_type(otherwise, scope, budget, depth + 1)?;
            (left == right).then_some(left)
        }
        TermNode::Application { .. } => {
            let (head, args) = primitive_parts(t, budget)?;
            let TermNode::Var { name } = &*head.node else {
                return None;
            };
            if scope.contains_key(name) {
                return None;
            }
            let types = args
                .into_iter()
                .map(|arg| scalar_actual_type(arg, scope, budget, depth + 1))
                .collect::<Option<Vec<_>>>()?;
            primitive_result(name.pretty(), &types)
        }
        _ => None,
    }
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
        TermNode::Rec {
            var_name,
            var_type,
            var_value,
            body,
            multiplicity,
            mutual_group_id,
            companions,
            ..
        } if Scalar::of(var_type).is_ok_and(value_scalar)
            && matches!(multiplicity, Multiplicity::One | Multiplicity::Omega)
            && mutual_group_id.is_none()
            && companions.is_empty() =>
        {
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

/// The source planner inlines a selected exact callee only when its
/// body contains a collective outside a function-valued callback.
fn contains_collective(
    t: &Term,
    ops: &HashMap<Name, arrays::ArrayOp>,
    budget: &mut usize,
    depth: usize,
) -> Option<bool> {
    *budget = budget.checked_sub(1)?;
    if depth > MAX_DEPTH {
        return None;
    }
    if application(t, ops).is_some_and(|a| a.op != Op::Discard) {
        return Some(true);
    }
    let children = match &*peel(t).ok()?.node {
        TermNode::Application { fun, arg } => vec![fun, arg],
        TermNode::Let {
            var_value, body, ..
        } => vec![var_value, body],
        TermNode::Rec {
            var_type,
            var_value,
            body,
            multiplicity,
            mutual_group_id,
            companions,
            ..
        } if Scalar::of(var_type).is_ok_and(value_scalar)
            && matches!(multiplicity, Multiplicity::One | Multiplicity::Omega)
            && mutual_group_id.is_none()
            && companions.is_empty() =>
        {
            vec![var_value, body]
        }
        TermNode::If {
            cond,
            then,
            otherwise,
        } => vec![cond, then, otherwise],
        TermNode::Abstraction { .. } | TermNode::Var { .. } | TermNode::Literal { .. } => vec![],
        _ => return None,
    };
    for child in children {
        if contains_collective(child, ops, budget, depth + 1)? {
            return Some(true);
        }
    }
    Some(false)
}

fn ordinary_scope(params: &[Name], sig: &Signature) -> HashMap<Name, Ref> {
    params
        .iter()
        .zip(&sig.args)
        .enumerate()
        .map(|(slot, (name, ty))| {
            (
                name.clone(),
                Ref {
                    name: name.clone(),
                    slot,
                    ty: *ty,
                },
            )
        })
        .collect()
}

/// Only pure scalar bodies or an exact *terminal* borrowed reduction
/// over a formal descriptor are lifted to an ordinary machine call.
/// Other providers (including fill/map_rows, whose source planner
/// treats them as collectives) must not bypass that planner.
pub(super) fn ordinary_body(
    t: &Term,
    ops: &HashMap<Name, arrays::ArrayOp>,
    params: &[Name],
    sig: &Signature,
) -> bool {
    let mut budget = MAX_NODES;
    let mut scope = ordinary_scope(params, sig);
    if sig.args.iter().all(|t| scalar(*t)) {
        return scalar_actual_type(t, &scope, &mut budget, 0) == Some(sig.result);
    }
    let Some(a) = application(t, ops) else {
        return false;
    };
    if a.op != Op::Reduce || a.types.len() != 2 {
        return false;
    }
    let Some(TermNode::Var { name }) = peel(a.args[0]).ok().map(|t| &*t.node) else {
        return false;
    };
    let Some(Scalar::NDArray(element, rank)) = scope.get(name).map(|r| r.ty) else {
        return false;
    };
    let element_ty = element.scalar();
    if sig.result != element_ty
        || ndarrays::nd_type(&[a.types[0].clone(), a.types[1].clone()]).ok()
            != Some(Scalar::NDArray(element, rank))
        || scalar_actual_type(a.args[2], &scope, &mut budget, 0) != Some(element_ty)
    {
        return false;
    }
    let mut body = a.args[1];
    for _ in 0..2 {
        let Some(TermNode::Abstraction {
            var_name,
            body: next,
        }) = peel(body).ok().map(|t| &*t.node)
        else {
            return false;
        };
        if scope.contains_key(var_name) || scalar_primitive(var_name) {
            return false;
        }
        scope.insert(
            var_name.clone(),
            Ref {
                name: var_name.clone(),
                slot: 0,
                ty: element_ty,
            },
        );
        body = next;
    }
    // A real callback may capture declared scalar formals, but never
    // reference outer caller SSA or an unrecognized provider.
    scalar_actual_type(body, &scope, &mut budget, 0) == Some(element_ty)
}

pub(super) fn ordinary_actual(
    t: &Term,
    expected: Scalar,
    params: &[Name],
    sig: &Signature,
) -> bool {
    let scope = ordinary_scope(params, sig);
    let mut budget = MAX_NODES;
    if matches!(expected, Scalar::NDArray(..)) {
        return matches!(peel(t).ok().map(|t| &*t.node), Some(TermNode::Var {name})
            if scope.get(name).is_some_and(|r| r.ty == expected));
    }
    scalar_actual_type(t, &scope, &mut budget, 0) == Some(expected)
}

/// Simultaneous substitution through the runtime term, retaining checked
/// concrete type instantiations and dropping eliminated refinement facts.
/// Checked linked names are globally distinct. Reject collisions in raw
/// core instead of capturing a caller variable or shadowing a formal.
fn instantiate(
    t: &Term,
    bindings: &HashMap<Name, Term>,
    counts: &mut HashMap<Name, usize>,
    caller: &HashMap<Name, Ref>,
    budget: &mut usize,
    depth: usize,
) -> Option<Term> {
    *budget = budget.checked_sub(1)?;
    if depth > MAX_DEPTH {
        return None;
    }
    let binder = |name: &Name| {
        !bindings.contains_key(name) && !caller.contains_key(name) && !scalar_primitive(name)
    };
    let mut go = |t: &Term| instantiate(t, bindings, counts, caller, budget, depth + 1);
    let node = match &*t.node {
        TermNode::Var { name } => {
            if let Some(value) = bindings.get(name) {
                *counts.entry(name.clone()).or_default() += 1;
                return Some(value.clone());
            }
            return Some(t.clone());
        }
        TermNode::Literal { .. } => return Some(t.clone()),
        TermNode::Application { fun, arg } => TermNode::Application {
            fun: go(fun)?,
            arg: go(arg)?,
        },
        TermNode::Abstraction { var_name, body } if binder(var_name) => TermNode::Abstraction {
            var_name: var_name.clone(),
            body: go(body)?,
        },
        TermNode::Let {
            var_name,
            var_value,
            body,
            multiplicity,
        } if binder(var_name) => TermNode::Let {
            var_name: var_name.clone(),
            var_value: go(var_value)?,
            body: go(body)?,
            multiplicity: *multiplicity,
        },
        TermNode::Rec {
            var_name,
            var_type,
            var_value,
            body,
            multiplicity,
            mutual_group_id,
            companions,
            decreasing_by,
        } if binder(var_name)
            && Scalar::of(var_type).is_ok_and(value_scalar)
            && matches!(multiplicity, Multiplicity::One | Multiplicity::Omega)
            && mutual_group_id.is_none()
            && companions.is_empty()
            && decreasing_by.is_empty() =>
        {
            TermNode::Rec {
                var_name: var_name.clone(),
                var_type: var_type.clone(),
                var_value: go(var_value)?,
                body: go(body)?,
                multiplicity: *multiplicity,
                mutual_group_id: None,
                companions: vec![],
                decreasing_by: vec![],
            }
        }
        TermNode::If {
            cond,
            then,
            otherwise,
        } => TermNode::If {
            cond: go(cond)?,
            then: go(then)?,
            otherwise: go(otherwise)?,
        },
        TermNode::TypeApplication { body, ty } => TermNode::TypeApplication {
            body: go(body)?,
            ty: ty.clone(),
        },
        TermNode::Annotation { expr, ty }
            if matches!(&*peel(expr).ok()?.node, TermNode::Abstraction { .. })
                && Signature::of(ty).is_ok() =>
        {
            // The anonymous callee's concrete function type is needed
            // after substituting caller values. Unlike a refinement fact,
            // this annotation records the flattened executable signature.
            TermNode::Annotation {
                expr: go(expr)?,
                ty: ty.clone(),
            }
        }
        TermNode::Annotation { expr: body, .. } | TermNode::RefinementApplication { body, .. } => {
            return go(body);
        }
        _ => return None,
    };
    Some(Term::new(node, t.loc.clone()))
}

/// The source keeps an owned array let when its value is borrowed
/// more than once. Start with the narrow, observable straight-line
/// pattern: one or more exact reduce borrows followed by one discard.
/// No other use, branch, callback capture, shadow, or second consume
/// is admissible. Single-use aliases follow the existing substitution.
fn borrow_then_discard(
    term: &Term,
    name: &Name,
    ops: &HashMap<Name, arrays::ArrayOp>,
    budget: &mut usize,
) -> Option<bool> {
    struct Uses {
        borrows: usize,
        discarded: bool,
    }
    fn visit(
        t: &Term,
        name: &Name,
        ops: &HashMap<Name, arrays::ArrayOp>,
        budget: &mut usize,
        uses: &mut Uses,
        depth: usize,
    ) -> Option<()> {
        *budget = budget.checked_sub(1)?;
        if depth > MAX_DEPTH {
            return None;
        }
        if let Some(a) = application(t, ops) {
            if matches!(&*peel(a.args[0]).ok()?.node, TermNode::Var { name: n } if n == name) {
                if uses.discarded {
                    return None;
                }
                match a.op {
                    Op::Reduce => uses.borrows += 1,
                    Op::Discard => uses.discarded = true,
                    _ => return None,
                }
            } else {
                visit(a.args[0], name, ops, budget, uses, depth + 1)?;
            }
            for arg in &a.args[1..] {
                visit(arg, name, ops, budget, uses, depth + 1)?;
            }
            return Some(());
        }
        let mut go = |child, uses: &mut Uses| visit(child, name, ops, budget, uses, depth + 1);
        match &*peel(t).ok()?.node {
            TermNode::Var { name: n } if n == name => return None,
            TermNode::Var { .. } | TermNode::Literal { .. } => (),
            TermNode::Application { fun, arg } => {
                go(fun, uses)?;
                go(arg, uses)?;
            }
            TermNode::Let {
                var_name,
                var_value,
                body,
                ..
            }
            | TermNode::Rec {
                var_name,
                var_value,
                body,
                ..
            } => {
                if var_name == name {
                    return None;
                }
                go(var_value, uses)?;
                go(body, uses)?;
            }
            TermNode::Abstraction { var_name, body } => {
                if var_name == name {
                    return None;
                }
                let before = (uses.borrows, uses.discarded);
                go(body, uses)?;
                if before != (uses.borrows, uses.discarded) {
                    return None;
                }
            }
            TermNode::If {
                cond,
                then,
                otherwise,
            } => {
                let before = (uses.borrows, uses.discarded);
                go(cond, uses)?;
                go(then, uses)?;
                go(otherwise, uses)?;
                if before != (uses.borrows, uses.discarded) {
                    return None;
                }
            }
            _ => return None,
        }
        Some(())
    }
    let mut uses = Uses {
        borrows: 0,
        discarded: false,
    };
    let valid = visit(term, name, ops, budget, &mut uses, 0).is_some();
    Some(valid && uses.borrows > 0 && uses.discarded)
}

/// A normalized expression tree contains exact checked collectives,
/// pure scalar/Unit results and retained lexical bindings. Single-use
/// owned array aliases are substituted; characterized shared borrows
/// remain explicit. Constructing the tree executes no stage.
struct ArrayExpr {
    term: Term,
    ty: Scalar,
}

struct Normalizer<'a> {
    ops: &'a HashMap<Name, arrays::ArrayOp>,
    params: &'a HashMap<Name, Ref>,
    definitions: &'a [Definition],
    locals: HashMap<Name, Definition>,
    value_locals: HashMap<Name, Ref>,
    stack: Vec<Name>,
    inlined: bool,
    aliases: HashMap<Name, Option<ArrayExpr>>,
    budget: usize,
}

impl Normalizer<'_> {
    fn local_scope(&self) -> HashMap<Name, Ref> {
        // Marker types are not runtime values. Array aliases and local
        // function values may only be consumed by explicit normalization.
        self.aliases
            .keys()
            .chain(self.locals.keys())
            .chain(
                self.value_locals
                    .iter()
                    .filter(|(_, r)| matches!(r.ty, Scalar::NDArray(..)))
                    .map(|(name, _)| name),
            )
            .map(|name| {
                (
                    name.clone(),
                    Ref {
                        name: name.clone(),
                        slot: 0,
                        ty: Scalar::Ptr,
                    },
                )
            })
            .collect()
    }

    fn scalar_scope(&self) -> HashMap<Name, Ref> {
        // Types only during normalization. The builder assigns real
        // scalar stage slots once, at the retained lexical binding.
        let mut scope = self.params.clone();
        scope.extend(
            self.value_locals
                .iter()
                .map(|(n, r)| (n.clone(), r.clone())),
        );
        scope
    }

    fn scalar_type(&mut self, t: &Term) -> Option<Scalar> {
        scalar_actual_type(t, &self.scalar_scope(), &mut self.budget, 0)
    }

    /// The source planner keeps shared scalar lets until host lowering.
    /// Never substitute a computed RHS directly into a callback: a
    /// separate typed scalar stage must return its declared width once.
    fn retained_binding(
        &mut self,
        original: &Term,
        value: ArrayExpr,
        depth: usize,
    ) -> Option<ArrayExpr> {
        let (name, body, multiplicity) = match &*peel(original).ok()?.node {
            TermNode::Let {
                var_name,
                body,
                multiplicity,
                ..
            }
            | TermNode::Rec {
                var_name,
                body,
                multiplicity,
                ..
            } => (var_name, body, *multiplicity),
            _ => return None,
        };
        if !matches!(multiplicity, Multiplicity::One | Multiplicity::Omega)
            || self.params.contains_key(name)
            || self.value_locals.contains_key(name)
            || self.aliases.contains_key(name)
            || self.locals.contains_key(name)
            || self.ops.contains_key(name)
            || self.definitions.iter().any(|d| d.name == *name)
            || scalar_primitive(name)
        {
            return None;
        }
        let ty = value.ty;
        self.value_locals.insert(
            name.clone(),
            Ref {
                name: name.clone(),
                slot: 0,
                ty,
            },
        );
        let result = self.normalize(body, depth + 1);
        self.value_locals.remove(name)?;
        let result = result?;
        self.inlined = true; // also permits a zero-launch literal/slot binding
        Some(ArrayExpr {
            ty: result.ty,
            term: Term::new(
                TermNode::Let {
                    var_name: name.clone(),
                    var_value: value.term,
                    body: result.term,
                    multiplicity,
                },
                original.loc.clone(),
            ),
        })
    }

    fn scalar_term(&mut self, t: &Term) -> Option<Term> {
        // Do not move an owned alias or a function value under a scalar
        // expression or callback. Only their supported application sites
        // may consume them.
        let scope = self.local_scope();
        let mut refs = vec![];
        used(t, &scope, &mut vec![], &mut refs, &mut self.budget, 0)?;
        refs.is_empty().then(|| t.clone())
    }

    /// The reference lowerer makes a checked typed Rec binding whose
    /// value is a flattened LLVMFunction. The array planner eliminates
    /// that function value and substitutes its exact applications. Retain
    /// a lexical definition for this bounded subset instead of adding
    /// a machine-call ABI or interpreting closures at run time.
    fn local_definition(&mut self, name: &Name, ty: &Type, value: &Term) -> Option<Definition> {
        if self.params.contains_key(name)
            || self.value_locals.contains_key(name)
            || self.aliases.contains_key(name)
            || self.locals.contains_key(name)
            || self.definitions.iter().any(|d| d.name == *name)
            || self.ops.contains_key(name)
            || scalar_primitive(name)
            || self.locals.len() >= MAX_STAGES
        {
            return None;
        }
        let sig = Signature::of(ty).ok()?;
        if !(matches!(sig.result, Scalar::NDArray(..)) || value_scalar(sig.result))
            || !sig
                .args
                .iter()
                .all(|t| scalar(*t) || matches!(t, Scalar::NDArray(..)))
            || !sig.args.iter().any(|t| matches!(t, Scalar::NDArray(..)))
        {
            return None;
        }
        let mut params = vec![];
        let mut body = value;
        while let TermNode::Abstraction {
            var_name,
            body: next,
        } = &*peel(body).ok()?.node
        {
            if params.len() >= MAX_ARGS
                || var_name == name
                || params.contains(var_name)
                || self.params.contains_key(var_name)
                || self.value_locals.contains_key(var_name)
                || self.aliases.contains_key(var_name)
                || self.locals.contains_key(var_name)
                || self.ops.contains_key(var_name)
                || scalar_primitive(var_name)
            {
                return None;
            }
            params.push(var_name.clone());
            body = next;
        }
        if params.len() != sig.args.len()
            || !contains_collective(body, self.ops, &mut self.budget, 0)?
        {
            return None;
        }
        // Capture only normalized caller scalar variables. Reject free
        // owned arrays, array aliases, self/other local function values
        // rather than duplicating captures or silently creating an
        // escaping/recursive closure. Linked operators/copy evidence
        // and ordinary selected scalar callback calls remain available
        // to the existing native emitter.
        let mut scope = self.local_scope();
        scope.extend(self.scalar_scope());
        scope.insert(
            name.clone(),
            Ref {
                name: name.clone(),
                slot: 0,
                ty: Scalar::Ptr,
            },
        );
        let mut captures = vec![];
        used(
            body,
            &scope,
            &mut params.clone(),
            &mut captures,
            &mut self.budget,
            0,
        )?;
        if captures.iter().any(|r| !scalar(r.ty)) {
            return None;
        }
        Some(Definition {
            name: name.clone(),
            sig,
            params,
            body: body.clone(),
            facts: vec![],
            result_fact: None,
        })
    }

    fn inline_helper(&mut self, t: &Term, depth: usize) -> Option<ArrayExpr> {
        let mut head = t;
        let mut args = vec![];
        // Peel to inspect the application spine, but retain the actual
        // target term (including its checked concrete annotation).
        while let TermNode::Application { fun, arg } = &*peel(head).ok()?.node {
            if args.len() >= MAX_ARGS {
                return None;
            }
            self.budget = self.budget.checked_sub(1)?;
            args.push(arg);
            head = fun;
        }
        let d = match &*peel(head).ok()?.node {
            TermNode::Var { name } => self
                .locals
                .get(name)
                .or_else(|| self.definitions.iter().find(|d| d.name == *name))?
                .clone(),
            TermNode::Abstraction { .. } => {
                let TermNode::Annotation { expr, ty } = &*head.node else {
                    return None;
                };
                // Source LLVMFunction.name is None for an inline lambda.
                // All anonymous callees share its recursion-stack identity;
                // do not treat nested anonymous expansion as a free pass.
                let name = Name::new("$aeon_anonymous_collective", -2);
                self.local_definition(&name, ty, expr)?
            }
            _ => return None,
        };
        let name = &d.name;
        if self.stack.contains(name)
            || self.params.contains_key(name)
            || self.value_locals.contains_key(name)
            || self.aliases.contains_key(name)
            || !(matches!(d.sig.result, Scalar::NDArray(..)) || value_scalar(d.sig.result))
            || d.params.len() != args.len()
            || !contains_collective(&d.body, self.ops, &mut self.budget, 0)?
        {
            return None;
        }
        // Exactly typed pure scalar expressions are substituted at
        // their use sites, neither narrowed by an ordinary call ABI
        // nor eagerly staged. The scheduler decides if the expression
        // belongs inside a callback or in a real scalar operand stage.
        // Source substitutes arguments before recursively normalizing
        // the expanded callee. Its active callee stack therefore also
        // covers inline actuals: f (f a) is rejected as recursive even
        // when a linear let f a followed by f of the normalized value
        // succeeds. Keep that observed distinction, not a guessed ABI.
        self.stack.push(name.clone());
        let result = (|| {
            args.reverse();
            let mut bindings = HashMap::new();
            for ((param, ty), arg) in d.params.iter().zip(&d.sig.args).zip(args) {
                let value = if matches!(ty, Scalar::NDArray(..)) {
                    let value = self.normalize(arg, depth + 1)?;
                    if value.ty != *ty {
                        return None;
                    }
                    value.term
                } else if scalar(*ty) {
                    let arg = self.scalar_term(arg)?;
                    if self.scalar_type(&arg)? != *ty {
                        return None;
                    }
                    peel(&arg).ok()?.clone()
                } else {
                    return None;
                };
                if bindings.insert(param.clone(), value).is_some() {
                    return None;
                }
            }
            let mut counts = HashMap::new();
            let mut caller = self.local_scope();
            caller.extend(self.scalar_scope());
            let body = instantiate(
                &d.body,
                &bindings,
                &mut counts,
                &caller,
                &mut self.budget,
                0,
            )?;
            if d.params
                .iter()
                .zip(&d.sig.args)
                .any(|(p, ty)| matches!(ty, Scalar::NDArray(..)) && counts.get(p) != Some(&1))
            {
                return None;
            }
            self.normalize(&body, depth + 1)
        })();
        self.stack.pop();
        let result = result?;
        if result.ty != d.sig.result {
            return None;
        }
        self.inlined = true;
        Some(result)
    }

    fn collective_call(&mut self, t: &Term, depth: usize) -> Option<bool> {
        self.budget = self.budget.checked_sub(1)?;
        if depth > MAX_DEPTH {
            return None;
        }
        if contains_collective(t, self.ops, &mut self.budget, 0) == Some(true) {
            return Some(true);
        }
        match &*peel(t).ok()?.node {
            TermNode::Application { fun, arg } => {
                let mut head = fun;
                let mut arity = 1;
                while let TermNode::Application { fun, .. } = &*peel(head).ok()?.node {
                    if arity >= MAX_ARGS {
                        return None;
                    }
                    arity += 1;
                    head = fun;
                }
                let candidate = match &*peel(head).ok()?.node {
                    TermNode::Var { name } => self
                        .locals
                        .get(name)
                        .or_else(|| self.definitions.iter().find(|d| d.name == *name))
                        .is_some_and(|d| {
                            d.sig.args.len() == arity
                                && contains_collective(&d.body, self.ops, &mut self.budget, 0)
                                    == Some(true)
                        }),
                    TermNode::Abstraction { .. } => {
                        if let TermNode::Annotation { expr, ty } = &*head.node {
                            Signature::of(ty).is_ok_and(|sig| sig.args.len() == arity) && {
                                let mut body = expr;
                                for _ in 0..arity {
                                    let TermNode::Abstraction { body: next, .. } =
                                        &*peel(body).ok()?.node
                                    else {
                                        return None;
                                    };
                                    body = next;
                                }
                                contains_collective(body, self.ops, &mut self.budget, 0)
                                    == Some(true)
                            }
                        } else {
                            false
                        }
                    }
                    _ => false,
                };
                if candidate {
                    Some(true)
                } else {
                    Some(
                        self.collective_call(fun, depth + 1)?
                            || self.collective_call(arg, depth + 1)?,
                    )
                }
            }
            TermNode::Let {
                var_value, body, ..
            } => Some(
                self.collective_call(var_value, depth + 1)?
                    || self.collective_call(body, depth + 1)?,
            ),
            TermNode::If {
                cond,
                then,
                otherwise,
            } => Some(
                self.collective_call(cond, depth + 1)?
                    || self.collective_call(then, depth + 1)?
                    || self.collective_call(otherwise, depth + 1)?,
            ),
            _ => Some(false),
        }
    }

    fn normalize(&mut self, t: &Term, depth: usize) -> Option<ArrayExpr> {
        self.budget = self.budget.checked_sub(1)?;
        if depth > MAX_DEPTH {
            return None;
        }
        if let Some(ty) = self.scalar_type(t) {
            return Some(ArrayExpr {
                term: self.scalar_term(t)?,
                ty,
            });
        }
        match &*peel(t).ok()?.node {
            TermNode::Literal {
                literal: CoreValue::Unit,
                ty,
            } if Scalar::of(ty).ok()? == Scalar::Unit => {
                return Some(ArrayExpr {
                    term: t.clone(),
                    ty: Scalar::Unit,
                });
            }
            TermNode::Var { name } => {
                if let Some(alias) = self.aliases.get_mut(name) {
                    return alias.take();
                }
                let param = self
                    .value_locals
                    .get(name)
                    .or_else(|| self.params.get(name))?;
                return (matches!(param.ty, Scalar::NDArray(..)) || param.ty == Scalar::Unit).then(
                    || ArrayExpr {
                        term: param.term(t),
                        ty: param.ty,
                    },
                );
            }
            TermNode::If {
                cond,
                then,
                otherwise,
            } => {
                // Source counts occurrences across both arms. Never
                // substitute a shared outer array binding into a branch
                // before its evaluation order has been characterized.
                if !self.aliases.is_empty()
                    || self
                        .value_locals
                        .values()
                        .any(|r| matches!(r.ty, Scalar::NDArray(..)))
                {
                    return None;
                }
                let cond = if self.collective_call(cond, 0) == Some(true) {
                    let value = self.normalize(cond, depth + 1)?;
                    if value.ty != Scalar::Bool {
                        return None;
                    }
                    value.term
                } else {
                    self.scalar_term(cond)?
                };
                let yes = self.normalize(then, depth + 1)?;
                let no = self.normalize(otherwise, depth + 1)?;
                if yes.ty != no.ty {
                    return None;
                }
                return Some(ArrayExpr {
                    ty: yes.ty,
                    term: Term::new(
                        TermNode::If {
                            cond,
                            then: yes.term,
                            otherwise: no.term,
                        },
                        t.loc.clone(),
                    ),
                });
            }
            TermNode::Rec {
                var_name,
                var_type,
                var_value,
                body,
                multiplicity,
                mutual_group_id,
                companions,
                ..
            } => {
                if !matches!(multiplicity, Multiplicity::One | Multiplicity::Omega)
                    || mutual_group_id.is_some()
                    || !companions.is_empty()
                {
                    return None;
                }
                if let Ok(ty) = Scalar::of(var_type)
                    && value_scalar(ty)
                {
                    let value = self.normalize(var_value, depth + 1)?;
                    if value.ty != ty {
                        return None;
                    }
                    return self.retained_binding(t, value, depth);
                }
                let definition = self.local_definition(var_name, var_type, var_value)?;
                self.locals.insert(var_name.clone(), definition);
                let result = self.normalize(body, depth + 1);
                // Even an unused supported function binding is removed
                // by the source planner. Do not retain a private entry
                // for the value itself. Lexical scope ends here.
                self.locals.remove(var_name)?;
                self.inlined = true;
                return result;
            }
            TermNode::Let {
                var_name,
                var_value,
                body,
                multiplicity,
            } => {
                let value = self.normalize(var_value, depth + 1)?;
                if value_scalar(value.ty) {
                    return self.retained_binding(t, value, depth);
                }
                if !matches!(value.ty, Scalar::NDArray(..))
                    || *multiplicity != Multiplicity::One
                    || self.params.contains_key(var_name)
                    || self.value_locals.contains_key(var_name)
                    || self.aliases.contains_key(var_name)
                    || self.locals.contains_key(var_name)
                {
                    return None;
                }
                if borrow_then_discard(body, var_name, self.ops, &mut self.budget)? {
                    return self.retained_binding(t, value, depth);
                }
                self.aliases.insert(var_name.clone(), Some(value));
                let result = self.normalize(body, depth + 1);
                // Unused or multiply used aliases are not eliminated.
                if self.aliases.remove(var_name)?.is_some() {
                    return None;
                }
                return result;
            }
            _ => (),
        }
        let Some(a) = application(t, self.ops) else {
            if let Some((head, args)) = primitive_parts(t, &mut self.budget) {
                let TermNode::Var { name } = &*head.node else {
                    return None;
                };
                if self.scalar_scope().contains_key(name) || self.local_scope().contains_key(name) {
                    return None;
                }
                let args = args
                    .into_iter()
                    .map(|arg| self.normalize(arg, depth + 1))
                    .collect::<Option<Vec<_>>>()?;
                let types = args.iter().map(|arg| arg.ty).collect::<Vec<_>>();
                return Some(ArrayExpr {
                    ty: primitive_result(name.pretty(), &types)?,
                    term: primitive_term(head, args.into_iter().map(|arg| arg.term).collect(), t),
                });
            }
            return self.inline_helper(t, depth);
        };
        let source = self.normalize(a.args[0], depth + 1)?;
        let (expected, output, rank_index) = match a.op {
            Op::Map => (3, 1, 2),
            Op::ZipWith => (4, 2, 3),
            _ => (2, 0, 1),
        };
        if a.types.len() != expected {
            return None;
        }
        let concrete = |at: usize| {
            ndarrays::nd_type(&[(*a.types[at]).clone(), (*a.types[rank_index]).clone()]).ok()
        };
        if concrete(0)? != source.ty {
            return None;
        }
        let Scalar::NDArray(element, rank) = source.ty else {
            return None;
        };
        let mut result = concrete(output)?;
        let mut args = vec![source.term];
        let mut remaining = 1;
        if matches!(a.op, Op::ZipWith) {
            let other = self.normalize(a.args[1], depth + 1)?;
            if concrete(1)? != other.ty {
                return None;
            }
            args.push(other.term);
            remaining += 1;
        }
        let callback = if matches!(a.op, Op::ReduceAxis | Op::ZipWith) {
            2
        } else {
            1
        };
        for (index, arg) in a.args.iter().enumerate().skip(remaining) {
            // Callback bodies are not stage operands. Collective axis/seed
            // expressions have not reached a checked source entry point;
            // keep their support separate instead of guessing that ABI.
            if index != callback
                && contains_collective(arg, self.ops, &mut self.budget, 0) == Some(true)
            {
                return None;
            }
            args.push(self.scalar_term(arg)?);
        }
        if a.op != Op::Discard
            && !matches!(
                &*peel(args.get(callback)?).ok()?.node,
                TermNode::Abstraction { .. }
            )
        {
            return None;
        }
        result = match a.op {
            Op::Reduce => element.scalar(),
            Op::Discard => Scalar::Unit,
            Op::Filter => Scalar::NDArray(element, 1),
            _ if matches!(result, Scalar::NDArray(_, r) if r == rank) => result,
            _ => return None,
        };
        // Preserve the checked type applications. Runtime copy evidence
        // is erased only after identifying the exact linked operation.
        let head = a.types.iter().fold(
            Term::new(
                TermNode::Var {
                    name: a.head.clone(),
                },
                t.loc.clone(),
            ),
            |body, ty| {
                Term::new(
                    TermNode::TypeApplication {
                        body,
                        ty: (*ty).clone(),
                    },
                    t.loc.clone(),
                )
            },
        );
        let term = args.into_iter().fold(head, |fun, arg| {
            Term::new(TermNode::Application { fun, arg }, t.loc.clone())
        });
        Some(ArrayExpr { term, ty: result })
    }
}

struct Builder<'a> {
    ops: &'a HashMap<Name, arrays::ArrayOp>,
    scope: HashMap<Name, Ref>,
    stages: Vec<Definition>,
    steps: Vec<Step>,
    slots: usize,
    branches: usize,
    public_index: usize,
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
        if refs.len() > MAX_ARGS || (producer.is_none() && refs.iter().any(|r| !value_scalar(r.ty)))
        {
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
            } else if matches!(op, Op::Reduce | Op::Discard) {
                // Direct borrowed reduction / discard stage, not a
                // destination-producing collective. Exactly one
                // descriptor, and a concrete scalar or Unit result.
                definition
                    .sig
                    .args
                    .iter()
                    .filter(|t| matches!(t, Scalar::NDArray(..)))
                    .count()
                    == 1
                    && (if op == Op::Discard {
                        result == Scalar::Unit
                    } else {
                        scalar(result)
                    })
            } else {
                ndarrays::PlanEntry::select(&definition, self.ops).is_some()
            };
            if !valid {
                return None;
            }
        }
        let reference = Ref {
            name,
            slot: self.slots,
            ty: result,
        };
        self.slots += 1;
        self.stages.push(definition);
        self.steps.push(Step::Launch {
            entry: n,
            inputs: refs.into_iter().map(|r| r.slot).collect(),
            output: reference.slot,
        });
        self.scope.insert(reference.name.clone(), reference.clone());
        Some(reference)
    }

    fn scalar_operand(&mut self, t: &Term, expected: Scalar, depth: usize) -> Option<Term> {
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
                let v = if contains_collective(t, self.ops, &mut self.budget, 0) == Some(true) {
                    self.lower(t, depth + 1)?
                } else {
                    self.allocate(t.clone(), expected, None)?
                };
                (v.ty == expected).then(|| v.term(t))
            }
        }
    }

    fn lower(&mut self, t: &Term, depth: usize) -> Option<Ref> {
        self.budget = self.budget.checked_sub(1)?;
        if depth > MAX_DEPTH {
            return None;
        }
        if !matches!(
            &*peel(t).ok()?.node,
            TermNode::Var { .. } | TermNode::Literal { .. }
        ) && let Some(ty) = scalar_actual_type(t, &self.scope, &mut self.budget, 0)
        {
            return self.allocate(t.clone(), ty, None);
        }
        match &*peel(t).ok()?.node {
            TermNode::Var { name } => return self.scope.get(name).cloned(),
            TermNode::Literal { literal, ty } => {
                let ty = Scalar::of(ty).ok()?;
                if !matches!(
                    (literal, ty),
                    (CoreValue::Unit, Scalar::Unit)
                        | (CoreValue::Bool(_), Scalar::Bool)
                        | (CoreValue::Int(_), Scalar::I32 | Scalar::I64)
                        | (CoreValue::Float(_), Scalar::F32 | Scalar::F64)
                ) {
                    return None;
                }
                let reference = Ref {
                    name: Name::new(
                        &format!(
                            "$aeon_const_{}_{slot}",
                            self.public_index,
                            slot = self.slots
                        ),
                        -2,
                    ),
                    slot: self.slots,
                    ty,
                };
                self.slots += 1;
                self.steps.push(Step::Constant {
                    output: reference.slot,
                    value: literal.clone(),
                });
                self.scope.insert(reference.name.clone(), reference.clone());
                return Some(reference);
            }
            TermNode::Let {
                var_name,
                var_value,
                body,
                ..
            } => {
                // Retained lexical bindings (shared scalar, Unit, or a
                // checked borrow-then-discard array) run RHS first.
                // Substitute the resolved value, not the old expression,
                // retaining sharing, ownership and return-width boundaries.
                if self.scope.contains_key(var_name) || scalar_primitive(var_name) {
                    return None;
                }
                let value = if let Some(ty) =
                    scalar_actual_type(var_value, &self.scope, &mut self.budget, 0)
                {
                    self.scalar_operand(var_value, ty, depth + 1)?
                } else {
                    self.lower(var_value, depth + 1)?.term(var_value)
                };
                let body = instantiate(
                    body,
                    &HashMap::from([(var_name.clone(), value)]),
                    &mut HashMap::new(),
                    &self.scope,
                    &mut self.budget,
                    0,
                )?;
                return self.lower(&body, depth + 1);
            }
            TermNode::If {
                cond,
                then,
                otherwise,
            } => {
                return self.branch(cond, then, otherwise, depth + 1);
            }
            _ => (),
        }
        if let Some((head, args)) = primitive_parts(t, &mut self.budget) {
            let TermNode::Var { name } = &*head.node else {
                return None;
            };
            if self.scope.contains_key(name) {
                return None;
            }
            let mut terms = vec![];
            let mut types = vec![];
            for arg in args {
                match &*peel(arg).ok()?.node {
                    TermNode::Literal { ty, .. } => {
                        types.push(Scalar::of(ty).ok()?);
                        terms.push(arg.clone());
                    }
                    _ => {
                        let value = self.lower(arg, depth + 1)?;
                        types.push(value.ty);
                        terms.push(value.term(arg));
                    }
                }
            }
            let ty = primitive_result(name.pretty(), &types)?;
            return self.allocate(primitive_term(head, terms, t), ty, None);
        }
        let (body, result, op) = self.stage_body(t, depth + 1)?;
        self.allocate(body, result, Some(op))
    }

    /// Compile both static arms, but represent them as isolated host
    /// step lists. Slots are allocated globally and never reused; a
    /// branch-local stage cannot be resolved from its sibling.
    fn branch(&mut self, cond: &Term, then: &Term, otherwise: &Term, depth: usize) -> Option<Ref> {
        if self.branches >= MAX_BRANCHES || depth > MAX_DEPTH {
            return None;
        }
        self.branches += 1;
        let condition_collective =
            contains_collective(cond, self.ops, &mut self.budget, 0) == Some(true);
        let operand = self.scalar_operand(cond, Scalar::Bool, depth + 1)?;
        let condition = match &*peel(&operand).ok()?.node {
            TermNode::Literal {
                literal: CoreValue::Bool(b),
                ..
            } => Condition::Literal(*b),
            TermNode::Var { name } => Condition::Slot(self.scope.get(name)?.slot),
            _ => return None,
        };
        let parent_steps = std::mem::take(&mut self.steps);
        let parent_scope = self.scope.clone();
        let before = self.stages.len();
        let yes_result = self.lower(then, depth + 1)?;
        let yes = std::mem::take(&mut self.steps);
        self.scope = parent_scope.clone();
        let no_result = self.lower(otherwise, depth + 1)?;
        let no = std::mem::replace(&mut self.steps, parent_steps);
        self.scope = parent_scope;
        // A noncollective array-valued conditional follows a different
        // source machine path. A collective condition also justifies
        // a host branch even when both arms resolve to existing values.
        if (!condition_collective && self.stages.len() == before)
            || yes_result.ty != no_result.ty
            || !(matches!(yes_result.ty, Scalar::NDArray(..)) || value_scalar(yes_result.ty))
        {
            return None;
        }
        let reference = Ref {
            name: Name::new(
                &format!("$aeon_join_{}_{slot}", self.public_index, slot = self.slots),
                -2,
            ),
            slot: self.slots,
            ty: yes_result.ty,
        };
        self.slots += 1;
        self.steps.push(Step::Branch {
            condition,
            yes,
            no,
            yes_result: yes_result.slot,
            no_result: no_result.slot,
            output: reference.slot,
        });
        self.scope.insert(reference.name.clone(), reference.clone());
        Some(reference)
    }

    /// Build one actual machine stage. Follow only inline map-after-map
    /// or map-after-zip edges; other dependencies execute first as their
    /// own stages, in normalized operand order. The existing destination
    /// planner owns the fused callback widths and error/owner semantics.
    fn stage_body(&mut self, t: &Term, depth: usize) -> Option<(Term, Scalar, Op)> {
        self.budget = self.budget.checked_sub(1)?;
        if depth > MAX_DEPTH {
            return None;
        }
        let a = application(t, self.ops)?;
        let (expected_types, output_index, rank_index) = match a.op {
            Op::Map => (3, 1, 2),
            Op::ZipWith => (4, 2, 3),
            _ => (2, 0, 1),
        };
        if a.types.len() != expected_types {
            return None;
        }
        let concrete = |at: usize| {
            ndarrays::nd_type(&[(*a.types[at]).clone(), (*a.types[rank_index]).clone()]).ok()
        };
        let (source, source_ty) = if matches!(a.op, Op::Map)
            && application(a.args[0], self.ops)
                .is_some_and(|inner| matches!(inner.op, Op::Map | Op::ZipWith))
        {
            let (body, result, _) = self.stage_body(a.args[0], depth + 1)?;
            (body, result)
        } else {
            let source = self.lower(a.args[0], depth + 1)?;
            (source.term(t), source.ty)
        };
        if concrete(0)? != source_ty {
            return None;
        }
        let Scalar::NDArray(element, rank) = source_ty else {
            return None;
        };
        let mut result = concrete(output_index)?;
        let mut args = vec![source];
        let callback_index = if matches!(a.op, Op::ZipWith) {
            let rhs = self.lower(a.args[1], depth + 1)?;
            if concrete(1)? != rhs.ty {
                return None;
            }
            args.push(rhs.term(t));
            2
        } else if matches!(a.op, Op::ReduceAxis) {
            args.push(self.scalar_operand(a.args[1], Scalar::I32, depth + 1)?);
            2
        } else {
            1
        };
        if a.op != Op::Discard {
            let callback = *a.args.get(callback_index)?;
            if !matches!(&*peel(callback).ok()?.node, TermNode::Abstraction { .. }) {
                return None;
            }
            if a.op == Op::Reduce {
                let mut captures = vec![];
                used(
                    callback,
                    &self.scope,
                    &mut vec![],
                    &mut captures,
                    &mut self.budget,
                    0,
                )?;
                if captures.iter().any(|r| !scalar(r.ty)) {
                    return None;
                }
            }
            args.push(callback.clone());
        }
        if matches!(a.op, Op::Scan(_) | Op::ReduceAxis | Op::Reduce) {
            args.push(self.scalar_operand(
                a.args[a.args.len() - 1],
                element.scalar(),
                depth + 1,
            )?);
        }
        result = match a.op {
            Op::Reduce => element.scalar(),
            Op::Discard => Scalar::Unit,
            Op::Filter => Scalar::NDArray(element, 1),
            _ if matches!(result, Scalar::NDArray(_, r) if r == rank) => result,
            _ => return None,
        };
        let body = args.into_iter().fold(
            Term::new(
                TermNode::Var {
                    name: a.head.clone(),
                },
                t.loc.clone(),
            ),
            |fun, arg| Term::new(TermNode::Application { fun, arg }, t.loc.clone()),
        );
        Some((body, result, a.op))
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
        let mut budget = MAX_NODES;
        if (!matches!(d.sig.result, Scalar::NDArray(..))
            && (!value_scalar(d.sig.result)
                || (contains_collective(&d.body, ops, &mut budget, 0) != Some(true)
                    && !d.sig.args.iter().any(|t| matches!(t, Scalar::NDArray(..))))))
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
                        },
                    )
                })
                .collect(),
            stages: vec![],
            steps: vec![],
            slots: d.params.len(),
            branches: 0,
            public_index: index,
            budget: MAX_NODES,
        };
        let mut normalizer = Normalizer {
            ops,
            params: &builder.scope,
            definitions: defs,
            locals: HashMap::new(),
            value_locals: HashMap::new(),
            stack: vec![d.name.clone()],
            inlined: false,
            aliases: HashMap::new(),
            budget: MAX_NODES,
        };
        let Some(normalized) = normalizer.normalize(&d.body, 0) else {
            continue;
        };
        if normalized.ty != d.sig.result {
            continue;
        }
        if value_scalar(d.sig.result) {
            // The Python planner tests the normalized body, not the
            // unexpanded call/closure. A direct terminal reduction
            // remains on the existing ordinary entry ABI, even if a
            // helper would otherwise eliminate to a single reduction.
            let mut work = MAX_NODES;
            if contains_collective(&normalized.term, ops, &mut work, 0) != Some(true) {
                continue;
            }
            if let Some(a) = application(&normalized.term, ops)
                && a.op == Op::Reduce
                && !a
                    .args
                    .iter()
                    .any(|arg| contains_collective(arg, ops, &mut work, 0) == Some(true))
            {
                continue;
            }
        }
        let inlined = normalizer.inlined;
        let Some(result) = builder.lower(&normalized.term, 0) else {
            continue;
        };
        if result.ty != d.sig.result
            || builder.stages.is_empty()
            || (builder.stages.len() < 2 && builder.branches == 0 && !inlined)
        {
            continue;
        }
        if out.definitions.len() + builder.stages.len() - 1 > MAX_MACHINE_ENTRIES {
            return Err("LLVM CPU private stage limit".into());
        }
        let mut entries = vec![];
        for (i, definition) in builder.stages.into_iter().enumerate() {
            let entry = if i == 0 {
                out.definitions[index] = definition;
                index
            } else {
                let n = out.definitions.len();
                out.definitions.push(definition);
                n
            };
            out.private.insert(entry);
            entries.push(entry);
        }
        let mut steps = builder.steps;
        for step in &mut steps {
            step.resolve_entries(&entries)
                .ok_or("LLVM CPU invalid stage index")?;
        }
        out.schedules.insert(
            index,
            Schedule {
                signature: d.sig.clone(),
                steps,
                result: result.slot,
                slots: builder.slots,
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
    fn scalar_reduction_and_discard_preserve_launches_and_owner_publication() {
        let map = Name::new("NDArray_map", 1);
        let filter = Name::new("NDArray_filter", 2);
        let reduce = Name::new("NDArray_reduce", 3);
        let discard = Name::new("NDArray_discard", 4);
        let a = Name::new("a", 5);
        let b = Name::new("b", 6);
        let x = Name::new("x", 7);
        let acc = Name::new("acc", 8);
        let n = Name::new("n", 9);
        let unused = Name::new("ignored", 10);
        let bias = Name::new("bias", 11);
        let ty = Scalar::NDArray(ndarrays::Element::Int, 1);
        let ops = HashMap::from([
            (map.clone(), arrays::ArrayOp::ND(Op::Map)),
            (filter.clone(), arrays::ArrayOp::ND(Op::Filter)),
            (reduce.clone(), arrays::ArrayOp::ND(Op::Reduce)),
            (discard.clone(), arrays::ArrayOp::ND(Op::Discard)),
        ]);
        let mapped = operation(
            &map,
            &["Int", "Int", "Rank1"],
            vec![var(&a), lambda(&x, bin("+", var(&x), var(&bias)))],
        );
        let reduce_body = |src| {
            operation(
                &reduce,
                &["Int", "Rank1"],
                vec![
                    src,
                    lambda(&acc, lambda(&x, bin("+", var(&acc), var(&x)))),
                    int(0),
                ],
            )
        };
        let discard_body = |src| operation(&discard, &["Int", "Rank1"], vec![src]);
        let binding = |name: &Name, rhs, body, multiplicity| {
            term(TermNode::Let {
                var_name: name.clone(),
                var_value: rhs,
                body,
                multiplicity,
            })
        };
        let shared = |src| {
            binding(
                &b,
                src,
                binding(
                    &n,
                    reduce_body(var(&b)),
                    binding(&unused, discard_body(var(&b)), var(&n), Multiplicity::Omega),
                    Multiplicity::Omega,
                ),
                Multiplicity::One,
            )
        };
        let filtered = operation(
            &filter,
            &["Int", "Rank1"],
            vec![mapped.clone(), lambda(&x, bin(">", var(&x), int(5)))],
        );
        let args = vec![(a.clone(), ty), (bias.clone(), Scalar::I32)];
        let defs = [
            definition(
                "shared",
                12,
                args.clone(),
                Scalar::I32,
                shared(mapped.clone()),
            ),
            definition("filtered", 13, args.clone(), Scalar::I32, shared(filtered)),
            definition(
                "terminal",
                14,
                args.clone(),
                Scalar::Unit,
                discard_body(mapped.clone()),
            ),
            definition(
                "literal",
                15,
                args.clone(),
                Scalar::I32,
                binding(
                    &unused,
                    discard_body(mapped.clone()),
                    int(42),
                    Multiplicity::Omega,
                ),
            ),
            definition(
                "nested",
                16,
                args.clone(),
                Scalar::I32,
                reduce_body(mapped.clone()),
            ),
        ];
        let expanded = expand(&defs, &ops).unwrap();
        assert_eq!(expanded.schedules[&0].steps.len(), 3);
        assert_eq!(expanded.schedules[&1].steps.len(), 4);
        assert_eq!(expanded.schedules[&2].steps.len(), 2);
        assert!(matches!(
            &expanded.schedules[&3].steps[..],
            [
                Step::Launch { .. },
                Step::Launch { .. },
                Step::Constant { .. }
            ]
        ));
        assert_eq!(expanded.schedules[&4].steps.len(), 2);
        let program = match CpuProgram::compile(&defs, &ops) {
            Ok(p) => p,
            Err(e)
                if std::env::var_os("AEON_REQUIRE_LLVM").is_none()
                    && e.contains("shared library not found") =>
            {
                return;
            }
            Err(e) => panic!("actual scalar reduction schedule: {e}"),
        };
        let cases = [
            (0, 7, Some(38), vec![8, 9, 10, 11], 3, 1),
            (1, 3, Some(13), vec![6, 7], 4, 3),
            (2, 3, None, vec![4, 5, 6, 7], 2, 1),
            (3, 3, Some(42), vec![4, 5, 6, 7], 2, 1),
            (4, 3, Some(22), vec![4, 5, 6, 7], 2, 1),
        ];
        for (i, n, expected, data, launches, version) in cases {
            let host = Rc::new(RuntimeValue::ManagedArray(ManagedArray::new(
                [1, 2, 3, 4].into_iter().map(value).collect(),
            )));
            let arr = NDArray::from_host(host.clone(), vec![4]).unwrap();
            let calls = program.calls();
            let result = program.invoke(i, &[arr.clone(), value(n)]).unwrap();
            if let Some(expected) = expected {
                assert!(matches!(&*result, RuntimeValue::Int(n) if *n == BigInt::from(expected)));
            } else {
                assert!(matches!(&*result, RuntimeValue::Unit));
            }
            assert_eq!(cells(&arr), data);
            let RuntimeValue::NDArray(array) = &*arr else {
                panic!()
            };
            assert_eq!(array.machine_shape().unwrap(), vec![data.len() as u64]);
            let RuntimeValue::ManagedArray(h) = &*host else {
                panic!()
            };
            assert_eq!(h.version(), version);
            assert_eq!(program.calls(), calls + launches);
        }
        // Do not turn a raw use-after-discard or duplicated owned map
        // into a shared lexical array binding.
        let invalid = definition(
            "invalid",
            17,
            args,
            Scalar::I32,
            binding(
                &b,
                mapped,
                binding(
                    &unused,
                    discard_body(var(&b)),
                    reduce_body(var(&b)),
                    Multiplicity::Omega,
                ),
                Multiplicity::One,
            ),
        );
        assert!(expand(&[invalid], &ops).unwrap().schedules.is_empty());
    }

    #[test]
    fn nested_collective_scalar_stages_keep_width_and_selected_branch() {
        let map = Name::new("NDArray_map", 1);
        let reduce = Name::new("NDArray_reduce", 2);
        let a = Name::new("a", 3);
        let bias = Name::new("bias", 4);
        let x = Name::new("x", 5);
        let acc = Name::new("acc", 6);
        let ty = Scalar::NDArray(ndarrays::Element::Int, 1);
        let ops = HashMap::from([
            (map.clone(), arrays::ArrayOp::ND(Op::Map)),
            (reduce.clone(), arrays::ArrayOp::ND(Op::Reduce)),
        ]);
        let reduction = operation(
            &reduce,
            &["Int", "Rank1"],
            vec![
                operation(
                    &map,
                    &["Int", "Int", "Rank1"],
                    vec![var(&a), lambda(&x, bin("+", var(&x), int(3)))],
                ),
                lambda(&acc, lambda(&x, bin("+", var(&acc), var(&x)))),
                int(0),
            ],
        );
        let args = vec![(a.clone(), ty), (bias.clone(), Scalar::I32)];
        let defs = [
            definition(
                "mixed_width",
                7,
                args.clone(),
                Scalar::I32,
                bin(
                    "+",
                    bin("/", bin("+", var(&bias), int(1)), int(2)),
                    reduction.clone(),
                ),
            ),
            definition(
                "conditional",
                8,
                args.clone(),
                Scalar::I32,
                term(TermNode::If {
                    cond: bin(">", reduction.clone(), var(&bias)),
                    then: int(2147483648),
                    otherwise: int(7),
                }),
            ),
            definition(
                "nested_branch",
                9,
                args,
                Scalar::I32,
                bin(
                    "*",
                    term(TermNode::If {
                        cond: bin(">", reduction, var(&bias)),
                        then: bin("+", var(&bias), int(1)),
                        otherwise: bin("-", var(&bias), int(1)),
                    }),
                    int(2),
                ),
            ),
        ];
        let expanded = expand(&defs, &ops).unwrap();
        assert_eq!(expanded.schedules[&0].steps.len(), 4);
        assert!(matches!(
            &expanded.schedules[&1].steps[..],
            [
                Step::Launch { .. },
                Step::Launch { .. },
                Step::Launch { .. },
                Step::Branch { .. }
            ]
        ));
        let program = match CpuProgram::compile(&defs, &ops) {
            Ok(p) => p,
            Err(e)
                if std::env::var_os("AEON_REQUIRE_LLVM").is_none()
                    && e.contains("shared library not found") =>
            {
                return;
            }
            Err(e) => panic!("actual scalar composition schedule: {e}"),
        };
        for (i, offset, expected, launches) in [
            (0, 2147483647, 1073741846, 4),
            (1, 7, 2147483648i64, 3),
            (1, 99, 7, 3),
            (2, 7, 16, 5),
            (2, 99, 196, 5),
        ] {
            let host = Rc::new(RuntimeValue::ManagedArray(ManagedArray::new(
                [1, 2, 3, 4].into_iter().map(value).collect(),
            )));
            let arr = NDArray::from_host(host.clone(), vec![4]).unwrap();
            let calls = program.calls();
            let result = program.invoke(i, &[arr.clone(), value(offset)]).unwrap();
            assert!(matches!(&*result, RuntimeValue::Int(n) if *n == BigInt::from(expected)));
            assert_eq!(calls + launches, program.calls());
            assert_eq!(cells(&arr), vec![4, 5, 6, 7]);
            let RuntimeValue::ManagedArray(h) = &*host else {
                panic!()
            };
            assert_eq!(h.version(), 1);
        }
    }

    #[test]
    fn scalar_collective_operands_preserve_order_on_machine_failure() {
        let map = Name::new("NDArray_map", 1);
        let reduce = Name::new("NDArray_reduce", 2);
        let axis = Name::new("NDArray_reduce_axis", 3);
        let a = Name::new("a", 4);
        let b = Name::new("b", 5);
        let dim = Name::new("dim", 6);
        let x = Name::new("x", 7);
        let acc = Name::new("acc", 8);
        let ty = Scalar::NDArray(ndarrays::Element::Int, 1);
        let ops = HashMap::from([
            (map.clone(), arrays::ArrayOp::ND(Op::Map)),
            (reduce.clone(), arrays::ArrayOp::ND(Op::Reduce)),
            (axis.clone(), arrays::ArrayOp::ND(Op::ReduceAxis)),
        ]);
        let callback = lambda(&acc, lambda(&x, bin("+", var(&acc), var(&x))));
        let reduction = |src| {
            operation(
                &reduce,
                &["Int", "Rank1"],
                vec![src, callback.clone(), int(0)],
            )
        };
        let left = reduction(operation(
            &map,
            &["Int", "Int", "Rank1"],
            vec![var(&a), lambda(&x, bin("+", var(&x), int(3)))],
        ));
        let right = reduction(operation(
            &axis,
            &["Int", "Rank1"],
            vec![var(&b), var(&dim), callback.clone(), int(0)],
        ));
        let args = vec![(a.clone(), ty), (b.clone(), ty), (dim, Scalar::I32)];
        let defs = [
            definition(
                "left_first",
                9,
                args.clone(),
                Scalar::I32,
                bin("+", left.clone(), right.clone()),
            ),
            definition("right_first", 10, args, Scalar::I32, bin("+", right, left)),
        ];
        let program = match CpuProgram::compile(&defs, &ops) {
            Ok(p) => p,
            Err(e)
                if std::env::var_os("AEON_REQUIRE_LLVM").is_none()
                    && e.contains("shared library not found") =>
            {
                return;
            }
            Err(e) => panic!("actual scalar composition schedule: {e}"),
        };
        for (i, launches, expected) in [(0, 2, vec![4, 5, 6, 7]), (1, 0, vec![1, 2, 3, 4])] {
            let array = |values: &[i64]| {
                NDArray::from_host(
                    Rc::new(RuntimeValue::ManagedArray(ManagedArray::new(
                        values.iter().copied().map(value).collect(),
                    ))),
                    vec![values.len() as u64],
                )
                .unwrap()
            };
            let a = array(&[1, 2, 3, 4]);
            let b = array(&[5, 6]);
            let before = program.calls();
            assert!(
                program
                    .invoke(i, &[a.clone(), b.clone(), value(1)])
                    .is_err()
            );
            assert_eq!(program.calls(), before + launches);
            assert_eq!(cells(&a), expected);
            assert_eq!(cells(&b), vec![5, 6]);
        }
    }

    #[test]
    fn typed_anonymous_and_scalar_helpers_use_real_owner_aware_stages() {
        let map = Name::new("NDArray_map", 1);
        let reduce = Name::new("NDArray_reduce", 2);
        let discard = Name::new("NDArray_discard", 3);
        let a = Name::new("a", 4);
        let arr = Name::new("arr", 5);
        let bias = Name::new("bias", 6);
        let x = Name::new("x", 7);
        let acc = Name::new("acc", 8);
        let helper = Name::new("helper", 9);
        let ty = Scalar::NDArray(ndarrays::Element::Int, 1);
        let array_type = Type::new(
            TypeNode::Constructor {
                name: Name::new("NDArray", 0),
                args: vec![Type::builtin("Int"), Type::builtin("Rank1")],
                refinements: vec![],
            },
            default_location(),
        );
        let function_type = |result| {
            Type::new(
                TypeNode::Abstraction {
                    var_name: arr.clone(),
                    var_type: array_type.clone(),
                    result,
                    multiplicity: Multiplicity::One,
                },
                default_location(),
            )
        };
        let ops = HashMap::from([
            (map.clone(), arrays::ArrayOp::ND(Op::Map)),
            (reduce.clone(), arrays::ArrayOp::ND(Op::Reduce)),
            (discard.clone(), arrays::ArrayOp::ND(Op::Discard)),
        ]);
        let map_body = operation(
            &map,
            &["Int", "Int", "Rank1"],
            vec![var(&arr), lambda(&x, bin("+", var(&x), var(&bias)))],
        );
        let folded = operation(
            &reduce,
            &["Int", "Rank1"],
            vec![
                map_body.clone(),
                lambda(&acc, lambda(&x, bin("+", var(&acc), var(&x)))),
                int(0),
            ],
        );
        let void_body = operation(&discard, &["Int", "Rank1"], vec![map_body.clone()]);
        let annotate = |body, result| {
            term(TermNode::Annotation {
                expr: lambda(&arr, body),
                ty: function_type(result),
            })
        };
        let rec = |body, result, continuation| {
            term(TermNode::Rec {
                var_name: helper.clone(),
                var_type: function_type(result),
                var_value: lambda(&arr, body),
                body: continuation,
                multiplicity: Multiplicity::Omega,
                decreasing_by: vec![],
                mutual_group_id: None,
                companions: vec![],
            })
        };
        let args = vec![(a.clone(), ty), (bias.clone(), Scalar::I32)];
        let defs = [
            definition(
                "fused",
                10,
                args.clone(),
                ty,
                operation(
                    &map,
                    &["Int", "Int", "Rank1"],
                    vec![
                        app(annotate(map_body.clone(), array_type.clone()), var(&a)),
                        lambda(&x, bin("*", var(&x), int(2))),
                    ],
                ),
            ),
            definition(
                "anon_scalar",
                11,
                args.clone(),
                Scalar::I32,
                app(annotate(folded.clone(), Type::builtin("Int")), var(&a)),
            ),
            definition(
                "local_scalar",
                12,
                args.clone(),
                Scalar::I32,
                rec(
                    folded.clone(),
                    Type::builtin("Int"),
                    bin("+", app(var(&helper), var(&a)), var(&bias)),
                ),
            ),
            definition(
                "local_unit",
                13,
                args.clone(),
                Scalar::Unit,
                rec(
                    void_body.clone(),
                    Type::builtin("Unit"),
                    app(var(&helper), var(&a)),
                ),
            ),
            definition(
                "anon_unit",
                14,
                args.clone(),
                Scalar::Unit,
                app(annotate(void_body, Type::builtin("Unit")), var(&a)),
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
            Err(e) => panic!("typed collective function: {e}"),
        };
        for (i, expected, launches) in [
            (0, None, 1),
            (1, Some(38), 2),
            (2, Some(45), 3),
            (3, None, 2),
            (4, None, 2),
        ] {
            let host = Rc::new(RuntimeValue::ManagedArray(ManagedArray::new(
                [1, 2, 3, 4].into_iter().map(value).collect(),
            )));
            let arr = NDArray::from_host(host.clone(), vec![4]).unwrap();
            let before = program.calls();
            let actual = program.invoke(i, &[arr.clone(), value(7)]).unwrap();
            if i == 0 {
                assert!(Rc::ptr_eq(&arr, &actual));
                assert_eq!(cells(&arr), vec![16, 18, 20, 22]);
            } else {
                if let Some(expected) = expected {
                    assert!(
                        matches!(&*actual, RuntimeValue::Int(n) if *n == BigInt::from(expected))
                    );
                } else {
                    assert!(matches!(&*actual, RuntimeValue::Unit));
                }
                assert_eq!(cells(&arr), vec![8, 9, 10, 11]);
            }
            assert_eq!(program.calls(), before + launches);
            let RuntimeValue::ManagedArray(h) = &*host else {
                panic!()
            };
            assert_eq!(h.version(), 1);
        }
        // Never guess a signature, accept an incorrectly typed callee,
        // or duplicate an owned captured array across the closure boundary.
        for (result, body) in [
            (Scalar::I32, app(lambda(&arr, folded.clone()), var(&a))),
            (
                Scalar::Bool,
                app(annotate(folded.clone(), Type::builtin("Bool")), var(&a)),
            ),
            (
                ty,
                app(
                    annotate(
                        operation(
                            &map,
                            &["Int", "Int", "Rank1"],
                            vec![var(&a), lambda(&x, var(&x))],
                        ),
                        array_type.clone(),
                    ),
                    var(&a),
                ),
            ),
            (
                ty,
                app(
                    annotate(map_body.clone(), array_type.clone()),
                    app(annotate(map_body.clone(), array_type.clone()), var(&a)),
                ),
            ),
        ] {
            let invalid = definition("invalid", 15, args.clone(), result, body);
            assert!(expand(&[invalid], &ops).unwrap().schedules.is_empty());
        }

        // A terminal direct reduction (even through an anonymous
        // scalar callee) does not trigger a source host plan. Do not
        // silently substitute an ordinary machine call's ABI.
        let direct = operation(
            &reduce,
            &["Int", "Rank1"],
            vec![
                var(&arr),
                lambda(&acc, lambda(&x, bin("+", var(&acc), var(&x)))),
                int(0),
            ],
        );
        let direct = definition(
            "direct",
            16,
            args,
            Scalar::I32,
            app(annotate(direct, Type::builtin("Int")), var(&a)),
        );
        assert!(expand(&[direct], &ops).unwrap().schedules.is_empty());
    }

    #[test]
    fn scalar_result_invalid_axis_preserves_preceding_machine_stage() {
        let map = Name::new("NDArray_map", 1);
        let axis = Name::new("NDArray_reduce_axis", 2);
        let reduce = Name::new("NDArray_reduce", 3);
        let a = Name::new("a", 4);
        let dim = Name::new("dim", 5);
        let x = Name::new("x", 6);
        let y = Name::new("y", 7);
        let ty = Scalar::NDArray(ndarrays::Element::Int, 2);
        let ops = HashMap::from([
            (map.clone(), arrays::ArrayOp::ND(Op::Map)),
            (axis.clone(), arrays::ArrayOp::ND(Op::ReduceAxis)),
            (reduce.clone(), arrays::ArrayOp::ND(Op::Reduce)),
        ]);
        let mapped = operation(
            &map,
            &["Int", "Int", "Rank2"],
            vec![var(&a), lambda(&x, bin("+", var(&x), int(3)))],
        );
        let combine = lambda(&x, lambda(&y, bin("+", var(&x), var(&y))));
        let reduced = operation(
            &axis,
            &["Int", "Rank2"],
            vec![mapped, bin("+", var(&dim), int(1)), combine.clone(), int(0)],
        );
        let body = operation(&reduce, &["Int", "Rank2"], vec![reduced, combine, int(0)]);
        let d = definition(
            "scalar_invalid_axis",
            8,
            vec![(a, ty), (dim, Scalar::I32)],
            Scalar::I32,
            body,
        );
        let program = match CpuProgram::compile(&[d], &ops) {
            Ok(p) => p,
            Err(e)
                if std::env::var_os("AEON_REQUIRE_LLVM").is_none()
                    && e.contains("shared library not found") =>
            {
                return;
            }
            Err(e) => panic!("actual scalar invalid axis schedule: {e}"),
        };
        let host = Rc::new(RuntimeValue::ManagedArray(ManagedArray::new(
            [1, 2, 3, 4, 5, 6].into_iter().map(value).collect(),
        )));
        let arr = NDArray::from_host(host.clone(), vec![2, 3]).unwrap();
        let calls = program.calls();
        assert_eq!(
            program.invoke(0, &[arr.clone(), value(1)]).unwrap_err(),
            RuntimeError::Index
        );
        assert_eq!(program.calls(), calls + 2);
        assert_eq!(cells(&arr), vec![4, 5, 6, 7, 8, 9]);
        let RuntimeValue::ManagedArray(host) = &*host else {
            panic!()
        };
        assert_eq!(host.version(), 1);
    }

    #[test]
    fn shared_scalar_let_stages_once_before_branch_and_narrows_width() {
        let map = Name::new("NDArray_map", 1);
        let a = Name::new("a", 3);
        let x = Name::new("x", 5);
        let bias = Name::new("bias", 6);
        let seed = Name::new("seed", 7);
        let gate = Name::new("gate", 8);
        let ty = Scalar::NDArray(ndarrays::Element::Int, 1);
        let ops = HashMap::from([(map.clone(), arrays::ArrayOp::ND(Op::Map))]);
        let mapped = |callback| operation(&map, &["Int", "Int", "Rank1"], vec![var(&a), callback]);
        let let_seed = |rhs, body| {
            term(TermNode::Let {
                var_name: seed.clone(),
                var_value: rhs,
                body,
                multiplicity: Multiplicity::Omega,
            })
        };
        let rhs = bin("+", var(&bias), int(1));
        let callback = lambda(&x, bin("+", var(&x), bin("/", var(&seed), int(2))));
        let computed = let_seed(rhs.clone(), mapped(callback.clone()));
        let typed = term(TermNode::Rec {
            var_name: seed.clone(),
            var_type: Type::builtin("Int"),
            var_value: rhs.clone(),
            body: mapped(callback.clone()),
            decreasing_by: vec![],
            multiplicity: Multiplicity::Omega,
            mutual_group_id: None,
            companions: vec![],
        });
        let unused = let_seed(rhs.clone(), mapped(lambda(&x, bin("+", var(&x), int(3)))));
        let literal = let_seed(int(6), mapped(callback.clone()));
        let alias = let_seed(var(&bias), mapped(callback.clone()));
        let outer = let_seed(
            rhs.clone(),
            term(TermNode::If {
                cond: var(&gate),
                then: mapped(callback.clone()),
                otherwise: var(&a),
            }),
        );
        let inner = term(TermNode::If {
            cond: var(&gate),
            then: let_seed(rhs, mapped(callback)),
            otherwise: var(&a),
        });
        let args = vec![
            (a.clone(), ty),
            (bias.clone(), Scalar::I32),
            (gate.clone(), Scalar::Bool),
        ];
        let defs = [
            definition("computed", 10, args.clone(), ty, computed),
            definition("typed", 11, args.clone(), ty, typed),
            definition("unused", 12, args.clone(), ty, unused),
            definition("literal", 13, args.clone(), ty, literal),
            definition("alias", 14, args.clone(), ty, alias),
            definition("outer", 15, args.clone(), ty, outer),
            definition("inner", 16, args.clone(), ty, inner),
        ];
        let expanded = expand(&defs, &ops).unwrap();
        assert_eq!(expanded.schedules[&0].steps.len(), 2);
        assert_eq!(expanded.schedules[&1].steps.len(), 2);
        assert_eq!(expanded.schedules[&2].steps.len(), 2);
        assert_eq!(expanded.schedules[&3].steps.len(), 1);
        assert_eq!(expanded.schedules[&4].steps.len(), 1);
        assert!(matches!(&expanded.schedules[&5].steps[..],
            [Step::Launch { .. }, Step::Branch { yes, no, .. }] if yes.len()==1 && no.is_empty()));
        assert!(matches!(&expanded.schedules[&6].steps[..],
            [Step::Branch { yes, no, .. }] if yes.len()==2 && no.is_empty()));
        let program = match CpuProgram::compile(&defs, &ops) {
            Ok(p) => p,
            Err(e)
                if std::env::var_os("AEON_REQUIRE_LLVM").is_none()
                    && e.contains("shared library not found") =>
            {
                return;
            }
            Err(e) => panic!("actual shared scalar let: {e}"),
        };
        let wide = vec![-1073741823, -1073741822, -1073741821, -1073741820];
        let cases = [
            (0, i64::from(i32::MAX), true, wide.clone(), 2, 1),
            (1, i64::from(i32::MAX), true, wide.clone(), 2, 1),
            (2, 7, true, vec![4, 5, 6, 7], 2, 1),
            (3, 7, true, vec![4, 5, 6, 7], 1, 1),
            (4, 6, true, vec![4, 5, 6, 7], 1, 1),
            (5, i64::from(i32::MAX), true, wide.clone(), 2, 1),
            (5, 7, false, vec![1, 2, 3, 4], 1, 0),
            (6, i64::from(i32::MAX), true, wide, 2, 1),
            (6, 7, false, vec![1, 2, 3, 4], 0, 0),
        ];
        for (i, n, choose, expected, launches, version) in cases {
            let host = Rc::new(RuntimeValue::ManagedArray(ManagedArray::new(
                [1, 2, 3, 4].into_iter().map(value).collect(),
            )));
            let a_value = NDArray::from_host(host.clone(), vec![4]).unwrap();
            let calls = program.calls();
            let result = program
                .invoke(
                    i,
                    &[
                        a_value.clone(),
                        value(n),
                        Rc::new(RuntimeValue::Bool(choose)),
                    ],
                )
                .unwrap();
            assert!(Rc::ptr_eq(&a_value, &result));
            assert_eq!(cells(&a_value), expected);
            assert_eq!(program.calls(), calls + launches);
            let RuntimeValue::ManagedArray(host) = &*host else {
                panic!()
            };
            assert_eq!(host.version(), version);
        }
        let wrong = term(TermNode::Rec {
            var_name: seed,
            var_type: Type::builtin("Bool"),
            var_value: int(3),
            body: mapped(lambda(&x, var(&x))),
            decreasing_by: vec![],
            multiplicity: Multiplicity::Omega,
            mutual_group_id: None,
            companions: vec![],
        });
        let invalid = definition("wrong_scalar_type", 17, args, ty, wrong);
        assert!(
            expand(std::slice::from_ref(&invalid), &ops)
                .unwrap()
                .schedules
                .is_empty()
        );
    }

    #[test]
    fn shared_scalar_axis_let_keeps_preceding_stage_publication_on_failure() {
        let map = Name::new("NDArray_map", 1);
        let axis = Name::new("NDArray_reduce_axis", 2);
        let a = Name::new("a", 3);
        let x = Name::new("x", 5);
        let y = Name::new("y", 6);
        let dim = Name::new("dim", 7);
        let seed = Name::new("seed", 8);
        let ty = Scalar::NDArray(ndarrays::Element::Int, 2);
        let ops = HashMap::from([
            (map.clone(), arrays::ArrayOp::ND(Op::Map)),
            (axis.clone(), arrays::ArrayOp::ND(Op::ReduceAxis)),
        ]);
        let mapped = operation(
            &map,
            &["Int", "Int", "Rank2"],
            vec![var(&a), lambda(&x, bin("+", var(&x), int(3)))],
        );
        let reduced = operation(
            &axis,
            &["Int", "Rank2"],
            vec![
                mapped,
                var(&seed),
                lambda(&x, lambda(&y, bin("+", var(&x), var(&y)))),
                int(1),
            ],
        );
        let body = term(TermNode::Let {
            var_name: seed,
            var_value: bin("+", var(&dim), int(1)),
            body: reduced,
            multiplicity: Multiplicity::Omega,
        });
        let d = definition(
            "shared_axis",
            9,
            vec![(a, ty), (dim, Scalar::I32)],
            ty,
            body,
        );
        let program = match CpuProgram::compile(&[d], &ops) {
            Ok(p) => p,
            Err(e)
                if std::env::var_os("AEON_REQUIRE_LLVM").is_none()
                    && e.contains("shared library not found") =>
            {
                return;
            }
            Err(e) => panic!("shared axis let: {e}"),
        };
        let host = Rc::new(RuntimeValue::ManagedArray(ManagedArray::new(
            [1, 2, 3, 4, 5, 6].into_iter().map(value).collect(),
        )));
        let a_value = NDArray::from_host(host.clone(), vec![2, 3]).unwrap();
        let calls = program.calls();
        assert_eq!(
            program.invoke(0, &[a_value.clone(), value(1)]).unwrap_err(),
            RuntimeError::Index
        );
        assert_eq!(program.calls(), calls + 2); // scalar let then map, no invalid axis launch
        assert_eq!(cells(&a_value), vec![4, 5, 6, 7, 8, 9]);
        let RuntimeValue::ManagedArray(host) = &*host else {
            panic!()
        };
        assert_eq!(host.version(), 1);
    }

    #[test]
    fn typed_local_collective_binding_preserves_capture_fusion_and_scope() {
        let map = Name::new("NDArray_map", 1);
        let a = Name::new("a", 3);
        let arr = Name::new("arr", 4);
        let x = Name::new("x", 5);
        let bias = Name::new("bias", 6);
        let helper = Name::new("helper", 7);
        let shadow = Name::new("helper", 8);
        let local_array = Name::new("tmp", 9);
        let ty = Scalar::NDArray(ndarrays::Element::Int, 1);
        let array_type = Type::new(
            TypeNode::Constructor {
                name: Name::new("NDArray", 0),
                args: vec![Type::builtin("Int"), Type::builtin("Rank1")],
                refinements: vec![],
            },
            default_location(),
        );
        let function_type = Type::new(
            TypeNode::Abstraction {
                var_name: arr.clone(),
                var_type: array_type.clone(),
                result: array_type,
                multiplicity: Multiplicity::One,
            },
            default_location(),
        );
        let ops = HashMap::from([(map.clone(), arrays::ArrayOp::ND(Op::Map))]);
        let mapped =
            |source, callback| operation(&map, &["Int", "Int", "Rank1"], vec![source, callback]);
        let captured = lambda(
            &arr,
            mapped(var(&arr), lambda(&x, bin("+", var(&x), var(&bias)))),
        );
        let doubled = lambda(
            &arr,
            mapped(var(&arr), lambda(&x, bin("*", var(&x), int(2)))),
        );
        let rec = |name: &Name, value: Term, body: Term| {
            term(TermNode::Rec {
                var_name: name.clone(),
                var_type: function_type.clone(),
                var_value: value,
                body,
                decreasing_by: vec![],
                multiplicity: Multiplicity::Omega,
                mutual_group_id: None,
                companions: vec![],
            })
        };
        let fused = rec(
            &helper,
            captured.clone(),
            mapped(
                app(var(&helper), var(&a)),
                lambda(&x, bin("*", var(&x), int(2))),
            ),
        );
        let unused = rec(
            &helper,
            captured.clone(),
            mapped(var(&a), lambda(&x, bin("*", var(&x), int(2)))),
        );
        let shadowed = rec(
            &helper,
            captured.clone(),
            term(TermNode::Let {
                var_name: local_array.clone(),
                var_value: app(var(&helper), var(&a)),
                body: rec(&shadow, doubled, app(var(&shadow), var(&local_array))),
                multiplicity: Multiplicity::One,
            }),
        );
        let bindings = vec![(a.clone(), ty), (bias.clone(), Scalar::I32)];
        let defs = [
            definition("fused", 10, bindings.clone(), ty, fused),
            definition("unused", 11, bindings.clone(), ty, unused),
            definition("shadowed", 12, bindings.clone(), ty, shadowed),
        ];
        let expanded = expand(&defs, &ops).unwrap();
        for i in 0..3 {
            assert_eq!(expanded.schedules[&i].steps.len(), 1);
        }
        let program = match CpuProgram::compile(&defs, &ops) {
            Ok(p) => p,
            Err(e)
                if std::env::var_os("AEON_REQUIRE_LLVM").is_none()
                    && e.contains("shared library not found") =>
            {
                return;
            }
            Err(e) => panic!("local collective function: {e}"),
        };
        for (i, expected) in [
            (0, vec![8, 10, 12, 14]),
            (1, vec![2, 4, 6, 8]),
            (2, vec![8, 10, 12, 14]),
        ] {
            let host = Rc::new(RuntimeValue::ManagedArray(ManagedArray::new(
                [1, 2, 3, 4].into_iter().map(value).collect(),
            )));
            let a_value = NDArray::from_host(host.clone(), vec![4]).unwrap();
            let calls = program.calls();
            let result = program.invoke(i, &[a_value.clone(), value(3)]).unwrap();
            assert!(Rc::ptr_eq(&a_value, &result));
            assert_eq!(cells(&a_value), expected);
            assert_eq!(program.calls(), calls + 1);
            let RuntimeValue::ManagedArray(host) = &*host else {
                panic!()
            };
            assert_eq!(host.version(), 1);
        }

        // Source treats a nested direct same-helper call as recursive,
        // unlike a linear let that was normalized first.
        let nested = rec(
            &helper,
            captured.clone(),
            app(var(&helper), app(var(&helper), var(&a))),
        );
        let invalid = definition("nested", 13, bindings.clone(), ty, nested);
        assert!(
            expand(std::slice::from_ref(&invalid), &ops)
                .unwrap()
                .schedules
                .is_empty()
        );
        assert!(CpuProgram::compile(&[invalid], &ops).is_err());
        let capture_owned = rec(
            &helper,
            lambda(&arr, mapped(var(&a), lambda(&x, var(&x)))),
            app(var(&helper), var(&a)),
        );
        let invalid = definition("capture_owned", 14, bindings.clone(), ty, capture_owned);
        assert!(expand(&[invalid], &ops).unwrap().schedules.is_empty());
        let escaped = rec(&helper, captured.clone(), var(&helper));
        let invalid = definition("escaped", 15, bindings.clone(), ty, escaped);
        assert!(expand(&[invalid], &ops).unwrap().schedules.is_empty());
        let wrong_name = rec(
            &helper,
            captured,
            app(var(&Name::new("helper", 999)), var(&a)),
        );
        let invalid = definition("wrong_name", 16, bindings.clone(), ty, wrong_name);
        assert!(expand(&[invalid], &ops).unwrap().schedules.is_empty());
        let recursive = rec(
            &helper,
            lambda(
                &arr,
                mapped(app(var(&helper), var(&arr)), lambda(&x, var(&x))),
            ),
            app(var(&helper), var(&a)),
        );
        let invalid = definition("recursive", 17, bindings, ty, recursive);
        assert!(expand(&[invalid], &ops).unwrap().schedules.is_empty());
    }

    #[test]
    fn computed_axis_helper_actual_validates_after_scalar_launch() {
        let axis = Name::new("NDArray_reduce_axis", 1);
        let a = Name::new("a", 3);
        let b = Name::new("a", 4);
        let x = Name::new("x", 5);
        let y = Name::new("y", 6);
        let dim = Name::new("dim", 7);
        let actual = Name::new("dim", 8);
        let ty = Scalar::NDArray(ndarrays::Element::Int, 2);
        let ops = HashMap::from([(axis.clone(), arrays::ArrayOp::ND(Op::ReduceAxis))]);
        let helper = definition(
            "axis_helper",
            9,
            vec![(b.clone(), ty), (dim.clone(), Scalar::I32)],
            ty,
            operation(
                &axis,
                &["Int", "Rank2"],
                vec![
                    var(&b),
                    var(&dim),
                    lambda(&x, lambda(&y, bin("+", var(&x), var(&y)))),
                    int(1),
                ],
            ),
        );
        let caller = definition(
            "axis_caller",
            10,
            vec![(a.clone(), ty), (actual.clone(), Scalar::I32)],
            ty,
            app(
                app(var(&helper.name), var(&a)),
                bin("+", var(&actual), int(1)),
            ),
        );
        let defs = [helper, caller];
        let expanded = expand(&defs, &ops).unwrap();
        assert_eq!(expanded.schedules[&1].steps.len(), 2);
        let program = match CpuProgram::compile(&defs, &ops) {
            Ok(p) => p,
            Err(e)
                if std::env::var_os("AEON_REQUIRE_LLVM").is_none()
                    && e.contains("shared library not found") =>
            {
                return;
            }
            Err(e) => panic!("computed axis helper: {e}"),
        };
        let host = Rc::new(RuntimeValue::ManagedArray(ManagedArray::new(
            [1, 2, 3, 4, 5, 6].into_iter().map(value).collect(),
        )));
        let a_value = NDArray::from_host(host.clone(), vec![2, 3]).unwrap();
        let calls = program.calls();
        assert_eq!(
            program.invoke(1, &[a_value.clone(), value(1)]).unwrap_err(),
            RuntimeError::Index
        );
        assert_eq!(program.calls(), calls + 1);
        assert_eq!(cells(&a_value), vec![1, 2, 3, 4, 5, 6]);
        let RuntimeValue::ManagedArray(host) = &*host else {
            panic!()
        };
        assert_eq!(host.version(), 0);
        let calls = program.calls();
        let result = program.invoke(1, &[a_value.clone(), value(0)]).unwrap();
        assert!(!Rc::ptr_eq(&a_value, &result));
        assert_eq!(cells(&result), vec![7, 16]);
        assert_eq!(program.calls(), calls + 2);
        assert_eq!(host.version(), 0);
        let RuntimeValue::NDArray(result) = &*result else {
            panic!()
        };
        assert_eq!(result.machine_shape().unwrap(), vec![2, 1]);
    }

    #[test]
    fn computed_helper_actual_keeps_contextual_width_and_stage_count() {
        let map = Name::new("NDArray_map", 1);
        let scan = Name::new("NDArray_scan", 2);
        let a = Name::new("a", 3);
        let b = Name::new("a", 4);
        let x = Name::new("x", 5);
        let y = Name::new("y", 6);
        let bias = Name::new("bias", 7);
        let actual = Name::new("bias", 8);
        let ty = Scalar::NDArray(ndarrays::Element::Int, 1);
        let ops = HashMap::from([
            (map.clone(), arrays::ArrayOp::ND(Op::Map)),
            (scan.clone(), arrays::ArrayOp::ND(Op::Scan(false))),
        ]);
        let helper = definition(
            "helper",
            9,
            vec![(b.clone(), ty), (bias.clone(), Scalar::I32)],
            ty,
            operation(
                &map,
                &["Int", "Int", "Rank1"],
                vec![
                    var(&b),
                    lambda(&x, bin("+", var(&x), bin("/", var(&bias), int(2)))),
                ],
            ),
        );
        let computed = bin("+", var(&actual), int(1));
        let caller = definition(
            "caller",
            10,
            vec![(a.clone(), ty), (actual.clone(), Scalar::I32)],
            ty,
            app(app(var(&helper.name), var(&a)), computed.clone()),
        );
        let seed_helper = definition(
            "seed_helper",
            11,
            vec![(b.clone(), ty), (bias.clone(), Scalar::I32)],
            ty,
            operation(
                &scan,
                &["Int", "Rank1"],
                vec![
                    var(&b),
                    lambda(&x, lambda(&y, bin("+", var(&x), var(&y)))),
                    var(&bias),
                ],
            ),
        );
        let seed_caller = definition(
            "seed_caller",
            12,
            vec![(a.clone(), ty), (actual.clone(), Scalar::I32)],
            ty,
            app(app(var(&seed_helper.name), var(&a)), computed.clone()),
        );
        let defs = [helper.clone(), caller, seed_helper, seed_caller];
        let expanded = expand(&defs, &ops).unwrap();
        assert_eq!(expanded.schedules[&1].steps.len(), 1);
        assert_eq!(expanded.schedules[&3].steps.len(), 2);
        let program = match CpuProgram::compile(&defs, &ops) {
            Ok(p) => p,
            Err(e)
                if std::env::var_os("AEON_REQUIRE_LLVM").is_none()
                    && e.contains("shared library not found") =>
            {
                return;
            }
            Err(e) => panic!("computed actual: {e}"),
        };
        let host = Rc::new(RuntimeValue::ManagedArray(ManagedArray::new(
            [1, 2, 3, 4].into_iter().map(value).collect(),
        )));
        let a_value = NDArray::from_host(host.clone(), vec![4]).unwrap();
        let calls = program.calls();
        let result = program
            .invoke(1, &[a_value.clone(), value(i32::MAX.into())])
            .unwrap();
        assert!(Rc::ptr_eq(&a_value, &result));
        assert_eq!(
            cells(&a_value),
            vec![1073741825, 1073741826, 1073741827, 1073741828]
        );
        assert_eq!(program.calls(), calls + 1);
        let RuntimeValue::ManagedArray(host) = &*host else {
            panic!()
        };
        assert_eq!(host.version(), 1);
        let host = Rc::new(RuntimeValue::ManagedArray(ManagedArray::new(
            [1, 2, 3, 4].into_iter().map(value).collect(),
        )));
        let a_value = NDArray::from_host(host.clone(), vec![4]).unwrap();
        let calls = program.calls();
        let result = program.invoke(3, &[a_value.clone(), value(4)]).unwrap();
        assert!(Rc::ptr_eq(&a_value, &result));
        assert_eq!(cells(&a_value), vec![6, 8, 11, 15]);
        assert_eq!(program.calls(), calls + 2);
        let RuntimeValue::ManagedArray(host) = &*host else {
            panic!()
        };
        assert_eq!(host.version(), 1); // only scan publishes the owner

        let wrong = definition(
            "wrong",
            13,
            vec![(a.clone(), ty), (actual.clone(), Scalar::I32)],
            ty,
            app(
                app(var(&helper.name), var(&a)),
                bin(">", var(&actual), int(0)),
            ),
        );
        assert!(
            !expand(&[helper.clone(), wrong], &ops)
                .unwrap()
                .schedules
                .contains_key(&1)
        );
        let not_builtin = definition(
            "not_builtin",
            14,
            vec![(a.clone(), ty), (actual.clone(), Scalar::I32)],
            ty,
            app(
                app(var(&helper.name), var(&a)),
                app(app(var(&Name::new("+", 999)), var(&actual)), int(1)),
            ),
        );
        assert!(
            !expand(&[helper, not_builtin], &ops)
                .unwrap()
                .schedules
                .contains_key(&1)
        );
    }

    #[test]
    fn exact_collective_helper_inlines_into_taken_branch_and_fuses() {
        let map = Name::new("NDArray_map", 1);
        let scan = Name::new("NDArray_scan", 2);
        let a = Name::new("a", 3);
        let b = Name::new("a", 4);
        let x = Name::new("x", 5);
        let y = Name::new("y", 6);
        let bias = Name::new("bias", 7);
        let gate = Name::new("gate", 8);
        let ty = Scalar::NDArray(ndarrays::Element::Int, 1);
        let ops = HashMap::from([
            (map.clone(), arrays::ArrayOp::ND(Op::Map)),
            (scan.clone(), arrays::ArrayOp::ND(Op::Scan(false))),
        ]);
        let helper = definition(
            "helper",
            9,
            vec![(b.clone(), ty), (bias.clone(), Scalar::I32)],
            ty,
            operation(
                &map,
                &["Int", "Int", "Rank1"],
                vec![var(&b), lambda(&x, bin("+", var(&x), var(&bias)))],
            ),
        );
        let single = definition(
            "single",
            10,
            vec![(a.clone(), ty)],
            ty,
            app(app(var(&helper.name), var(&a)), int(3)),
        );
        let fused = operation(
            &map,
            &["Int", "Int", "Rank1"],
            vec![single.body.clone(), lambda(&y, bin("*", var(&y), int(2)))],
        );
        let conditional = definition(
            "conditional",
            11,
            vec![(a.clone(), ty), (gate.clone(), Scalar::Bool)],
            ty,
            operation(
                &scan,
                &["Int", "Rank1"],
                vec![
                    term(TermNode::If {
                        cond: var(&gate),
                        then: fused,
                        otherwise: var(&a),
                    }),
                    lambda(&x, lambda(&y, bin("+", var(&x), var(&y)))),
                    int(0),
                ],
            ),
        );
        let defs = [helper.clone(), single, conditional];
        let expanded = expand(&defs, &ops).unwrap();
        assert_eq!(expanded.schedules[&1].steps.len(), 1);
        assert!(matches!(&expanded.schedules[&2].steps[..],
            [Step::Branch { yes, no, .. }, Step::Launch { .. }] if yes.len() == 1 && no.is_empty()));
        let program = match CpuProgram::compile(&defs, &ops) {
            Ok(p) => p,
            Err(e)
                if std::env::var_os("AEON_REQUIRE_LLVM").is_none()
                    && e.contains("shared library not found") =>
            {
                return;
            }
            Err(e) => panic!("actual helper schedule: {e}"),
        };
        for choose in [true, false] {
            let host = Rc::new(RuntimeValue::ManagedArray(ManagedArray::new(
                [1, 2, 3, 4].into_iter().map(value).collect(),
            )));
            let a = NDArray::from_host(host.clone(), vec![4]).unwrap();
            let calls = program.calls();
            let result = program
                .invoke(2, &[a.clone(), Rc::new(RuntimeValue::Bool(choose))])
                .unwrap();
            assert!(Rc::ptr_eq(&a, &result));
            let (expected, launches) = if choose {
                (vec![8, 18, 30, 44], 2)
            } else {
                (vec![1, 3, 6, 10], 1)
            };
            assert_eq!(cells(&a), expected);
            assert_eq!(program.calls(), calls + launches);
            let RuntimeValue::ManagedArray(host) = &*host else {
                panic!()
            };
            assert_eq!(host.version(), launches as u64);
        }
        let a_value = NDArray::from_host(
            Rc::new(RuntimeValue::ManagedArray(ManagedArray::new(vec![
                value(2);
                4
            ]))),
            vec![4],
        )
        .unwrap();
        let calls = program.calls();
        assert!(Rc::ptr_eq(
            &program.invoke(1, std::slice::from_ref(&a_value)).unwrap(),
            &a_value
        ));
        assert_eq!(cells(&a_value), vec![5; 4]);
        assert_eq!(program.calls(), calls + 1);

        // A same-spelling unselected identity, a partially applied
        // helper and recursive collective body are never scheduled.
        let wrong = definition(
            "wrong",
            12,
            vec![(a.clone(), ty)],
            ty,
            app(app(var(&Name::new("helper", 999)), var(&a)), int(3)),
        );
        assert!(
            !expand(&[helper.clone(), wrong], &ops)
                .unwrap()
                .schedules
                .contains_key(&1)
        );
        let partial = definition(
            "partial",
            13,
            vec![(a.clone(), ty)],
            ty,
            app(var(&helper.name), var(&a)),
        );
        assert!(
            !expand(&[helper.clone(), partial], &ops)
                .unwrap()
                .schedules
                .contains_key(&1)
        );
        let mut recursive = helper.clone();
        recursive.body = operation(
            &map,
            &["Int", "Int", "Rank1"],
            vec![
                app(app(var(&helper.name), var(&b)), var(&bias)),
                lambda(&x, var(&x)),
            ],
        );
        assert!(
            expand(std::slice::from_ref(&recursive), &ops)
                .unwrap()
                .schedules
                .is_empty()
        );
        assert!(CpuProgram::compile(&[recursive], &ops).is_err());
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
    fn fused_stage_inside_pipeline_executes_once() {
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
            vec![var(&a), lambda(&x, bin("+", var(&x), int(1)))],
        );
        let second = operation(
            &map,
            &["Int", "Int", "Rank1"],
            vec![first, lambda(&x, bin("*", var(&x), int(2)))],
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
        let expanded = expand(std::slice::from_ref(&d), &ops).unwrap();
        assert_eq!(expanded.schedules[&0].steps.len(), 2);
        let program = match CpuProgram::compile(&[d], &ops) {
            Ok(p) => p,
            Err(e)
                if std::env::var_os("AEON_REQUIRE_LLVM").is_none()
                    && e.contains("shared library not found") =>
            {
                return;
            }
            Err(e) => panic!("fused schedule: {e}"),
        };
        let host = Rc::new(RuntimeValue::ManagedArray(ManagedArray::new(
            [1, 2, 3, 4].into_iter().map(value).collect(),
        )));
        let a = NDArray::from_host(host.clone(), vec![4]).unwrap();
        let calls = program.calls();
        let result = program.invoke(0, std::slice::from_ref(&a)).unwrap();
        assert!(Rc::ptr_eq(&a, &result));
        assert_eq!(cells(&a), vec![4, 10, 18, 28]);
        assert_eq!(program.calls(), calls + 2);
        let RuntimeValue::ManagedArray(host) = &*host else {
            panic!()
        };
        assert_eq!(host.version(), 2);
    }
    #[test]
    fn independent_let_chains_execute_in_operand_order() {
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
        let d = definition(
            "independent",
            9,
            vec![(a.clone(), ty), (b.clone(), ty)],
            ty,
            body,
        );
        let expanded = expand(std::slice::from_ref(&d), &ops).unwrap();
        let steps = &expanded.schedules[&0].steps;
        assert_eq!(steps.len(), 3);
        for (step, expected) in steps.iter().zip([vec![1], vec![0], vec![2, 3]]) {
            let Step::Launch { inputs, .. } = step else {
                panic!("expected launch")
            };
            assert_eq!(inputs, &expected);
        }
        let program = match CpuProgram::compile(&[d], &ops) {
            Ok(p) => p,
            Err(e)
                if std::env::var_os("AEON_REQUIRE_LLVM").is_none()
                    && e.contains("shared library not found") =>
            {
                return;
            }
            Err(e) => panic!("independent schedule: {e}"),
        };
        let a = NDArray::from_host(
            Rc::new(RuntimeValue::ManagedArray(ManagedArray::new(vec![
                value(2);
                3
            ]))),
            vec![3],
        )
        .unwrap();
        let b = NDArray::from_host(
            Rc::new(RuntimeValue::ManagedArray(ManagedArray::new(vec![
                value(3);
                3
            ]))),
            vec![3],
        )
        .unwrap();
        let calls = program.calls();
        let result = program.invoke(0, &[a.clone(), b.clone()]).unwrap();
        assert!(Rc::ptr_eq(&result, &b));
        assert_eq!(program.calls(), calls + 3);
        assert_eq!(cells(&a), vec![3, 5, 7]);
        assert_eq!(cells(&b), vec![7, 12, 17]);
        // A shape failure occurs after both successfully published stages.
        let a = NDArray::from_host(
            Rc::new(RuntimeValue::ManagedArray(ManagedArray::new(vec![
                value(2);
                3
            ]))),
            vec![3],
        )
        .unwrap();
        let b = NDArray::from_host(
            Rc::new(RuntimeValue::ManagedArray(ManagedArray::new(vec![
                value(3);
                2
            ]))),
            vec![2],
        )
        .unwrap();
        let calls = program.calls();
        assert!(program.invoke(0, &[a.clone(), b.clone()]).is_err());
        assert_eq!(program.calls(), calls + 2);
        assert_eq!(cells(&a), vec![3, 5, 7]);
        assert_eq!(cells(&b), vec![4, 7]);
    }
    #[test]
    fn normalized_dependency_failure_precedes_unrelated_lexical_let() {
        let map = Name::new("NDArray_map", 1);
        let axis = Name::new("NDArray_reduce_axis", 2);
        let zip = Name::new("NDArray_zipWith", 3);
        let a = Name::new("a", 4);
        let b = Name::new("b", 5);
        let left = Name::new("left", 6);
        let right = Name::new("right", 7);
        let x = Name::new("x", 8);
        let y = Name::new("y", 9);
        let dim = Name::new("dim", 10);
        let ty = Scalar::NDArray(ndarrays::Element::Int, 1);
        let ops = HashMap::from([
            (map.clone(), arrays::ArrayOp::ND(Op::Map)),
            (axis.clone(), arrays::ArrayOp::ND(Op::ReduceAxis)),
            (zip.clone(), arrays::ArrayOp::ND(Op::ZipWith)),
        ]);
        let callback = lambda(&x, lambda(&y, bin("+", var(&x), var(&y))));
        let body = term(TermNode::Let {
            var_name: left.clone(),
            var_value: operation(
                &map,
                &["Int", "Int", "Rank1"],
                vec![var(&a), lambda(&x, bin("+", var(&x), int(10)))],
            ),
            multiplicity: Multiplicity::One,
            body: term(TermNode::Let {
                var_name: right.clone(),
                var_value: operation(
                    &axis,
                    &["Int", "Rank1"],
                    vec![var(&b), var(&dim), callback.clone(), int(1)],
                ),
                multiplicity: Multiplicity::One,
                body: operation(
                    &zip,
                    &["Int", "Int", "Int", "Rank1"],
                    vec![var(&right), var(&left), callback],
                ),
            }),
        });
        let d = definition(
            "dependency_failure",
            11,
            vec![(a, ty), (b, ty), (dim, Scalar::I32)],
            ty,
            body,
        );
        let program = match CpuProgram::compile(&[d], &ops) {
            Ok(p) => p,
            Err(e)
                if std::env::var_os("AEON_REQUIRE_LLVM").is_none()
                    && e.contains("shared library not found") =>
            {
                return;
            }
            Err(e) => panic!("dependency failure schedule: {e}"),
        };
        let a = NDArray::from_host(
            Rc::new(RuntimeValue::ManagedArray(ManagedArray::new(vec![
                value(2);
                3
            ]))),
            vec![3],
        )
        .unwrap();
        let b = NDArray::from_host(
            Rc::new(RuntimeValue::ManagedArray(ManagedArray::new(vec![
                value(3);
                3
            ]))),
            vec![3],
        )
        .unwrap();
        let calls = program.calls();
        assert_eq!(
            program
                .invoke(0, &[a.clone(), b.clone(), value(1)])
                .unwrap_err(),
            RuntimeError::Index
        );
        assert_eq!(program.calls(), calls);
        assert_eq!(cells(&a), vec![2; 3]);
        assert_eq!(cells(&b), vec![3; 3]);
    }

    #[test]
    fn conditional_schedule_runs_only_selected_arm_and_join() {
        let map = Name::new("NDArray_map", 1);
        let scan = Name::new("NDArray_scan", 2);
        let axis = Name::new("NDArray_reduce_axis", 3);
        let a = Name::new("a", 4);
        let dim = Name::new("dim", 5);
        let choose = Name::new("choose", 6);
        let x = Name::new("x", 7);
        let y = Name::new("y", 8);
        let ty = Scalar::NDArray(ndarrays::Element::Int, 2);
        let ops = HashMap::from([
            (map.clone(), arrays::ArrayOp::ND(Op::Map)),
            (scan.clone(), arrays::ArrayOp::ND(Op::Scan(false))),
            (axis.clone(), arrays::ArrayOp::ND(Op::ReduceAxis)),
        ]);
        let plus = lambda(&x, lambda(&y, bin("+", var(&x), var(&y))));
        let mapped = operation(
            &map,
            &["Int", "Int", "Rank2"],
            vec![var(&a), lambda(&x, bin("+", var(&x), int(1)))],
        );
        let fused = operation(
            &map,
            &["Int", "Int", "Rank2"],
            vec![mapped, lambda(&x, bin("*", var(&x), int(2)))],
        );
        let reduced = operation(
            &axis,
            &["Int", "Rank2"],
            vec![var(&a), var(&dim), plus.clone(), int(1)],
        );
        let branch = term(TermNode::If {
            cond: var(&choose),
            then: fused,
            otherwise: reduced,
        });
        let body = operation(&scan, &["Int", "Rank2"], vec![branch, plus, int(0)]);
        let d = definition(
            "conditional_pipeline",
            20,
            vec![(a, ty), (dim, Scalar::I32), (choose, Scalar::Bool)],
            ty,
            body,
        );
        let program = match CpuProgram::compile(&[d], &ops) {
            Ok(p) => p,
            Err(e)
                if std::env::var_os("AEON_REQUIRE_LLVM").is_none()
                    && e.contains("shared library not found") =>
            {
                return;
            }
            Err(e) => panic!("conditional schedule: {e}"),
        };
        let schedule = &program.schedules[&0];
        assert_eq!(schedule.steps.len(), 2);
        let Step::Branch {
            yes,
            no,
            condition: Condition::Slot(2),
            ..
        } = &schedule.steps[0]
        else {
            panic!("expected conditional")
        };
        assert_eq!(yes.len(), 1);
        assert_eq!(no.len(), 1);
        let bool_value = |b| Rc::new(RuntimeValue::Bool(b));
        let input = || {
            let host = Rc::new(RuntimeValue::ManagedArray(ManagedArray::new(
                [1, 2, 3, 4, 5, 6].into_iter().map(value).collect(),
            )));
            let a = NDArray::from_host(host.clone(), vec![2, 3]).unwrap();
            (a, host)
        };
        let (a, host) = input();
        let calls = program.calls();
        let result = program
            .invoke(0, &[a.clone(), value(99), bool_value(true)])
            .unwrap();
        assert!(Rc::ptr_eq(&a, &result));
        assert_eq!(program.calls(), calls + 2);
        assert_eq!(cells(&a), vec![4, 10, 18, 28, 40, 54]);
        let RuntimeValue::ManagedArray(host) = &*host else {
            panic!()
        };
        assert_eq!(host.version(), 2);
        let (a, _) = input();
        let calls = program.calls();
        assert_eq!(
            program
                .invoke(0, &[a.clone(), value(99), bool_value(false)])
                .unwrap_err(),
            RuntimeError::Index
        );
        assert_eq!(program.calls(), calls);
        assert_eq!(cells(&a), vec![1, 2, 3, 4, 5, 6]);
        let calls = program.calls();
        let result = program
            .invoke(0, &[a.clone(), value(1), bool_value(false)])
            .unwrap();
        assert!(!Rc::ptr_eq(&a, &result));
        assert_eq!(program.calls(), calls + 2);
        assert_eq!(cells(&a), vec![1, 2, 3, 4, 5, 6]);
        assert_eq!(cells(&result), vec![7, 23]);
        let RuntimeValue::NDArray(r) = &*result else {
            panic!()
        };
        assert_eq!(r.machine_shape().unwrap(), vec![2, 1]);
    }

    #[test]
    fn branch_literal_and_computed_condition_with_identity_arm() {
        let map = Name::new("NDArray_map", 1);
        let a = Name::new("a", 2);
        let choose = Name::new("choose", 3);
        let x = Name::new("x", 4);
        let ty = Scalar::NDArray(ndarrays::Element::Int, 1);
        let ops = HashMap::from([(map.clone(), arrays::ArrayOp::ND(Op::Map))]);
        let mapped = operation(
            &map,
            &["Int", "Int", "Rank1"],
            vec![var(&a), lambda(&x, bin("+", var(&x), int(10)))],
        );
        let body = term(TermNode::If {
            cond: bin(">", var(&choose), int(0)),
            then: term(TermNode::If {
                cond: term(TermNode::Literal {
                    literal: CoreValue::Bool(true),
                    ty: Type::builtin("Bool"),
                }),
                then: mapped,
                otherwise: var(&a),
            }),
            otherwise: var(&a),
        });
        let d = definition(
            "nested_condition",
            10,
            vec![(a, ty), (choose, Scalar::I32)],
            ty,
            body,
        );
        let program = match CpuProgram::compile(&[d], &ops) {
            Ok(p) => p,
            Err(e)
                if std::env::var_os("AEON_REQUIRE_LLVM").is_none()
                    && e.contains("shared library not found") =>
            {
                return;
            }
            Err(e) => panic!("nested conditional schedule: {e}"),
        };
        let a = NDArray::from_host(
            Rc::new(RuntimeValue::ManagedArray(ManagedArray::new(vec![
                value(2);
                3
            ]))),
            vec![3],
        )
        .unwrap();
        let calls = program.calls();
        assert!(Rc::ptr_eq(
            &a,
            &program.invoke(0, &[a.clone(), value(0)]).unwrap()
        ));
        assert_eq!(program.calls(), calls + 1);
        assert_eq!(cells(&a), vec![2; 3]);
        let calls = program.calls();
        assert!(Rc::ptr_eq(
            &a,
            &program.invoke(0, &[a.clone(), value(1)]).unwrap()
        ));
        assert_eq!(program.calls(), calls + 2);
        assert_eq!(cells(&a), vec![12; 3]);
    }

    #[test]
    fn identity_arm_of_single_collective_has_zero_launches() {
        let map = Name::new("NDArray_map", 1);
        let a = Name::new("a", 2);
        let choose = Name::new("choose", 3);
        let x = Name::new("x", 4);
        let ty = Scalar::NDArray(ndarrays::Element::Int, 1);
        let ops = HashMap::from([(map.clone(), arrays::ArrayOp::ND(Op::Map))]);
        let body = term(TermNode::If {
            cond: var(&choose),
            then: operation(
                &map,
                &["Int", "Int", "Rank1"],
                vec![var(&a), lambda(&x, bin("+", var(&x), int(10)))],
            ),
            otherwise: var(&a),
        });
        let d = definition(
            "identity_arm",
            10,
            vec![(a, ty), (choose, Scalar::Bool)],
            ty,
            body,
        );
        let program = match CpuProgram::compile(&[d], &ops) {
            Ok(p) => p,
            Err(e)
                if std::env::var_os("AEON_REQUIRE_LLVM").is_none()
                    && e.contains("shared library not found") =>
            {
                return;
            }
            Err(e) => panic!("single collective conditional schedule: {e}"),
        };
        let a = NDArray::from_host(
            Rc::new(RuntimeValue::ManagedArray(ManagedArray::new(vec![
                value(2);
                3
            ]))),
            vec![3],
        )
        .unwrap();
        let calls = program.calls();
        assert!(Rc::ptr_eq(
            &a,
            &program
                .invoke(0, &[a.clone(), Rc::new(RuntimeValue::Bool(false))])
                .unwrap()
        ));
        assert_eq!(program.calls(), calls);
        assert_eq!(cells(&a), vec![2; 3]);
        assert!(Rc::ptr_eq(
            &a,
            &program
                .invoke(0, &[a.clone(), Rc::new(RuntimeValue::Bool(true))])
                .unwrap()
        ));
        assert_eq!(program.calls(), calls + 1);
        assert_eq!(cells(&a), vec![12; 3]);
    }

    #[test]
    fn rejects_non_single_use_array_aliases() {
        let map = Name::new("NDArray_map", 1);
        let zip = Name::new("NDArray_zipWith", 2);
        let scan = Name::new("NDArray_scan", 3);
        let a = Name::new("a", 4);
        let b = Name::new("b", 5);
        let x = Name::new("x", 6);
        let y = Name::new("y", 7);
        let ty = Scalar::NDArray(ndarrays::Element::Int, 1);
        let ops = HashMap::from([
            (map.clone(), arrays::ArrayOp::ND(Op::Map)),
            (zip.clone(), arrays::ArrayOp::ND(Op::ZipWith)),
            (scan.clone(), arrays::ArrayOp::ND(Op::Scan(false))),
        ]);
        let callback = lambda(&x, lambda(&y, bin("+", var(&x), var(&y))));
        let mapped = operation(
            &map,
            &["Int", "Int", "Rank1"],
            vec![var(&a), lambda(&x, var(&x))],
        );
        let duplicated = operation(
            &zip,
            &["Int", "Int", "Int", "Rank1"],
            vec![var(&b), var(&b), callback.clone()],
        );
        let unused = operation(&scan, &["Int", "Rank1"], vec![var(&a), callback, int(0)]);
        for body in [duplicated, unused] {
            let d = definition(
                "not_linear",
                9,
                vec![(a.clone(), ty)],
                ty,
                term(TermNode::Let {
                    var_name: b.clone(),
                    var_value: mapped.clone(),
                    body,
                    multiplicity: Multiplicity::One,
                }),
            );
            assert!(
                expand(std::slice::from_ref(&d), &ops)
                    .unwrap()
                    .schedules
                    .is_empty()
            );
            assert!(CpuProgram::compile(&[d], &ops).is_err());
        }
    }
}
