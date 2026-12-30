//! Whole-constraint predicate abstraction. Candidates are hypotheses, never
//! proof results. One assignment is weakened against all Horn-head clauses.
use crate::{
    ast::{DecimalInt, Liquid, LiquidNode, Literal, Type, TypeNode, default_location},
    bindings::BinderData,
    core_typing::{Result, TypingContext, TypingError, app, liquid_and},
    horn::{contains_horn_constraint, obtain_holes, obtain_holes_constraint},
    inductives::ConstructorRegistry,
    liquid_typing::{LiquidContext, check, infer, lower_abstraction_type, lower_context},
    name::{FreshCounter, Name},
    qualifiers::{Key, candidate_key, extract_qualifier_atoms},
    smt_prepare::Scope,
    smt_solver::{Verdict, verify},
    vcs::{Constraint, ConstraintNode},
};
use std::collections::{HashMap, HashSet};

pub type Assignment = Vec<(Name, Vec<Liquid>)>;
type Signatures = Vec<(Name, Vec<Type>)>;
type Bindings = Vec<(Name, Type)>;
type Components = (Bindings, Liquid, Liquid);
fn arg(i: usize) -> Name {
    Name::new(&format!("arg_{i}"), 0)
}
fn truth() -> Liquid {
    Liquid::literal(Literal::Bool(true))
}
fn key(l: &Liquid) -> Result<Key> {
    candidate_key(l).map_err(|_| TypingError::ResourceLimit)
}
pub(crate) fn prelude() -> Signatures {
    let a = Type::new(
        TypeNode::Var {
            name: Name::unresolved("a"),
        },
        default_location(),
    );
    let b = Type::builtin("Bool");
    let i = Type::builtin("Int");
    let s = Type::builtin("Set");
    let mut signatures = vec![];
    let mut add = |name, types: &[Type]| signatures.push((Name::new(name, 0), types.to_vec()));
    for name in ["==", "!=", "<", "<=", ">", ">="] {
        add(name, &[a.clone(), a.clone(), b.clone()]);
    }
    for name in ["-->", "&&", "||"] {
        add(name, &[b.clone(), b.clone(), b.clone()]);
    }
    for name in ["+", "-", "*", "/"] {
        add(name, &[a.clone(), a.clone(), a.clone()]);
    }
    add("%", &[i.clone(), i.clone(), i.clone()]);
    add("!", &[b.clone(), b.clone()]);
    add("Set_sng", &[i.clone(), s.clone()]);
    for name in ["Set_cup", "Set_cap", "Set_dif"] {
        add(name, &[s.clone(), s.clone(), s.clone()]);
    }
    add("Set_mem", &[i, s.clone(), b.clone()]);
    add("Set_sub", &[s.clone(), s, b]);
    signatures
}
fn hole_parts(h: &Liquid) -> Result<(&Name, &[(Liquid, Type)])> {
    if let LiquidNode::Horn { name, argtypes } = &*h.node {
        Ok((name, argtypes))
    } else {
        Err(TypingError::Assertion)
    }
}
fn hole_context(ctx: Option<&TypingContext>, slots: &[(Liquid, Type)]) -> Result<LiquidContext> {
    let mut lc = match ctx {
        Some(ctx) => lower_context(ctx, None, None)?,
        None => LiquidContext {
            known_types: ["Unit", "Bool", "Int", "Float", "String", "Set", "Tensor"]
                .into_iter()
                .map(Type::builtin)
                .collect(),
            ..Default::default()
        },
    };
    lc.variables = slots
        .iter()
        .enumerate()
        .map(|(i, (_, t))| (arg(i), t.clone()))
        .collect();
    for (n, t) in prelude() {
        lc.functions.insert(n, t);
    }
    // The source constructs a new liquid context without implicit-evidence metadata.
    lc.implicit_evidence.clear();
    Ok(lc)
}
fn measures(ctx: Option<&TypingContext>) -> Result<Signatures> {
    let mut result: Signatures = vec![];
    if let Some(ctx) = ctx {
        for entry in ctx.scope.entries() {
            if let BinderData::Uninterpreted(ty) | BinderData::Refinement(ty) = entry.data() {
                let t = lower_abstraction_type(&ty)?;
                if t.len() < 2 {
                    continue;
                }
                let n = entry.name().value();
                if let Some((_, old)) = result.iter_mut().find(|(k, _)| k == &n) {
                    *old = t;
                } else {
                    result.push((n, t));
                }
            }
        }
    }
    Ok(result)
}
fn compatible(actual: &Type, expected: &Type) -> bool {
    match (&*actual.node, &*expected.node) {
        (TypeNode::Refined { base, .. }, _) => compatible(base, expected),
        (_, TypeNode::Refined { base, .. }) => compatible(actual, base),
        (TypeNode::Var { .. }, _) | (_, TypeNode::Var { .. }) => true,
        (
            TypeNode::Constructor {
                name: a, args: x, ..
            },
            TypeNode::Constructor {
                name: b, args: y, ..
            },
        ) => {
            (matches!(a.pretty(), "Int" | "Float") && matches!(b.pretty(), "Int" | "Float"))
                || (a == b && x.len() == y.len() && x.iter().zip(y).all(|(a, b)| compatible(a, b)))
        }
        _ => true,
    }
}
fn pool(slots: &[(Liquid, Type)], extra: &[Liquid]) -> Result<Vec<Liquid>> {
    let mut seen = HashSet::new();
    let mut out = vec![];
    for a in (0..slots.len())
        .flat_map(|i| {
            [
                Liquid::variable(arg(i)),
                truth(),
                Liquid::literal(Literal::Bool(false)),
                Liquid::literal(Literal::Int(DecimalInt(0.into()))),
                Liquid::literal(Literal::Int(DecimalInt(1.into()))),
            ]
        })
        .chain(extra.iter().cloned())
    {
        if seen.insert(key(&a)?) {
            out.push(a);
        }
    }
    Ok(out)
}
struct Budget {
    remaining: usize,
}
impl Budget {
    fn tick(&mut self) -> Result<()> {
        self.remaining = self
            .remaining
            .checked_sub(1)
            .ok_or(TypingError::ResourceLimit)?;
        Ok(())
    }
}
/// Enumerate the actual typed source Cartesian product, first formal fastest,
/// without allocating the entire (potentially exponential) product.
fn candidates(
    ctx: &LiquidContext,
    atoms: &[Liquid],
    domains: &[Type],
    budget: &mut Budget,
    mut visit: impl FnMut(Vec<Liquid>) -> Result<()>,
) -> Result<()> {
    let mut typed = vec![];
    for a in atoms {
        budget.tick()?;
        match infer(ctx, a) {
            Ok(t) => typed.push((a, t)),
            Err(TypingError::Liquid(_)) => {}
            Err(e) => return Err(e),
        }
    }
    let pools: Vec<Vec<&Liquid>> = domains
        .iter()
        .map(|d| {
            typed
                .iter()
                .filter(|(_, t)| compatible(t, d))
                .map(|(a, _)| *a)
                .collect()
        })
        .collect();
    if pools.iter().any(Vec::is_empty) {
        return Ok(());
    }
    let mut indices = vec![0; pools.len()];
    loop {
        budget.tick()?;
        visit(
            pools
                .iter()
                .zip(&indices)
                .map(|(p, i)| p[*i].clone())
                .collect(),
        )?;
        let mut i = 0;
        while i < indices.len() {
            indices[i] += 1;
            if indices[i] < pools[i].len() {
                break;
            }
            indices[i] = 0;
            i += 1;
        }
        if i == indices.len() {
            return Ok(());
        }
    }
}
fn var(l: &Liquid) -> bool {
    matches!(*l.node, LiquidNode::Var { .. })
}
fn collect_var_names(t: &Liquid) -> bool {
    match &*t.node {
        LiquidNode::Var { name } => name.pretty().starts_with("arg_"),
        LiquidNode::App { args, .. } => args.iter().all(collect_var_names),
        _ => true,
    }
}
fn adapt(slots: &[(Liquid, Type)], q: &Liquid) -> Result<Option<Liquid>> {
    let mut t = q.clone();
    for (i, (slot, _)) in slots.iter().enumerate() {
        let LiquidNode::Var { name } = &*slot.node else {
            return Ok(None);
        };
        t = t.substitute(&Liquid::variable(arg(i)), name)?;
    }
    Ok(collect_var_names(&t).then_some(t))
}
fn possible(
    h: &Liquid,
    ctx: Option<&TypingContext>,
    atoms: &[Liquid],
    budget: &mut Budget,
) -> Result<Vec<Liquid>> {
    let (_, slots) = hole_parts(h)?;
    let lc = hole_context(ctx, slots)?;
    let measures = measures(ctx)?;
    let base = pool(slots, &[])?;
    let mut measure_atoms = vec![];
    let mut measure_keys = HashSet::new();
    let b = Type::builtin("Bool");
    for (n, signature) in &measures {
        if signature.last().is_some_and(|t| t.source_eq(&b)) {
            continue;
        }
        candidates(
            &lc,
            &base,
            &signature[..signature.len() - 1],
            budget,
            |args| {
                if !args.iter().any(var) {
                    return Ok(());
                }
                let a = app(n.clone(), args);
                let k = key(&a)?;
                if !measure_keys.contains(&k) {
                    match infer(&lc, &a) {
                        Ok(_) => {
                            measure_keys.insert(k);
                            measure_atoms.push(a);
                        }
                        Err(TypingError::Liquid(_)) => {}
                        Err(e) => return Err(e),
                    }
                }
                Ok(())
            },
        )?;
    }
    let mut signatures = prelude();
    for (n, t) in measures {
        if !signatures.iter().any(|(x, _)| x == &n) {
            signatures.push((n, t));
        }
    }
    let full = pool(slots, &measure_atoms)?;
    let mut result = vec![];
    let mut seen = HashSet::new();
    for (n, signature) in signatures {
        candidates(
            &lc,
            &full,
            &signature[..signature.len() - 1],
            budget,
            |args| {
                let mut used = false;
                for a in &args {
                    if var(a) || measure_keys.contains(&key(a)?) {
                        used = true;
                        break;
                    }
                }
                if used {
                    let p = app(n.clone(), args);
                    if check(&lc, &p, &b)? {
                        seen.insert(key(&p)?);
                        if result.len() >= 4096 {
                            return Err(TypingError::ResourceLimit);
                        }
                        result.push(p);
                    }
                }
                Ok(())
            },
        )?;
    }
    for q in atoms {
        budget.tick()?;
        if let Some(q) = adapt(slots, q)?
            && check(&lc, &q, &b)?
            && seen.insert(key(&q)?)
        {
            if result.len() >= 4096 {
                return Err(TypingError::ResourceLimit);
            }
            result.push(q);
        }
    }
    Ok(result)
}
/// Source build_qualifier_candidates: adapt only the supplied finite
/// atoms to this occurrence's canonical argument slots and sort-check.
pub(crate) fn search_qualifier_candidates(
    ctx: &TypingContext,
    occurrence: &Liquid,
    atoms: &[Liquid],
) -> Result<Vec<Liquid>> {
    let (_, slots) = hole_parts(occurrence)?;
    let lc = hole_context(Some(ctx), slots)?;
    let mut seen = HashSet::new();
    let mut out = vec![];
    for q in atoms {
        if let Some(q) = adapt(slots, q)?
            && check(&lc, &q, &Type::builtin("Bool"))?
            && seen.insert(key(&q)?)
        {
            if out.len() >= 4096 {
                return Err(TypingError::ResourceLimit);
            }
            out.push(q);
        }
    }
    Ok(out)
}

pub fn initial_assignment(
    c: &Constraint,
    ctx: Option<&TypingContext>,
    atoms: &[Liquid],
) -> Result<Assignment> {
    fn walk(
        c: &Constraint,
        ctx: Option<&TypingContext>,
        atoms: &[Liquid],
        seen: &mut HashSet<Name>,
        out: &mut Assignment,
        budget: &mut Budget,
        depth: usize,
    ) -> Result<()> {
        budget.tick()?;
        if depth > 2048 {
            return Err(TypingError::ResourceLimit);
        }
        let mut emit = |l: &Liquid| -> Result<()> {
            for h in obtain_holes(l)? {
                let (n, _) = hole_parts(&h)?;
                if seen.insert(n.clone()) {
                    out.push((n.clone(), possible(&h, ctx, atoms, budget)?));
                }
            }
            Ok(())
        };
        match &*c.0 {
            ConstraintNode::Liquid { expr, .. } => emit(expr),
            ConstraintNode::Conjunction { left, right, .. } => {
                walk(left, ctx, atoms, seen, out, budget, depth + 1)?;
                walk(right, ctx, atoms, seen, out, budget, depth + 1)
            }
            ConstraintNode::Implication { pred, seq, .. } => {
                emit(pred)?;
                walk(seq, ctx, atoms, seen, out, budget, depth + 1)
            }
            ConstraintNode::Uninterpreted {
                name,
                ty,
                seq,
                is_refinement: true,
            } => {
                let empty;
                let local = match ctx {
                    Some(c) => c,
                    None => {
                        empty = TypingContext::new(vec![]);
                        &empty
                    }
                };
                let local = local.with_binding(name.clone(), BinderData::Refinement(ty.clone()));
                walk(seq, Some(&local), atoms, seen, out, budget, depth + 1)
            }
            ConstraintNode::Uninterpreted { seq, .. } | ConstraintNode::Reflected { seq, .. } => {
                walk(seq, ctx, atoms, seen, out, budget, depth + 1)
            }
            _ => Err(TypingError::Assertion),
        }
    }
    let mut result = vec![];
    walk(
        c,
        ctx,
        atoms,
        &mut HashSet::new(),
        &mut result,
        &mut Budget {
            remaining: 1_000_000,
        },
        0,
    )?;
    Ok(result)
}
fn fill(h: &Liquid, q: &Liquid) -> Result<Liquid> {
    let (_, slots) = hole_parts(h)?;
    let mut q = q.clone();
    for (i, (slot, _)) in slots.iter().enumerate() {
        q = q.substitute(slot, &arg(i))?;
    }
    Ok(q)
}
fn apply_liquid(assign: &HashMap<Name, Liquid>, l: &Liquid, depth: usize) -> Result<Liquid> {
    if depth > 2048 {
        return Err(TypingError::ResourceLimit);
    }
    match &*l.node {
        LiquidNode::Horn { name, .. } => match assign.get(name) {
            Some(q) => fill(l, q),
            None => Ok(l.clone()),
        },
        LiquidNode::App { fun, args } => Ok(app(
            fun.clone(),
            args.iter()
                .map(|a| apply_liquid(assign, a, depth + 1))
                .collect::<Result<_>>()?,
        )),
        _ => Ok(l.clone()),
    }
}
fn merged(a: &Assignment) -> Result<HashMap<Name, Liquid>> {
    if a.iter().any(|(_, qs)| qs.len() > 4096) {
        return Err(TypingError::ResourceLimit);
    }
    Ok(a.iter()
        .map(|(n, qs)| (n.clone(), qs.iter().cloned().fold(truth(), liquid_and)))
        .collect())
}
fn rewrap(c: &Constraint, seq: Constraint) -> Result<Constraint> {
    Ok(Constraint::new(match &*c.0 {
        ConstraintNode::Implication {
            name,
            base,
            pred,
            loc,
            ..
        } => ConstraintNode::Implication {
            name: name.clone(),
            base: base.clone(),
            pred: pred.clone(),
            seq,
            loc: loc.clone(),
        },
        ConstraintNode::Uninterpreted {
            name,
            ty,
            is_refinement,
            ..
        } => ConstraintNode::Uninterpreted {
            name: name.clone(),
            ty: ty.clone(),
            is_refinement: *is_refinement,
            seq,
        },
        ConstraintNode::Reflected {
            name,
            ty,
            params,
            body,
            ..
        } => ConstraintNode::Reflected {
            name: name.clone(),
            ty: ty.clone(),
            params: params.clone(),
            body: body.clone(),
            seq,
        },
        _ => return Err(TypingError::Assertion),
    }))
}
fn apply_at(
    a: &HashMap<Name, Liquid>,
    c: &Constraint,
    b: &mut Budget,
    depth: usize,
) -> Result<Constraint> {
    b.tick()?;
    if depth > 2048 {
        return Err(TypingError::ResourceLimit);
    }
    let mut rec = |c| apply_at(a, c, b, depth + 1);
    Ok(Constraint::new(match &*c.0 {
        ConstraintNode::Liquid { expr, loc } => ConstraintNode::Liquid {
            expr: apply_liquid(a, expr, 0)?,
            loc: loc.clone(),
        },
        ConstraintNode::Conjunction { left, right, loc } => ConstraintNode::Conjunction {
            left: rec(left)?,
            right: rec(right)?,
            loc: loc.clone(),
        },
        ConstraintNode::Implication {
            name,
            base,
            pred,
            seq,
            loc,
        } => ConstraintNode::Implication {
            name: name.clone(),
            base: base.clone(),
            pred: apply_liquid(a, pred, 0)?,
            seq: rec(seq)?,
            loc: loc.clone(),
        },
        ConstraintNode::Reflected {
            name,
            ty,
            params,
            body,
            seq,
        } => ConstraintNode::Reflected {
            name: name.clone(),
            ty: ty.clone(),
            params: params.clone(),
            body: apply_liquid(a, body, 0)?,
            seq: rec(seq)?,
        },
        ConstraintNode::Uninterpreted { seq, .. } => return rewrap(c, rec(seq)?),
        _ => return Err(TypingError::Assertion),
    }))
}
pub fn apply_assignment(a: &Assignment, c: &Constraint) -> Result<Constraint> {
    apply_at(
        &merged(a)?,
        c,
        &mut Budget {
            remaining: 1_000_000,
        },
        0,
    )
}
fn flatten(c: &Constraint) -> Result<Vec<Constraint>> {
    // Split each branch with the exact lexical wrappers, then simplify only
    // the initial contiguous implication spine, as source flat does.
    let mut out = vec![];
    let mut work = vec![(c, Vec::<&Constraint>::new())];
    let mut budget = Budget {
        remaining: 1_000_000,
    };
    while let Some((c, mut path)) = work.pop() {
        budget.tick()?;
        match &*c.0 {
            ConstraintNode::Conjunction { left, right, .. } => {
                work.push((right, path.clone()));
                work.push((left, path));
            }
            ConstraintNode::Implication { seq, .. }
            | ConstraintNode::Reflected { seq, .. }
            | ConstraintNode::Uninterpreted { seq, .. } => {
                path.push(c);
                work.push((seq, path));
            }
            ConstraintNode::Liquid { .. } => {
                let count = path
                    .iter()
                    .take_while(|c| matches!(*c.0, ConstraintNode::Implication { .. }))
                    .count();
                let mut pred = truth();
                for c in &path[..count] {
                    let ConstraintNode::Implication { base, pred: p, .. } = &*c.0 else {
                        unreachable!()
                    };
                    if !matches!(*base.node, TypeNode::Constructor { .. }) {
                        return Err(TypingError::Assertion);
                    }
                    pred = liquid_and(pred, p.clone());
                }
                let mut seq = c.clone();
                for (i, c) in path.into_iter().enumerate().rev() {
                    budget.tick()?;
                    seq = if i < count {
                        let ConstraintNode::Implication {
                            name, base, loc, ..
                        } = &*c.0
                        else {
                            unreachable!()
                        };
                        Constraint::new(ConstraintNode::Implication {
                            name: name.clone(),
                            base: base.clone(),
                            pred: if i + 1 == count {
                                pred.clone()
                            } else {
                                truth()
                            },
                            seq,
                            loc: loc.clone(),
                        })
                    } else {
                        rewrap(c, seq)?
                    };
                }
                out.push(seq);
            }
            _ => return Err(TypingError::Assertion),
        }
    }
    Ok(out)
}
fn components(c: &Constraint) -> Result<Components> {
    let mut c = c;
    let mut bindings = vec![];
    let mut ps = vec![];
    loop {
        match &*c.0 {
            ConstraintNode::Liquid { expr, .. } => {
                return Ok((
                    bindings,
                    ps.into_iter().rev().fold(truth(), |a, p| liquid_and(p, a)),
                    expr.clone(),
                ));
            }
            ConstraintNode::Implication {
                name,
                base,
                pred,
                seq,
                ..
            } => {
                bindings.push((name.clone(), base.clone()));
                ps.push(pred.clone());
                c = seq;
            }
            ConstraintNode::Uninterpreted { name, ty, seq, .. }
            | ConstraintNode::Reflected { name, ty, seq, .. } => {
                bindings.push((name.clone(), ty.clone()));
                c = seq;
            }
            _ => return Err(TypingError::Assertion),
        }
    }
}
fn conjoin(cs: impl IntoIterator<Item = Constraint>) -> Constraint {
    cs.into_iter().fold(Constraint::truth(true), |left, right| {
        Constraint::new(ConstraintNode::Conjunction {
            left,
            right,
            loc: None,
        })
    })
}
fn build(
    bindings: &[(Name, Type)],
    premise: Liquid,
    goal: Liquid,
    fresh: &mut FreshCounter,
) -> Constraint {
    let mut seq = Constraint::new(ConstraintNode::Implication {
        name: Name::new("_", fresh.fresh()),
        base: Type::builtin("Bool"),
        pred: premise,
        seq: Constraint::liquid(goal, None),
        loc: None,
    });
    for (name, ty) in bindings.iter().rev() {
        seq = Constraint::new(if matches!(*ty.node, TypeNode::Abstraction { .. }) {
            ConstraintNode::Uninterpreted {
                name: name.clone(),
                ty: ty.clone(),
                seq,
                is_refinement: false,
            }
        } else {
            ConstraintNode::Implication {
                name: name.clone(),
                base: ty.clone(),
                pred: truth(),
                seq,
                loc: None,
            }
        });
    }
    seq
}
struct Solver<'a> {
    registry: &'a ConstructorRegistry,
    fresh: &'a mut FreshCounter,
    timeout_ms: u32,
    budget: Budget,
}
impl Solver<'_> {
    fn prove(&mut self, c: &Constraint) -> Result<Verdict> {
        self.budget.tick()?;
        Ok(verify(
            c,
            Scope::default(),
            self.fresh,
            self.registry,
            self.timeout_ms,
        ))
    }
    fn infer(
        &mut self,
        c: &Constraint,
        ctx: Option<&TypingContext>,
        atoms: &[Liquid],
    ) -> Result<(Assignment, Option<Verdict>)> {
        let mut seen = HashSet::new();
        let mut unconstrained = vec![];
        for h in obtain_holes_constraint(c)? {
            let (n, _) = hole_parts(&h)?;
            if seen.insert(n.clone()) {
                unconstrained.push((n.clone(), vec![]));
            }
        }
        if self.prove(&apply_assignment(&unconstrained, c)?)?.proved() {
            return Ok((unconstrained, None));
        }
        let clauses = flatten(c)?;
        let mut independent = vec![];
        let mut heads = vec![];
        for clause in clauses {
            if !contains_horn_constraint(&clause)? {
                independent.push(clause.clone());
            }
            if matches!(*components(&clause)?.2.node, LiquidNode::Horn { .. }) {
                heads.push(clause);
            }
        }
        let verdict = self.prove(&conjoin(independent))?;
        if !verdict.proved() {
            return Ok((unconstrained, Some(verdict)));
        }
        let mut assign = initial_assignment(c, ctx, atoms)?;
        loop {
            let mut changed = false;
            for clause in &heads {
                let verdict = self.prove(&apply_assignment(&assign, clause)?)?;
                if verdict.proved() {
                    continue;
                }
                let (bindings, p, h) = components(clause)?;
                let (n, _) = hole_parts(&h)?;
                let p = apply_liquid(&merged(&assign)?, &p, 0)?;
                let Some(i) = assign.iter().position(|(k, _)| k == n) else {
                    return Err(TypingError::Assertion);
                };
                let mut kept = vec![];
                for q in &assign[i].1 {
                    let nc = build(&bindings, p.clone(), fill(&h, q)?, self.fresh);
                    if self.prove(&nc)?.proved() {
                        kept.push(q.clone());
                    }
                }
                if kept.len() == assign[i].1.len() {
                    // Source would restart forever if unsupported or otherwise
                    // unable to weaken further. Never claim a proof here.
                    return Ok((
                        assign,
                        Some(match verdict {
                            Verdict::Invalid { .. } => Verdict::Unsupported {
                                reason: "Horn fixpoint made no progress".into(),
                            },
                            v => v,
                        }),
                    ));
                }
                assign[i].1 = kept;
                changed = true;
                break;
            }
            if !changed {
                return Ok((assign, None));
            }
        }
    }
}
/// Source solve computes a single assignment, checks the non-head clauses,
/// and does not split independent unknowns into per-diagnostic solutions.
/// Any proof failure or exhausted native resource remains explicit.
pub fn solve(
    c: &Constraint,
    ctx: Option<&TypingContext>,
    atoms: Option<&[Liquid]>,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> (Assignment, Verdict) {
    let result = (|| -> Result<(Assignment, Verdict)> {
        let mut solver = Solver {
            registry,
            fresh,
            timeout_ms,
            budget: Budget { remaining: 100_000 },
        };
        if !contains_horn_constraint(c)? {
            return Ok((vec![], solver.prove(c)?));
        }
        let owned;
        let atoms = match atoms {
            Some(a) => a,
            None => {
                owned = match ctx {
                    Some(ctx) => extract_qualifier_atoms(ctx, None, None, Some(512))
                        .map_err(|_| TypingError::ResourceLimit)?,
                    None => vec![],
                };
                &owned
            }
        };
        let (a, incomplete) = solver.infer(c, ctx, atoms)?;
        if let Some(v) = incomplete {
            return Ok((a, v));
        }
        let mut consumers = vec![];
        for clause in flatten(c)? {
            if !matches!(*components(&clause)?.2.node, LiquidNode::Horn { .. }) {
                consumers.push(clause);
            }
        }
        let v = solver.prove(&apply_assignment(&a, &conjoin(consumers))?)?;
        Ok((a, v))
    })();
    result.unwrap_or_else(|e| {
        (
            vec![],
            Verdict::Unsupported {
                reason: format!("{e:?}"),
            },
        )
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    fn int(n: i64) -> Liquid {
        Liquid::literal(Literal::Int(DecimalInt(n.into())))
    }
    fn cmp(op: &str, a: Liquid, b: Liquid) -> Liquid {
        app(Name::new(op, 0), vec![a, b])
    }
    fn hole(n: &Name, v: &Name) -> Liquid {
        Liquid::new(
            LiquidNode::Horn {
                name: n.clone(),
                argtypes: vec![(Liquid::variable(v.clone()), Type::builtin("Int"))],
            },
            Some(default_location()),
        )
    }
    fn imp(n: &Name, pred: Liquid, expr: Liquid) -> Constraint {
        Constraint::new(ConstraintNode::Implication {
            name: n.clone(),
            base: Type::builtin("Int"),
            pred,
            seq: Constraint::liquid(expr, None),
            loc: None,
        })
    }
    fn run(c: &Constraint) -> (Assignment, Verdict) {
        solve(
            c,
            None,
            None,
            &mut FreshCounter::default(),
            &ConstructorRegistry::default(),
            1000,
        )
    }
    #[test]
    fn one_solution_for_coupled_holes_and_counterexample() {
        let x = Name::new("x", 77);
        let y = Name::new("y", 78);
        let k = Name::new("k", 79);
        let j = Name::new("j", 80);
        let seed = imp(
            &x,
            cmp("==", Liquid::variable(x.clone()), int(0)),
            hole(&k, &x),
        );
        let link = imp(&x, hole(&k, &x), hole(&j, &x));
        for (op, valid) in [(">=", true), (">", false)] {
            let consumer = imp(
                &y,
                hole(&j, &y),
                cmp(op, Liquid::variable(y.clone()), int(0)),
            );
            for c in [
                conjoin([seed.clone(), link.clone(), consumer.clone()]),
                conjoin([link.clone(), seed.clone(), consumer]),
            ] {
                let (a, v) = run(&c);
                assert_eq!(a.len(), 2);
                assert_eq!(v.proved(), valid);
                // After one whole-constraint assignment, every head is
                // proved, while the actual negative consumer is not.
                for clause in flatten(&c).unwrap() {
                    let head = matches!(
                        *components(&clause).unwrap().2.node,
                        LiquidNode::Horn { .. }
                    );
                    let v = verify(
                        &apply_assignment(&a, &clause).unwrap(),
                        Scope::default(),
                        &mut FreshCounter::default(),
                        &ConstructorRegistry::default(),
                        1000,
                    );
                    assert_eq!(v.proved(), head || valid || clause.is_literal_true());
                }
            }
        }
    }
    #[test]
    fn true_shortcut_must_check_explicit_contract_and_unsupported_never_proves() {
        let x = Name::new("x", 90);
        let k = Name::new("k", 91);
        let c = imp(&x, truth(), hole(&k, &x));
        let (a, v) = run(&c);
        assert!(v.proved());
        assert_eq!(a, vec![(k.clone(), vec![])]);
        let (a, v) = run(&conjoin([c.clone(), Constraint::truth(false)]));
        assert_eq!(a, vec![(k, vec![])]);
        assert!(matches!(v, Verdict::Invalid { .. }));
        let unresolved = Constraint::new(ConstraintNode::TypeVariable {
            name: Name::new("a", 95),
            seq: c,
        });
        assert!(matches!(run(&unresolved).1, Verdict::Unsupported { .. }));
    }
}
