//! Source-compatible, **display-only** VC simplification and rendering.
//! Never pass the result to the verifier, Horn solver, proof cache, or model
//! checker. Some source rewrites preserve historical quirks (notably signed
//! integer truncation in the display folder), not solver semantics.
use crate::{
    ast::{DecimalInt, Liquid, LiquidNode, Literal, Type, TypeNode, default_location},
    kind::Kind,
    location::Location,
    name::{FreshCounter, Name},
    vcs::{Constraint, ConstraintNode},
};
use num_bigint::{BigInt, Sign};
use std::collections::HashSet;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DisplayError {
    UnsupportedConstraint,
    InvalidSubstitution,
    MalformedApplication,
    ResourceLimit,
}
type Result<T> = std::result::Result<T, DisplayError>;
// Check iteratively before recursive source-compatible routines; remain
// safe on the default Rust library thread stack as well as the larger CLI.
const MAX_DEPTH: usize = 128;
const MAX_WORK: usize = 1_000_000;
const PASSES: usize = 32;

struct Display<'a> {
    fresh: &'a mut FreshCounter,
    work: usize,
}
impl<'a> Display<'a> {
    fn new(fresh: &'a mut FreshCounter) -> Self {
        Self {
            fresh,
            work: MAX_WORK,
        }
    }
    fn tick(&mut self, depth: usize) -> Result<()> {
        if depth > MAX_DEPTH {
            return Err(DisplayError::ResourceLimit);
        }
        self.work = self
            .work
            .checked_sub(1)
            .ok_or(DisplayError::ResourceLimit)?;
        Ok(())
    }
}
#[derive(Clone, Copy)]
enum Shape<'a> {
    Vc(&'a Constraint),
    Expr(&'a Liquid),
    Ty(&'a Type),
    Kind(&'a Kind),
}
fn check_shape(root: Shape<'_>) -> Result<()> {
    // Count expanded occurrences, not only unique DAG nodes: rendering
    // and source-compatible rewriting can expand shared subtrees.
    let mut budget = MAX_WORK;
    let mut stack = vec![(root, 0)];
    while let Some((node, depth)) = stack.pop() {
        budget = budget.checked_sub(1).ok_or(DisplayError::ResourceLimit)?;
        if depth > MAX_DEPTH {
            return Err(DisplayError::ResourceLimit);
        }
        let mut push = |node| stack.push((node, depth + 1));
        match node {
            Shape::Vc(c) => match &*c.0 {
                ConstraintNode::Liquid { expr, .. } => push(Shape::Expr(expr)),
                ConstraintNode::Conjunction { left, right, .. } => {
                    push(Shape::Vc(left));
                    push(Shape::Vc(right));
                }
                ConstraintNode::Implication {
                    base, pred, seq, ..
                } => {
                    push(Shape::Ty(base));
                    push(Shape::Expr(pred));
                    push(Shape::Vc(seq));
                }
                ConstraintNode::Uninterpreted { ty, seq, .. } => {
                    push(Shape::Ty(ty));
                    push(Shape::Vc(seq));
                }
                ConstraintNode::Reflected { ty, body, seq, .. } => {
                    push(Shape::Ty(ty));
                    push(Shape::Expr(body));
                    push(Shape::Vc(seq));
                }
                ConstraintNode::TypeVariable { seq, .. } => push(Shape::Vc(seq)),
            },
            Shape::Expr(l) => match &*l.node {
                LiquidNode::App { args, .. } => {
                    for a in args {
                        push(Shape::Expr(a));
                    }
                }
                LiquidNode::Horn { argtypes, .. } => {
                    for (a, t) in argtypes {
                        push(Shape::Expr(a));
                        push(Shape::Ty(t));
                    }
                }
                LiquidNode::Literal {
                    literal: Literal::Int(n),
                } if n.0.bits() > 1_000_000 => return Err(DisplayError::ResourceLimit),
                _ => {}
            },
            Shape::Ty(t) => match &*t.node {
                TypeNode::Abstraction {
                    var_type, result, ..
                } => {
                    push(Shape::Ty(var_type));
                    push(Shape::Ty(result));
                }
                TypeNode::Refined {
                    base, refinement, ..
                } => {
                    push(Shape::Ty(base));
                    push(Shape::Expr(refinement));
                }
                TypeNode::Polymorphism { kind, body, .. } => {
                    push(Shape::Kind(kind));
                    push(Shape::Ty(body));
                }
                TypeNode::RefinementPolymorphism { sort, body, .. } => {
                    push(Shape::Ty(sort));
                    push(Shape::Ty(body));
                }
                TypeNode::Constructor {
                    args, refinements, ..
                } => {
                    for t in args {
                        push(Shape::Ty(t));
                    }
                    for p in refinements {
                        push(Shape::Expr(&p.body));
                    }
                }
                TypeNode::Existential { binders, body } => {
                    for (_, t) in binders {
                        push(Shape::Ty(t));
                    }
                    push(Shape::Ty(body));
                }
                _ => {}
            },
            Shape::Kind(Kind::Arrow(a, b)) => {
                push(Shape::Kind(a));
                push(Shape::Kind(b));
            }
            Shape::Kind(..) => {}
        }
    }
    Ok(())
}
fn app(fun: Name, args: Vec<Liquid>) -> Liquid {
    Liquid::new(LiquidNode::App { fun, args }, Some(default_location()))
}
fn int(n: impl Into<BigInt>) -> Liquid {
    Liquid::literal(Literal::Int(DecimalInt(n.into())))
}
fn boolean(b: bool) -> Liquid {
    Liquid::literal(Literal::Bool(b))
}
fn float(f: f64) -> Liquid {
    Liquid::literal(Literal::from_float(f))
}
fn eq(l: &Liquid, r: &Liquid) -> bool {
    // The source comparator deliberately accepts matching application
    // prefixes. Deduplicate shared DAG pairs while retaining that quirk.
    let mut work = vec![(l, r)];
    let mut seen = HashSet::new();
    while let Some((l, r)) = work.pop() {
        if !seen.insert((
            std::sync::Arc::as_ptr(&l.node),
            std::sync::Arc::as_ptr(&r.node),
        )) {
            continue;
        }
        match (&*l.node, &*r.node) {
            (LiquidNode::App { fun: a, args: xs }, LiquidNode::App { fun: b, args: ys })
                if a == b =>
            {
                work.extend(xs.iter().zip(ys))
            }
            (LiquidNode::App { .. }, _) | (_, LiquidNode::App { .. }) => return false,
            _ if !l.source_eq(r) => return false,
            _ => {}
        }
    }
    true
}
fn builtin(n: &Name, s: &str) -> bool {
    n.pretty() == s && *n.id() == BigInt::from(0)
}
fn is_true(l: &Liquid) -> bool {
    matches!(
        &*l.node,
        LiquidNode::Literal {
            literal: Literal::Bool(true)
        }
    )
}
fn is_false(l: &Liquid) -> bool {
    matches!(
        &*l.node,
        LiquidNode::Literal {
            literal: Literal::Bool(false)
        }
    )
}
fn is_int(l: &Liquid, n: i64) -> bool {
    matches!(&*l.node, LiquidNode::Literal { literal: Literal::Int(i) } if i.0 == BigInt::from(n))
}
fn is_float(l: &Liquid, n: f64) -> bool {
    matches!(&*l.node, LiquidNode::Literal { literal: Literal::Float(b) } if f64::from_bits(*b) == n)
}
fn fold_int(op: &str, a: &BigInt, b: &BigInt) -> Option<Liquid> {
    // The source display function uses truncating quotient/remainder even
    // though its actual runtime and SMT semantics use signed floor division.
    // Preserve this only in the non-authoritative display path.
    Some(match op {
        "+" => int(a + b),
        "-" => int(a - b),
        "*" => int(a * b),
        "/" if b.sign() != Sign::NoSign => int(a / b),
        "%" if b.sign() != Sign::NoSign => int(a % b),
        ">" => boolean(a > b),
        ">=" => boolean(a >= b),
        "<" => boolean(a < b),
        "<=" => boolean(a <= b),
        "!=" => boolean(a != b),
        _ => return None,
    })
}
fn fold_float(op: &str, a: f64, b: f64) -> Option<Liquid> {
    Some(match op {
        "+" => float(a + b),
        "-" => float(a - b),
        "*" => float(a * b),
        "/" if b != 0.0 => float(a / b),
        ">" => boolean(a > b),
        ">=" => boolean(a >= b),
        "<" => boolean(a < b),
        "<=" => boolean(a <= b),
        "!=" => boolean(a != b),
        _ => return None,
    })
}
impl Display<'_> {
    fn expr(&mut self, e: &Liquid, depth: usize) -> Result<Liquid> {
        self.tick(depth)?;
        let LiquidNode::App { fun, args } = &*e.node else {
            return Ok(e.clone());
        };
        let xs = args
            .iter()
            .map(|a| self.expr(a, depth + 1))
            .collect::<Result<Vec<_>>>()?;
        if builtin(fun, "&&") || builtin(fun, "||") {
            let a = xs.first().ok_or(DisplayError::MalformedApplication)?;
            // Python's boolean short-circuit means a malformed unary &&/||
            // can still simplify if its first literal decides the result.
            let and = builtin(fun, "&&");
            if (and && is_false(a)) || (!and && is_true(a)) {
                return Ok(boolean(!and));
            }
            let b = xs.get(1).ok_or(DisplayError::MalformedApplication)?;
            if and {
                if is_false(b) {
                    return Ok(boolean(false));
                }
                if is_true(a) {
                    return Ok(b.clone());
                }
                if is_true(b) || eq(a, b) {
                    return Ok(a.clone());
                }
            } else {
                if is_true(b) {
                    return Ok(boolean(true));
                }
                if is_false(a) {
                    return Ok(b.clone());
                }
                if is_false(b) || eq(a, b) {
                    return Ok(a.clone());
                }
            }
        }
        if builtin(fun, "!")
            && let [a] = xs.as_slice()
        {
            if is_true(a) {
                return Ok(boolean(false));
            }
            if is_false(a) {
                return Ok(boolean(true));
            }
            if let LiquidNode::App { fun: f, args: a } = &*a.node
                && builtin(f, "!")
                && a.len() == 1
            {
                return Ok(a[0].clone());
            }
        }
        if let [a, b] = xs.as_slice() {
            if builtin(fun, "==") && eq(a, b) {
                return Ok(boolean(true));
            }
            let folded = match (&*a.node, &*b.node) {
                (
                    LiquidNode::Literal {
                        literal: Literal::Int(a),
                    },
                    LiquidNode::Literal {
                        literal: Literal::Int(b),
                    },
                ) => {
                    if a.0.bits().saturating_add(b.0.bits()) > 1_000_000 {
                        return Err(DisplayError::ResourceLimit);
                    }
                    fold_int(fun.pretty(), &a.0, &b.0)
                }
                (
                    LiquidNode::Literal {
                        literal: Literal::Float(a),
                    },
                    LiquidNode::Literal {
                        literal: Literal::Float(b),
                    },
                ) => fold_float(fun.pretty(), f64::from_bits(*a), f64::from_bits(*b)),
                _ => None,
            };
            if let Some(folded) = folded {
                return Ok(folded);
            }
            if builtin(fun, "+") {
                if is_int(a, 0) {
                    return Ok(b.clone());
                }
                if is_int(b, 0) {
                    return Ok(a.clone());
                }
                if is_float(a, 0.0) {
                    return Ok(b.clone());
                }
                if is_float(b, 0.0) {
                    return Ok(a.clone());
                }
            }
            if builtin(fun, "-") {
                if is_int(b, 0) || is_float(b, 0.0) {
                    return Ok(a.clone());
                }
                if eq(a, b) {
                    return Ok(int(0));
                }
            }
            if builtin(fun, "*") {
                if is_int(a, 0) || is_int(b, 0) {
                    return Ok(int(0));
                }
                if is_int(a, 1) {
                    return Ok(b.clone());
                }
                if is_int(b, 1) {
                    return Ok(a.clone());
                }
                if is_float(a, 1.0) {
                    return Ok(b.clone());
                }
                if is_float(b, 1.0) {
                    return Ok(a.clone());
                }
            }
        }
        // Source simplification reconstructs applications with default loc.
        Ok(app(fun.clone(), xs))
    }
}
fn liquid_vars(l: &Liquid) -> HashSet<Name> {
    let mut work = vec![l];
    let mut seen = HashSet::new();
    let mut names = HashSet::new();
    while let Some(l) = work.pop() {
        if !seen.insert(std::sync::Arc::as_ptr(&l.node)) {
            continue;
        }
        match &*l.node {
            LiquidNode::Var { name } => {
                names.insert(name.clone());
            }
            LiquidNode::App { fun, args } => {
                names.insert(fun.clone());
                work.extend(args);
            }
            // Exactly source liquid_free_vars: Horn args aren't walked.
            _ => {}
        }
    }
    names
}
fn free(l: &Liquid, n: &Name) -> bool {
    liquid_vars(l).contains(n)
}
fn used(c: &Constraint, n: &Name) -> bool {
    let mut work = vec![c];
    let mut seen = HashSet::new();
    while let Some(c) = work.pop() {
        if !seen.insert(std::sync::Arc::as_ptr(&c.0)) {
            continue;
        }
        match &*c.0 {
            ConstraintNode::Liquid { expr, .. } => {
                if free(expr, n) {
                    return true;
                }
            }
            ConstraintNode::Reflected { body, seq, .. } => {
                if free(body, n) {
                    return true;
                }
                work.push(seq);
            }
            ConstraintNode::Implication {
                name, pred, seq, ..
            } if name != n => {
                if free(pred, n) {
                    return true;
                }
                work.push(seq);
            }
            ConstraintNode::Conjunction { left, right, .. } => {
                work.push(left);
                work.push(right);
            }
            // Source uninterpreted binder makes is_used false even if
            // the sequence uses the name. Shadowing also stops traversal.
            _ => {}
        }
    }
    false
}
fn used_vars(l: &Liquid) -> HashSet<Name> {
    liquid_vars(l)
        .into_iter()
        .filter(|n| {
            !matches!(
                n.pretty(),
                "==" | "!="
                    | "<"
                    | "<="
                    | ">"
                    | ">="
                    | "!"
                    | "&&"
                    | "||"
                    | "+"
                    | "-"
                    | "*"
                    | "/"
                    | "%"
                    | "-->"
                    | "ite"
                    | "String_len"
                    | "Set_empty"
                    | "Set_sng"
                    | "Set_cup"
                    | "Set_cap"
                    | "Set_dif"
                    | "Set_mem"
                    | "Set_sub"
            )
        })
        .collect()
}
impl Display<'_> {
    fn flatten(&mut self, l: &Liquid) -> Result<Vec<Liquid>> {
        let mut work = vec![(l, 0)];
        let mut out = vec![];
        while let Some((l, depth)) = work.pop() {
            self.tick(depth)?;
            match &*l.node {
                LiquidNode::App { fun, args } if builtin(fun, "&&") && args.len() == 2 => {
                    work.push((&args[1], depth + 1));
                    work.push((&args[0], depth + 1));
                }
                _ if is_true(l) => {}
                _ => out.push(l.clone()),
            }
        }
        Ok(out)
    }
}
fn rebuild(parts: Vec<Liquid>) -> Liquid {
    let mut it = parts.into_iter();
    let first = it.next().unwrap_or_else(|| boolean(true));
    it.fold(first, |l, r| app(Name::new("&&", 0), vec![l, r]))
}
fn with_loc(l: &Liquid, loc: Option<Location>) -> Liquid {
    match &*l.node {
        LiquidNode::Literal { .. } | LiquidNode::Var { .. } | LiquidNode::App { .. } => Liquid {
            node: l.node.clone(),
            loc,
        },
        _ => l.clone(),
    }
}
enum Substitution<'a> {
    Variable(&'a Name, &'a Liquid),
    Term(&'a Liquid, &'a Liquid),
}
impl Display<'_> {
    fn substitute_liquid(
        &mut self,
        l: &Liquid,
        sub: &Substitution,
        depth: usize,
    ) -> Result<Liquid> {
        self.tick(depth)?;
        if let Substitution::Term(old, new) = sub
            && eq(l, old)
        {
            return Ok(with_loc(new, l.loc.clone()));
        }
        match &*l.node {
            LiquidNode::Var { name } => match sub {
                Substitution::Variable(n, r) if *n == name => Ok(with_loc(r, l.loc.clone())),
                _ => Ok(l.clone()),
            },
            LiquidNode::App { fun, args } => {
                let args = args
                    .iter()
                    .map(|a| self.substitute_liquid(a, sub, depth + 1))
                    .collect::<Result<Vec<_>>>()?;
                let fun = match sub {
                    Substitution::Variable(n, r) if *n == fun => match &*r.node {
                        LiquidNode::Var { name } => name.clone(),
                        _ => return Err(DisplayError::InvalidSubstitution),
                    },
                    _ => fun.clone(),
                };
                Ok(Liquid::new(LiquidNode::App { fun, args }, l.loc.clone()))
            }
            _ => match sub {
                Substitution::Variable(n, r) => l
                    .substitute(r, n)
                    .map_err(|_| DisplayError::InvalidSubstitution),
                Substitution::Term(..) => Ok(l.clone()),
            },
        }
    }
    fn substitute_constraint(
        &mut self,
        c: &Constraint,
        sub: &Substitution,
        depth: usize,
    ) -> Result<Constraint> {
        self.tick(depth)?;
        use ConstraintNode::*;
        Ok(Constraint::new(match &*c.0 {
            Liquid { expr, loc } => Liquid {
                expr: self.substitute_liquid(expr, sub, depth + 1)?,
                loc: loc.clone(),
            },
            Conjunction { left, right, loc } => Conjunction {
                left: self.substitute_constraint(left, sub, depth + 1)?,
                right: self.substitute_constraint(right, sub, depth + 1)?,
                loc: loc.clone(),
            },
            Implication {
                name,
                base,
                pred,
                seq,
                loc,
            } => {
                if matches!(sub,Substitution::Variable(n,_) if *n==name) {
                    return Ok(c.clone());
                }
                Implication {
                    name: name.clone(),
                    base: base.clone(),
                    pred: self.substitute_liquid(pred, sub, depth + 1)?,
                    seq: self.substitute_constraint(seq, sub, depth + 1)?,
                    loc: loc.clone(),
                }
            }
            Uninterpreted {
                name,
                ty,
                seq,
                is_refinement,
            } => Uninterpreted {
                name: name.clone(),
                ty: ty.clone(),
                seq: self.substitute_constraint(seq, sub, depth + 1)?,
                is_refinement: *is_refinement,
            },
            Reflected {
                name,
                ty,
                params,
                body,
                seq,
            } => Reflected {
                name: name.clone(),
                ty: ty.clone(),
                params: params.clone(),
                body: self.substitute_liquid(body, sub, depth + 1)?,
                seq: self.substitute_constraint(seq, sub, depth + 1)?,
            },
            TypeVariable { .. } => return Err(DisplayError::UnsupportedConstraint),
        }))
    }
}
fn propagate_loc(c: Constraint, loc: &Option<Location>) -> Constraint {
    let Some(loc) = loc else { return c };
    let replace = |existing: &Option<Location>| {
        existing.is_none()
            || (matches!(loc, Location::File { .. })
                && !matches!(existing, Some(Location::File { .. })))
    };
    match &*c.0 {
        ConstraintNode::Liquid {
            expr,
            loc: existing,
        } if replace(existing) => Constraint::liquid(expr.clone(), Some(loc.clone())),
        ConstraintNode::Implication {
            name,
            base,
            pred,
            seq,
            loc: existing,
        } if replace(existing) => imply(
            name.clone(),
            base.clone(),
            pred.clone(),
            seq.clone(),
            Some(loc.clone()),
        ),
        ConstraintNode::Conjunction {
            left,
            right,
            loc: existing,
        } if replace(existing) => Constraint::new(ConstraintNode::Conjunction {
            left: left.clone(),
            right: right.clone(),
            loc: Some(loc.clone()),
        }),
        _ => c,
    }
}
fn imply(
    name: Name,
    base: Type,
    pred: Liquid,
    seq: Constraint,
    loc: Option<Location>,
) -> Constraint {
    Constraint::new(ConstraintNode::Implication {
        name,
        base,
        pred,
        seq,
        loc,
    })
}
fn equality_parts(l: &Liquid) -> Option<(&Liquid, &Liquid)> {
    match &*l.node {
        LiquidNode::App { fun, args } if builtin(fun, "==") && args.len() == 2 => {
            Some((&args[0], &args[1]))
        }
        _ => None,
    }
}
fn alpha_equal(l: &Liquid, r: &Liquid) -> bool {
    let mut work = vec![(l, r)];
    let mut seen = HashSet::new();
    while let Some((l, r)) = work.pop() {
        if !seen.insert((
            std::sync::Arc::as_ptr(&l.node),
            std::sync::Arc::as_ptr(&r.node),
        )) {
            continue;
        }
        match (&*l.node, &*r.node) {
            (LiquidNode::Literal { .. }, LiquidNode::Literal { .. }) if eq(l, r) => {}
            (LiquidNode::Var { name: a }, LiquidNode::Var { name: b }) if a == b => {}
            (LiquidNode::App { fun: a, args: xs }, LiquidNode::App { fun: b, args: ys })
                if a.pretty() == b.pretty() && xs.len() == ys.len() =>
            {
                work.extend(xs.iter().zip(ys))
            }
            _ => return false,
        }
    }
    true
}
impl Display<'_> {
    fn simplify_conclusion(&mut self, p: &Liquid, c: &Liquid) -> Result<Liquid> {
        let premise = self.flatten(p)?;
        let mut result = vec![];
        for v in self.flatten(c)? {
            let mut found = false;
            for q in &premise {
                self.tick(0)?;
                if alpha_equal(&v, q) {
                    found = true;
                    break;
                }
            }
            if !found {
                result.push(v);
            }
        }
        Ok(rebuild(result))
    }
}
impl Display<'_> {
    fn constraint(&mut self, c: &Constraint, preserve: bool, depth: usize) -> Result<Constraint> {
        self.tick(depth)?;
        use ConstraintNode::*;
        match &*c.0 {
            Liquid { expr, loc } => Ok(Constraint::liquid(
                if preserve {
                    expr.clone()
                } else {
                    self.expr(expr, depth + 1)?
                },
                loc.clone(),
            )),
            Conjunction { left, right, loc } => {
                let l = self.constraint(left, preserve, depth + 1)?;
                let r = self.constraint(right, preserve, depth + 1)?;
                if l.source_eq(&r) || matches!(&*l.0,Liquid{expr,..} if is_false(expr)) {
                    return Ok(l);
                }
                if matches!(&*r.0,Liquid{expr,..} if is_false(expr)) {
                    return Ok(r);
                }
                if l.is_literal_true() {
                    return Ok(r);
                }
                if r.is_literal_true() {
                    return Ok(l);
                }
                Ok(Constraint::new(Conjunction {
                    left: l,
                    right: r,
                    loc: loc.clone(),
                }))
            }
            Implication {
                name,
                base,
                pred,
                seq,
                loc,
            } => {
                if is_true(pred) && seq.source_eq(&Constraint::truth(true)) {
                    return Ok(seq.clone());
                }
                let conjuncts = self.flatten(pred)?;
                let mut selected = None;
                for (i, p) in conjuncts.iter().enumerate() {
                    if let Some((a, b)) = equality_parts(p) {
                        if matches!(&*a.node,LiquidNode::Var{name:n} if n==name) {
                            selected = Some((i, Substitution::Variable(name, b)));
                            break;
                        }
                        if matches!(&*b.node,LiquidNode::Var{name:n} if n==name) {
                            selected = Some((i, Substitution::Variable(name, a)));
                            break;
                        }
                    }
                }
                if selected.is_none() {
                    for (i, p) in conjuncts.iter().enumerate() {
                        if let Some((a, b)) = equality_parts(p) {
                            let (ha, hb) = (free(a, name), free(b, name));
                            if ha && !hb {
                                selected = Some((i, Substitution::Term(a, b)));
                                break;
                            }
                            if hb && !ha {
                                selected = Some((i, Substitution::Term(b, a)));
                                break;
                            }
                        }
                    }
                }
                if let Some((i, sub)) = selected {
                    let rest = conjuncts
                        .iter()
                        .enumerate()
                        .filter(|(j, _)| *j != i)
                        .map(|(_, x)| self.substitute_liquid(x, &sub, depth + 1))
                        .collect::<Result<Vec<_>>>()?;
                    let subs_seq = self.substitute_constraint(seq, &sub, depth + 1)?;
                    // Variable equalities always eliminate the original binder.
                    // Term equalities retain it if references remain.
                    let new_pred = self.expr(&rebuild(rest.clone()), depth + 1)?;
                    let remove = matches!(sub, Substitution::Variable(..))
                        || (!free(&new_pred, name) && !used(&subs_seq, name));
                    if remove {
                        if rest.is_empty() {
                            return Ok(propagate_loc(
                                self.constraint(&subs_seq, preserve, depth + 1)?,
                                loc,
                            ));
                        }
                        let n = Name::new("_", self.fresh.fresh());
                        return self.constraint(
                            &imply(n, Type::builtin("Bool"), new_pred, subs_seq, loc.clone()),
                            preserve,
                            depth + 1,
                        );
                    }
                    return self.constraint(
                        &imply(name.clone(), base.clone(), new_pred, subs_seq, loc.clone()),
                        preserve,
                        depth + 1,
                    );
                }
                let mut cont = self.constraint(seq, preserve, depth + 1)?;
                let pred = self.expr(pred, depth + 1)?;
                let iname_used = used(&cont, name);
                if let Liquid { expr, loc } = &*cont.0
                    && !preserve
                {
                    let simplified = self.simplify_conclusion(&pred, expr)?;
                    if !eq(&simplified, expr) {
                        cont = Constraint::liquid(self.expr(&simplified, depth + 1)?, loc.clone());
                    }
                }
                if !iname_used && used_vars(&pred).iter().all(|n| n == name) {
                    return Ok(propagate_loc(cont, loc));
                }
                Ok(imply(name.clone(), base.clone(), pred, cont, loc.clone()))
            }
            Uninterpreted {
                name,
                ty,
                seq,
                is_refinement,
            } => Ok(Constraint::new(Uninterpreted {
                name: name.clone(),
                ty: ty.clone(),
                seq: self.constraint(seq, preserve, depth + 1)?,
                is_refinement: *is_refinement,
            })),
            Reflected {
                name,
                ty,
                params,
                body,
                seq,
            } => {
                let cont = self.constraint(seq, preserve, depth + 1)?;
                Ok(Constraint::new(Reflected {
                    name: name.clone(),
                    ty: ty.clone(),
                    params: params.clone(),
                    body: self.expr(body, depth + 1)?,
                    seq: cont,
                }))
            }
            TypeVariable { .. } => Ok(c.clone()),
        }
    }
    fn fixpoint(&mut self, c: &Constraint, preserve: bool, max_steps: usize) -> Result<Constraint> {
        let mut cur = c.clone();
        for _ in 0..max_steps.min(PASSES) {
            let next = self.constraint(&cur, preserve, 0)?;
            check_shape(Shape::Vc(&next))?;
            if next.source_eq(&cur) {
                return Ok(cur);
            }
            cur = next;
        }
        Ok(cur)
    }
}

fn conclusion_vars(c: &Constraint) -> HashSet<Name> {
    let mut work = vec![c];
    let mut seen = HashSet::new();
    let mut vars = HashSet::new();
    while let Some(c) = work.pop() {
        if !seen.insert(std::sync::Arc::as_ptr(&c.0)) {
            continue;
        }
        match &*c.0 {
            ConstraintNode::Liquid { expr, .. } => vars.extend(used_vars(expr)),
            ConstraintNode::Implication { seq, .. }
            | ConstraintNode::Uninterpreted { seq, .. }
            | ConstraintNode::Reflected { seq, .. } => work.push(seq),
            ConstraintNode::Conjunction { left, right, .. } => {
                work.push(left);
                work.push(right);
            }
            ConstraintNode::TypeVariable { .. } => {}
        }
    }
    vars
}
/// innermost source goal; conjunctions don't have one single goal.
pub fn constraint_goal(c: &Constraint) -> Option<&Liquid> {
    let mut c = c;
    loop {
        match &*c.0 {
            ConstraintNode::Liquid { expr, .. } => return Some(expr),
            ConstraintNode::Implication { seq, .. }
            | ConstraintNode::Uninterpreted { seq, .. }
            | ConstraintNode::Reflected { seq, .. } => c = seq,
            _ => return None,
        }
    }
}
fn extract_bound(l: &Liquid) -> Option<(&Name, bool, &BigInt)> {
    let LiquidNode::App { fun, args } = &*l.node else {
        return None;
    };
    let [a, b] = args.as_slice() else { return None };
    let op = fun.pretty();
    if !matches!(op, ">" | ">=" | "<" | "<=") {
        return None;
    }
    // Source bounds helper records strictness but treats each of the
    // comparison operands as the first/second bound in encounter order,
    // even when both point in the same direction. Keep this display quirk.
    match (&*a.node, &*b.node) {
        (
            LiquidNode::Var { name },
            LiquidNode::Literal {
                literal: Literal::Int(n),
            },
        )
        | (
            LiquidNode::Literal {
                literal: Literal::Int(n),
            },
            LiquidNode::Var { name },
        ) => Some((name, matches!(op, ">" | "<"), &n.0)),
        _ => None,
    }
}
fn extract_equality(l: &Liquid) -> Option<(&Name, &Liquid)> {
    let (a, b) = equality_parts(l)?;
    if let LiquidNode::Var { name } = &*a.node {
        return Some((name, b));
    }
    if let LiquidNode::Var { name } = &*b.node {
        return Some((name, a));
    }
    None
}
impl Display<'_> {
    fn contradict(&mut self, a: &Liquid, b: &Liquid) -> Result<bool> {
        let mut xs = self.flatten(a)?;
        if xs.is_empty() {
            xs.push(a.clone());
        }
        let mut ys = self.flatten(b)?;
        if ys.is_empty() {
            ys.push(b.clone());
        }
        for x in &xs {
            for y in &ys {
                self.tick(0)?;
                if let (Some((n, l)), Some((m, r))) = (extract_equality(x), extract_equality(y))
                    && n == m
                    && !alpha_equal(l, r)
                {
                    return Ok(true);
                }
                if let (Some((n, sl, lo)), Some((m, _su, hi))) =
                    (extract_bound(x), extract_bound(y))
                    && n == m
                    && (if sl { lo >= hi } else { lo > hi })
                {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }
    fn inert(&mut self, c: &Constraint, depth: usize) -> Result<Constraint> {
        self.tick(depth)?;
        use ConstraintNode::*;
        match &*c.0 {
            Uninterpreted {
                name,
                ty,
                seq,
                is_refinement,
            } => {
                return Ok(Constraint::new(Uninterpreted {
                    name: name.clone(),
                    ty: ty.clone(),
                    seq: self.inert(seq, depth + 1)?,
                    is_refinement: *is_refinement,
                }));
            }
            Reflected {
                name,
                ty,
                params,
                body,
                seq,
            } => {
                return Ok(Constraint::new(Reflected {
                    name: name.clone(),
                    ty: ty.clone(),
                    params: params.clone(),
                    body: body.clone(),
                    seq: self.inert(seq, depth + 1)?,
                }));
            }
            _ => {}
        }
        let mut parts = vec![];
        let mut goal = c;
        while let Implication {
            name,
            base,
            pred,
            seq,
            loc,
        } = &*goal.0
        {
            self.tick(depth + parts.len())?;
            parts.push((name, base, pred, loc));
            goal = seq;
        }
        let vars = conclusion_vars(goal);
        let mut kept = vec![];
        for (i, (n, b, p, l)) in parts.iter().enumerate() {
            let mut keep = is_false(&self.expr(p, depth + 1)?);
            if !keep {
                for (j, (_, _, other, _)) in parts.iter().enumerate() {
                    if i != j && self.contradict(p, other)? {
                        keep = true;
                        break;
                    }
                }
            }
            if !keep {
                let mut pred_vars = used_vars(p);
                pred_vars.insert((*n).clone());
                keep = !vars.is_disjoint(&pred_vars);
            }
            if keep {
                kept.push((n, b, p, l));
            }
        }
        Ok(kept
            .into_iter()
            .rev()
            .fold(goal.clone(), |seq, (n, b, p, l)| {
                imply((*n).clone(), (*b).clone(), (*p).clone(), seq, (*l).clone())
            }))
    }
    fn prune(
        &mut self,
        c: &Constraint,
        ignore: &HashSet<Name>,
        depth: usize,
    ) -> Result<(Constraint, HashSet<Name>)> {
        self.tick(depth)?;
        match &*c.0 {
            ConstraintNode::Liquid { expr, .. } => Ok((
                c.clone(),
                used_vars(expr).difference(ignore).cloned().collect(),
            )),
            ConstraintNode::Uninterpreted { name, seq, .. }
            | ConstraintNode::Reflected { name, seq, .. } => {
                let mut ignore = ignore.clone();
                ignore.insert(name.clone());
                self.prune(seq, &ignore, depth + 1)
            }
            ConstraintNode::Implication {
                name, pred, seq, ..
            } => {
                let (ic, mut vars) = self.prune(seq, ignore, depth + 1)?;
                let mut now: HashSet<_> = used_vars(pred).difference(ignore).cloned().collect();
                now.insert(name.clone());
                if vars.is_disjoint(&now) {
                    return Ok((ic, vars));
                }
                vars.extend(now);
                vars.remove(name);
                // Intentional source behavior: keep the original outer
                // implication (not a rebuilt wrapper around pruned child).
                Ok((c.clone(), vars))
            }
            ConstraintNode::Conjunction { left, right, loc } => {
                let (l, mut vs) = self.prune(left, ignore, depth + 1)?;
                let (r, rs) = self.prune(right, ignore, depth + 1)?;
                vs.extend(rs);
                Ok((
                    Constraint::new(ConstraintNode::Conjunction {
                        left: l,
                        right: r,
                        loc: loc.clone(),
                    }),
                    vs,
                ))
            }
            ConstraintNode::TypeVariable { .. } => Err(DisplayError::UnsupportedConstraint),
        }
    }
    fn prepare(&mut self, c: &Constraint, preserve: bool) -> Result<Constraint> {
        let mut simplified = self.fixpoint(c, preserve, PASSES)?;
        if preserve
            && let Some(s) = constraint_goal(&simplified)
            && matches!(
                &*s.node,
                LiquidNode::Literal {
                    literal: Literal::Bool(_)
                }
            )
            && !constraint_goal(c).is_some_and(|g| eq(g, s))
        {
            simplified = c.clone();
        }
        let cleaned = self.inert(&simplified, 0)?;
        Ok(self.prune(&cleaned, &HashSet::new(), 0)?.0)
    }
    fn cnf(&mut self, c: &Constraint, depth: usize) -> Result<Vec<Constraint>> {
        self.tick(depth)?;
        use ConstraintNode::*;
        match &*c.0 {
            Liquid { .. } => Ok(vec![c.clone()]),
            Conjunction { left, right, .. } => {
                let mut l = self.cnf(left, depth + 1)?;
                l.extend(self.cnf(right, depth + 1)?);
                Ok(l)
            }
            Implication { seq, .. } | Uninterpreted { seq, .. } | Reflected { seq, .. } => {
                let inners = self.cnf(seq, depth + 1)?;
                let mut out = vec![];
                for seq in inners {
                    self.tick(depth)?;
                    out.push(Constraint::new(match &*c.0 {
                        Implication {
                            name,
                            base,
                            pred,
                            loc,
                            ..
                        } => Implication {
                            name: name.clone(),
                            base: base.clone(),
                            pred: pred.clone(),
                            seq,
                            loc: loc.clone(),
                        },
                        Uninterpreted {
                            name,
                            ty,
                            is_refinement,
                            ..
                        } => Uninterpreted {
                            name: name.clone(),
                            ty: ty.clone(),
                            seq,
                            is_refinement: *is_refinement,
                        },
                        Reflected {
                            name,
                            ty,
                            params,
                            body,
                            ..
                        } => Reflected {
                            name: name.clone(),
                            ty: ty.clone(),
                            params: params.clone(),
                            body: body.clone(),
                            seq,
                        },
                        _ => unreachable!(),
                    }));
                }
                Ok(out)
            }
            TypeVariable { .. } => Err(DisplayError::UnsupportedConstraint),
        }
    }
    fn lines(&mut self, c: &Constraint, depth: usize, out: &mut Vec<String>) -> Result<()> {
        self.tick(depth)?;
        use ConstraintNode::*;
        match &*c.0 {
            Liquid { expr, .. } => out.push(expr.to_string()),
            Uninterpreted { name, ty, seq, .. } => {
                out.push(format!("fun {name} : {ty}"));
                self.lines(seq, depth + 1, out)?;
            }
            Reflected {
                name,
                ty,
                params,
                seq,
                ..
            } => {
                out.push(format!(
                    "reflected {name}({}) : {ty}",
                    params
                        .iter()
                        .map(ToString::to_string)
                        .collect::<Vec<_>>()
                        .join(", ")
                ));
                self.lines(seq, depth + 1, out)?;
            }
            Implication {
                name,
                base,
                pred,
                seq,
                ..
            } => {
                let trivial = is_true(pred);
                if used(seq, name) {
                    out.push(if trivial {
                        format!("∀{name}:{base}")
                    } else {
                        format!("∀{name}:{base} | {pred}")
                    });
                } else if !trivial {
                    out.push(format!("{name}:_ | {pred}"));
                }
                if !matches!(&*seq.0, Implication { .. }) {
                    out.push("====>".into());
                }
                self.lines(seq, depth + 1, out)?;
            }
            _ => return Err(DisplayError::UnsupportedConstraint),
        }
        Ok(())
    }
    fn render(
        &mut self,
        c: &Constraint,
        simplify: Option<bool>,
        separator: &str,
    ) -> Result<String> {
        let mut out = vec![];
        for part in self.cnf(c, 0)? {
            if constraint_goal(&part).is_some_and(is_true) {
                continue;
            }
            let part = if let Some(preserve) = simplify {
                self.prepare(&part, preserve)?
            } else {
                part
            };
            let mut lines = vec![];
            self.lines(&part, 0, &mut lines)?;
            out.push(lines.join("\n"));
        }
        Ok(out.join(separator))
    }
}
/// Pure source expression simplification. No SMT translation or proof.
pub fn simplify_expr(e: &Liquid) -> Result<Liquid> {
    check_shape(Shape::Expr(e))?;
    Display::new(&mut FreshCounter::default()).expr(e, 0)
}
pub fn prepare_vc_for_display(
    c: &Constraint,
    preserve_goal: bool,
    fresh: &mut FreshCounter,
) -> Result<Constraint> {
    check_shape(Shape::Vc(c))?;
    Display::new(fresh).prepare(c, preserve_goal)
}
pub fn render_constraint_for_display(c: &Constraint, fresh: &mut FreshCounter) -> Result<String> {
    check_shape(Shape::Vc(c))?;
    let text = Display::new(fresh).render(c, None, "\n\n")?;
    Ok(if text.is_empty() { "true".into() } else { text })
}
pub fn pretty_print_constraint(
    c: &Constraint,
    preserve_goal: bool,
    fresh: &mut FreshCounter,
) -> Result<String> {
    check_shape(Shape::Vc(c))?;
    let text = Display::new(fresh).render(c, Some(preserve_goal), "\n+--------------------+\n")?;
    Ok(format!(
        "\n+-----Constraint-----+\n{text}\n+---------//---------+\n"
    ))
}
pub fn vc_simplification_steps(
    c: &Constraint,
    max_steps: usize,
    fresh: &mut FreshCounter,
) -> Result<Vec<(String, String)>> {
    check_shape(Shape::Vc(c))?;
    let mut d = Display::new(fresh);
    let mut stages = vec![("Original".into(), c.clone())];
    let mut cur = c.clone();
    for i in 0..max_steps.min(PASSES) {
        let next = d.constraint(&cur, false, 0)?;
        check_shape(Shape::Vc(&next))?;
        if next.source_eq(&cur) {
            break;
        }
        cur = next;
        stages.push((format!("Rewrite pass {}", i + 1), cur.clone()));
    }
    let cleaned = d.inert(&cur, 0)?;
    stages.push(("Drop inert preconditions".into(), cleaned.clone()));
    stages.push((
        "Prune unrelated context".into(),
        d.prune(&cleaned, &HashSet::new(), 0)?.0,
    ));
    let mut out: Vec<(String, String)> = vec![];
    for (label, c) in stages {
        let text = match d.render(&c, None, "\n\n") {
            Ok(text) if text.is_empty() => "true".into(),
            Ok(text) => text,
            Err(DisplayError::ResourceLimit) => return Err(DisplayError::ResourceLimit),
            Err(_) => continue,
        };
        // Source keeps the *earlier* label when consecutive renderings match.
        if out.last().is_none_or(|(_, last)| *last != text) {
            out.push((label, text));
        }
    }
    Ok(out)
}

/// Source scalar coordinates are independent of byte and UTF-16 offsets.
/// Python splitlines includes these Unicode line boundaries and keeps CRLF
/// together. The final/first scalar slices deliberately follow source order.
pub fn source_excerpt(location: &Location, source: &str, filename: &str) -> Option<String> {
    let Location::File { file, start, end } = location else {
        return None;
    };
    if file != filename
        || start.line == 0
        || end.line < start.line
        || start.column == 0
        || end.column == 0
    {
        return None;
    }
    let mut lines = vec![];
    let mut begin = 0;
    let mut chars = source.char_indices().peekable();
    while let Some((i, c)) = chars.next() {
        if matches!(
            c,
            '\n' | '\r'
                | '\u{b}'
                | '\u{c}'
                | '\u{1c}'
                | '\u{1d}'
                | '\u{1e}'
                | '\u{85}'
                | '\u{2028}'
                | '\u{2029}'
        ) {
            let mut end = i + c.len_utf8();
            if c == '\r' && chars.peek().is_some_and(|(_, ch)| *ch == '\n') {
                let (j, ch) = chars.next().expect("peeked LF");
                end = j + ch.len_utf8();
            }
            lines.push(&source[begin..end]);
            begin = end;
        }
    }
    if begin < source.len() {
        lines.push(&source[begin..]);
    }
    let mut pieces: Vec<String> = lines
        .get(start.line - 1..end.line)?
        .iter()
        .map(|x| (*x).to_owned())
        .collect();
    let last = pieces.last_mut()?;
    *last = last.chars().take(end.column - 1).collect();
    let first = pieces.first_mut()?;
    *first = first.chars().skip(start.column - 1).collect();
    let joined = pieces.concat();
    let trimmed =
        joined.trim_matches(|c: char| c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&c));
    if trimmed.is_empty() {
        None
    } else {
        Some(trimmed.into())
    }
}
pub fn shorten_excerpt(s: &str) -> String {
    if s.chars().count() > 120 {
        s.chars().take(117).collect::<String>() + "..."
    } else {
        s.into()
    }
}
pub fn location_repr(l: &Location) -> String {
    match l {
        Location::File { file, start, end } => format!(
            "FileLocation(file={}, start=({}, {}), end=({}, {}))",
            crate::vcs::python_string_repr(file),
            start.line,
            start.column,
            end.line,
            end.column
        ),
        Location::Synthesized { reason } => format!(
            "SynthesizedLocation(reason={})",
            crate::vcs::python_string_repr(reason)
        ),
    }
}

fn displayed_binders(c: &Constraint) -> HashSet<String> {
    let mut work = vec![c];
    let mut names = HashSet::new();
    let mut seen = HashSet::new();
    while let Some(c) = work.pop() {
        if !seen.insert(std::sync::Arc::as_ptr(&c.0)) {
            continue;
        }
        match &*c.0 {
            ConstraintNode::Implication { name, seq, .. } => {
                names.insert(name.to_string());
                work.push(seq);
            }
            ConstraintNode::Uninterpreted { seq, .. }
            | ConstraintNode::Reflected { seq, .. }
            | ConstraintNode::TypeVariable { seq, .. } => work.push(seq),
            ConstraintNode::Conjunction { left, right, .. } => {
                work.push(left);
                work.push(right);
            }
            ConstraintNode::Liquid { .. } => {}
        }
    }
    names
}
/// Only show authentic interpretations of arity-0 binders that remain in
/// the displayed obligation. Do not solve the simplified display constraint
/// to obtain a potentially different witness, invent unconstrained values,
/// or parse human-readable model text. The raw SAT model remains available.
pub fn render_counterexample(
    prepared: &Constraint,
    bindings: &[(String, String)],
) -> Option<String> {
    let names = displayed_binders(prepared);
    let mut shown = bindings
        .iter()
        .filter(|(n, _)| names.contains(n))
        .map(|(n, v)| {
            (
                n.chars()
                    .filter(|c| !"⁰¹²³⁴⁵⁶⁷⁸⁹".contains(*c))
                    .collect::<String>(),
                v,
            )
        })
        .collect::<Vec<_>>();
    shown.sort();
    if shown.is_empty() {
        return None;
    }
    let mut body = shown
        .iter()
        .take(8)
        .map(|(n, v)| format!("{n} = {v}"))
        .collect::<Vec<_>>()
        .join(", ");
    if shown.len() > 8 {
        body.push_str(", …");
    }
    Some(body)
}
/// Source-style refinement failure from an already rejected raw obligation.
/// The caller must only invoke this for a real invalid solver verdict.
pub fn refinement_message(
    raw: &Constraint,
    location: &Location,
    excerpt: Option<&str>,
    bindings: &[(String, String)],
    fresh: &mut FreshCounter,
) -> Result<String> {
    let prepared = prepare_vc_for_display(raw, true, fresh)?;
    let position = location_repr(location);
    let mut base = if let Some(goal) = constraint_goal(&prepared) {
        let mut message = format!("Failed to prove `{goal}` in {position}");
        if !is_false(goal) && is_false(&simplify_expr(goal)?) {
            message.push_str("\n    This condition is false for these values.");
        } else {
            message.push_str("\n    Could not establish it from the available facts:");
            message.push_str(&pretty_print_constraint(&prepared, true, fresh)?);
        }
        message
    } else {
        format!(
            "Failed to prove ({}) in {position}",
            pretty_print_constraint(&prepared, true, fresh)?
        )
    };
    if let Some(cex) = render_counterexample(&prepared, bindings) {
        base.push_str(&format!("\n    counterexample: {cex}"));
    }
    if let Some(excerpt) = excerpt.filter(|s| !s.is_empty()) {
        base = format!(
            "Required while checking `{}`.\n    {base}",
            shorten_excerpt(excerpt)
        );
    }
    Ok(base)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn display_retains_comparison_and_exact_unicode_excerpt_without_touching_raw() {
        let x = Name::new("x", 42);
        let site = Location::File {
            file: "unicode.ae".into(),
            start: crate::location::Position { line: 1, column: 2 },
            end: crate::location::Position { line: 1, column: 4 },
        };
        let goal = Liquid::new(
            LiquidNode::App {
                fun: Name::new("!=", 0),
                args: vec![
                    Liquid::new(LiquidNode::Var { name: x.clone() }, Some(site.clone())),
                    int(0),
                ],
            },
            Some(site.clone()),
        );
        let raw = imply(
            x.clone(),
            Type::builtin("Int"),
            app(Name::new("==", 0), vec![Liquid::variable(x), int(0)]),
            Constraint::liquid(goal, Some(site.clone())),
            None,
        );
        let mut fresh = FreshCounter::default();
        assert_eq!(
            constraint_goal(&prepare_vc_for_display(&raw, true, &mut fresh).unwrap())
                .unwrap()
                .to_string(),
            "(0 != 0)"
        );
        assert_eq!(
            constraint_goal(&prepare_vc_for_display(&raw, false, &mut fresh).unwrap())
                .unwrap()
                .to_string(),
            "false"
        );
        assert!(constraint_goal(&raw).unwrap().to_string().contains("x⁴²"));
        assert_eq!(
            source_excerpt(&site, "aé😀b", "unicode.ae").as_deref(),
            Some("é😀")
        );
        assert!(source_excerpt(&site, "aé😀b", "other.ae").is_none());
        assert!(
            refinement_message(&raw, &site, Some("é😀"), &[], &mut fresh)
                .unwrap()
                .contains("This condition is false for these values.")
        );
    }
    #[test]
    fn resource_boundary_preserves_raw_constraint_and_signed_display_quirk() {
        // Display arithmetic has source truncation for negative division,
        // never the logical/operational solver's signed floor rule.
        let expr = app(Name::new("/", 0), vec![int(-7), int(2)]);
        assert_eq!(simplify_expr(&expr).unwrap(), int(-3));
        let mut deep = Liquid::variable(Name::new("x", 0));
        for _ in 0..MAX_DEPTH + 2 {
            deep = app(Name::new("f", 0), vec![deep]);
        }
        assert_eq!(simplify_expr(&deep), Err(DisplayError::ResourceLimit));
        let raw = Constraint::liquid(deep, None);
        let copy = raw.clone();
        assert_eq!(
            prepare_vc_for_display(&raw, false, &mut FreshCounter::default()),
            Err(DisplayError::ResourceLimit)
        );
        assert!(std::sync::Arc::ptr_eq(&copy.0, &raw.0));
    }
}
