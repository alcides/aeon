//! Typed partial term worklist and the source's deferred existential
//! constraints. Syntactic feasibility is a necessary condition, not a proof.
//! All completed proposals still go through the ordinary compiler.
use crate::{
    ast::{CoreValue, DecimalInt, Liquid, LiquidNode, Literal, Term, TermNode, Type, TypeNode},
    bindings::BinderData,
    core_check::Checker,
    core_liquid::liquefy,
    core_typing::{TypingContext, app},
    inductives::ConstructorRegistry,
    literal_models::{self, LiteralHole, has_refinement},
    location::Location,
    name::{FreshCounter, Name},
    qualifiers::{Key, candidate_key},
};
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

type Result<T> = std::result::Result<T, String>;
const MAX_WORK: usize = 100_000;
const MAX_DEPTH: usize = 512;

fn tick(work: &mut usize, depth: usize) -> Result<()> {
    if depth > MAX_DEPTH || *work == 0 {
        return Err("search worklist resource limit".into());
    }
    *work -= 1;
    Ok(())
}
fn loc() -> Location {
    Location::Synthesized {
        reason: "tdsyn".into(),
    }
}
fn term(node: TermNode) -> Term {
    Term::new(node, loc())
}
fn binary(op: &str, a: Liquid, b: Liquid) -> Liquid {
    app(Name::new(op, 0), vec![a, b])
}
fn truth() -> Liquid {
    Liquid::literal(Literal::Bool(true))
}
fn predicate_at(ty: &Type, value: &Liquid) -> Result<Liquid> {
    match &*ty.node {
        TypeNode::Refined {
            name, refinement, ..
        } => refinement
            .substitute(value, name)
            .map_err(|e| format!("{e:?}")),
        _ => Ok(truth()),
    }
}
fn guarded(hole: &LiteralHole, mut predicate: Liquid) -> Liquid {
    for guard in hole.guards.iter().rev() {
        predicate = binary("-->", guard.clone(), predicate);
    }
    predicate
}
fn insert_binding(bindings: &mut Vec<(Name, Type)>, n: Name, ty: Type) {
    if let Some((_, old)) = bindings.iter_mut().find(|(k, _)| k == &n) {
        *old = ty;
    } else {
        bindings.push((n, ty));
    }
}
fn extend_bindings(bindings: &mut Vec<(Name, Type)>, other: &[(Name, Type)]) {
    for (n, t) in other {
        insert_binding(bindings, n.clone(), t.clone());
    }
}
fn stable_unique(predicates: impl IntoIterator<Item = Liquid>) -> Result<Vec<Liquid>> {
    let mut keys = HashSet::new();
    let mut out = vec![];
    for p in predicates {
        if out.len() >= MAX_WORK {
            return Err("search worklist resource limit".into());
        }
        let key = candidate_key(&p).map_err(|e| format!("{e:?}"))?;
        if keys.insert(key) {
            out.push(p);
        }
    }
    Ok(out)
}

struct EqualityClasses {
    index: HashMap<Key, usize>,
    parents: Vec<usize>,
    values: Vec<Option<DecimalInt>>,
}
impl EqualityClasses {
    fn new() -> Self {
        Self {
            index: HashMap::new(),
            parents: vec![],
            values: vec![],
        }
    }
    fn root(&mut self, p: &Liquid) -> Result<usize> {
        let key = candidate_key(p).map_err(|e| format!("{e:?}"))?;
        let i = if let Some(&i) = self.index.get(&key) {
            i
        } else {
            let i = self.parents.len();
            if i >= MAX_WORK {
                return Err("search equality resource limit".into());
            }
            self.index.insert(key, i);
            self.parents.push(i);
            self.values.push(match &*p.node {
                LiquidNode::Literal {
                    literal: Literal::Int(n),
                } => Some(n.clone()),
                _ => None,
            });
            i
        };
        let mut r = i;
        while self.parents[r] != r {
            r = self.parents[r];
        }
        let mut node = i;
        while self.parents[node] != node {
            let prev = self.parents[node];
            self.parents[node] = r;
            node = prev;
        }
        Ok(r)
    }
    fn join(&mut self, a: &Liquid, b: &Liquid) -> Result<bool> {
        let left = self.root(a)?;
        let right = self.root(b)?;
        if left == right {
            return Ok(false);
        }
        if let (Some(a), Some(b)) = (&self.values[left], &self.values[right])
            && a != b
        {
            return Ok(true);
        }
        self.parents[right] = left;
        if self.values[left].is_none() {
            self.values[left] = self.values[right].clone();
        }
        Ok(false)
    }
}
/// Source constant_constraints: only conjunctions of exact integer
/// equalities. Other connectives and arithmetic are opaque, even when
/// an actual solver could prove inconsistency. Ignore location, retain
/// exact name identities and full application arity in immutable keys.
pub fn conflicting_integer_equalities(predicates: &[Liquid]) -> Result<bool> {
    let mut classes = EqualityClasses::new();
    let mut pending = predicates.iter().collect::<Vec<_>>();
    let mut work = MAX_WORK;
    while let Some(p) = pending.pop() {
        tick(&mut work, 0)?;
        if let LiquidNode::App { fun, args } = &*p.node
            && args.len() == 2
        {
            if *fun == Name::new("&&", 0) {
                pending.extend(args);
            } else if *fun == Name::new("==", 0) && classes.join(&args[0], &args[1])? {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Child {
    Fun,
    Arg,
    Body,
    Cond,
    Then,
    Otherwise,
    Expr,
    Value,
    Refinement,
}
pub type Path = Vec<Child>;
pub(crate) fn edges(t: &Term) -> Vec<(Child, &Term)> {
    use Child::*;
    match &*t.node {
        TermNode::Application { fun, arg } => vec![(Fun, fun), (Arg, arg)],
        TermNode::Abstraction { body, .. }
        | TermNode::TypeAbstraction { body, .. }
        | TermNode::TypeApplication { body, .. }
        | TermNode::RefinementAbstraction { body, .. } => vec![(Body, body)],
        TermNode::If {
            cond,
            then,
            otherwise,
        } => vec![(Cond, cond), (Then, then), (Otherwise, otherwise)],
        TermNode::Annotation { expr, .. } => vec![(Expr, expr)],
        TermNode::Let {
            var_value, body, ..
        }
        | TermNode::Rec {
            var_value, body, ..
        } => vec![(Value, var_value), (Body, body)],
        TermNode::RefinementApplication { body, refinement } => {
            vec![(Body, body), (Refinement, refinement)]
        }
        _ => vec![],
    }
}
fn child_mut(node: &mut TermNode, step: Child) -> Result<&mut Term> {
    use Child::*;
    Ok(match (node, step) {
        (TermNode::Application { fun, .. }, Fun) => fun,
        (TermNode::Application { arg, .. }, Arg) => arg,
        (
            TermNode::Abstraction { body, .. }
            | TermNode::TypeAbstraction { body, .. }
            | TermNode::TypeApplication { body, .. }
            | TermNode::RefinementAbstraction { body, .. }
            | TermNode::RefinementApplication { body, .. }
            | TermNode::Let { body, .. }
            | TermNode::Rec { body, .. },
            Body,
        ) => body,
        (TermNode::If { cond, .. }, Cond) => cond,
        (TermNode::If { then, .. }, Then) => then,
        (TermNode::If { otherwise, .. }, Otherwise) => otherwise,
        (TermNode::Annotation { expr, .. }, Expr) => expr,
        (TermNode::Let { var_value, .. } | TermNode::Rec { var_value, .. }, Value) => var_value,
        (TermNode::RefinementApplication { refinement, .. }, Refinement) => refinement,
        _ => return Err("zipper path does not match term".into()),
    })
}
pub(crate) fn term_at<'a>(mut t: &'a Term, path: &[Child]) -> Result<&'a Term> {
    if path.len() > MAX_DEPTH {
        return Err("search worklist resource limit".into());
    }
    for &step in path {
        t = edges(t)
            .into_iter()
            .find(|(s, _)| *s == step)
            .ok_or("zipper path does not match term")?
            .1;
    }
    Ok(t)
}
fn substitute_at(t: &Term, path: &[Child], replacement: &Term) -> Result<Term> {
    if path.len() > MAX_DEPTH {
        return Err("search worklist resource limit".into());
    }
    let Some((&step, rest)) = path.split_first() else {
        return Ok(replacement.clone());
    };
    let mut node = (*t.node).clone();
    let child = child_mut(&mut node, step)?;
    *child = substitute_at(child, rest, replacement)?;
    Ok(Term::new(node, t.loc.clone()))
}
fn locate(t: &Term) -> Result<HashMap<Name, Path>> {
    fn visit(
        t: &Term,
        path: &mut Path,
        out: &mut HashMap<Name, Path>,
        work: &mut usize,
    ) -> Result<()> {
        tick(work, path.len())?;
        if let TermNode::Hole { name } = &*t.node {
            out.insert(name.clone(), path.clone());
        }
        for (c, sub) in edges(t) {
            path.push(c);
            visit(sub, path, out, work)?;
            path.pop();
        }
        Ok(())
    }
    let mut out = HashMap::new();
    let mut work = MAX_WORK;
    visit(t, &mut vec![], &mut out, &mut work)?;
    Ok(out)
}
pub fn substitute_holes_map(t: &Term, mapping: &HashMap<Name, Term>) -> Result<Term> {
    fn visit(
        t: &Term,
        mapping: &HashMap<Name, Term>,
        work: &mut usize,
        depth: usize,
    ) -> Result<Term> {
        tick(work, depth)?;
        if let TermNode::Hole { name } = &*t.node
            && let Some(v) = mapping.get(name)
        {
            return Ok(v.clone());
        }
        let mut node = (*t.node).clone();
        for (c, sub) in edges(t) {
            *child_mut(&mut node, c)? = visit(sub, mapping, work, depth + 1)?;
        }
        Ok(Term::new(node, t.loc.clone()))
    }
    if mapping.is_empty() {
        return Ok(t.clone());
    }
    let mut work = MAX_WORK;
    visit(t, mapping, &mut work, 0)
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct TypedHole {
    #[serde(flatten)]
    pub hole: LiteralHole,
    #[serde(default)]
    pub path: Path,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Partial {
    pub term: Term,
    pub holes: Vec<TypedHole>,
    pub depth: usize,
    #[serde(default)]
    pub constraints: Vec<Liquid>,
    #[serde(default)]
    pub expected_type: Option<Type>,
}
impl Partial {
    pub fn leaf(hole: LiteralHole) -> Self {
        Self {
            term: term(TermNode::Hole {
                name: hole.name.clone(),
            }),
            expected_type: Some(hole.expected.clone()),
            holes: vec![TypedHole { hole, path: vec![] }],
            depth: 0,
            constraints: vec![],
        }
    }
    pub fn qtt_feasible(&self, ctx: &TypingContext) -> Result<bool> {
        if let Some(ty) = &self.expected_type {
            let annotated = term(TermNode::Annotation {
                expr: self.term.clone(),
                ty: ty.clone(),
            });
            Ok(crate::linearity::check_linearity(&annotated, Some(ctx))
                .map_err(|e| format!("{e:?}"))?
                .is_empty())
        } else {
            Ok(true)
        }
    }
}
fn symbolic_term(
    t: &Term,
    children: &[TypedHole],
    registry: &ConstructorRegistry,
) -> Result<Option<Liquid>> {
    let mapping = children
        .iter()
        .map(|h| {
            (
                h.hole.name.clone(),
                term(TermNode::Var {
                    name: h.hole.name.clone(),
                }),
            )
        })
        .collect();
    liquefy(&substitute_holes_map(t, &mapping)?, registry).map_err(|e| format!("{e:?}"))
}
fn scoped_children(
    hole: &TypedHole,
    replacement: &Term,
    children: &[TypedHole],
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
) -> Result<Vec<TypedHole>> {
    let paths = locate(replacement)?;
    let mut out = vec![];
    for c in children {
        let mut guards = hole.hole.guards.clone();
        let mut t = replacement;
        let path = paths
            .get(&c.hole.name)
            .map(Vec::as_slice)
            .unwrap_or_default();
        for &step in path {
            if let TermNode::If { cond, .. } = &*t.node
                && matches!(step, Child::Then | Child::Otherwise)
            {
                let mut p = symbolic_term(cond, children, registry)?
                    .unwrap_or_else(|| Liquid::variable(Name::new("tdsyn_guard", fresh.fresh())));
                if step == Child::Otherwise {
                    p = app(Name::new("!", 0), vec![p]);
                }
                guards.push(p);
            }
            t = term_at(t, &[step])?;
        }
        let mut next = c.clone();
        next.hole.guards = guards;
        next.path = path.to_vec();
        out.push(next);
    }
    Ok(out)
}
fn add_hole_binding(
    hole: &LiteralHole,
    bindings: &mut Vec<(Name, Type)>,
    predicates: &mut Vec<Liquid>,
) -> Result<()> {
    let ty = &hole.expected;
    if !hole.guards.is_empty() && matches!(*ty.node, TypeNode::Refined { .. }) {
        insert_binding(bindings, hole.name.clone(), ty.base());
        predicates.push(guarded(
            hole,
            predicate_at(ty, &Liquid::variable(hole.name.clone()))?,
        ));
    } else {
        insert_binding(bindings, hole.name.clone(), ty.clone());
    }
    Ok(())
}
#[derive(Clone, Debug, Serialize)]
pub struct Obligations {
    pub bindings: Vec<(Name, Type)>,
    pub predicates: Vec<Liquid>,
}
fn runtime_polymorphic(ctx: &TypingContext, p: &Liquid) -> bool {
    let LiquidNode::App { fun, .. } = &*p.node else {
        return false;
    };
    let builtin = fun == &Name::new(fun.pretty(), 0)
        && matches!(
            fun.pretty(),
            "==" | "!="
                | "<"
                | "<="
                | ">"
                | ">="
                | "-->"
                | "&&"
                | "||"
                | "+"
                | "-"
                | "*"
                | "/"
                | "%"
                | "!"
                | "Set_sng"
                | "Set_cup"
                | "Set_cap"
                | "Set_dif"
                | "Set_mem"
                | "Set_sub"
        );
    !builtin && ctx.scope.entries().iter().any(|b| b.name().value()==*fun && matches!(b.data(),BinderData::Variable(t) if matches!(*t.node,TypeNode::Polymorphism{..}|TypeNode::RefinementPolymorphism{..})))
}
pub fn obligations(
    ctx: &TypingContext,
    hole: &TypedHole,
    replacement: &Term,
    children: &[TypedHole],
    actual_type: Option<&Type>,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
) -> Result<Obligations> {
    if hole.hole.refinement_domain {
        return Ok(Obligations {
            bindings: vec![],
            predicates: vec![],
        });
    }
    let mut bindings = hole.hole.bindings.clone();
    let mut predicates = hole.hole.constraints.clone();
    add_hole_binding(&hole.hole, &mut bindings, &mut predicates)?;
    for child in scoped_children(hole, replacement, children, fresh, registry)? {
        extend_bindings(&mut bindings, &child.hole.bindings);
        predicates.extend(child.hole.constraints.iter().cloned());
        add_hole_binding(&child.hole, &mut bindings, &mut predicates)?;
    }
    if bindings.len() + predicates.len() > 4096 {
        return Err("search worklist resource limit".into());
    }
    if predicates.is_empty() && !bindings.iter().any(|(_, t)| has_refinement(t)) {
        return Ok(Obligations {
            bindings,
            predicates: vec![],
        });
    }
    let inferred = if actual_type.is_none() && children.is_empty() {
        Some(
            Checker::new(fresh, registry)
                .synth(ctx, replacement)
                .map_err(|e| format!("{e:?}"))?
                .1,
        )
    } else {
        None
    };
    let value = Liquid::variable(hole.hole.name.clone());
    if let Some(ty) = actual_type.or(inferred.as_ref()) {
        predicates.push(guarded(&hole.hole, predicate_at(ty, &value)?));
    }
    if let Some(p) = symbolic_term(replacement, children, registry)?
        && !runtime_polymorphic(ctx, &p)
    {
        predicates.push(guarded(&hole.hole, binary("==", value, p)));
    }
    let predicates = stable_unique(predicates.into_iter().filter(|p| !p.source_eq(&truth())))?;
    Ok(Obligations {
        bindings,
        predicates,
    })
}
pub fn cheap_feasible(o: &Obligations) -> Result<bool> {
    let mut facts = o
        .bindings
        .iter()
        .map(|(n, t)| predicate_at(t, &Liquid::variable(n.clone())))
        .collect::<Result<Vec<_>>>()?;
    facts.extend(o.predicates.iter().cloned());
    Ok(!conflicting_integer_equalities(&facts)?)
}
#[allow(clippy::too_many_arguments)]
pub fn expand(
    ctx: &TypingContext,
    partial: &Partial,
    hole: &TypedHole,
    replacement: &Term,
    children: &[TypedHole],
    depth: usize,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
) -> Result<Partial> {
    if depth > MAX_DEPTH || partial.holes.len() + children.len() > 4096 {
        return Err("search worklist resource limit".into());
    }
    if !matches!(&*term_at(&partial.term,&hole.path)?.node,TermNode::Hole{name} if *name==hole.hole.name)
    {
        return Err("zipper path does not identify selected hole".into());
    }
    let new_term = substitute_at(&partial.term, &hole.path, replacement)?;
    let mut placed = scoped_children(hole, replacement, children, fresh, registry)?;
    for child in &mut placed {
        let mut path = hole.path.clone();
        path.extend(&child.path);
        child.path = path;
    }
    let o = obligations(ctx, hole, replacement, children, None, fresh, registry)?;
    let mut holes: Vec<_> = partial
        .holes
        .iter()
        .filter(|h| h.hole.name != hole.hole.name)
        .cloned()
        .chain(placed)
        .collect();
    for h in &mut holes {
        extend_bindings(&mut h.hole.bindings, &o.bindings);
        h.hole.constraints = stable_unique(
            h.hole
                .constraints
                .iter()
                .cloned()
                .chain(o.predicates.iter().cloned()),
        )?;
    }
    Ok(Partial {
        term: new_term,
        holes,
        depth,
        constraints: partial.constraints.clone(),
        expected_type: partial.expected_type.clone(),
    })
}
/// The source random walk disables only the expensive SMT branch, not
/// the necessary equality-conflict check.
pub fn candidate_feasible(
    ctx: &TypingContext,
    o: &Obligations,
    eager: bool,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> Result<bool> {
    Ok(cheap_feasible(o)?
        && (!eager
            || literal_models::feasible(
                ctx,
                &o.bindings,
                &o.predicates,
                fresh,
                registry,
                timeout_ms,
            )))
}

/// Cheap source literal descriptions; callers decide whether and when to
/// shuffle and prove them.
pub(crate) fn scalar_descriptions(hole: &TypedHole) -> Vec<Term> {
    let Some(base) = literal_models::base_name(&hole.hole.expected) else {
        return vec![];
    };
    let values = match base.as_str() {
        "Int" => (-2..=10)
            .map(|v| CoreValue::Int(DecimalInt(v.into())))
            .collect(),
        "Bool" => vec![CoreValue::Bool(true), CoreValue::Bool(false)],
        "Float" => [-1.0f64, -0.5, 0.0, 0.5, 1.0, 2.0]
            .into_iter()
            .map(|v| CoreValue::Float(v.to_bits()))
            .collect(),
        "String" => ["", "a", "b", "hello", " "]
            .into_iter()
            .map(|s| CoreValue::String(s.into()))
            .collect(),
        _ => return vec![],
    };
    values
        .into_iter()
        .map(|literal| {
            term(TermNode::Literal {
                literal,
                ty: Type::builtin(&base),
            })
        })
        .collect()
}

/// Ordered terminal expansions of the source's backward_lit_candidates,
/// including deferred (non-SMT) feasibility and whole partial QTT.
pub fn closed_scalar_expansions(
    ctx: &TypingContext,
    partial: &Partial,
    hole: &TypedHole,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
) -> Result<Vec<Partial>> {
    let mut out = vec![];
    for replacement in scalar_descriptions(hole) {
        let o = obligations(ctx, hole, &replacement, &[], None, fresh, registry)?;
        if !cheap_feasible(&o)? {
            continue;
        }
        let next = expand(
            ctx,
            partial,
            hole,
            &replacement,
            &[],
            partial.depth,
            fresh,
            registry,
        )?;
        if next.qtt_feasible(ctx)? {
            out.push(next);
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn int(n: i64) -> Liquid {
        Liquid::literal(Literal::Int(DecimalInt(n.into())))
    }
    fn value(n: i64) -> Term {
        term(TermNode::Literal {
            literal: CoreValue::Int(DecimalInt(n.into())),
            ty: Type::builtin("Int"),
        })
    }
    #[test]
    fn exact_conjunction_conflict_and_opaque_guards() {
        let a = Liquid::variable(Name::new("x", 101));
        let b = Liquid::variable(Name::new("x", 102));
        let left = binary("==", a.clone(), int(1));
        let right = binary("==", a.clone(), int(2));
        assert!(
            conflicting_integer_equalities(&[binary("&&", left.clone(), right.clone())]).unwrap()
        );
        assert!(
            !conflicting_integer_equalities(&[binary("||", left.clone(), right.clone())]).unwrap()
        );
        assert!(
            !conflicting_integer_equalities(&[left.clone(), binary("==", b.clone(), int(2))])
                .unwrap()
        );
        assert!(
            conflicting_integer_equalities(&[
                left,
                binary("==", a, b.clone()),
                binary("==", b, int(2))
            ])
            .unwrap()
        );
    }
    #[test]
    fn selected_zipper_preserves_sibling_and_refuses_malformed_path() {
        let h = Name::new("h", 11);
        let j = Name::new("j", 12);
        let sibling = term(TermNode::Hole { name: j.clone() });
        let root = term(TermNode::Application {
            fun: term(TermNode::Hole { name: h.clone() }),
            arg: sibling.clone(),
        });
        let p = Partial {
            term: root,
            holes: vec![
                TypedHole {
                    hole: LiteralHole::new(h.clone(), Type::builtin("Int")),
                    path: vec![Child::Fun],
                },
                TypedHole {
                    hole: LiteralHole::new(j.clone(), Type::builtin("Int")),
                    path: vec![Child::Arg],
                },
            ],
            depth: 0,
            constraints: vec![],
            expected_type: None,
        };
        let ctx = TypingContext::new(vec![]);
        let reg = ConstructorRegistry::default();
        let mut fresh = FreshCounter::default();
        let next = expand(&ctx, &p, &p.holes[0], &value(3), &[], 0, &mut fresh, &reg).unwrap();
        assert_eq!(next.holes.len(), 1);
        assert_eq!(next.holes[0].hole.name, j);
        assert!(std::sync::Arc::ptr_eq(
            &term_at(&next.term, &[Child::Arg]).unwrap().node,
            &sibling.node
        ));
        let wrong = TypedHole {
            hole: p.holes[0].hole.clone(),
            path: vec![Child::Arg],
        };
        assert!(expand(&ctx, &p, &wrong, &value(3), &[], 0, &mut fresh, &reg).is_err());
    }
    #[test]
    fn bounded_equality_walk_rejects_resource_exhaustion() {
        let values = vec![truth(); MAX_WORK + 1];
        assert!(
            conflicting_integer_equalities(&values)
                .unwrap_err()
                .contains("resource")
        );
    }
}
