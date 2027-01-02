//! Scope and specialization for SMT leaves, before reflection evaluation and
//! solver translation. A prepared clause is not a checked proof.
use crate::{
    ast::{Liquid, LiquidNode, Literal, Term, TermNode, Type, TypeNode, default_location},
    core_liquid::datatype_operation,
    core_reflection::has_copy_array_read_body,
    core_typing::{Result, TypingError, app, liquid_and},
    core_value_substitute::substitution_in_type,
    inductives::ConstructorRegistry,
    multiplicity::Multiplicity,
    name::{FreshCounter, Name},
    persistent::{PersistentMap, PersistentSequence},
    subtyping::lower_constraint_type,
    vcs::{Constraint, ConstraintNode},
};
use serde::Serialize;
use std::{
    collections::{HashMap, HashSet},
    sync::Arc,
};

pub type Reflected = (Vec<Name>, Liquid);
#[derive(Clone, Debug)]
pub struct Scope {
    pub sorts: Vec<String>,
    pub functions: PersistentMap<String, Type>,
    pub variables: PersistentMap<String, Type>,
    pub premises: PersistentSequence<Liquid>,
    pub reflected: PersistentMap<String, Reflected>,
}
impl Default for Scope {
    fn default() -> Self {
        Self {
            sorts: vec!["Top".into()],
            functions: Default::default(),
            variables: Default::default(),
            premises: Default::default(),
            reflected: Default::default(),
        }
    }
}
impl Scope {
    pub fn from_snapshot(s: ScopeSnapshot) -> Self {
        Self {
            sorts: s.sorts,
            functions: s.functions.into_iter().collect(),
            variables: s.variables.into_iter().collect(),
            premises: s.premises.into_iter().collect(),
            reflected: s.reflected.into_iter().collect(),
        }
    }
    pub fn snapshot(&self) -> ScopeSnapshot {
        ScopeSnapshot {
            sorts: self.sorts.clone(),
            functions: entries(&self.functions),
            variables: entries(&self.variables),
            premises: self.premises.iter().cloned().collect(),
            reflected: entries(&self.reflected),
        }
    }
    pub fn with_var(&self, n: &Name, t: Type) -> Self {
        Self {
            variables: self.variables.set(n.to_string(), t),
            ..self.clone()
        }
    }
    pub fn with_function(&self, n: &Name, t: Type) -> Self {
        Self {
            functions: self.functions.set(n.to_string(), t),
            ..self.clone()
        }
    }
    pub fn with_premise(&self, p: Liquid) -> Self {
        Self {
            premises: self.premises.append(p),
            ..self.clone()
        }
    }
    pub fn with_reflected(&self, n: &Name, params: Vec<Name>, body: Liquid) -> Self {
        Self {
            reflected: self.reflected.set(n.to_string(), (params, body)),
            ..self.clone()
        }
    }
}
fn entries<V: Clone>(m: &PersistentMap<String, V>) -> Vec<(String, V)> {
    m.keys()
        .map(|k| (k.clone(), m.get(k).expect("key in map").clone()))
        .collect()
}
#[derive(Clone, Debug, Serialize, serde::Deserialize)]
pub struct ScopeSnapshot {
    pub sorts: Vec<String>,
    pub functions: Vec<(String, Type)>,
    pub variables: Vec<(String, Type)>,
    pub premises: Vec<Liquid>,
    pub reflected: Vec<(String, Reflected)>,
}
#[derive(Clone, Debug)]
pub struct Clause {
    pub scope: Scope,
    pub conclusion: Liquid,
}
impl Clause {
    pub fn premise(&self) -> Liquid {
        self.scope
            .premises
            .iter()
            .cloned()
            .fold(Liquid::literal(Literal::Bool(true)), liquid_and)
    }
}
struct Budget(usize);
impl Default for Budget {
    fn default() -> Self {
        Self(1_000_000)
    }
}
impl Budget {
    fn tick(&mut self, depth: usize) -> Result<()> {
        if depth > 512 || self.0 == 0 {
            return Err(TypingError::ResourceLimit);
        }
        self.0 -= 1;
        Ok(())
    }
}
fn boolean(t: &Liquid, v: bool) -> bool {
    matches!(&*t.node,LiquidNode::Literal{literal:Literal::Bool(b)} if *b==v)
}
fn named(name: Name, args: Vec<Type>) -> Type {
    Type::new(
        TypeNode::Constructor {
            name,
            args,
            refinements: vec![],
        },
        default_location(),
    )
}
fn constructor(t: &Type) -> bool {
    matches!(*t.node, TypeNode::Constructor { .. })
}
fn base(t: &Type) -> bool {
    matches!(*t.node, TypeNode::Constructor { .. } | TypeNode::Var { .. })
}

/// Source name occurrence analysis must include bound occurrences and
/// erased predicate arguments, not only free variables. Unknown holes
/// conservatively disable the shortcut; known scopes use memoized identity.
#[derive(Default)]
struct Occurrences {
    liquids: HashMap<usize, (Liquid, Option<HashSet<Name>>)>,
    types: HashMap<usize, (Type, Option<HashSet<Name>>)>,
}
fn union(a: &mut Option<HashSet<Name>>, b: Option<HashSet<Name>>) {
    match (a.as_mut(), b) {
        (Some(a), Some(b)) => a.extend(b),
        (_, None) => *a = None,
        _ => {}
    }
}
impl Occurrences {
    fn liquid(&mut self, l: &Liquid, b: &mut Budget, d: usize) -> Result<Option<HashSet<Name>>> {
        b.tick(d)?;
        let key = Arc::as_ptr(&l.node) as usize;
        if let Some((_, v)) = self.liquids.get(&key) {
            return Ok(v.clone());
        }
        let mut names = Some(HashSet::new());
        match &*l.node {
            LiquidNode::Hole => names = None,
            LiquidNode::Unliquefiable | LiquidNode::Literal { .. } => {}
            LiquidNode::Var { name } => {
                names.as_mut().unwrap().insert(name.clone());
            }
            LiquidNode::App { fun, args } => {
                names.as_mut().unwrap().insert(fun.clone());
                for a in args {
                    union(&mut names, self.liquid(a, b, d + 1)?);
                }
            }
            LiquidNode::Horn { name, argtypes } => {
                names.as_mut().unwrap().insert(name.clone());
                for (a, t) in argtypes {
                    union(&mut names, self.liquid(a, b, d + 1)?);
                    union(&mut names, self.ty(t, b, d + 1)?);
                }
            }
        }
        self.liquids.insert(key, (l.clone(), names.clone()));
        Ok(names)
    }
    fn ty(&mut self, t: &Type, b: &mut Budget, d: usize) -> Result<Option<HashSet<Name>>> {
        b.tick(d)?;
        let key = Arc::as_ptr(&t.node) as usize;
        if let Some((_, v)) = self.types.get(&key) {
            return Ok(v.clone());
        }
        let mut names = Some(HashSet::new());
        match &*t.node {
            TypeNode::Top => {}
            TypeNode::Var { name } => {
                names.as_mut().unwrap().insert(name.clone());
            }
            TypeNode::Abstraction {
                var_name,
                var_type,
                result,
                ..
            } => {
                names.as_mut().unwrap().insert(var_name.clone());
                union(&mut names, self.ty(var_type, b, d + 1)?);
                union(&mut names, self.ty(result, b, d + 1)?);
            }
            TypeNode::Refined {
                name,
                base,
                refinement,
            } => {
                names.as_mut().unwrap().insert(name.clone());
                union(&mut names, self.ty(base, b, d + 1)?);
                union(&mut names, self.liquid(refinement, b, d + 1)?);
            }
            TypeNode::Polymorphism { name, body, .. } => {
                names.as_mut().unwrap().insert(name.clone());
                union(&mut names, self.ty(body, b, d + 1)?);
            }
            TypeNode::RefinementPolymorphism { name, sort, body } => {
                names.as_mut().unwrap().insert(name.clone());
                union(&mut names, self.ty(sort, b, d + 1)?);
                union(&mut names, self.ty(body, b, d + 1)?);
            }
            TypeNode::Constructor {
                name,
                args,
                refinements,
            } => {
                names.as_mut().unwrap().insert(name.clone());
                for a in args {
                    union(&mut names, self.ty(a, b, d + 1)?);
                }
                for p in refinements {
                    if let Some(n) = names.as_mut() {
                        n.extend(p.parameters.clone());
                    }
                    union(&mut names, self.liquid(&p.body, b, d + 1)?);
                }
            }
            TypeNode::Existential { binders, body } => {
                for (n, t) in binders {
                    if let Some(s) = names.as_mut() {
                        s.insert(n.clone());
                    }
                    union(&mut names, self.ty(t, b, d + 1)?);
                }
                union(&mut names, self.ty(body, b, d + 1)?);
            }
        }
        self.types.insert(key, (t.clone(), names.clone()));
        Ok(names)
    }
}
struct Renamer<'a> {
    old: &'a Name,
    new: &'a Name,
    fresh: &'a mut FreshCounter,
    registry: &'a ConstructorRegistry,
    occurrences: &'a mut Occurrences,
    budget: &'a mut Budget,
    memo: HashMap<usize, Constraint>,
}
impl Renamer<'_> {
    fn liquid(&mut self, l: &Liquid) -> Result<Liquid> {
        if self
            .occurrences
            .liquid(l, self.budget, 0)?
            .is_none_or(|ns| ns.contains(self.old))
        {
            Ok(l.substitute(&Liquid::variable(self.new.clone()), self.old)?)
        } else {
            Ok(l.clone())
        }
    }
    fn ty(&mut self, t: &Type) -> Result<Type> {
        if self
            .occurrences
            .ty(t, self.budget, 0)?
            .is_none_or(|ns| ns.contains(self.old))
        {
            let v = Term::new(
                TermNode::Var {
                    name: self.new.clone(),
                },
                default_location(),
            );
            let next = substitution_in_type(t, &v, self.old, self.fresh, self.registry)?;
            if !matches!(*next.node, TypeNode::Abstraction { .. }) {
                return Err(TypingError::Assertion);
            }
            Ok(next)
        } else {
            Ok(t.clone())
        }
    }
    fn visit(&mut self, c: &Constraint, d: usize) -> Result<Constraint> {
        self.budget.tick(d)?;
        let key = Arc::as_ptr(&c.0) as usize;
        if let Some(v) = self.memo.get(&key) {
            return Ok(v.clone());
        }
        let node = match &*c.0 {
            ConstraintNode::Liquid { expr, loc } => ConstraintNode::Liquid {
                expr: self.liquid(expr)?,
                loc: loc.clone(),
            },
            ConstraintNode::Conjunction { left, right, loc } => ConstraintNode::Conjunction {
                left: self.visit(left, d + 1)?,
                right: self.visit(right, d + 1)?,
                loc: loc.clone(),
            },
            ConstraintNode::Implication {
                name,
                base,
                pred,
                seq,
                loc,
            } => {
                if name == self.old || name == self.new {
                    return Ok(c.clone());
                }
                ConstraintNode::Implication {
                    name: name.clone(),
                    base: base.clone(),
                    pred: self.liquid(pred)?,
                    seq: self.visit(seq, d + 1)?,
                    loc: loc.clone(),
                }
            }
            ConstraintNode::Uninterpreted {
                name,
                ty,
                seq,
                is_refinement,
            } => {
                let seq = self.visit(seq, d + 1)?;
                ConstraintNode::Uninterpreted {
                    name: name.clone(),
                    ty: self.ty(ty)?,
                    seq,
                    is_refinement: *is_refinement,
                }
            }
            ConstraintNode::Reflected {
                name,
                ty,
                params,
                body,
                seq,
            } => {
                let body = self.liquid(body)?;
                let params = params
                    .iter()
                    .map(|n| {
                        if n == self.old {
                            self.new.clone()
                        } else {
                            n.clone()
                        }
                    })
                    .collect();
                let seq = self.visit(seq, d + 1)?;
                ConstraintNode::Reflected {
                    name: name.clone(),
                    ty: self.ty(ty)?,
                    params,
                    body,
                    seq,
                }
            }
            ConstraintNode::TypeVariable { .. } => return Err(TypingError::Assertion),
        };
        let result = Constraint::new(node);
        self.memo.insert(key, result.clone());
        Ok(result)
    }
}
pub fn rename_constraint(
    c: &Constraint,
    old: &Name,
    new: &Name,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
) -> Result<Constraint> {
    Renamer {
        old,
        new,
        fresh,
        registry,
        occurrences: &mut Occurrences::default(),
        budget: &mut Budget::default(),
        memo: HashMap::new(),
    }
    .visit(c, 0)
}

fn curried_formals(mut scope: Scope, mut t: &Type, b: &mut Budget) -> Result<Scope> {
    while let TypeNode::Abstraction {
        var_name,
        var_type,
        result,
        ..
    } = &*t.node
    {
        b.tick(0)?;
        let ty = lower_constraint_type(var_type, false)?;
        let ty = match &*ty.node {
            TypeNode::Var { name } => named(name.clone(), vec![]),
            TypeNode::Constructor { .. } => ty,
            TypeNode::Abstraction { .. }
            | TypeNode::Polymorphism { .. }
            | TypeNode::RefinementPolymorphism { .. } => Type::builtin("Int"),
            _ => return Err(TypingError::Assertion),
        };
        scope = scope.with_var(var_name, ty);
        t = result;
    }
    Ok(scope)
}
struct Flattener<'a, F> {
    fresh: &'a mut FreshCounter,
    registry: &'a ConstructorRegistry,
    used: HashSet<String>,
    trivial: HashMap<usize, (Constraint, bool)>,
    occurrences: Occurrences,
    budget: Budget,
    emit: F,
}
impl<F: FnMut(Clause, &mut FreshCounter) -> Result<bool>> Flattener<'_, F> {
    fn trivial(&mut self, c: &Constraint, d: usize) -> Result<bool> {
        self.budget.tick(d)?;
        let key = Arc::as_ptr(&c.0) as usize;
        if let Some((_, v)) = self.trivial.get(&key) {
            return Ok(*v);
        }
        let v = match &*c.0 {
            ConstraintNode::Liquid { expr, .. } => boolean(expr, true),
            ConstraintNode::Implication { pred, .. } if boolean(pred, false) => true,
            ConstraintNode::Conjunction { left, right, .. } => {
                self.trivial(left, d + 1)? && self.trivial(right, d + 1)?
            }
            ConstraintNode::Implication { seq, .. }
            | ConstraintNode::Uninterpreted { seq, .. }
            | ConstraintNode::Reflected { seq, .. } => self.trivial(seq, d + 1)?,
            _ => false,
        };
        self.trivial.insert(key, (c.clone(), v));
        Ok(v)
    }
    fn visit(&mut self, c: &Constraint, scope: Scope, d: usize) -> Result<bool> {
        self.budget.tick(d)?;
        if self.trivial(c, d)? {
            return Ok(true);
        }
        match &*c.0 {
            ConstraintNode::Liquid { expr, .. } => (self.emit)(
                Clause {
                    scope,
                    conclusion: expr.clone(),
                },
                self.fresh,
            ),
            ConstraintNode::Conjunction { left, right, .. } => {
                if !self.visit(left, scope.clone(), d + 1)? {
                    return Ok(false);
                }
                self.visit(right, scope, d + 1)
            }
            ConstraintNode::Implication {
                name,
                base: ty,
                pred,
                seq,
                ..
            } => {
                let mut n = name.clone();
                let mut pred = pred.clone();
                let mut seq = seq.clone();
                let occupied = |n: &Name, used: &HashSet<String>| {
                    let s = n.to_string();
                    used.contains(&s)
                        || scope.variables.contains_key(&s)
                        || scope.functions.contains_key(&s)
                };
                if occupied(&n, &self.used) {
                    loop {
                        self.budget.tick(d)?;
                        n = Name::new(name.pretty(), self.fresh.fresh());
                        if !occupied(&n, &self.used) {
                            break;
                        }
                    }
                    pred = pred.substitute(&Liquid::variable(n.clone()), name)?;
                    seq = Renamer {
                        old: name,
                        new: &n,
                        fresh: self.fresh,
                        registry: self.registry,
                        occurrences: &mut self.occurrences,
                        budget: &mut self.budget,
                        memo: HashMap::new(),
                    }
                    .visit(&seq, 0)?;
                }
                self.used.insert(n.to_string());
                if !base(ty) {
                    return Err(TypingError::Assertion);
                }
                let lowered = lower_constraint_type(ty, false)?;
                if !constructor(&lowered) {
                    return Err(TypingError::Assertion);
                }
                self.visit(&seq, scope.with_var(&n, lowered).with_premise(pred), d + 1)
            }
            ConstraintNode::Uninterpreted { name, ty, seq, .. } => {
                let s =
                    curried_formals(scope, ty, &mut self.budget)?.with_function(name, ty.clone());
                self.visit(seq, s, d + 1)
            }
            ConstraintNode::Reflected {
                name,
                ty,
                params,
                body,
                seq,
            } => {
                let s = curried_formals(scope, ty, &mut self.budget)?
                    .with_function(name, ty.clone())
                    .with_reflected(name, params.clone(), body.clone());
                self.visit(seq, s, d + 1)
            }
            ConstraintNode::TypeVariable { .. } => Err(TypingError::Assertion),
        }
    }
}
/// Raw scope traversal, no call facts or specialization yet. Global used names
/// span siblings, while the actual lexical scope is persistent per clause.
pub fn flatten_scoped(
    c: &Constraint,
    scope: Scope,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
) -> Result<Vec<Clause>> {
    let mut clauses = vec![];
    walk_scoped(c, scope, fresh, registry, |c, _| {
        clauses.push(c);
        Ok(true)
    })?;
    Ok(clauses)
}

/// Visit source-order leaves lazily. The callback shares the real fresh
/// counter so guarded instantiation can interleave with subsequent alpha
/// renaming; returning false stops before discharging any later sibling.
pub(crate) fn walk_scoped<F: FnMut(Clause, &mut FreshCounter) -> Result<bool>>(
    c: &Constraint,
    scope: Scope,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    emit: F,
) -> Result<()> {
    let used = scope
        .variables
        .keys()
        .chain(scope.functions.keys())
        .cloned()
        .collect();
    let mut f = Flattener {
        fresh,
        registry,
        used,
        trivial: HashMap::new(),
        occurrences: Occurrences::default(),
        budget: Budget::default(),
        emit,
    };
    f.visit(c, scope, 0)?;
    Ok(())
}
fn open_formals(mut p: Liquid, formals: &[Name], actuals: &[Liquid]) -> Result<Liquid> {
    for (n, a) in formals.iter().zip(actuals) {
        p = p.substitute(a, n)?;
    }
    Ok(p)
}
/// The source contract is conditional on every refined input domain;
/// the native/uninterpreted bottom result is never injected as a fact.
pub fn refined_return_contract(call: &Liquid, mut ty: &Type) -> Result<Option<Liquid>> {
    let LiquidNode::App { args, .. } = &*call.node else {
        return Err(TypingError::Assertion);
    };
    let mut names = vec![];
    let mut types = vec![];
    while let TypeNode::Abstraction {
        var_name,
        var_type,
        result,
        ..
    } = &*ty.node
    {
        names.push(var_name.clone());
        types.push(var_type);
        ty = result;
    }
    let TypeNode::Refined {
        name, refinement, ..
    } = &*ty.node
    else {
        return Ok(None);
    };
    if names.len() != args.len() {
        return Ok(None);
    }
    let post = open_formals(refinement.substitute(call, name)?, &names, args)?;
    if boolean(&post, true) || boolean(&post, false) {
        return Ok(None);
    }
    let mut guard = None;
    for (ty, actual) in types.into_iter().zip(args) {
        if let TypeNode::Refined {
            name, refinement, ..
        } = &*ty.node
        {
            let p = open_formals(refinement.substitute(actual, name)?, &names, args)?;
            if !boolean(&p, true) {
                guard = Some(match guard {
                    None => p,
                    Some(g) => liquid_and(g, p),
                });
            }
        }
    }
    Ok(Some(match guard {
        None => post,
        Some(g) => app(Name::new("-->", 0), vec![g, post]),
    }))
}
fn builtin(n: &str) -> bool {
    matches!(
        n,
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
}
fn internal_array(n: &Name) -> bool {
    n.id() == &0.into()
        && matches!(
            n.pretty(),
            "__array_literal" | "__array_concat" | "__array_get" | "__array_size"
        )
}
fn contract_well_scoped(
    t: &Liquid,
    scope: &Scope,
    registry: &ConstructorRegistry,
    b: &mut Budget,
    d: usize,
) -> Result<bool> {
    b.tick(d)?;
    Ok(match &*t.node {
        LiquidNode::Horn { .. } => false,
        LiquidNode::Var { name } => {
            scope.variables.contains_key(&name.to_string())
                || registry
                    .groups
                    .values()
                    .flatten()
                    .any(|n| n == name.pretty())
        }
        LiquidNode::App { fun, args } => {
            // Match Python Unicode 15 alnum and underscore distinction.
            let operator = fun
                .pretty()
                .chars()
                .all(|c| !crate::vcs::python_is_alnum(c) && c != '_');
            if !(operator
                || scope.functions.contains_key(&fun.to_string())
                || builtin(fun.pretty())
                || internal_array(fun)
                || datatype_operation(fun)?.is_some())
            {
                return Ok(false);
            }
            for a in args {
                if !contract_well_scoped(a, scope, registry, b, d + 1)? {
                    return Ok(false);
                }
            }
            true
        }
        _ => true,
    })
}
pub fn refined_return_contracts(
    expr: &Liquid,
    scope: &Scope,
    registry: &ConstructorRegistry,
) -> Result<Vec<Liquid>> {
    let mut b = Budget::default();
    let mut seen = HashSet::new();
    let mut out = vec![];
    let mut stack: Vec<_> = scope.premises.iter().collect();
    stack.reverse();
    stack.push(expr);
    while let Some(t) = stack.pop() {
        b.tick(0)?;
        if let LiquidNode::App { fun, args } = &*t.node {
            if let Some(ty) = scope.functions.get(&fun.to_string())
                && matches!(*ty.node, TypeNode::Abstraction { .. })
                && let Some(p) = refined_return_contract(t, ty)?
                && contract_well_scoped(&p, scope, registry, &mut b, 0)?
                && seen.insert(p.to_string())
            {
                out.push(p);
            }
            stack.extend(args.iter().rev());
        }
    }
    Ok(out)
}

fn token(n: &Name) -> String {
    if n.id() <= &0.into() {
        n.pretty().into()
    } else {
        format!("{}__{}", n.pretty(), n.id())
    }
}
pub fn mangle_sort_name(t: &Type) -> String {
    match &*t.node {
        TypeNode::Constructor { name, args, .. } if args.is_empty() => token(name),
        TypeNode::Constructor { name, args, .. } => format!(
            "{}_{}",
            token(name),
            args.iter()
                .map(mangle_sort_name)
                .collect::<Vec<_>>()
                .join("_")
        ),
        TypeNode::Var { name } => token(name),
        _ => t.to_string(),
    }
}
pub type Substitution = HashMap<String, Type>;
fn specialize_type(t: &Type, subst: &Substitution, b: &mut Budget, d: usize) -> Result<Type> {
    b.tick(d)?;
    let node = match &*t.node {
        TypeNode::Constructor { name, args, .. } if args.is_empty() => {
            return Ok(subst
                .get(name.pretty())
                .cloned()
                .unwrap_or_else(|| t.clone()));
        }
        TypeNode::Constructor {
            name,
            args,
            refinements,
        } => {
            let args = args
                .iter()
                .map(|a| specialize_type(a, subst, b, d + 1))
                .collect::<Result<Vec<_>>>()?;
            if !args
                .iter()
                .all(|a| base(a) || matches!(*a.node, TypeNode::Refined { .. }))
            {
                return Err(TypingError::Assertion);
            }
            TypeNode::Constructor {
                name: name.clone(),
                args,
                refinements: refinements.clone(),
            }
        }
        TypeNode::Abstraction {
            var_name,
            var_type,
            result,
            ..
        } => {
            let arg = specialize_type(var_type, subst, b, d + 1)?;
            let result = specialize_type(result, subst, b, d + 1)?;
            if !matches!(
                *arg.node,
                TypeNode::Top
                    | TypeNode::Var { .. }
                    | TypeNode::Constructor { .. }
                    | TypeNode::Refined { .. }
                    | TypeNode::Abstraction { .. }
            ) {
                return Err(TypingError::Assertion);
            }
            TypeNode::Abstraction {
                var_name: var_name.clone(),
                var_type: arg,
                result,
                multiplicity: Multiplicity::Omega,
            }
        }
        TypeNode::Polymorphism { body, .. } | TypeNode::RefinementPolymorphism { body, .. } => {
            return specialize_type(body, subst, b, d + 1);
        }
        TypeNode::Refined {
            name,
            base: bt,
            refinement,
        } => {
            let bt = specialize_type(bt, subst, b, d + 1)?;
            if !base(&bt) {
                return Err(TypingError::Assertion);
            }
            TypeNode::Refined {
                name: name.clone(),
                base: bt,
                refinement: refinement.clone(),
            }
        }
        _ => return Ok(t.clone()),
    };
    Ok(Type::new(node, t.loc.clone()))
}
pub fn specialize(t: &Type, subst: &Substitution) -> Result<Type> {
    specialize_type(t, subst, &mut Budget::default(), 0)
}
fn harvest(
    mut expected: &Type,
    actual: &Type,
    subst: &mut Substitution,
    b: &mut Budget,
    d: usize,
) -> Result<()> {
    b.tick(d)?;
    let TypeNode::Constructor {
        name: an, args: aa, ..
    } = &*actual.node
    else {
        return Err(TypingError::Assertion);
    };
    while let TypeNode::Refined { base, .. } = &*expected.node {
        expected = base;
    }
    let TypeNode::Constructor { name, args, .. } = &*expected.node else {
        return Ok(());
    };
    if args.is_empty() {
        if name
            .pretty()
            .chars()
            .next()
            .is_some_and(crate::vcs::python_is_lower)
            && !matches!(
                name.pretty(),
                "Int" | "Bool" | "Float" | "String" | "Unit" | "Top"
            )
        {
            subst.insert(name.pretty().into(), actual.clone());
        }
    } else if name == an && args.len() == aa.len() {
        for (x, y) in args.iter().zip(aa) {
            harvest(x, y, subst, b, d + 1)?;
        }
    }
    Ok(())
}
fn index<T>(xs: &[T], i: isize) -> Result<&T> {
    let j = if i < 0 {
        xs.len().checked_sub(i.unsigned_abs())
    } else {
        Some(i as usize)
    };
    j.and_then(|j| xs.get(j)).ok_or(TypingError::Index)
}
fn term_base_type(
    t: &Liquid,
    scope: &Scope,
    registry: &ConstructorRegistry,
    b: &mut Budget,
    d: usize,
) -> Result<Option<Type>> {
    b.tick(d)?;
    if let LiquidNode::App { fun, args } = &*t.node
        && let Some((kind, ctor, i)) = datatype_operation(fun)?
    {
        if kind == "$is" {
            return Ok(Some(Type::builtin("Bool")));
        }
        let carrier = term_base_type(
            args.first().ok_or(TypingError::Index)?,
            scope,
            registry,
            b,
            d + 1,
        )?;
        let fields = registry.constructor_fields(ctor).unwrap_or(&[]);
        if let Some(carrier) = carrier
            && i < fields.len().into()
        {
            let field = index(fields, isize::try_from(i).map_err(|_| TypingError::Index)?)?;
            let TypeNode::Constructor { name, args, .. } = &*carrier.node else {
                return Err(TypingError::Assertion);
            };
            if let Some(s) = field.strip_prefix('#') {
                let i = s
                    .parse::<isize>()
                    .map_err(|_| TypingError::Value("invalid datatype field index".into()))?;
                return Ok(Some(index(args, i)?.clone()));
            }
            if field == name.pretty() {
                return Ok(Some(carrier));
            }
            return Ok(Some(named(Name::unresolved(field), vec![])));
        }
    }
    Ok(match &*t.node {
        LiquidNode::Literal { literal } => Some(Type::builtin(match literal {
            Literal::Int(_) => "Int",
            Literal::Float(_) => "Float",
            Literal::Bool(_) => "Bool",
            Literal::String(_) => "String",
            Literal::Unit => "Unit",
        })),
        LiquidNode::Var { name } => scope.variables.get(&name.to_string()).cloned(),
        LiquidNode::App { fun, args } => {
            let Some(mut f) = scope.functions.get(&fun.to_string()) else {
                return Ok(None);
            };
            while let TypeNode::Polymorphism { body, .. }
            | TypeNode::RefinementPolymorphism { body, .. } = &*f.node
            {
                f = body;
            }
            for _ in args {
                let TypeNode::Abstraction { result, .. } = &*f.node else {
                    return Ok(None);
                };
                f = result;
            }
            let lowered = lower_constraint_type(f, false)?;
            constructor(&lowered).then_some(lowered)
        }
        _ => None,
    })
}
pub fn term_type(
    t: &Liquid,
    scope: &Scope,
    registry: &ConstructorRegistry,
) -> Result<Option<Type>> {
    term_base_type(t, scope, registry, &mut Budget::default(), 0)
}
#[derive(Default)]
pub struct Specializer {
    // Match source per-leaf specialization key and resolution order.
    names: HashMap<(String, Vec<String>), String>,
    budget: Budget,
}
impl Specializer {
    pub fn term(
        &mut self,
        t: &Liquid,
        scope: &mut Scope,
        registry: &ConstructorRegistry,
    ) -> Result<Liquid> {
        self.visit(t, scope, registry, 0)
    }
    fn visit(
        &mut self,
        t: &Liquid,
        scope: &mut Scope,
        registry: &ConstructorRegistry,
        d: usize,
    ) -> Result<Liquid> {
        self.budget.tick(d)?;
        let LiquidNode::App { fun, args } = &*t.node else {
            return Ok(t.clone());
        };
        let mut changed = false;
        let mut next = vec![];
        for a in args {
            let v = self.visit(a, scope, registry, d + 1)?;
            changed |= !Arc::ptr_eq(&v.node, &a.node);
            next.push(v);
        }
        let fname = fun.to_string();
        let same = || {
            if changed {
                Liquid::new(
                    LiquidNode::App {
                        fun: fun.clone(),
                        args: next.clone(),
                    },
                    t.loc.clone(),
                )
            } else {
                t.clone()
            }
        };
        let Some(fty) = scope.functions.get(&fname).cloned() else {
            return Ok(same());
        };
        if next.len() == 2
            && let Some((params, body)) = scope.reflected.get(&fname).cloned()
            && has_copy_array_read_body(&params, &body)
            && let TypeNode::Abstraction { result, .. } = &*fty.node
            && matches!(*result.node, TypeNode::Abstraction { .. })
        {
            let name = format!("{fname}__logical");
            scope.functions = scope.functions.set(name.clone(), result.clone());
            scope.reflected = scope
                .reflected
                .set(name.clone(), (params[1..].to_vec(), body));
            let t = Liquid::new(
                LiquidNode::App {
                    fun: Name::new(&name, 0),
                    args: next,
                },
                t.loc.clone(),
            );
            return self.visit(&t, scope, registry, d + 1);
        }
        let mut cur = &fty;
        let mut subst = Substitution::new();
        for arg in &next {
            let TypeNode::Abstraction {
                var_type, result, ..
            } = &*cur.node
            else {
                break;
            };
            if let Some(actual) = term_base_type(arg, scope, registry, &mut self.budget, d + 1)? {
                harvest(var_type, &actual, &mut subst, &mut self.budget, d + 1)?;
            }
            cur = result;
        }
        if subst.is_empty() {
            return Ok(same());
        }
        let mut concrete: Vec<_> = subst.values().map(mangle_sort_name).collect();
        concrete.sort();
        let key = (fname.clone(), concrete.clone());
        let sname = if let Some(s) = self.names.get(&key) {
            s.clone()
        } else {
            let s = format!("{fname}__spec__{}", concrete.join("__"));
            let ty = specialize_type(&fty, &subst, &mut self.budget, d + 1)?;
            if !matches!(*ty.node, TypeNode::Abstraction { .. }) {
                return Err(TypingError::Assertion);
            }
            scope.functions = scope.functions.set(s.clone(), ty);
            if let Some(body) = scope.reflected.get(&fname).cloned() {
                scope.reflected = scope.reflected.set(s.clone(), body);
            }
            self.names.insert(key, s.clone());
            s
        };
        Ok(Liquid::new(
            LiquidNode::App {
                fun: Name::new(&sname, 0),
                args: next,
            },
            t.loc.clone(),
        ))
    }
}
/// Full source preparation up to (but not including) guarded reflection/PLE.
pub(crate) fn prepare_clause_with_specializer(
    mut clause: Clause,
    registry: &ConstructorRegistry,
) -> Result<(Clause, Specializer)> {
    let contracts = refined_return_contracts(&clause.conclusion, &clause.scope, registry)?;
    let mut s = Specializer::default();
    let mut inputs: Vec<_> = clause.scope.premises.iter().cloned().collect();
    inputs.extend(contracts);
    let mut premises = Vec::with_capacity(inputs.len());
    for p in inputs {
        premises.push(s.term(&p, &mut clause.scope, registry)?);
    }
    clause.conclusion = s.term(&clause.conclusion, &mut clause.scope, registry)?;
    clause.scope.premises = premises.into_iter().collect();
    Ok((clause, s))
}
pub fn prepare_clause(clause: Clause, registry: &ConstructorRegistry) -> Result<Clause> {
    Ok(prepare_clause_with_specializer(clause, registry)?.0)
}
pub(crate) fn well_scoped_contract(
    t: &Liquid,
    scope: &Scope,
    registry: &ConstructorRegistry,
) -> Result<bool> {
    contract_well_scoped(t, scope, registry, &mut Budget::default(), 0)
}
pub fn flatten_prepared(
    c: &Constraint,
    scope: Scope,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
) -> Result<Vec<Clause>> {
    flatten_scoped(c, scope, fresh, registry)?
        .into_iter()
        .map(|c| prepare_clause(c, registry))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn sibling_binders_are_fresh_without_scope_leak() {
        let x = Name::new("x", 1);
        let expr = Liquid::variable(x.clone());
        let imp = Constraint::new(ConstraintNode::Implication {
            name: x.clone(),
            base: Type::builtin("Bool"),
            pred: Liquid::literal(Literal::Bool(true)),
            seq: Constraint::liquid(expr, None),
            loc: None,
        });
        let vc = Constraint::new(ConstraintNode::Conjunction {
            left: imp.clone(),
            right: imp,
            loc: None,
        });
        let cs = flatten_scoped(
            &vc,
            Scope::default(),
            &mut FreshCounter::default(),
            &ConstructorRegistry::default(),
        )
        .unwrap();
        assert_eq!(cs.len(), 2);
        assert_eq!(cs[0].scope.variables.len(), 1);
        assert_eq!(cs[1].scope.variables.len(), 1);
        assert!(cs[0].scope.variables.contains_key(&x.to_string()));
        assert!(!cs[1].scope.variables.contains_key(&x.to_string()));
        assert_ne!(cs[0].conclusion, cs[1].conclusion);
    }
    #[test]
    fn per_call_postconditions_are_guarded_and_bottom_is_not_a_fact() {
        let x = Name::new("x", 1);
        let r = Name::new("r", 2);
        let int = Type::builtin("Int");
        let refi = |name: Name, p: Liquid| {
            Type::new(
                TypeNode::Refined {
                    name,
                    base: int.clone(),
                    refinement: p,
                },
                default_location(),
            )
        };
        let pre = refi(
            x.clone(),
            app(
                Name::new(">", 0),
                vec![
                    Liquid::variable(x.clone()),
                    Liquid::literal(Literal::Int(crate::ast::DecimalInt(0.into()))),
                ],
            ),
        );
        let post = refi(
            r.clone(),
            app(
                Name::new("==", 0),
                vec![Liquid::variable(r), Liquid::variable(x.clone())],
            ),
        );
        let ty = crate::core_typing::abstraction(x.clone(), pre.clone(), post);
        let f = Name::new("f", 70);
        let call = app(f, vec![Liquid::variable(x.clone())]);
        let c = refined_return_contract(&call, &ty).unwrap().unwrap();
        assert!(matches!(&*c.node,LiquidNode::App{fun,..} if fun.pretty()=="-->"));
        let bottom = crate::core_typing::abstraction(
            x,
            pre,
            refi(Name::new("r", 3), Liquid::literal(Literal::Bool(false))),
        );
        assert!(refined_return_contract(&call, &bottom).unwrap().is_none());
    }
}
