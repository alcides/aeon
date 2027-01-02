//! Infer ownership and loans on linked core syntax. Every term occurrence is
//! isolated before inference (an Arc shared across different lexical positions
//! is not a suitable occurrence key). The temporary analysis tree is retained
//! with its fact table, never used to rewrite the compiler's input.
use crate::{
    ast::{Term, TermNode, Type, TypeNode},
    bindings::BinderData,
    core_liquid::{self, CoreLiquidError},
    core_typing::TypingContext,
    core_typing::{self, TypingError},
    multiplicity::{Multiplicity as M, MultiplicityError},
    name::Name,
    ownership::{Ownership, Roots, Shapes, can_retain, unwrapped},
    qtt_usage::{Moves, Tally, Usage},
};
use std::{cell::Cell, collections::HashMap, sync::Arc};

#[derive(Debug, Eq, PartialEq)]
pub enum AnalysisError {
    ResourceLimit,
    MissingOccurrence,
    Multiplicity(MultiplicityError),
    Typing(TypingError),
    Substitution(CoreLiquidError),
}
impl From<MultiplicityError> for AnalysisError {
    fn from(e: MultiplicityError) -> Self {
        Self::Multiplicity(e)
    }
}
impl From<TypingError> for AnalysisError {
    fn from(e: TypingError) -> Self {
        Self::Typing(e)
    }
}
impl From<CoreLiquidError> for AnalysisError {
    fn from(e: CoreLiquidError) -> Self {
        Self::Substitution(e)
    }
}
type Result<T> = std::result::Result<T, AnalysisError>;
pub(crate) struct Budget(Cell<usize>);
impl Budget {
    fn new() -> Self {
        Self(Cell::new(1_000_000))
    }
    pub(crate) fn tick(&self, depth: usize) -> Result<()> {
        if depth > 512 || self.0.get() == 0 {
            return Err(AnalysisError::ResourceLimit);
        }
        self.0.set(self.0.get() - 1);
        Ok(())
    }
}

/// The source walker strips only outer existential and polymorphic wrappers,
/// unlike the ownership-shape helper, which also removes refinements.
pub fn peel(mut ty: Option<&Type>) -> Option<&Type> {
    while let Some(t) = ty {
        ty = match &*t.node {
            TypeNode::Existential { body, .. }
            | TypeNode::Polymorphism { body, .. }
            | TypeNode::RefinementPolymorphism { body, .. } => Some(body),
            _ => return ty,
        };
    }
    None
}
pub fn strip_annotations(mut t: &Term) -> &Term {
    while let TermNode::Annotation { expr, .. } = &*t.node {
        t = expr;
    }
    t
}
pub fn linear_head<'a>(ty: Option<&'a Type>, linear_types: &Roots) -> Option<&'a Name> {
    let mut ty = peel(ty)?;
    while let TypeNode::Refined { base, .. } = &*ty.node {
        ty = base;
    }
    match &*ty.node {
        TypeNode::Constructor { name, .. } if linear_types.contains(name) => Some(name),
        _ => None,
    }
}
pub fn application_spine(mut t: &Term) -> (&Term, Vec<(&Term, &Term)>) {
    let mut args = vec![];
    loop {
        match &*t.node {
            TermNode::Application { fun, arg } => {
                args.push((fun, arg));
                t = fun;
            }
            TermNode::TypeApplication { body, .. }
            | TermNode::RefinementApplication { body, .. } => t = body,
            TermNode::Annotation { expr, .. } => t = expr,
            _ => {
                args.reverse();
                return (t, args);
            }
        }
    }
}
/// Source lexical FFI sentinel. The source recognizes the reserved spelling,
/// not a type, annotation, or user's claim of trust. Deliberately keep this
/// separate from the verified reflection and artifact trust gates.
pub fn is_native_ffi(mut t: &Term) -> bool {
    loop {
        match &*t.node {
            TermNode::Annotation { expr, .. } => t = expr,
            TermNode::TypeApplication { body, .. }
            | TermNode::RefinementApplication { body, .. } => t = body,
            _ => break,
        }
    }
    while let TermNode::Application { fun, .. } = &*t.node {
        t = fun;
    }
    while let TermNode::TypeApplication { body, .. }
    | TermNode::RefinementApplication { body, .. } = &*t.node
    {
        t = body;
    }
    matches!(&*t.node, TermNode::Var { name } if matches!(name.pretty(), "native" | "native_import"))
}
fn is_prelude(name: &Name) -> bool {
    name.id() == &0.into()
        && matches!(
            name.pretty(),
            "native"
                | "native_import"
                | "unit"
                | "print"
                | "=="
                | "!="
                | "<"
                | "<="
                | ">="
                | ">"
                | "+"
                | "-"
                | "*"
                | "/"
                | "%"
                | "toFloat"
                | "&&"
                | "||"
                | "-->"
                | "!"
                | "Set_empty"
                | "Set_sng"
                | "Set_cup"
                | "Set_cap"
                | "Set_dif"
                | "Set_mem"
                | "Set_sub"
                | "$"
                | "__index__"
        )
}
fn instantiate(ty: Option<Type>, actual: &Type) -> Result<Option<Type>> {
    let Some(mut t) = ty else { return Ok(None) };
    while let TypeNode::Existential { body, .. } = &*t.node {
        t = body.clone();
    }
    if let TypeNode::Polymorphism { name, body, .. } = &*t.node {
        t = match core_typing::type_substitution(body, name, actual) {
            Ok(value) => value,
            Err(TypingError::Assertion | TypingError::Value(_)) => body.clone(),
            Err(e) => return Err(e.into()),
        };
    }
    Ok(Some(t))
}
fn apply_refinement(ty: Option<Type>) -> Option<Type> {
    let mut t = ty?;
    while let TypeNode::Existential { body, .. } = &*t.node {
        t = body.clone();
    }
    if let TypeNode::RefinementPolymorphism { body, .. } = &*t.node {
        return Some(body.clone());
    }
    Some(t)
}

/// Isolate runtime term occurrences. Erased predicate applications and Rec
/// metadata are not traversed by ownership, and remain immutable shared data.
fn isolated(t: &Term, budget: &Budget, depth: usize) -> Result<Term> {
    budget.tick(depth)?;
    let mut n = (*t.node).clone();
    let go = |child: &mut Term| -> Result<()> {
        *child = isolated(child, budget, depth + 1)?;
        Ok(())
    };
    match &mut n {
        TermNode::Annotation { expr, .. } => go(expr)?,
        TermNode::Application { fun, arg } => {
            go(fun)?;
            go(arg)?;
        }
        TermNode::Abstraction { body, .. }
        | TermNode::TypeAbstraction { body, .. }
        | TermNode::RefinementAbstraction { body, .. }
        | TermNode::TypeApplication { body, .. }
        | TermNode::RefinementApplication { body, .. } => go(body)?,
        TermNode::Let {
            var_value, body, ..
        }
        | TermNode::Rec {
            var_value, body, ..
        } => {
            go(var_value)?;
            go(body)?;
        }
        TermNode::If {
            cond,
            then,
            otherwise,
        } => {
            go(cond)?;
            go(then)?;
            go(otherwise)?;
        }
        _ => {}
    }
    Ok(Term::new(n, t.loc.clone()))
}
fn key(t: &Term) -> usize {
    Arc::as_ptr(&t.node) as usize
}

#[derive(Clone, Debug)]
pub struct Binding {
    pub ty: Option<Type>,
    pub ownership: Ownership,
    pub quantity: M,
}
#[derive(Clone, Debug, Default)]
pub struct Fact {
    pub value: Ownership,
    pub ty: Option<Type>,
    pub references: Roots,
}
type Env = HashMap<Name, Binding>;
#[derive(Default)]
pub struct Facts {
    pub linear_types: Roots,
    pub unrestricted_types: Roots,
    entries: HashMap<usize, Fact>,
    pub bindings: HashMap<Name, Binding>,
    pub origins: HashMap<Name, Name>,
    pub borrowed_functions: Roots,
    pub recursive: HashMap<Name, Ownership>,
    changed: bool,
}
impl Facts {
    pub fn shape(&self) -> Shapes<'_> {
        Shapes {
            linear_types: &self.linear_types,
        }
    }
    pub fn origin(&self, name: &Name) -> Name {
        self.origins.get(name).unwrap_or(name).clone()
    }
    pub fn fact(&self, t: &Term) -> Option<&Fact> {
        self.entries.get(&key(t))
    }
    pub fn value(&self, t: &Term) -> Ownership {
        self.fact(t)
            .map(|f| f.value.clone())
            .or_else(|| {
                if let TermNode::Var { name } = &*t.node {
                    self.bindings.get(name).map(|b| b.ownership.clone())
                } else {
                    None
                }
            })
            .unwrap_or_default()
    }
    pub fn borrow_roots(&self, t: &Term) -> Roots {
        let t = strip_annotations(t);
        let value = self.value(t);
        let mut roots = value.borrows;
        if let TermNode::Var { name } = &*t.node
            && (value.owned
                || self
                    .bindings
                    .get(name)
                    .is_some_and(|b| b.quantity == M::One))
        {
            roots.insert(self.origin(name));
        }
        roots
    }
    fn infer(
        &mut self,
        t: &Term,
        env: &Env,
        expected: Option<&Type>,
        initial: &HashMap<Name, Type>,
        budget: &Budget,
        depth: usize,
    ) -> Result<Fact> {
        budget.tick(depth)?;
        let mut refs = Roots::new();
        let mut ty = expected.cloned();
        let mut value = self.shape().from_type(expected, false);
        use TermNode::*;
        match &*t.node {
            Var { name } => {
                if let Some(b) = env.get(name) {
                    value = b.ownership.clone();
                    ty = b.ty.clone();
                }
                refs.insert(name.clone());
            }
            Literal {
                ty: literal_type, ..
            } => {
                ty = Some(literal_type.clone());
                value = self.shape().from_type(ty.as_ref(), false);
            }
            Annotation {
                expr,
                ty: annotation,
            } => {
                let f = self.infer(expr, env, Some(annotation), initial, budget, depth + 1)?;
                value = f.value;
                refs = f.references;
                ty = Some(annotation.clone());
            }
            Abstraction {
                var_name: name,
                body,
            } => {
                let (arg_ty, result_ty, quantity) = match unwrapped(expected).map(|t| &*t.node) {
                    Some(TypeNode::Abstraction {
                        var_type,
                        result,
                        multiplicity,
                        ..
                    }) => (Some(var_type), Some(result), *multiplicity),
                    _ => (None, None, M::Omega),
                };
                let mut argument = self.shape().from_type(arg_ty, quantity == M::One);
                if quantity == M::Borrow {
                    argument.owned = false;
                    argument.borrows.clear();
                    argument = argument.borrowing(&Roots::from([name.clone()]));
                    if matches!(
                        unwrapped(arg_ty).map(|t| &*t.node),
                        Some(TypeNode::Abstraction { .. })
                    ) {
                        self.borrowed_functions.insert(name.clone());
                    }
                }
                let binding = Binding {
                    ty: arg_ty.cloned(),
                    ownership: argument,
                    quantity,
                };
                self.bindings.insert(name.clone(), binding.clone());
                let mut local = env.clone();
                local.insert(name.clone(), binding);
                let f = self.infer(body, &local, result_ty, initial, budget, depth + 1)?;
                let result = if can_retain(result_ty) {
                    f.value
                } else {
                    Ownership::default()
                };
                refs = f.references;
                refs.remove(name);
                let captures_resource = refs.iter().any(|r| {
                    env.get(r).is_some_and(|b| {
                        b.ownership.owned
                            || !b.ownership.borrows.is_empty()
                            || matches!(b.quantity, M::One | M::Borrow)
                    })
                });
                let mut reads: Roots = if captures_resource {
                    Walker::root(initial, self, budget)
                        .tally(body, depth + 1)?
                        .uses
                        .into_iter()
                        .filter_map(|(n, u)| {
                            (u.read.is_some() && u.moves == Moves::ZERO).then_some(n)
                        })
                        .collect()
                } else {
                    Roots::new()
                };
                reads.remove(name);
                let owned = refs.iter().any(|r| {
                    !reads.contains(r)
                        && env
                            .get(r)
                            .is_some_and(|b| b.ownership.owned || b.quantity == M::One)
                });
                let mut loans: Roots = reads
                    .iter()
                    .filter(|r| {
                        env.get(*r).is_some_and(|b| {
                            b.ownership.owned || matches!(b.quantity, M::One | M::Borrow)
                        })
                    })
                    .map(|r| self.origin(r))
                    .collect();
                for r in &refs {
                    if let Some(b) = env.get(r) {
                        loans.extend(b.ownership.borrows.iter().cloned());
                    }
                }
                value = Ownership {
                    owned,
                    result: Some(Box::new(result)),
                    borrows: loans,
                    parameter: Some(name.clone()),
                };
            }
            Application { fun, arg } => {
                let f = self.infer(fun, env, None, initial, budget, depth + 1)?;
                let (arg_ty, result_ty, quantity) = match unwrapped(f.ty.as_ref()).map(|t| &*t.node)
                {
                    Some(TypeNode::Abstraction {
                        var_type,
                        result,
                        multiplicity,
                        ..
                    }) => (Some(var_type), Some(result), *multiplicity),
                    _ => (None, None, M::One),
                };
                let actual = self.infer(arg, env, arg_ty, initial, budget, depth + 1)?;
                if let Some(result) = result_ty {
                    ty = Some(result.clone());
                }
                refs = f.references;
                if quantity != M::Zero {
                    refs.extend(actual.references);
                }
                let roots = self.borrow_roots(arg);
                value = f
                    .value
                    .result
                    .map_or_else(
                        || self.shape().from_type(ty.as_ref(), false),
                        |inner| *inner,
                    )
                    .substitute(f.value.parameter.as_ref(), &roots);
                if can_retain(ty.as_ref()) {
                    if f.value.owned
                        || (actual.value.has_ownership()
                            && matches!(quantity, M::One | M::Polymorphic))
                    {
                        value = value.retaining();
                    }
                    let inferred = self.shape().from_type(ty.as_ref(), value.owned);
                    value = value.merge(inferred);
                    if quantity == M::Borrow
                        && matches!(
                            unwrapped(ty.as_ref()).map(|t| &*t.node),
                            Some(TypeNode::Abstraction { .. })
                        )
                    {
                        value = value.borrowing(&roots);
                    }
                } else {
                    value = Ownership::default();
                }
            }
            Let {
                var_name: name,
                var_value: val,
                body,
                multiplicity: quantity,
            }
            | Rec {
                var_name: name,
                var_value: val,
                body,
                multiplicity: quantity,
                ..
            } => {
                let mut local = env.clone();
                let declared =
                    if let Rec {
                        var_type,
                        companions,
                        ..
                    } = &*t.node
                    {
                        local.insert(
                            name.clone(),
                            Binding {
                                ty: Some(var_type.clone()),
                                ownership: self.recursive.get(name).cloned().unwrap_or_else(|| {
                                    self.shape().from_type(Some(var_type), false)
                                }),
                                quantity: *quantity,
                            },
                        );
                        for c in companions {
                            local.insert(
                                c.name.clone(),
                                Binding {
                                    ty: Some(c.ty.clone()),
                                    ownership: self.recursive.get(&c.name).cloned().unwrap_or_else(
                                        || self.shape().from_type(Some(&c.ty), false),
                                    ),
                                    quantity: M::Omega,
                                },
                            );
                        }
                        Some(var_type)
                    } else {
                        None
                    };
                let actual = self.infer(val, &local, declared, initial, budget, depth + 1)?;
                if let Rec {
                    var_type,
                    companions,
                    ..
                } = &*t.node
                    && (actual.references.contains(name)
                        || companions
                            .iter()
                            .any(|c| actual.references.contains(&c.name)))
                {
                    let previous = self
                        .recursive
                        .get(name)
                        .cloned()
                        .unwrap_or_else(|| self.shape().from_type(Some(var_type), false));
                    let inferred = previous.clone().merge(
                        self.shape()
                            .recursive_shape(actual.value.clone(), Some(var_type)),
                    );
                    if inferred != previous {
                        self.recursive.insert(name.clone(), inferred);
                        self.changed = true;
                    }
                }
                let binding = Binding {
                    ty: actual.ty.clone(),
                    ownership: actual.value.clone(),
                    quantity: *quantity,
                };
                local.insert(name.clone(), binding.clone());
                self.bindings.insert(name.clone(), binding);
                if let Var { name: alias } = &*strip_annotations(val).node
                    && (actual.value.owned
                        || !matches!(
                            unwrapped(actual.ty.as_ref()).map(|t| &*t.node),
                            Some(TypeNode::Abstraction { .. })
                        ))
                {
                    self.origins.insert(name.clone(), self.origin(alias));
                }
                let f = self.infer(body, &local, expected, initial, budget, depth + 1)?;
                value = f.value;
                ty = f.ty;
                refs = f.references;
                refs.remove(name);
                if *quantity != M::Zero {
                    refs.extend(actual.references.into_iter().filter(|r| r != name));
                }
            }
            If {
                cond,
                then,
                otherwise,
            } => {
                let c = self.infer(cond, env, None, initial, budget, depth + 1)?;
                let l = self.infer(then, env, expected, initial, budget, depth + 1)?;
                let r = self.infer(otherwise, env, expected, initial, budget, depth + 1)?;
                value = l.value.merge(r.value);
                ty = l.ty.or(r.ty);
                refs = c.references;
                refs.extend(l.references);
                refs.extend(r.references);
            }
            TypeApplication { body, ty: actual } => {
                let f = self.infer(body, env, None, initial, budget, depth + 1)?;
                ty = instantiate(f.ty, actual)?;
                value = self.shape().specialize(f.value, ty.as_ref());
                refs = f.references;
            }
            RefinementApplication { body, .. } => {
                let f = self.infer(body, env, None, initial, budget, depth + 1)?;
                ty = apply_refinement(f.ty);
                value = f.value;
                refs = f.references;
            }
            TypeAbstraction { body, .. } | RefinementAbstraction { body, .. } => {
                let inner = match expected.map(|ty| &*ty.node) {
                    Some(
                        TypeNode::Polymorphism { body, .. }
                        | TypeNode::RefinementPolymorphism { body, .. },
                    ) => Some(body),
                    _ => None,
                };
                let f = self.infer(body, env, inner, initial, budget, depth + 1)?;
                value = f.value;
                refs = f.references;
            }
            Hole { .. } | ImplicitRefinementHole { .. } => {}
        }
        if is_native_ffi(t) {
            ty = expected.cloned().or(ty);
            value = self.shape().from_type(ty.as_ref(), false);
            refs.clear();
        }
        // Source retains an earlier known type if a later fixed-point pass
        // has no type for the same occurrence.
        let fact = Fact {
            value,
            ty,
            references: refs,
        };
        let mut stored = fact.clone();
        if stored.ty.is_none() {
            stored.ty = self.fact(t).and_then(|f| f.ty.clone());
        }
        self.entries.insert(key(t), stored);
        Ok(fact)
    }
}

pub struct Analysis {
    term: Term,
    pub facts: Facts,
    initial: HashMap<Name, Type>,
    budget: Budget,
}
impl Analysis {
    pub fn infer(term: &Term, context: Option<&TypingContext>) -> Result<Self> {
        let budget = Budget::new();
        let term = isolated(term, &budget, 0)?;
        let initial: HashMap<_, _> = context
            .map(|ctx| ctx.vars().into_iter().collect())
            .unwrap_or_default();
        let mut facts = Facts::default();
        facts.unrestricted_types.extend(
            ["Unit", "Bool", "Int", "Float", "String", "Set", "Tensor"].map(|n| Name::new(n, 0)),
        );
        if let Some(ctx) = context {
            for b in ctx.scope.entries() {
                if let BinderData::TypeConstructor { linear, .. } = b.data() {
                    let name = b.name().value();
                    if linear {
                        facts.linear_types.insert(name);
                    } else {
                        facts.unrestricted_types.insert(name);
                    }
                }
            }
        }
        facts
            .unrestricted_types
            .retain(|n| !facts.linear_types.contains(n));
        let env: Env = initial
            .iter()
            .map(|(name, ty)| {
                let shape = if is_prelude(name) {
                    facts.shape().from_type(Some(ty), false)
                } else {
                    facts.shape().external_type(Some(ty))
                };
                (
                    name.clone(),
                    Binding {
                        ty: Some(ty.clone()),
                        ownership: shape,
                        quantity: M::Omega,
                    },
                )
            })
            .collect();
        facts.bindings = env.clone();
        loop {
            budget.tick(0)?;
            facts.changed = false;
            facts.infer(&term, &env, None, &initial, &budget, 0)?;
            if !facts.changed {
                break;
            }
        }
        Ok(Self {
            term,
            facts,
            initial,
            budget,
        })
    }
    pub fn term(&self) -> &Term {
        &self.term
    }
    pub(crate) fn walker(&self) -> Walker<'_> {
        Walker::root(&self.initial, &self.facts, &self.budget)
    }
    pub fn tally(&self) -> Result<Tally> {
        self.walker().tally(&self.term, 0)
    }
}

/// A lexical usage walker. It may inspect the partially built fact table
/// during the fixed-point inference of read-only closure captures.
#[derive(Clone)]
pub(crate) struct Walker<'a> {
    var_types: HashMap<Name, Type>,
    in_scope: Roots,
    pub(crate) facts: &'a Facts,
    pub(crate) budget: &'a Budget,
}
impl<'a> Walker<'a> {
    fn root(initial: &HashMap<Name, Type>, facts: &'a Facts, budget: &'a Budget) -> Self {
        Self {
            var_types: initial.clone(),
            in_scope: initial.keys().cloned().collect(),
            facts,
            budget,
        }
    }
    pub(crate) fn with_var(&self, name: &Name, ty: Option<&Type>) -> Self {
        let mut inner = self.clone();
        if let Some(ty) = ty {
            inner.var_types.insert(name.clone(), ty.clone());
        } else {
            inner.var_types.remove(name);
        }
        inner.in_scope.insert(name.clone());
        inner
    }
    pub(crate) fn term_type(&self, t: &Term, depth: usize) -> Result<Option<Type>> {
        self.budget.tick(depth)?;
        if let Some(ty) = self.facts.fact(t).and_then(|f| f.ty.as_ref()) {
            return Ok(Some(ty.clone()));
        }
        Ok(match &*t.node {
            TermNode::Var { name } => self
                .var_types
                .get(name)
                .cloned()
                .or_else(|| self.facts.bindings.get(name).and_then(|b| b.ty.clone())),
            TermNode::Annotation { ty, .. } | TermNode::Literal { ty, .. } => Some(ty.clone()),
            TermNode::Application { fun, .. } => {
                match peel(self.term_type(fun, depth + 1)?.as_ref()).map(|t| &*t.node) {
                    Some(TypeNode::Abstraction { result, .. }) => Some(result.clone()),
                    _ => None,
                }
            }
            TermNode::TypeApplication { body, ty } => {
                instantiate(self.term_type(body, depth + 1)?, ty)?
            }
            TermNode::RefinementApplication { body, .. } => {
                apply_refinement(self.term_type(body, depth + 1)?)
            }
            _ => None,
        })
    }
    pub(crate) fn function_body_tally(
        &self,
        body: &Term,
        expected: Option<&Type>,
        depth: usize,
    ) -> Result<Tally> {
        self.budget.tick(depth)?;
        if let (
            TermNode::Abstraction { var_name, body },
            Some(TypeNode::Abstraction {
                var_type, result, ..
            }),
        ) = (&*body.node, peel(expected).map(|t| &*t.node))
        {
            return Ok(self
                .with_var(var_name, Some(var_type))
                .function_body_tally(body, Some(result), depth + 1)?
                .drop_name(var_name));
        }
        self.tally(body, depth + 1)
    }
    pub(crate) fn tally(&self, term: &Term, depth: usize) -> Result<Tally> {
        self.budget.tick(depth)?;
        if is_native_ffi(term) {
            return Ok(Tally {
                uses: self
                    .in_scope
                    .iter()
                    .cloned()
                    .map(|n| (n, Usage::moves(Moves::Bottom)))
                    .collect(),
                ..Tally::default()
            });
        }
        use TermNode::*;
        Ok(match &*term.node {
            Var { name } => {
                let reads = Tally {
                    uses: self
                        .facts
                        .value(term)
                        .borrows
                        .into_iter()
                        .map(|n| (n, Usage::READ))
                        .collect(),
                    ..Tally::default()
                };
                reads.sequence(Tally::one(
                    name.clone(),
                    if self.facts.borrowed_functions.contains(name) {
                        Usage::READ
                    } else {
                        Usage::ONE
                    },
                    1,
                ))?
            }
            Hole { .. } => Tally {
                uses: self
                    .in_scope
                    .iter()
                    .cloned()
                    .map(|n| (n, Usage::moves(Moves::Deferred { minimum: M::Zero })))
                    .collect(),
                ..Tally::default()
            },
            Literal { .. } | ImplicitRefinementHole { .. } => Tally::default(),
            Annotation { expr, .. } => self.tally(expr, depth + 1)?,
            Application { .. } => {
                let (head, apps) = application_spine(term);
                let mut total = self.tally(head, depth + 1)?;
                let mut active = Tally {
                    uses: self
                        .facts
                        .value(head)
                        .borrows
                        .into_iter()
                        .map(|n| (n, Usage::READ))
                        .collect(),
                    ..Tally::default()
                };
                if matches!(&*head.node, Abstraction { .. }) && self.facts.fact(head).is_none() {
                    active.uses.extend(
                        total
                            .uses
                            .iter()
                            .filter(|(_, u)| u.read.is_some())
                            .map(|(n, _)| (n.clone(), Usage::READ)),
                    );
                }
                let mut reserved = Tally::default();
                let result_ty = self.term_type(term, depth + 1)?;
                let complete = result_ty.is_some()
                    && !matches!(
                        peel(result_ty.as_ref()).map(|t| &*t.node),
                        Some(TypeNode::Abstraction { .. })
                    );
                for (fun, arg) in apps {
                    self.budget.tick(depth + 1)?;
                    let fty = self.term_type(fun, depth + 1)?;
                    let pmult = match peel(fty.as_ref()).map(|t| &*t.node) {
                        Some(TypeNode::Abstraction { multiplicity, .. }) => *multiplicity,
                        _ => M::One,
                    };
                    let borrowed = strip_annotations(arg);
                    let at = if complete
                        && pmult == M::One
                        && matches!(&*borrowed.node, Var { .. })
                        && linear_head(
                            self.term_type(arg, depth + 1)?.as_ref(),
                            &self.facts.linear_types,
                        )
                        .is_some()
                    {
                        let Var { name } = &*borrowed.node else {
                            unreachable!()
                        };
                        reserved = reserved.sequence(Tally {
                            uses: HashMap::from([(name.clone(), Usage::ONE)]),
                            ..Tally::default()
                        })?;
                        Tally {
                            counts: HashMap::from([(name.clone(), 1)]),
                            ..Tally::default()
                        }
                    } else if pmult == M::Borrow {
                        let at = if let Var { name } = &*borrowed.node {
                            active.uses.insert(name.clone(), Usage::READ);
                            Tally::one(name.clone(), Usage::READ, 1)
                        } else {
                            self.tally(arg, depth + 1)?
                        };
                        let mut roots = self.facts.borrow_roots(arg);
                        roots.extend(
                            at.uses
                                .iter()
                                .filter(|(_, u)| u.read.is_some())
                                .map(|(n, _)| n.clone()),
                        );
                        let reads = Tally {
                            uses: roots.into_iter().map(|n| (n, Usage::READ)).collect(),
                            ..Tally::default()
                        };
                        active.uses.extend(reads.uses.clone());
                        at.sequence(reads)?
                    } else {
                        self.tally(arg, depth + 1)?.scale(pmult)?
                    };
                    total = total.sequence(at)?;
                }
                total.sequence(reserved)?.sequence(active)?
            }
            Abstraction { var_name, body } => {
                let mut tally = self
                    .with_var(var_name, None)
                    .tally(body, depth + 1)?
                    .drop_name(var_name);
                for u in tally.uses.values_mut() {
                    *u = u.closure_capture();
                }
                tally
            }
            Let {
                var_name,
                var_value,
                body,
                multiplicity,
            } => {
                let ty = self.term_type(var_value, depth + 1)?;
                let bt = self
                    .with_var(var_name, ty.as_ref())
                    .tally(body, depth + 1)?;
                if let Var { name: target } = &*var_value.node
                    && target != var_name
                {
                    if self.facts.borrowed_functions.contains(target) {
                        self.tally(var_value, depth + 1)?
                            .sequence(bt.drop_name(var_name))?
                    } else if bt.usage(var_name).read.is_some() || bt.usage(target).read.is_some() {
                        let substituted = core_liquid::substitute_term(body, var_value, var_name)?;
                        self.tally(&substituted, depth + 1)?
                    } else {
                        bt.alias(var_name, target)?
                    }
                } else {
                    let mut vt = self.tally(var_value, depth + 1)?;
                    if *multiplicity == M::Zero {
                        vt = vt.scale(M::Zero)?;
                    }
                    vt.sequence(bt.drop_name(var_name))?
                }
            }
            Rec {
                var_name,
                var_type,
                var_value,
                body,
                multiplicity,
                ..
            } => {
                let inner = self.with_var(var_name, Some(var_type));
                let mut vt = inner.tally(var_value, depth + 1)?;
                if *multiplicity == M::Zero {
                    vt = vt.scale(M::Zero)?;
                }
                vt.drop_name(var_name)
                    .sequence(inner.tally(body, depth + 1)?.drop_name(var_name))?
            }
            If {
                cond,
                then,
                otherwise,
            } => self.tally(cond, depth + 1)?.sequence(
                self.tally(then, depth + 1)?
                    .branch(self.tally(otherwise, depth + 1)?)?,
            )?,
            TypeApplication { body, .. }
            | RefinementApplication { body, .. }
            | TypeAbstraction { body, .. }
            | RefinementAbstraction { body, .. } => self.tally(body, depth + 1)?,
        })
    }
}
