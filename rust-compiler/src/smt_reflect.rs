//! Reflection mode selection and bounded acyclic PLE. Guarded recursive or
//! datatype calls require solver-backed path decisions, not eager unfolding.
use crate::{
    ast::{Liquid, LiquidNode},
    core_liquid::datatype_operation,
    core_typing::{Result, TypingError},
    name::Name,
    persistent::PersistentMap,
    smt_prepare::{Clause, Reflected},
};
use std::collections::{HashMap, HashSet};

pub type Reflections = PersistentMap<String, Reflected>;
const MAX_WORK: usize = 1_000_000;
struct Budget(usize);
impl Default for Budget {
    fn default() -> Self {
        Self(MAX_WORK)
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
/// Source selects guarded evaluation for any internal datatype tester or
/// selector, or any dependency cycle, including mutually recursive aliases.
pub fn needs_guarded_evaluation(reflections: &Reflections) -> Result<bool> {
    let mut dependencies = HashMap::<String, HashSet<String>>::new();
    let mut b = Budget::default();
    for key in reflections.keys() {
        let (_, body) = reflections.get(key).expect("key in scope");
        let mut deps = HashSet::new();
        // Source liquid_free_vars traverses app heads and args, not Horns.
        let mut stack = vec![body];
        while let Some(t) = stack.pop() {
            b.tick(0)?;
            match &*t.node {
                LiquidNode::Var { name } => {
                    if datatype_operation(name)?.is_some() {
                        return Ok(true);
                    }
                    let key = name.to_string();
                    if reflections.contains_key(&key) {
                        deps.insert(key);
                    }
                }
                LiquidNode::App { fun, args } => {
                    if datatype_operation(fun)?.is_some() {
                        return Ok(true);
                    }
                    let key = fun.to_string();
                    if reflections.contains_key(&key) {
                        deps.insert(key);
                    }
                    stack.extend(args.iter().rev());
                }
                _ => {}
            }
        }
        dependencies.insert(key.clone(), deps);
    }
    fn visit(
        key: &str,
        deps: &HashMap<String, HashSet<String>>,
        visited: &mut HashSet<String>,
        active: &mut HashSet<String>,
        b: &mut Budget,
        d: usize,
    ) -> Result<bool> {
        b.tick(d)?;
        if active.contains(key) {
            return Ok(true);
        }
        if !visited.insert(key.into()) {
            return Ok(false);
        }
        active.insert(key.into());
        for child in &deps[key] {
            if visit(child, deps, visited, active, b, d + 1)? {
                return Ok(true);
            }
        }
        active.remove(key);
        Ok(false)
    }
    let mut visited = HashSet::new();
    let mut active = HashSet::new();
    for key in reflections.keys() {
        if visit(key, &dependencies, &mut visited, &mut active, &mut b, 0)? {
            return Ok(true);
        }
    }
    Ok(false)
}
struct Unfolder<'a> {
    functions: &'a Reflections,
    // Source semantics of substitution; native structural identity includes
    // exact arity, locations, and bits rather than legacy prefix equality.
    cache: HashMap<(Name, Vec<Liquid>), Liquid>,
    budget: Budget,
}
impl Unfolder<'_> {
    fn once(&mut self, t: &Liquid, d: usize) -> Result<(Liquid, bool)> {
        self.budget.tick(d)?;
        let LiquidNode::App { fun, args } = &*t.node else {
            return Ok((t.clone(), false));
        };
        let mut next = Vec::with_capacity(args.len());
        let mut changed = false;
        for a in args {
            let (a, c) = self.once(a, d + 1)?;
            next.push(a);
            changed |= c;
        }
        if let Some((params, body)) = self.functions.get(&fun.to_string())
            && params.len() == next.len()
        {
            let key = (fun.clone(), next.clone());
            if let Some(v) = self.cache.get(&key) {
                return Ok((v.clone(), true));
            }
            let mut unfolded = body.clone();
            for (p, a) in params.iter().zip(next) {
                unfolded = unfolded.substitute(&a, p)?;
            }
            self.cache.insert(key, unfolded.clone());
            return Ok((unfolded, true));
        }
        Ok(if changed {
            (
                Liquid::new(
                    LiquidNode::App {
                        fun: fun.clone(),
                        args: next,
                    },
                    t.loc.clone(),
                ),
                true,
            )
        } else {
            (t.clone(), false)
        })
    }
}
fn size(t: &Liquid, b: &mut Budget) -> Result<usize> {
    let mut stack = vec![t];
    let mut len = 0;
    while let Some(t) = stack.pop() {
        b.tick(0)?;
        len += 1;
        if len > 4096 {
            return Ok(len);
        }
        if let LiquidNode::App { args, .. } = &*t.node {
            stack.extend(args);
        }
    }
    Ok(len)
}
/// The exact source bounded unfolding shape and termination cases. A limit
/// leaves remaining calls opaque; it is not acceptance of an obligation.
pub fn ple_unfold(t: &Liquid, functions: &Reflections, max_steps: usize) -> Result<Liquid> {
    if functions.is_empty() {
        return Ok(t.clone());
    }
    let mut u = Unfolder {
        functions,
        cache: HashMap::new(),
        budget: Budget::default(),
    };
    let mut current = t.clone();
    let mut seen = HashSet::from([current.to_string()]);
    for _ in 0..max_steps {
        let (next, changed) = u.once(&current, 0)?;
        current = next;
        if !changed || size(&current, &mut u.budget)? > 4096 || !seen.insert(current.to_string()) {
            break;
        }
    }
    Ok(current)
}
/// Guarded clauses stay visibly ineligible for the acyclic route. Native
/// guarded solver-backed evaluation uses the separate decision routine below.
#[derive(Clone, Debug)]
pub enum ReflectionPreparation {
    Acyclic(Clause),
    Guarded(Clause),
}
pub fn prepare_reflection(mut clause: Clause) -> Result<ReflectionPreparation> {
    if needs_guarded_evaluation(&clause.scope.reflected)? {
        return Ok(ReflectionPreparation::Guarded(clause));
    }
    let premises = clause
        .scope
        .premises
        .iter()
        .map(|p| ple_unfold(p, &clause.scope.reflected, 256))
        .collect::<Result<Vec<_>>>()?;
    clause.conclusion = ple_unfold(&clause.conclusion, &clause.scope.reflected, 256)?;
    clause.scope.premises = premises.into_iter().collect();
    Ok(ReflectionPreparation::Acyclic(clause))
}

use crate::{
    ast::{Literal, TypeNode},
    core_typing::{app, liquid_and},
    inductives::ConstructorRegistry,
    name::FreshCounter,
    smt_prepare::{Scope, Specializer, refined_return_contracts, well_scoped_contract},
};

/// A decision procedure must establish the condition or its negation from
/// the actual scope. Inconclusive/unsupported results are not decisions.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GuardDecision {
    True,
    False,
    Undecided,
    Unsupported,
}
#[derive(Clone, Debug)]
pub struct GuardedResult {
    pub clause: Clause,
    pub unsupported_decision: bool,
}
fn instantiate(
    mut t: Liquid,
    params: &[Name],
    args: &[Liquid],
    fresh: &mut FreshCounter,
) -> Result<Liquid> {
    let names: Vec<_> = params
        .iter()
        .map(|_| Name::new("_reflect", fresh.fresh()))
        .collect();
    for (p, n) in params.iter().zip(&names) {
        t = t.substitute(&Liquid::variable(n.clone()), p)?;
    }
    for (n, a) in names.iter().zip(args) {
        t = t.substitute(a, n)?;
    }
    Ok(t)
}
fn domain(call: &Liquid, scope: &Scope, fresh: &mut FreshCounter) -> Result<Liquid> {
    let LiquidNode::App { fun, args } = &*call.node else {
        return Err(TypingError::Assertion);
    };
    let mut t = scope
        .functions
        .get(&fun.to_string())
        .ok_or(TypingError::Assertion)?;
    let mut params = vec![];
    let mut refined = vec![];
    for a in args {
        let TypeNode::Abstraction {
            var_name,
            var_type,
            result,
            ..
        } = &*t.node
        else {
            return Ok(Liquid::literal(Literal::Bool(false)));
        };
        if let TypeNode::Refined {
            name, refinement, ..
        } = &*var_type.node
        {
            refined.push((name, refinement, a));
        }
        params.push(var_name.clone());
        t = result;
    }
    let mut guard = Liquid::literal(Literal::Bool(true));
    for (binder, p, a) in refined {
        let mut ps = params.clone();
        ps.push(binder.clone());
        let mut xs = args.clone();
        xs.push(a.clone());
        guard = liquid_and(guard, instantiate(p.clone(), &ps, &xs, fresh)?);
    }
    Ok(guard)
}
fn logical_equal(a: &Liquid, b: &Liquid) -> bool {
    match (&*a.node, &*b.node) {
        (LiquidNode::App { fun: x, args: xs }, LiquidNode::App { fun: y, args: ys }) => {
            x == y && xs.len() == ys.len() && xs.iter().zip(ys).all(|(a, b)| logical_equal(a, b))
        }
        _ => a.source_eq(b),
    }
}
fn within_budget(t: &Liquid) -> bool {
    let mut work = vec![(t, 0)];
    let mut nodes = 0;
    while let Some((t, d)) = work.pop() {
        nodes += 1;
        if nodes > 4096 || d > 96 {
            return false;
        }
        if let LiquidNode::App { args, .. } = &*t.node {
            work.extend(args.iter().map(|a| (a, d + 1)));
        }
    }
    true
}
struct Guarded<'a, F> {
    scope: Scope,
    pending: Vec<Liquid>,
    done: Vec<Liquid>,
    budget: Budget,
    fresh: &'a mut FreshCounter,
    specializer: &'a mut Specializer,
    registry: &'a ConstructorRegistry,
    decide: F,
    unsupported_decision: bool,
}
impl<F: FnMut(&Scope, &Liquid) -> GuardDecision> Guarded<'_, F> {
    fn collect(&mut self, term: &Liquid) -> Result<()> {
        let mut work = vec![term];
        while let Some(t) = work.pop() {
            self.budget.tick(0)?;
            if let LiquidNode::App { fun, args } = &*t.node {
                if self.scope.reflected.contains_key(&fun.to_string())
                    && !self.done.iter().any(|a| logical_equal(a, t))
                    && !self.pending.iter().any(|a| logical_equal(a, t))
                {
                    self.pending.push(t.clone());
                }
                work.extend(args.iter().rev());
            }
        }
        Ok(())
    }
    fn decide(&mut self, p: &Liquid) -> Option<bool> {
        if let LiquidNode::Literal {
            literal: Literal::Bool(v),
        } = &*p.node
        {
            return Some(*v);
        }
        match (self.decide)(&self.scope, p) {
            GuardDecision::True => Some(true),
            GuardDecision::False => Some(false),
            GuardDecision::Undecided => None,
            GuardDecision::Unsupported => {
                self.unsupported_decision = true;
                None
            }
        }
    }
    fn select(&mut self, t: &Liquid, depth: usize) -> Result<Option<Liquid>> {
        self.budget.tick(depth)?;
        let LiquidNode::App { fun, args } = &*t.node else {
            return Ok(Some(t.clone()));
        };
        if *fun == Name::new("ite", 0) && args.len() == 3 {
            if let Some(truth) = self.decide(&args[0]) {
                return self.select(&args[if truth { 1 } else { 2 }], depth + 1);
            }
            self.collect(&args[0])?;
            return Ok(None);
        }
        let mut next = vec![];
        let mut missing = false;
        for a in args {
            match self.select(a, depth + 1)? {
                Some(v) => next.push(v),
                None => missing = true,
            }
        }
        if missing {
            return Ok(None);
        }
        Ok(Some(Liquid::new(
            LiquidNode::App {
                fun: fun.clone(),
                args: next,
            },
            t.loc.clone(),
        )))
    }
    fn remove(&mut self, t: &Liquid) {
        if let Some(i) = self.pending.iter().position(|a| logical_equal(a, t)) {
            self.pending.remove(i);
        }
    }
    fn run(&mut self, conclusion: &Liquid) -> Result<()> {
        let premises: Vec<_> = self.scope.premises.iter().cloned().collect();
        for p in premises {
            self.collect(&p)?;
        }
        self.collect(conclusion)?;
        for _ in 0..256 {
            let mut progressed = false;
            for call in self.pending.clone() {
                self.budget.tick(0)?;
                let LiquidNode::App { fun, args } = &*call.node else {
                    return Err(TypingError::Assertion);
                };
                let (params, body) = self
                    .scope
                    .reflected
                    .get(&fun.to_string())
                    .cloned()
                    .ok_or(TypingError::Assertion)?;
                if params.len() != args.len() {
                    self.remove(&call);
                    continue;
                }
                let guard = domain(&call, &self.scope, self.fresh)?;
                if !well_scoped_contract(&guard, &self.scope, self.registry)?
                    || self.decide(&guard) != Some(true)
                {
                    continue;
                }
                let body = instantiate(body, &params, args, self.fresh)?;
                if !within_budget(&body) {
                    self.remove(&call);
                    continue;
                }
                let body = self
                    .specializer
                    .term(&body, &mut self.scope, self.registry)?;
                let Some(selected) = self.select(&body, 0)? else {
                    continue;
                };
                self.scope = self.scope.with_premise(app(
                    Name::new("==", 0),
                    vec![call.clone(), selected.clone()],
                ));
                let no_premises = Scope {
                    premises: Default::default(),
                    ..self.scope.clone()
                };
                for contract in refined_return_contracts(&selected, &no_premises, self.registry)? {
                    if !self
                        .scope
                        .premises
                        .iter()
                        .any(|p| logical_equal(p, &contract))
                    {
                        self.scope = self.scope.with_premise(contract);
                    }
                }
                self.done.push(call.clone());
                self.remove(&call);
                self.collect(&selected)?;
                progressed = true;
                if self.done.len() >= 256 {
                    return Ok(());
                }
            }
            if !progressed {
                break;
            }
        }
        Ok(())
    }
}
/// Source path-sensitive evaluation over a prepared scope, using actual
/// solver entailment through the supplied decision routine. No undecided
/// branch is unfolded. Bounds leave calls opaque, not proven.
pub(crate) fn evaluate_guarded<F: FnMut(&Scope, &Liquid) -> GuardDecision>(
    clause: Clause,
    specializer: &mut Specializer,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    decide: F,
) -> Result<GuardedResult> {
    let mut e = Guarded {
        scope: clause.scope,
        pending: vec![],
        done: vec![],
        budget: Budget::default(),
        fresh,
        specializer,
        registry,
        decide,
        unsupported_decision: false,
    };
    e.run(&clause.conclusion)?;
    Ok(GuardedResult {
        clause: Clause {
            scope: e.scope,
            conclusion: clause.conclusion,
        },
        unsupported_decision: e.unsupported_decision,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ast::{Literal, Type},
        core_typing::{abstraction, app},
        smt_prepare::Scope,
    };
    #[test]
    fn guarded_undecided_branch_never_adds_an_equation() {
        let f = Name::new("f", 1);
        let x = Name::new("x", 2);
        let xv = Liquid::variable(x.clone());
        let body = app(
            Name::new("ite", 0),
            vec![
                app(
                    Name::new(">", 0),
                    vec![
                        xv.clone(),
                        Liquid::literal(Literal::Int(crate::ast::DecimalInt(0.into()))),
                    ],
                ),
                xv.clone(),
                app(f.clone(), vec![xv.clone()]),
            ],
        );
        let scope = Scope::default()
            .with_var(&x, Type::builtin("Int"))
            .with_function(
                &f,
                abstraction(x.clone(), Type::builtin("Int"), Type::builtin("Int")),
            )
            .with_reflected(&f, vec![x], body);
        assert!(needs_guarded_evaluation(&scope.reflected).unwrap());
        let clause = Clause {
            scope,
            conclusion: app(f, vec![xv]),
        };
        let result = evaluate_guarded(
            clause,
            &mut Specializer::default(),
            &mut FreshCounter::default(),
            &ConstructorRegistry::default(),
            |_, _| GuardDecision::Undecided,
        )
        .unwrap();
        assert!(result.clause.scope.premises.is_empty());
    }
}
