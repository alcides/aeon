//! The actual source TDSyn recursive-fold production. Use the already
//! monomorphized, source-ordered grammar and ordinary feasibility, not a
//! guessed recursion based on the spelling of a datatype.
use crate::{
    ast::{Liquid, LiquidNode, Term, TermNode, Type, TypeNode},
    core_typing::TypingContext,
    core_value_substitute::substitution_in_type,
    inductives::ConstructorRegistry,
    location::Location,
    name::{FreshCounter, Name},
    search_components::{
        ComponentLibrary, Entry, Production, SkipPolicy, concrete_vars, is_constructor,
    },
    search_walk::WalkError,
    search_worklist::{TypedHole, candidate_feasible, obligations},
    theorem_completion::search_shapes_match,
};
use std::{
    collections::HashSet,
    time::{Duration, Instant},
};

type Result<T> = std::result::Result<T, WalkError>;
fn term(node: TermNode) -> Term {
    Term::new(
        node,
        Location::Synthesized {
            reason: "tdsyn".into(),
        },
    )
}
pub(crate) fn is_eliminator(mut t: &Term) -> bool {
    loop {
        match &*t.node {
            TermNode::Var { name } => return name.pretty().ends_with("_rec"),
            TermNode::Application { fun, .. } => t = fun,
            TermNode::Annotation { expr, .. } => t = expr,
            TermNode::TypeApplication { body, .. }
            | TermNode::RefinementApplication { body, .. } => t = body,
            _ => return false,
        }
    }
}
fn liquid_decreases(t: &Liquid) -> bool {
    match &*t.node {
        LiquidNode::App { fun, args } => fun.pretty() == "<" || args.iter().any(liquid_decreases),
        _ => false,
    }
}
fn type_decreases(ty: &Type) -> bool {
    match &*ty.node {
        TypeNode::Refined {
            base, refinement, ..
        } => liquid_decreases(refinement) || type_decreases(base),
        TypeNode::Abstraction {
            var_type, result, ..
        } => type_decreases(var_type) || type_decreases(result),
        TypeNode::Polymorphism { body, .. } | TypeNode::RefinementPolymorphism { body, .. } => {
            type_decreases(body)
        }
        _ => false,
    }
}
struct Builder<'a> {
    variables: &'a [(Name, Type)],
    datatype: &'a Type,
    fresh: &'a mut FreshCounter,
    registry: &'a ConstructorRegistry,
    deadline: Instant,
    work: usize,
}
impl Builder<'_> {
    fn tick(&mut self, depth: usize) -> Result<()> {
        if depth > 512 || self.work == 0 {
            return Err(WalkError::ResourceLimit);
        }
        self.work -= 1;
        self.remaining_ms().map(|_| ())
    }
    fn remaining_ms(&self) -> Result<u32> {
        let now = Instant::now();
        if now >= self.deadline {
            return Err(WalkError::Timeout);
        }
        Ok(self
            .deadline
            .duration_since(now)
            .as_millis()
            .clamp(1, u32::MAX as u128) as u32)
    }
    fn apply(
        &mut self,
        fun: &Term,
        arg: Term,
        formal: &Name,
        result: &Type,
    ) -> Result<(Term, Type)> {
        let next = substitution_in_type(result, &arg, formal, self.fresh, self.registry)
            .map_err(|e| format!("{e:?}"))?;
        Ok((
            term(TermNode::Application {
                fun: fun.clone(),
                arg,
            }),
            next,
        ))
    }
    /// Exact source ordering: only the first matching datatype slot uses
    /// nearest-first variables. Later datatype arguments may not reuse a
    /// previously used name, while scalar arguments may.
    fn apply_variables(&mut self, entry: &Entry) -> Result<Vec<Term>> {
        let mut found = vec![];
        self.recursive_calls(&entry.0, &entry.1, true, &mut HashSet::new(), &mut found, 0)?;
        Ok(found)
    }
    fn recursive_calls(
        &mut self,
        fun: &Term,
        ty: &Type,
        prefer_recent: bool,
        used: &mut HashSet<Name>,
        found: &mut Vec<Term>,
        depth: usize,
    ) -> Result<()> {
        if found.len() >= 4 {
            return Ok(());
        }
        self.tick(depth)?;
        let TypeNode::Abstraction {
            var_name,
            var_type,
            result,
            ..
        } = &*ty.node
        else {
            found.push(fun.clone());
            return Ok(());
        };
        let datatype_slot = search_shapes_match(var_type, self.datatype);
        let mut matches: Vec<_> = self
            .variables
            .iter()
            .filter(|(_, ty)| search_shapes_match(ty, var_type))
            .map(|(n, _)| n.clone())
            .collect();
        if prefer_recent && datatype_slot {
            matches.reverse();
        }
        for name in matches {
            if datatype_slot && used.contains(&name) {
                continue;
            }
            let inserted = used.insert(name.clone());
            let (applied, next) = self.apply(
                fun,
                term(TermNode::Var { name: name.clone() }),
                var_name,
                result,
            )?;
            self.recursive_calls(&applied, &next, false, used, found, depth + 1)?;
            if inserted {
                used.remove(&name);
            }
            if found.len() >= 4 {
                break;
            }
        }
        Ok(())
    }
    fn apply_constructor(
        &mut self,
        entry: &Entry,
        calls: &[Term],
        limit: usize,
    ) -> Result<Vec<Term>> {
        let mut found = vec![];
        self.constructor_calls(&entry.0, &entry.1, true, calls, limit, &mut found, 0)?;
        Ok(found)
    }
    #[allow(clippy::too_many_arguments)]
    fn constructor_calls(
        &mut self,
        fun: &Term,
        ty: &Type,
        recursive_open: bool,
        calls: &[Term],
        limit: usize,
        found: &mut Vec<Term>,
        depth: usize,
    ) -> Result<()> {
        if found.len() >= limit {
            return Ok(());
        }
        self.tick(depth)?;
        let TypeNode::Abstraction {
            var_name,
            var_type,
            result,
            ..
        } = &*ty.node
        else {
            if !recursive_open {
                found.push(fun.clone());
            }
            return Ok(());
        };
        if recursive_open && search_shapes_match(var_type, self.datatype) {
            for call in calls {
                let (applied, next) = self.apply(fun, call.clone(), var_name, result)?;
                self.constructor_calls(&applied, &next, false, calls, limit, found, depth + 1)?;
                if found.len() >= limit {
                    break;
                }
            }
            return Ok(());
        }
        let matches: Vec<_> = self
            .variables
            .iter()
            .filter(|(_, ty)| search_shapes_match(ty, var_type))
            .map(|(n, _)| n.clone())
            .collect();
        for name in matches {
            let (applied, next) =
                self.apply(fun, term(TermNode::Var { name }), var_name, result)?;
            self.constructor_calls(
                &applied,
                &next,
                recursive_open,
                calls,
                limit,
                found,
                depth + 1,
            )?;
            if found.len() >= limit {
                break;
            }
        }
        Ok(())
    }
}

/// Like source recursive_fold_candidates, collect up to eight actual
/// feasible closed productions *before* the lazy scheduler considers the
/// shuffled ordinary families. The caller still checks whole-partial QTT.
#[allow(clippy::too_many_arguments)]
pub fn recursive_fold_candidates(
    ctx: &TypingContext,
    lib: &ComponentLibrary,
    hole: &TypedHole,
    policy: &SkipPolicy,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    eager: bool,
    timeout_ms: u32,
) -> Result<Vec<Production>> {
    let datatype = hole.hole.expected.base();
    if !matches!(*datatype.node, TypeNode::Constructor { .. })
        || hole.hole.refinement_domain
        || ["Int", "Bool", "Float", "String"]
            .iter()
            .any(|name| datatype.source_eq(&Type::builtin(name)))
    {
        return Ok(vec![]);
    }
    let deadline = Instant::now() + Duration::from_millis(timeout_ms.into());
    let functions = lib.returning(&hole.hole.expected);
    let decreasing: Vec<_> = functions
        .iter()
        .copied()
        .filter(|(t, ty)| type_decreases(ty) && !is_constructor(t, registry) && !is_eliminator(t))
        .collect();
    let constructors: Vec<_> = functions
        .iter()
        .copied()
        .filter(|(t, _)| is_constructor(t, registry))
        .collect();
    if decreasing.is_empty() || constructors.is_empty() {
        return Ok(vec![]);
    }
    let variables = concrete_vars(ctx, false, policy);
    let mut builder = Builder {
        variables: &variables,
        datatype: &datatype,
        fresh,
        registry,
        deadline,
        work: 100_000,
    };
    let mut found = vec![];
    let mut seen = HashSet::new();
    for cons in constructors {
        for dec in &decreasing {
            builder.tick(0)?;
            let calls = builder.apply_variables(dec)?;
            if calls.is_empty() {
                continue;
            }
            let terms = builder.apply_constructor(cons, &calls, 8 - found.len())?;
            for replacement in terms {
                // Source uses repr(application): its child spelling includes
                // exact bound names and instantiated type/guard expressions.
                // All emitted candidates are application spines.
                if !seen.insert(replacement.to_string()) {
                    continue;
                }
                let o = obligations(ctx, hole, &replacement, &[], None, builder.fresh, registry)?;
                let ms = builder.remaining_ms()?;
                if candidate_feasible(ctx, &o, eager, builder.fresh, registry, ms)? {
                    found.push(Production {
                        replacement,
                        children: vec![],
                    });
                }
                builder.remaining_ms()?;
                if found.len() >= 8 {
                    return Ok(found);
                }
            }
        }
    }
    Ok(found)
}

// Source synthesis's recursive hypothesis is intentionally different from
// the ordinary checker, whose metric obligations are checked globally.
// A grammar can call an in-scope recursive function only via its actual
// weakened precondition, not via a fictitious recursive contract.
use crate::{
    ast::{DecimalInt, Literal, default_location},
    core_liquid::liquefy,
    core_reflection::erase_return_refinement,
    core_typing::{app, liquid_and, type_substitution, var},
    core_value_substitute::substitution_liquid_in_type,
    termination::{lexicographic_less, peel_abstractions},
};

fn ty(node: TypeNode) -> Type {
    Type::new(node, default_location())
}
fn top() -> Type {
    ty(TypeNode::Top)
}
fn variable(name: Name) -> Term {
    term(TermNode::Var { name })
}

fn aligned_poly(
    schema: &Type,
    value: &Term,
    fresh: &mut FreshCounter,
    depth: usize,
) -> Result<Type> {
    if depth > 512 {
        return Err(WalkError::ResourceLimit);
    }
    match (&*schema.node, &*value.node) {
        (_, TermNode::Annotation { expr, .. }) => aligned_poly(schema, expr, fresh, depth + 1),
        (
            TypeNode::Polymorphism { name, body, .. },
            TermNode::TypeAbstraction {
                name: n,
                kind,
                body: value,
            },
        ) => {
            let replaced =
                type_substitution(body, name, &var(n.clone())).map_err(|e| format!("{e:?}"))?;
            Ok(ty(TypeNode::Polymorphism {
                name: n.clone(),
                kind: kind.clone(),
                body: aligned_poly(&replaced, value, fresh, depth + 1)?,
            }))
        }
        (
            TypeNode::RefinementPolymorphism { name, body, .. },
            TermNode::RefinementAbstraction {
                name: n,
                sort,
                body: value,
            },
        ) => {
            let replaced =
                substitution_liquid_in_type(body, &Liquid::variable(n.clone()), name, fresh)
                    .map_err(|e| format!("{e:?}"))?;
            Ok(ty(TypeNode::RefinementPolymorphism {
                name: n.clone(),
                sort: sort.clone(),
                body: aligned_poly(&replaced, value, fresh, depth + 1)?,
            }))
        }
        _ => Ok(schema.clone()),
    }
}
fn rename_formals(
    schema: &Type,
    formals: &mut std::slice::Iter<'_, Name>,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    depth: usize,
) -> Result<Type> {
    if depth > 512 {
        return Err(WalkError::ResourceLimit);
    }
    Ok(match &*schema.node {
        TypeNode::Polymorphism { name, kind, body } => ty(TypeNode::Polymorphism {
            name: name.clone(),
            kind: kind.clone(),
            body: rename_formals(body, formals, fresh, registry, depth + 1)?,
        }),
        TypeNode::RefinementPolymorphism { name, sort, body } => {
            ty(TypeNode::RefinementPolymorphism {
                name: name.clone(),
                sort: sort.clone(),
                body: rename_formals(body, formals, fresh, registry, depth + 1)?,
            })
        }
        TypeNode::Abstraction {
            var_name,
            var_type,
            result,
            multiplicity,
        } => {
            let n = formals
                .next()
                .ok_or_else(|| WalkError::Unsupported {
                    reason: "recursive declaration/body arity mismatch".into(),
                })?
                .clone();
            let replaced =
                substitution_in_type(result, &variable(n.clone()), var_name, fresh, registry)
                    .map_err(|e| format!("{e:?}"))?;
            ty(TypeNode::Abstraction {
                var_name: n,
                var_type: var_type.clone(),
                result: rename_formals(&replaced, formals, fresh, registry, depth + 1)?,
                multiplicity: *multiplicity,
            })
        }
        _ => schema.clone(),
    })
}
struct Weaken<'a> {
    entries: &'a [Liquid],
    caller: &'a [Liquid],
    last: usize,
    fresh: &'a mut FreshCounter,
    registry: &'a ConstructorRegistry,
}
impl Weaken<'_> {
    fn replace(&mut self, ty: &Type, mapping: &[(Name, Name)]) -> Result<Type> {
        let mut current = ty.clone();
        for (original, replacement) in mapping {
            current = substitution_in_type(
                &current,
                &variable(replacement.clone()),
                original,
                self.fresh,
                self.registry,
            )
            .map_err(|e| format!("{e:?}"))?;
        }
        Ok(current)
    }
    fn build(
        &mut self,
        schema: &Type,
        index: usize,
        mapping: &mut Vec<(Name, Name)>,
        depth: usize,
    ) -> Result<Type> {
        if depth > 512 {
            return Err(WalkError::ResourceLimit);
        }
        Ok(match &*schema.node {
            TypeNode::Polymorphism { name, kind, body } => ty(TypeNode::Polymorphism {
                name: name.clone(),
                kind: kind.clone(),
                body: self.build(body, index, mapping, depth + 1)?,
            }),
            TypeNode::RefinementPolymorphism { name, sort, body } => {
                ty(TypeNode::RefinementPolymorphism {
                    name: name.clone(),
                    sort: sort.clone(),
                    body: self.build(body, index, mapping, depth + 1)?,
                })
            }
            TypeNode::Abstraction {
                var_name,
                var_type,
                result,
                multiplicity,
            } => {
                let fresh_name = Name::new("_sq_recursive_arg", self.fresh.fresh());
                let mut domain = self.replace(var_type, mapping)?;
                mapping.push((var_name.clone(), fresh_name.clone()));
                if index == self.last {
                    let (value, base, predicate) = domain
                        .extract_parts(self.fresh)
                        .map_err(|e| format!("{e:?}"))?;
                    let mut calls = self.entries.to_vec();
                    for (original, replacement) in mapping.iter() {
                        let n = if replacement == &fresh_name {
                            &value
                        } else {
                            replacement
                        };
                        for call in &mut calls {
                            *call = call
                                .substitute(&Liquid::variable(n.clone()), original)
                                .map_err(|e| format!("{e:?}"))?;
                        }
                    }
                    let mut condition =
                        lexicographic_less(&calls, self.caller).map_err(|e| format!("{e:?}"))?;
                    for call in calls {
                        let zero = Liquid::literal(Literal::Int(DecimalInt(0.into())));
                        condition =
                            liquid_and(app(Name::new(">=", 0), vec![call, zero]), condition);
                    }
                    domain = ty(TypeNode::Refined {
                        name: value,
                        base,
                        refinement: liquid_and(predicate, condition),
                    });
                }
                let mut body = self.build(result, index + 1, mapping, depth + 1)?;
                if !matches!(*result.node, TypeNode::Abstraction { .. }) {
                    body = self.replace(&body, mapping)?;
                }
                mapping.pop();
                ty(TypeNode::Abstraction {
                    var_name: fresh_name,
                    var_type: domain,
                    result: body,
                    multiplicity: *multiplicity,
                })
            }
            _ => schema.clone(),
        })
    }
}

/// Weaken an aligned recursive schema with actual caller/callee metric
/// expressions, including all lexicographic/nonnegative conditions.
pub fn weaken(
    schema: &Type,
    entries: &[Liquid],
    caller: &[Liquid],
    last: usize,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
) -> Result<Type> {
    if entries.is_empty() || entries.len() != caller.len() {
        return Err(WalkError::Unsupported {
            reason: "recursive metric arity mismatch".into(),
        });
    }
    Weaken {
        entries,
        caller,
        last,
        fresh,
        registry,
    }
    .build(schema, 0, &mut vec![], 0)
}
fn owner<'a>(mut program: &'a Term, name: &Name) -> Option<&'a Term> {
    while let TermNode::Rec { var_name, body, .. } = &*program.node {
        if var_name == name {
            return Some(program);
        }
        program = body;
    }
    None
}
fn liquids(terms: &[Term], registry: &ConstructorRegistry) -> Result<Vec<Liquid>> {
    terms
        .iter()
        .map(|t| {
            liquefy(t, registry)
                .map_err(|e| format!("{e:?}").into())
                .and_then(|v| {
                    v.ok_or_else(|| WalkError::Unsupported {
                        reason: "recursive metric is not a liquid expression".into(),
                    })
                })
        })
        .collect()
}
fn hypothesis(
    schema: &Type,
    value: &Term,
    measures: &[Term],
    caller: &[Term],
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
) -> Result<Type> {
    if caller.is_empty() {
        return Ok(erase_return_refinement(schema).map_err(|e| format!("{e:?}"))?);
    }
    if measures.is_empty() || measures.len() != caller.len() {
        return Ok(top());
    }
    let (formals, _) = peel_abstractions(value);
    let aligned = aligned_poly(schema, value, fresh, 0)?;
    let aligned = rename_formals(&aligned, &mut formals.iter(), fresh, registry, 0)?;
    let mut inner = &aligned;
    while let TypeNode::Polymorphism { body, .. } | TypeNode::RefinementPolymorphism { body, .. } =
        &*inner.node
    {
        inner = body;
    }
    let mut domains = vec![];
    while let TypeNode::Abstraction {
        var_type, result, ..
    } = &*inner.node
    {
        domains.push(var_type);
        inner = result;
    }
    let position = domains.iter().rposition(|d| {
        matches!(
            *d.base().node,
            TypeNode::Constructor { .. } | TypeNode::Var { .. }
        )
    });
    let entries = liquids(measures, registry)?;
    let refs: HashSet<_> = entries.iter().flat_map(Liquid::free_vars).collect();
    let Some(position) =
        position.filter(|&p| formals.iter().skip(p + 1).all(|n| !refs.contains(n)))
    else {
        return Ok(top());
    };
    weaken(
        &aligned,
        &entries,
        &liquids(caller, registry)?,
        position,
        fresh,
        registry,
    )
}

/// Source recursive_context: exact replacement of every member of the
/// mutual family in the existing lexical context. No caller/parameter
/// identity is inferred by pretty name. No metric → erased result;
/// incomparable/missing mutual metrics → Top.
pub fn recursive_context(
    ctx: &TypingContext,
    program: &Term,
    name: &Name,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
) -> Result<TypingContext> {
    let Some(owner) = owner(program, name) else {
        return if let Some(schema) = ctx.scope.type_of(name) {
            Ok(ctx.replace_recursive_binding(
                name,
                &erase_return_refinement(&schema).map_err(|e| format!("{e:?}"))?,
            ))
        } else {
            Ok(ctx.snapshot())
        };
    };
    let TermNode::Rec {
        var_name,
        var_type,
        var_value,
        decreasing_by,
        companions,
        ..
    } = &*owner.node
    else {
        unreachable!()
    };
    let hyp = hypothesis(
        var_type,
        var_value,
        decreasing_by,
        decreasing_by,
        fresh,
        registry,
    )?;
    let mut context = ctx.replace_recursive_binding(var_name, &hyp);
    for c in companions {
        let hyp = if let Some(value) = &c.value {
            hypothesis(
                &c.ty,
                value,
                &c.decreasing_by,
                decreasing_by,
                fresh,
                registry,
            )?
        } else if decreasing_by.is_empty() {
            erase_return_refinement(&c.ty).map_err(|e| format!("{e:?}"))?
        } else if c.decreasing_by.is_empty() || c.decreasing_by.len() != decreasing_by.len() {
            top()
        } else {
            return Err(WalkError::Unsupported {
                reason: "recursive companion value unavailable".into(),
            });
        };
        context = context.replace_recursive_binding(&c.name, &hyp);
    }
    Ok(context)
}

/// Source TDSyn prepare_context only opens recursion when the actual owner
/// has decreasing_by. Ordinary nonmetric sites are kept unchanged.
pub(crate) fn has_recursive_metric(program: &Term, function: &Name) -> bool {
    owner(program, function).is_some_and(|owner| matches!(&*owner.node, TermNode::Rec { decreasing_by,.. } if !decreasing_by.is_empty()))
}
pub fn prepare_context(
    ctx: &TypingContext,
    program: &Term,
    policy: &SkipPolicy,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
) -> Result<(TypingContext, SkipPolicy)> {
    let mut policy = policy.clone();
    if has_recursive_metric(program, &policy.target) {
        policy.recursion = true;
        Ok((
            recursive_context(ctx, program, &policy.target, fresh, registry)?,
            policy,
        ))
    } else {
        Ok((ctx.snapshot(), policy))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::core_typing::abstraction;
    #[test]
    fn weakening_keeps_caller_and_callee_metrics_distinct() {
        let n = Name::new("n", 77);
        let ty = abstraction(n.clone(), Type::builtin("Int"), Type::builtin("Int"));
        let entry = Liquid::variable(n.clone());
        let registry = ConstructorRegistry::default();
        let result = weaken(
            &ty,
            std::slice::from_ref(&entry),
            std::slice::from_ref(&entry),
            0,
            &mut FreshCounter::default(),
            &registry,
        )
        .unwrap();
        let TypeNode::Abstraction {
            var_name, var_type, ..
        } = &*result.node
        else {
            panic!()
        };
        assert_ne!(var_name, &n);
        let TypeNode::Refined {
            name, refinement, ..
        } = &*var_type.node
        else {
            panic!()
        };
        assert!(refinement.free_vars().contains(&n));
        assert!(refinement.free_vars().contains(name));
        assert!(type_decreases(&result));
    }
}
