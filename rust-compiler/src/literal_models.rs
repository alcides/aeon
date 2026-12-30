//! Native scalar leaf completion. The existential query is a search
//! operation, not a proof; callers must verify candidates independently.
use crate::{
    ast::{Liquid, LiquidNode, Literal, Term, TermNode, Type, TypeNode},
    bindings::BinderData,
    core_typing::{TypingContext, app},
    entailment::entailment_context,
    inductives::ConstructorRegistry,
    location::Location,
    name::{FreshCounter, Name},
    smt_prepare::Scope,
    subtyping::implication_constraint,
    vcs::{Constraint, ConstraintNode},
};
use serde::{Deserialize, Serialize};
use std::collections::HashSet;
type Result<T> = std::result::Result<T, String>;

/// Ordered constraints shared by pending value holes. Logical expression
/// holes cannot be completed by materialising runtime literals.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct LiteralHole {
    pub name: Name,
    pub expected: Type,
    #[serde(default)]
    pub bindings: Vec<(Name, Type)>,
    #[serde(default)]
    pub constraints: Vec<Liquid>,
    #[serde(default)]
    pub guards: Vec<Liquid>,
    #[serde(default)]
    pub refinement_domain: bool,
}
impl LiteralHole {
    pub fn new(name: Name, expected: Type) -> Self {
        Self {
            name,
            expected,
            bindings: vec![],
            constraints: vec![],
            guards: vec![],
            refinement_domain: false,
        }
    }
}
pub fn base_name(ty: &Type) -> Option<String> {
    if let TypeNode::Constructor { name, .. } = &*ty.base().node {
        Some(name.pretty().into())
    } else {
        None
    }
}
pub fn has_refinement(ty: &Type) -> bool {
    matches!(&*ty.node, TypeNode::Refined{refinement,..} if !is_true(refinement))
}
fn is_true(p: &Liquid) -> bool {
    matches!(
        *p.node,
        LiquidNode::Literal {
            literal: Literal::Bool(true)
        }
    )
}
fn predicate_at(ty: &Type, name: &Name) -> Result<Liquid> {
    if let TypeNode::Refined {
        name: binder,
        refinement,
        ..
    } = &*ty.node
    {
        refinement
            .substitute(&Liquid::variable(name.clone()), binder)
            .map_err(|e| format!("{e:?}"))
    } else {
        Ok(Liquid::literal(Literal::Bool(true)))
    }
}
fn update(bindings: &mut Vec<(Name, Type)>, n: Name, ty: Type) {
    if let Some((_, old)) = bindings.iter_mut().find(|(k, _)| k == &n) {
        *old = ty;
    } else {
        bindings.push((n, ty));
    }
}
fn unique(parts: impl IntoIterator<Item = Liquid>) -> Result<Vec<Liquid>> {
    let mut result = vec![];
    let mut keys = HashSet::new();
    for p in parts {
        // Same immutable atom key as qualifier generation, retaining full
        // arity instead of relying on the source's prefix-comparator bug.
        let key = crate::qualifiers::candidate_key(&p).map_err(|e| format!("{e:?}"))?;
        if keys.insert(key) {
            result.push(p);
        }
    }
    Ok(result)
}
fn existential(
    ctx: &TypingContext,
    bindings: &[(Name, Type)],
    predicates: &[Liquid],
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> Result<Vec<crate::smt_prepare::Clause>> {
    let mut vc = Constraint::truth(false);
    for p in predicates.iter().rev() {
        vc = Constraint::new(ConstraintNode::Implication {
            name: Name::new("_tdsyn_constraint", fresh.fresh()),
            base: Type::builtin("Unit"),
            pred: p.clone(),
            seq: vc,
            loc: None,
        });
    }
    for (name, ty) in bindings.iter().rev() {
        vc = implication_constraint(name.clone(), ty, vc, None, None, false, registry)
            .map_err(|e| format!("{e:?}"))?;
    }
    let vc = entailment_context(ctx, vc, fresh, registry).map_err(|e| format!("{e:?}"))?;
    crate::smt_solver::prepare_model_clauses(&vc, fresh, registry, timeout_ms)
}
fn declared_names(ctx: &TypingContext) -> HashSet<Name> {
    let mut names = HashSet::new();
    for entry in ctx.scope.entries() {
        names.insert(entry.name().value());
        let data = entry.data();
        let mut ty = match data {
            BinderData::Variable(t)
            | BinderData::Uninterpreted(t)
            | BinderData::Refinement(t)
            | BinderData::Reflected { ty: t, .. } => t,
            _ => continue,
        };
        loop {
            match &*ty.node {
                TypeNode::Abstraction {
                    var_name, result, ..
                } => {
                    names.insert(var_name.clone());
                    ty = result.clone();
                }
                TypeNode::Polymorphism { body, .. }
                | TypeNode::RefinementPolymorphism { body, .. } => ty = body.clone(),
                _ => break,
            }
        }
    }
    names
}
fn prepare_query(
    ctx: &TypingContext,
    bindings: &[(Name, Type)],
    predicates: &[Liquid],
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> Result<(Vec<Vec<crate::smt_prepare::Clause>>, bool)> {
    if bindings.len() + predicates.len() > 4096 {
        return Err("literal query resource limit".into());
    }
    let predicates = unique(predicates.iter().cloned())?;
    let declared = declared_names(ctx);
    let whole = bindings.iter().any(|(n, t)| {
        declared.contains(n)
            || matches!(
                *t.node,
                TypeNode::Abstraction { .. }
                    | TypeNode::Polymorphism { .. }
                    | TypeNode::RefinementPolymorphism { .. }
            )
    });
    let groups = if whole {
        vec![existential(
            ctx,
            bindings,
            &predicates,
            fresh,
            registry,
            timeout_ms,
        )?]
    } else {
        let bare: Vec<_> = bindings
            .iter()
            .map(|(n, t)| (n.clone(), t.base()))
            .collect();
        let mut atoms = vec![];
        for (n, t) in bindings {
            atoms.push(predicate_at(t, n)?);
        }
        atoms.extend(predicates);
        let mut atoms = unique(atoms.into_iter().filter(|p| !is_true(p)))?;
        if atoms.is_empty() {
            atoms.push(Liquid::literal(Literal::Bool(true)));
        }
        atoms
            .iter()
            .map(|p| {
                existential(
                    ctx,
                    &bare,
                    std::slice::from_ref(p),
                    fresh,
                    registry,
                    timeout_ms,
                )
            })
            .collect::<Result<Vec<_>>>()?
    };
    Ok((groups, !whole))
}

/// Existential pruning is intentionally asymmetric: only actual UNSAT
/// removes a search candidate. Unknown or unsupported translation retains it
/// for later search and full universal verification.
pub fn feasible(
    ctx: &TypingContext,
    bindings: &[(Name, Type)],
    predicates: &[Liquid],
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> bool {
    if timeout_ms == 0
        || (predicates.is_empty() && !bindings.iter().any(|(_, t)| has_refinement(t)))
    {
        return true;
    }
    let Ok((groups, selectors)) =
        prepare_query(ctx, bindings, predicates, fresh, registry, timeout_ms)
    else {
        return true;
    };
    !matches!(
        crate::smt_solver::model_witnesses(&groups, selectors, &[], registry, 1, timeout_ms),
        Ok(crate::smt_solver::ModelWitnesses {
            first: Some(z3::SatResult::Unsat),
            ..
        })
    )
}

/// Return source-ordered concrete model tuples as native Literal terms.
/// The first context is the lexical context of the whole existential query,
/// matching the source solve_literals API. All previous bindings survive.
pub(crate) struct LiteralCompletion {
    pub rows: Vec<Vec<(Name, Term)>>,
    // Only the solver's actual initial UNSAT, never an empty decoder
    // result, UNKNOWN or unsupported translation, is reusable evidence.
    pub proved_unsat: bool,
    pub proved_exhausted: bool,
}
pub fn solve_literals(
    ctx: &TypingContext,
    holes: &[LiteralHole],
    max_models: usize,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> Result<Vec<Vec<(Name, Term)>>> {
    Ok(solve_literals_with_status(ctx, holes, max_models, fresh, registry, timeout_ms)?.rows)
}

pub(crate) fn solve_literals_with_status(
    ctx: &TypingContext,
    holes: &[LiteralHole],
    max_models: usize,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> Result<LiteralCompletion> {
    if timeout_ms == 0 || holes.is_empty() || holes.iter().any(|h| h.refinement_domain) {
        return Ok(LiteralCompletion {
            rows: vec![],
            proved_unsat: false,
            proved_exhausted: false,
        });
    }
    if holes.len() > 1024 {
        return Err("literal query resource limit".into());
    }
    let mut bindings = vec![];
    let mut predicates = vec![];
    for h in holes {
        for (n, t) in &h.bindings {
            update(&mut bindings, n.clone(), t.clone());
        }
        predicates.extend(h.constraints.iter().cloned());
        if !h.guards.is_empty() && matches!(*h.expected.node, TypeNode::Refined { .. }) {
            update(&mut bindings, h.name.clone(), h.expected.base());
            let mut p = predicate_at(&h.expected, &h.name)?;
            for g in h.guards.iter().rev() {
                p = app(Name::new("-->", 0), vec![g.clone(), p]);
            }
            predicates.push(p);
        } else {
            update(&mut bindings, h.name.clone(), h.expected.clone());
        }
        if bindings.len() + predicates.len() > 4096 {
            return Err("literal query resource limit".into());
        }
    }
    if predicates.is_empty() && !bindings.iter().any(|(_, t)| has_refinement(t)) {
        return Ok(LiteralCompletion {
            rows: vec![],
            proved_unsat: false,
            proved_exhausted: false,
        });
    }
    let (groups, selectors) =
        prepare_query(ctx, &bindings, &predicates, fresh, registry, timeout_ms)?;
    let mut witnesses = vec![];
    for h in holes {
        let base = base_name(&h.expected).ok_or("not a scalar type")?;
        if !matches!(base.as_str(), "Int" | "Bool" | "Float" | "String") {
            return Ok(LiteralCompletion {
                rows: vec![],
                proved_unsat: false,
                proved_exhausted: false,
            });
        }
        if let Some((_, prev)) = witnesses.iter().find(|(n, _)| n == &h.name)
            && base_name(prev).as_deref() != Some(&base)
        {
            return Ok(LiteralCompletion {
                rows: vec![],
                proved_unsat: false,
                proved_exhausted: false,
            });
        }
        update(&mut witnesses, h.name.clone(), h.expected.base());
    }
    let models = crate::smt_solver::model_witnesses(
        &groups, selectors, &witnesses, registry, max_models, timeout_ms,
    )?;
    let rows = models
        .rows
        .into_iter()
        .map(|row| {
            row.into_iter()
                .zip(&witnesses)
                .map(|(literal, (name, _))| {
                    let base = match &literal {
                        Literal::Int(_) => "Int",
                        Literal::Bool(_) => "Bool",
                        Literal::Float(_) => "Float",
                        Literal::String(_) => "String",
                        Literal::Unit => "Unit",
                    };
                    (
                        name.clone(),
                        Term::new(
                            TermNode::Literal {
                                literal: literal.into(),
                                ty: Type::builtin(base),
                            },
                            Location::Synthesized {
                                reason: "tdsyn".into(),
                            },
                        ),
                    )
                })
                .collect()
        })
        .collect();
    Ok(LiteralCompletion {
        rows,
        proved_unsat: models.first == Some(z3::SatResult::Unsat),
        proved_exhausted: models.exhausted,
    })
}

/// Validate a scalar literal by the closed substituted predicate. This is
/// independent of the model query (which ranges over exact mathematical
/// Reals and may round to an invalid binary Float witness).
pub fn literal_satisfies(term: &Term, expected: &Type, registry: &ConstructorRegistry) -> bool {
    let TypeNode::Refined {
        name,
        base,
        refinement,
    } = &*expected.node
    else {
        return false;
    };
    let TermNode::Literal { literal, ty } = &*term.node else {
        return false;
    };
    if !ty.source_eq(base) {
        return false;
    }
    let Some(value) = literal.scalar() else {
        return false;
    };
    let Ok(pred) = refinement.substitute(&Liquid::literal(value), name) else {
        return false;
    };
    crate::smt_solver::verify(
        &Constraint::liquid(pred, None),
        Scope::default(),
        &mut FreshCounter::default(),
        registry,
        500,
    )
    .proved()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ast::{DecimalInt, default_location},
        smt_solver,
    };
    fn val(i: i64) -> Liquid {
        Liquid::literal(Literal::Int(DecimalInt(i.into())))
    }
    fn call(op: &str, a: Liquid, b: Liquid) -> Liquid {
        app(Name::new(op, 0), vec![a, b])
    }
    fn refined(name: Name, base: Type, predicate: Liquid) -> Type {
        Type::new(
            TypeNode::Refined {
                name,
                base,
                refinement: predicate,
            },
            default_location(),
        )
    }
    #[test]
    fn model_completion_and_blocking_are_query_local() {
        let v = Name::new("v", 23);
        let h = Name::new("h", 24);
        let k = Name::new("k", 25);
        let ty = refined(
            v.clone(),
            Type::builtin("Int"),
            call("==", Liquid::variable(v), val(1)),
        );
        let hs = [
            LiteralHole::new(h, ty),
            LiteralHole::new(k, Type::builtin("Bool")),
        ];
        let ctx = TypingContext::new(vec![]);
        let reg = ConstructorRegistry::default();
        for _ in 0..2 {
            let rows =
                solve_literals(&ctx, &hs, 5, &mut FreshCounter::default(), &reg, 500).unwrap();
            assert_eq!(rows.len(), 2);
            let extract = |t: &Term| {
                if let TermNode::Literal { literal, .. } = &*t.node {
                    literal.scalar().unwrap()
                } else {
                    panic!("not a literal")
                }
            };
            assert_eq!(extract(&rows[0][0].1), Literal::Int(DecimalInt(1.into())));
            assert_eq!(extract(&rows[1][0].1), Literal::Int(DecimalInt(1.into())));
            assert_ne!(extract(&rows[0][1].1), extract(&rows[1][1].1));
        }
    }
    #[test]
    fn only_actual_blocking_unsat_certifies_exhaustion() {
        let v = Name::new("v", 53);
        let ty = refined(
            v.clone(),
            Type::builtin("Int"),
            call("==", Liquid::variable(v.clone()), val(7)),
        );
        let hs = [LiteralHole::new(Name::new("h", 54), ty)];
        let ctx = TypingContext::new(vec![]);
        let reg = ConstructorRegistry::default();
        let one = solve_literals_with_status(&ctx, &hs, 1, &mut FreshCounter::default(), &reg, 500)
            .unwrap();
        assert_eq!(one.rows.len(), 1);
        assert!(!one.proved_exhausted && !one.proved_unsat);
        let complete =
            solve_literals_with_status(&ctx, &hs, 5, &mut FreshCounter::default(), &reg, 500)
                .unwrap();
        assert_eq!(complete.rows.len(), 1);
        assert!(complete.proved_exhausted && !complete.proved_unsat);
        let empty = [LiteralHole::new(
            Name::new("h", 54),
            refined(
                v,
                Type::builtin("Int"),
                Liquid::literal(Literal::Bool(false)),
            ),
        )];
        let none =
            solve_literals_with_status(&ctx, &empty, 5, &mut FreshCounter::default(), &reg, 500)
                .unwrap();
        assert!(none.rows.is_empty() && none.proved_unsat && none.proved_exhausted);
        let timeout =
            solve_literals_with_status(&ctx, &hs, 5, &mut FreshCounter::default(), &reg, 0)
                .unwrap();
        assert!(timeout.rows.is_empty() && !timeout.proved_unsat && !timeout.proved_exhausted);
    }
    #[test]
    fn narrow_real_model_has_independent_typed_literal_check() {
        let v = Name::new("v", 41);
        let vv = Liquid::variable(v.clone());
        let predicate = call(
            "&&",
            call(">", vv.clone(), Liquid::literal(Literal::from_float(0.0))),
            call("<", vv, Liquid::literal(Literal::from_float(1e-11))),
        );
        let ty = refined(v, Type::builtin("Float"), predicate);
        let reg = ConstructorRegistry::default();
        let ctx = TypingContext::new(vec![]);
        let rows = solve_literals(
            &ctx,
            &[LiteralHole::new(Name::new("h", 42), ty.clone())],
            5,
            &mut FreshCounter::default(),
            &reg,
            500,
        )
        .unwrap();
        assert_eq!(rows.len(), 5);
        for row in rows {
            assert!(literal_satisfies(&row[0].1, &ty, &reg));
        }
        let zero = Term::new(
            TermNode::Literal {
                literal: Literal::from_float(0.0).into(),
                ty: Type::builtin("Float"),
            },
            default_location(),
        );
        assert!(!literal_satisfies(&zero, &ty, &reg));
    }
    #[test]
    fn only_a_proved_infeasibility_can_prune() {
        let ctx = TypingContext::new(vec![]);
        let reg = ConstructorRegistry::default();
        let n = Name::new("h", 42);
        let bindings = vec![(n.clone(), Type::builtin("Int"))];
        let impossible = Liquid::literal(Literal::Bool(false));
        let untranslatable = app(Name::new("no_such_operation", 0), vec![Liquid::variable(n)]);
        assert!(!feasible(
            &ctx,
            &bindings,
            std::slice::from_ref(&impossible),
            &mut FreshCounter::default(),
            &reg,
            500
        ));
        assert!(feasible(
            &ctx,
            &bindings,
            &[untranslatable],
            &mut FreshCounter::default(),
            &reg,
            500
        ));
        assert!(feasible(
            &ctx,
            &bindings,
            &[impossible],
            &mut FreshCounter::default(),
            &reg,
            0
        ));
        assert!(smt_solver::solver_version().starts_with("5.4.1.0"));
    }
}
