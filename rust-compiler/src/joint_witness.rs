//! Recheck the *decoded* candidate, without a model from search. Each
//! implication is falsified with fresh free variables (universal validity).
//! Only the candidate's actual first-order body is substituted; an unknown,
//! ill-typed or open expression must never become an uninterpreted witness.
use super::{Carrier, Result, Translator, Value, joint_smt::sort};
use crate::{
    ast::{Liquid, LiquidNode, Literal, Term, TermNode, Type},
    core_liquid::liquefy,
    inductives::ConstructorRegistry,
    name::Name,
    smt_prepare::Scope,
    synthesis_problem::SolverProblem,
};
use serde::Serialize;
use std::{
    collections::{HashMap, HashSet},
    time::{Duration, Instant},
};
use z3::{
    Config, Params, SatResult, Solver, Sort,
    ast::{Ast, Dynamic},
};

#[derive(Debug, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum WitnessCheck {
    Valid {
        clauses: usize,
    },
    Invalid {
        clause: usize,
        model: Option<String>,
    },
    Timeout,
    ResourceLimit,
    Unknown {
        clause: usize,
        reason: String,
    },
    Unsupported {
        reason: String,
    },
}
impl WitnessCheck {
    pub fn proved(&self) -> bool {
        matches!(self, Self::Valid { .. })
    }
}

struct Definition {
    params: Vec<(Name, Type)>,
    result: Sort,
    body: Liquid,
}

fn builtin(n: &Name) -> bool {
    matches!(
        n.pretty(),
        "+" | "-"
            | "*"
            | "/"
            | "%"
            | "<"
            | "<="
            | ">"
            | ">="
            | "=="
            | "!="
            | "&&"
            | "||"
            | "!"
            | "-->"
            | "ite"
    )
}

fn fresh_values(params: &[(Name, Type)]) -> Result<HashMap<Name, Value>> {
    let mut result = HashMap::new();
    let mut spellings = HashSet::new();
    for (name, ty) in params {
        if !spellings.insert(name.to_string()) || name.to_string().contains('\0') {
            return Err("invalid/duplicate witness binding".into());
        }
        let carrier = if ty.source_eq(&Type::builtin("Int")) {
            Carrier::Int
        } else if ty.source_eq(&Type::builtin("Bool")) {
            Carrier::Bool
        } else if ty.source_eq(&Type::builtin("Float")) {
            Carrier::Real
        } else {
            return Err("unsupported witness carrier".into());
        };
        let constant = Dynamic::fresh_const("witness_input", &sort(ty)?);
        result.insert(name.clone(), Value::new(&constant, carrier));
    }
    Ok(result)
}

// Evaluate the liquid syntax using the ordinary native SMT primitive
// translator, but resolve every variable and candidate application by
// *exact* identity. Candidate bodies get only their formal bindings and
// cannot invoke one another or a fallback uninterpreted declaration.
fn expression(
    t: &Liquid,
    env: &HashMap<Name, Value>,
    definitions: &HashMap<Name, Definition>,
    translator: &mut Translator<'_>,
    budget: &mut usize,
    depth: usize,
) -> Result<Value> {
    *budget = budget
        .checked_sub(1)
        .ok_or("witness expression resource limit")?;
    if depth > 256 {
        return Err("witness expression depth limit".into());
    }
    match &*t.node {
        LiquidNode::Literal {
            literal: Literal::Int(_) | Literal::Float(_) | Literal::Bool(_),
        } => translator.term(t, 0),
        LiquidNode::Var { name } => env
            .get(name)
            .cloned()
            .ok_or_else(|| format!("unbound witness variable {name}")),
        LiquidNode::App { fun, args } => {
            let inputs = args
                .iter()
                .map(|arg| expression(arg, env, definitions, translator, budget, depth + 1))
                .collect::<Result<Vec<_>>>()?;
            if let Some(definition) = definitions.get(fun) {
                let arity = definition.params.len().max(1);
                if inputs.len() != arity {
                    return Err("witness application arity mismatch".into());
                }
                if definition.params.is_empty() && inputs[0].ast()?.get_sort() != Sort::int() {
                    return Err("witness dummy must be Int".into());
                }
                let mut formal = HashMap::new();
                for ((name, ty), value) in definition.params.iter().zip(inputs) {
                    if value.ast()?.get_sort() != sort(ty)? {
                        return Err("witness application sort mismatch".into());
                    }
                    formal.insert(name.clone(), value);
                }
                let output = expression(
                    &definition.body,
                    &formal,
                    &HashMap::new(),
                    translator,
                    budget,
                    depth + 1,
                )?;
                if output.ast()?.get_sort() != definition.result {
                    return Err("witness result sort mismatch".into());
                }
                Ok(output)
            } else if builtin(fun) {
                translator.apply(fun, &inputs)
            } else {
                Err(format!("unknown witness function {fun}"))
            }
        }
        _ => Err("nonlogical witness expression".into()),
    }
}

fn run(
    problem: &SolverProblem,
    candidate: &[Term],
    timeout_ms: u32,
    registry: &ConstructorRegistry,
) -> Result<WitnessCheck> {
    if timeout_ms == 0 {
        return Ok(WitnessCheck::Timeout);
    }
    if problem.holes.len() > 64 || problem.clauses.len() > 4096 {
        return Ok(WitnessCheck::ResourceLimit);
    }
    if problem.holes.is_empty() || candidate.len() != problem.holes.len() {
        return Err("witness candidate coverage mismatch".into());
    }
    let deadline = Instant::now() + Duration::from_millis(timeout_ms.into());
    let scope = Scope::default();
    let mut translator = Translator::new(&scope, registry);
    let mut definitions = HashMap::new();
    let mut names = HashSet::new();
    let mut symbols = HashSet::new();
    let mut budget = 1_000_000;
    for (hole, term) in problem.holes.iter().zip(candidate) {
        if hole.params.len() > 64 || hole.abstractions.len() > 64 {
            return Ok(WitnessCheck::ResourceLimit);
        }
        if !names.insert(hole.name.clone())
            || !symbols.insert(hole.symbol.to_string())
            || hole.symbol.to_string().contains('\0')
            || builtin(&hole.symbol)
        {
            return Err("invalid/duplicate witness hole/schema".into());
        }
        if !crate::theorem_completion::get_holes(term)
            .map_err(|e| {
                if matches!(e, crate::theorem_completion::ProofError::ResourceLimit) {
                    "witness hole inventory resource limit".to_owned()
                } else {
                    format!("witness hole inventory failed: {e:?}")
                }
            })?
            .is_empty()
        {
            return Err("unresolved witness hole".into());
        }
        let mut body = term;
        for expected in &hole.abstractions {
            match &*body.node {
                TermNode::Abstraction {
                    var_name,
                    body: next,
                } if var_name == expected => body = next,
                _ => return Err("witness abstraction mismatch".into()),
            }
        }
        let params = fresh_values(&hole.params)?;
        let mut seen = HashSet::new();
        if hole
            .abstractions
            .iter()
            .any(|name| !params.contains_key(name) || !seen.insert(name))
        {
            return Err("invalid witness abstraction binding".into());
        }
        let logical = liquefy(body, registry)
            .map_err(|e| {
                if e == crate::core_liquid::CoreLiquidError::ResourceLimit {
                    "witness liquefaction resource limit".to_owned()
                } else {
                    format!("witness liquefaction failed: {e:?}")
                }
            })?
            .ok_or("nonlogical witness body")?;
        // Even a function not used by any clause must be closed and have the
        // declared formal/result sorts. No arbitrary defaults for open terms.
        let result = sort(&hole.base)?;
        let checked = expression(
            &logical,
            &params,
            &HashMap::new(),
            &mut translator,
            &mut budget,
            0,
        )?;
        if checked.ast()?.get_sort() != result {
            return Err("witness body sort mismatch".into());
        }
        definitions.insert(
            hole.symbol.clone(),
            Definition {
                params: hole.params.clone(),
                result,
                body: logical,
            },
        );
    }
    let solver = Solver::new();
    for (index, clause) in problem.clauses.iter().enumerate() {
        if clause.variables.len() > 4096 {
            return Ok(WitnessCheck::ResourceLimit);
        }
        if clause
            .variables
            .iter()
            .any(|(name, _)| symbols.contains(&name.to_string()))
        {
            return Err("witness clause binding shadows a joint symbol".into());
        }
        let variables = fresh_values(&clause.variables)?;
        let premise = expression(
            &clause.premise,
            &variables,
            &definitions,
            &mut translator,
            &mut budget,
            0,
        )?
        .as_bool()?;
        let conclusion = expression(
            &clause.conclusion,
            &variables,
            &definitions,
            &mut translator,
            &mut budget,
            0,
        )?
        .as_bool()?;
        let remaining = deadline.saturating_duration_since(Instant::now());
        if remaining.is_zero() {
            return Ok(WitnessCheck::Timeout);
        }
        solver.reset();
        let mut params = Params::new();
        params.set_u32(
            "timeout",
            remaining.as_millis().clamp(1, u32::MAX as u128) as u32,
        );
        solver.set_params(&params).map_err(|e| e.to_string())?;
        solver.assert(premise.implies(&conclusion).not());
        match solver.check() {
            SatResult::Unsat => {}
            SatResult::Sat => {
                return Ok(WitnessCheck::Invalid {
                    clause: index,
                    model: solver.get_model().map(|m| m.to_string()),
                });
            }
            SatResult::Unknown => {
                let reason = solver
                    .get_reason_unknown()
                    .unwrap_or_else(|| "unknown".into());
                return Ok(
                    if reason.contains("timeout") || Instant::now() >= deadline {
                        WitnessCheck::Timeout
                    } else {
                        WitnessCheck::Unknown {
                            clause: index,
                            reason,
                        }
                    },
                );
            }
        }
    }
    if Instant::now() >= deadline {
        return Ok(WitnessCheck::Timeout);
    }
    Ok(WitnessCheck::Valid {
        clauses: problem.clauses.len(),
    })
}

/// A fresh context, fresh solver, and decoded source syntax; no search-model
/// constraints or model interpretation can make this check vacuously valid.
pub fn verify_joint_witness(
    problem: &SolverProblem,
    candidate: &[Term],
    timeout_ms: u32,
    registry: &ConstructorRegistry,
) -> WitnessCheck {
    z3::with_z3_config(&Config::new(), || {
        run(problem, candidate, timeout_ms, registry).unwrap_or_else(|reason| {
            if reason.contains("resource limit") || reason.contains("depth limit") {
                WitnessCheck::ResourceLimit
            } else {
                WitnessCheck::Unsupported { reason }
            }
        })
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ast::{CoreValue, default_location},
        synthesis_problem::{SolverClause, SolverHole},
    };

    fn term(node: TermNode) -> Term {
        Term::new(node, default_location())
    }
    fn value(n: i64) -> Term {
        term(TermNode::Literal {
            literal: CoreValue::Int(crate::ast::DecimalInt(n.into())),
            ty: Type::builtin("Int"),
        })
    }
    fn problem() -> SolverProblem {
        SolverProblem {
            holes: vec![SolverHole {
                name: Name::new("hole", 19),
                symbol: Name::new("joint_hole", 20),
                params: vec![],
                abstractions: vec![],
                base: Type::builtin("Int"),
            }],
            clauses: vec![],
        }
    }
    fn check(problem: &SolverProblem, values: &[Term], timeout: u32) -> WitnessCheck {
        verify_joint_witness(problem, values, timeout, &ConstructorRegistry::default())
    }

    #[test]
    fn empty_clauses_do_not_bypass_schema_closure_and_sort_guards() {
        let p = problem();
        assert!(matches!(
            check(&p, &[value(2)], 1000),
            WitnessCheck::Valid { clauses: 0 }
        ));
        let open = term(TermNode::Var {
            name: Name::new("open", 111),
        });
        let unresolved = term(TermNode::Hole {
            name: Name::new("unresolved", 111),
        });
        let wrong_sort = term(TermNode::Literal {
            literal: CoreValue::Bool(true),
            ty: Type::builtin("Bool"),
        });
        for candidate in [open, unresolved, wrong_sort] {
            assert!(matches!(
                check(&p, &[candidate], 1000),
                WitnessCheck::Unsupported { .. }
            ));
        }
        let mut duplicates = p.clone();
        duplicates.holes.push(p.holes[0].clone());
        assert!(matches!(
            check(&duplicates, &[value(3), value(3)], 1000),
            WitnessCheck::Unsupported { .. }
        ));
        assert!(matches!(
            check(&p, &[], 1000),
            WitnessCheck::Unsupported { .. }
        ));
        assert!(matches!(check(&p, &[value(2)], 0), WitnessCheck::Timeout));
        duplicates.holes.resize(65, p.holes[0].clone());
        assert!(matches!(
            check(&duplicates, &[], 1000),
            WitnessCheck::ResourceLimit
        ));
    }

    #[test]
    fn exact_symbol_and_formal_ids_arity_and_typed_arguments_are_required() {
        let mut p = problem();
        let symbol = p.holes[0].symbol.clone();
        let call = |fun: Name, args| Liquid::new(LiquidNode::App { fun, args }, None);
        let x = Name::new("x", 10);
        let different_x = Name::new("x", 11);
        let same_text_fun = Name::new(symbol.pretty(), 99);
        let atom = |n: i64| Liquid::literal(Literal::Int(crate::ast::DecimalInt(n.into())));
        for bad in [
            call(symbol.clone(), vec![]),
            call(symbol.clone(), vec![Liquid::literal(Literal::Bool(true))]),
            call(same_text_fun, vec![atom(0)]),
            Liquid::variable(different_x),
        ] {
            p.clauses = vec![SolverClause {
                variables: vec![(x.clone(), Type::builtin("Int"))],
                premise: Liquid::literal(Literal::Bool(true)),
                conclusion: call(Name::new("==", 0), vec![bad, atom(3)]),
            }];
            assert!(matches!(
                check(&p, &[value(3)], 1000),
                WitnessCheck::Unsupported { .. }
            ));
        }
        p.clauses[0].conclusion = call(
            Name::new("==", 0),
            vec![call(symbol, vec![atom(0)]), atom(3)],
        );
        assert!(matches!(
            check(&p, &[value(3)], 1000),
            WitnessCheck::Valid { clauses: 1 }
        ));
        assert!(matches!(
            check(&p, &[value(4)], 1000),
            WitnessCheck::Invalid {
                clause: 0,
                model: Some(_)
            }
        ));
    }
}
