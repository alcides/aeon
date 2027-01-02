//! Shared existential function search. Z3 models are candidate suggestions,
//! not proofs. No candidate evaluation or fitness occurs at this boundary.
use super::{Result, Translator};
use crate::{
    ast::{CoreValue, DecimalInt, Term, TermNode, Type, default_location},
    core_typing::abstraction,
    inductives::ConstructorRegistry,
    name::Name,
    smt_prepare::Scope,
    synthesis_problem::SolverProblem,
};
use num_bigint::{BigInt, Sign};
use serde::Serialize;
use std::{
    collections::HashSet,
    time::{Duration, Instant},
};
use z3::{
    Config, DeclKind, FuncDecl, Model, Params, SatResult, Solver, Sort, SortKind,
    ast::{Ast, Bool, Dynamic, Int, exists_const, forall_const},
};

#[derive(Debug, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum SearchEnd {
    Limit,
    Unsat,
    Timeout,
    ResourceLimit,
    Unknown { reason: String },
    Unsupported { reason: String },
}
#[derive(Debug, Serialize)]
pub struct JointSearch {
    pub candidates: Vec<Vec<Term>>,
    pub end: SearchEnd,
}
pub(super) fn sort(t: &Type) -> Result<Sort> {
    for (name, s) in [
        ("Int", Sort::int()),
        ("Bool", Sort::bool()),
        ("Float", Sort::real()),
    ] {
        if t.source_eq(&Type::builtin(name)) {
            return Ok(s);
        }
    }
    Err("unsupported joint SMT sort".into())
}
fn base(t: &Dynamic) -> Result<Type> {
    Ok(Type::builtin(match t.get_sort().kind() {
        SortKind::Int => "Int",
        SortKind::Bool => "Bool",
        SortKind::Real => "Float",
        _ => return Err("unsupported model expression sort".into()),
    }))
}
fn refs(args: &[Dynamic]) -> Vec<&dyn Ast> {
    args.iter().map(|a| a as &dyn Ast).collect()
}
fn term(node: TermNode) -> Term {
    Term::new(node, default_location())
}
fn var(n: Name) -> Term {
    term(TermNode::Var { name: n })
}
fn op(name: &str, ty: Type, args: impl IntoIterator<Item = Term>) -> Term {
    args.into_iter().fold(
        term(TermNode::TypeApplication {
            body: var(Name::new(name, 0)),
            ty,
        }),
        |fun, arg| term(TermNode::Application { fun, arg }),
    )
}
fn int_literal(n: BigInt, ty: &Type) -> Result<Term> {
    let literal = |n: BigInt| -> Result<Term> {
        let value = if ty.source_eq(&Type::builtin("Int")) {
            CoreValue::Int(DecimalInt(n))
        } else {
            // Source converts the integer numerator/denominator separately
            // to Float. Never silently round an overflowing model to infinity.
            CoreValue::from_float(crate::smt_model_values::rational_to_float(n, 1.into())?)
        };
        Ok(term(TermNode::Literal {
            literal: value,
            ty: ty.clone(),
        }))
    };
    if n.sign() == Sign::Minus {
        Ok(op("-", ty.clone(), [literal(0.into())?, literal(-n)?]))
    } else {
        literal(n)
    }
}
fn interpret(model: &Model, f: &FuncDecl, args: &[Dynamic]) -> Result<Dynamic> {
    if f.arity() != args.len() || args.len() > 64 {
        return Err("model interpretation arity".into());
    }
    let fresh: Vec<_> = args
        .iter()
        .map(|a| Dynamic::fresh_const("model_completion", &a.get_sort()))
        .collect();
    model
        .eval(&f.apply(&refs(&fresh)), true)
        .ok_or("missing completed model")?;
    let Some(table) = model.get_func_interp(f) else {
        return model
            .eval(&f.apply(&refs(args)), true)
            .ok_or("missing function interpretation".into());
    };
    if table.get_num_entries() > 4096 {
        return Err("model table resource limit".into());
    }
    let otherwise = table.get_else().ok_or("missing else interpretation")?;
    let asts: Vec<_> = args.iter().map(Ast::get_z3_ast).collect();
    // SAFETY: all arguments and else AST belong to the same current model
    // context. Z3 substitutes free de Bruijn indices in order (as Z3Py).
    // Wrap the result immediately so its reference remains live.
    let mut value = unsafe {
        Dynamic::wrap(
            otherwise.get_ctx(),
            z3_sys::Z3_substitute_vars(
                otherwise.get_ctx().get_z3_context(),
                otherwise.get_z3_ast(),
                asts.len() as u32,
                asts.as_ptr(),
            )
            .ok_or("missing instantiated else")?,
        )
    };
    for entry in table.get_entries() {
        let inputs = entry.get_args();
        if inputs.len() != args.len() {
            return Err("model table entry arity".into());
        }
        let comparisons = args
            .iter()
            .zip(inputs)
            .map(|(a, b)| a.safe_eq(&b).map_err(|_| "model entry sort mismatch"))
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let guard = Bool::and(&comparisons.iter().collect::<Vec<_>>());
        let next = entry.get_value();
        if next.get_sort() != value.get_sort() {
            return Err("model entry result sort mismatch".into());
        }
        value = guard.ite(&next, &value);
    }
    Ok(value.simplify())
}
// Close every helper while treating formal inputs as opaque. Expanding a
// helper with model.eval on the whole application would assign the formal
// inputs arbitrary values and corrupt the generalized candidate.
fn close(
    node: &Dynamic,
    inputs: &[Dynamic],
    model: &Model,
    expanding: &mut Vec<u32>,
    budget: &mut usize,
    depth: usize,
) -> Result<Dynamic> {
    *budget = budget
        .checked_sub(1)
        .ok_or("model expression resource limit")?;
    if depth > 256 {
        return Err("model expression depth limit".into());
    }
    if inputs.iter().any(|a| a == node) {
        return Ok(node.clone());
    }
    if !node.is_app() {
        return Err("non-application model expression".into());
    }
    let f = node.decl();
    let children = node.children();
    if f.kind() == DeclKind::Uninterpreted {
        if children.is_empty() {
            return model
                .eval(node, true)
                .ok_or("missing model constant".into());
        }
        // Exact declaration identity from the live application's context.
        // SAFETY: node.is_app() was checked above; the app and declaration
        // remain borrowed from node for this call.
        let id = unsafe {
            let c = node.get_ctx().get_z3_context();
            let a = z3_sys::Z3_to_app(c, node.get_z3_ast()).ok_or("missing model app")?;
            let d = z3_sys::Z3_get_app_decl(c, a).ok_or("missing model declaration")?;
            z3_sys::Z3_get_func_decl_id(c, d)
        };
        if expanding.contains(&id) {
            return Err("recursive model interpretation".into());
        }
        let expr = interpret(model, &f, &children)?;
        expanding.push(id);
        let result = close(&expr, inputs, model, expanding, budget, depth + 1);
        expanding.pop();
        return result;
    }
    if children.is_empty() {
        return Ok(node.clone());
    }
    let closed = children
        .iter()
        .map(|a| close(a, inputs, model, expanding, budget, depth + 1))
        .collect::<Result<Vec<_>>>()?;
    Ok(f.apply(&refs(&closed)))
}
fn decode(
    node: &Dynamic,
    inputs: &[(Dynamic, Name)],
    budget: &mut usize,
    depth: usize,
) -> Result<Term> {
    *budget = budget.checked_sub(1).ok_or("model decode resource limit")?;
    if depth > 256 {
        return Err("model decode depth limit".into());
    }
    if let Some(b) = node.as_bool().and_then(|b| b.as_bool()) {
        return Ok(term(TermNode::Literal {
            literal: CoreValue::Bool(b),
            ty: Type::builtin("Bool"),
        }));
    }
    if node.kind() == z3::AstKind::Numeral {
        let ty = base(node)?;
        let text = crate::smt_model_values::numeral(node)?;
        let (num, den) = text.split_once('/').unwrap_or((&text, "1"));
        let num: BigInt = num.parse().map_err(|_| "invalid model numerator")?;
        let den: BigInt = den.parse().map_err(|_| "invalid model denominator")?;
        if den == 1.into() {
            return int_literal(num, &ty);
        }
        if !ty.source_eq(&Type::builtin("Float")) {
            return Err("nonintegral Int model".into());
        }
        return Ok(op(
            "/",
            ty.clone(),
            [int_literal(num, &ty)?, int_literal(den, &ty)?],
        ));
    }
    if let Some((_, n)) = inputs.iter().find(|(a, _)| a == node) {
        return Ok(var(n.clone()));
    }
    if !node.is_app() {
        return Err("nonapplication model result".into());
    }
    let kind = node.decl().kind();
    let args = node.children();
    let mut children = args
        .iter()
        .map(|a| decode(a, inputs, budget, depth + 1))
        .collect::<Result<Vec<_>>>()?
        .into_iter();
    if kind == DeclKind::Ite {
        if args.len() != 3 {
            return Err("bad model ite".into());
        }
        return Ok(term(TermNode::If {
            cond: children.next().unwrap(),
            then: children.next().unwrap(),
            otherwise: children.next().unwrap(),
        }));
    }
    let ty = base(args.first().ok_or("unsupported model atom")?)?;
    let first = children.next().ok_or("missing model operand")?;
    if kind == DeclKind::Uminus {
        return Ok(op("-", ty.clone(), [int_literal(0.into(), &ty)?, first]));
    }
    let name = match kind {
        DeclKind::Add => "+",
        DeclKind::Sub => "-",
        DeclKind::Mul => "*",
        DeclKind::Div | DeclKind::Idiv => "/",
        DeclKind::Mod => "%",
        DeclKind::Lt => "<",
        DeclKind::Le => "<=",
        DeclKind::Gt => ">",
        DeclKind::Ge => ">=",
        DeclKind::Eq => "==",
        DeclKind::Distinct => "!=",
        DeclKind::And => "&&",
        DeclKind::Or => "||",
        DeclKind::Not => "!",
        DeclKind::Implies => "-->",
        _ => return Err(format!("unsupported model operator {kind:?}")),
    };
    if let Some(second) = children.next() {
        Ok(
            children.fold(op(name, ty.clone(), [first, second]), |v, c| {
                op(name, ty.clone(), [v, c])
            }),
        )
    } else {
        Ok(op(name, ty, [first]))
    }
}
fn run(
    problem: &SolverProblem,
    max_models: usize,
    timeout_ms: u32,
    candidates: &mut Vec<Vec<Term>>,
) -> Result<SearchEnd> {
    if max_models == 0 {
        return Ok(SearchEnd::Limit);
    }
    if timeout_ms == 0 {
        return Ok(SearchEnd::Timeout);
    }
    if max_models > 64 || problem.holes.len() > 64 || problem.clauses.len() > 4096 {
        return Ok(SearchEnd::ResourceLimit);
    }
    if problem.holes.is_empty() {
        return Err("no joint holes".into());
    }
    let deadline = Instant::now() + Duration::from_millis(timeout_ms.into());
    let solver = Solver::new();
    let registry = ConstructorRegistry::default();
    let mut common = Scope::default();
    let mut names = HashSet::new();
    let mut functions = vec![];
    for h in &problem.holes {
        if h.params.len() > 64 {
            return Ok(SearchEnd::ResourceLimit);
        }
        if !names.insert(h.symbol.to_string()) || h.symbol.to_string().contains('\0') {
            return Err("invalid/duplicate joint symbol".into());
        }
        let params = if h.params.is_empty() {
            vec![(Name::new("_dummy", 0), Type::builtin("Int"))]
        } else {
            h.params.clone()
        };
        let domain = params
            .iter()
            .map(|(_, ty)| sort(ty))
            .collect::<Result<Vec<_>>>()?;
        let signature = params
            .into_iter()
            .rev()
            .fold(h.base.clone(), |ret, (name, ty)| abstraction(name, ty, ret));
        common = common.with_function(&h.symbol, signature);
        let f = FuncDecl::new(
            h.symbol.to_string(),
            &domain.iter().collect::<Vec<_>>(),
            &sort(&h.base)?,
        );
        functions.push(f);
    }
    let mut scoped = Vec::with_capacity(problem.clauses.len());
    for clause in &problem.clauses {
        if clause.variables.len() > 4096 {
            return Ok(SearchEnd::ResourceLimit);
        }
        let mut scope = common.clone();
        let mut bound = vec![];
        let mut seen = HashSet::new();
        for (n, t) in &clause.variables {
            if !seen.insert(n.to_string())
                || names.contains(&n.to_string())
                || n.to_string().contains('\0')
            {
                return Err("invalid clause bound name".into());
            }
            bound.push(Dynamic::new_const(n.to_string(), &sort(t)?));
            scope = scope.with_var(n, t.clone());
        }
        scoped.push((scope, bound));
    }
    // A single translator owns the common Z3 sorts and function declarations.
    // Recreating it per clause would redeclare Unit in the same context.
    let mut translator = Translator::new(&common, &registry);
    for (clause, (scope, bound)) in problem.clauses.iter().zip(&scoped) {
        translator.scope = scope;
        translator.vars.clear();
        translator.memo.clear();
        let implication = translator
            .term(&clause.premise, 0)?
            .as_bool()?
            .implies(translator.term(&clause.conclusion, 0)?.as_bool()?);
        solver.assert(if bound.is_empty() {
            implication
        } else {
            forall_const(&refs(bound), &[], &implication)
        });
    }
    while candidates.len() < max_models {
        let remaining = deadline.saturating_duration_since(Instant::now());
        if remaining.is_zero() {
            return Ok(SearchEnd::Timeout);
        }
        let mut params = Params::new();
        params.set_u32(
            "timeout",
            remaining.as_millis().clamp(1, u32::MAX as u128) as u32,
        );
        solver.set_params(&params).map_err(|e| e.to_string())?;
        match solver.check() {
            SatResult::Unsat => return Ok(SearchEnd::Unsat),
            SatResult::Unknown => {
                let reason = solver
                    .get_reason_unknown()
                    .unwrap_or_else(|| "unknown".into());
                return Ok(
                    if reason.contains("timeout") || Instant::now() >= deadline {
                        SearchEnd::Timeout
                    } else {
                        SearchEnd::Unknown { reason }
                    },
                );
            }
            SatResult::Sat => {}
        }
        let model = solver.get_model().ok_or("missing joint solver model")?;
        let mut terms = vec![];
        let mut differences = vec![];
        for (h, f) in problem.holes.iter().zip(&functions) {
            let inputs = h
                .params
                .iter()
                .map(|(n, t)| {
                    if n.to_string().contains('\0') {
                        return Err("NUL formal parameter".into());
                    }
                    Ok(Dynamic::fresh_const("joint_input", &sort(t)?))
                })
                .collect::<Result<Vec<_>>>()?;
            let args = if inputs.is_empty() {
                vec![Dynamic::from_ast(&Int::from_i64(0))]
            } else {
                inputs.clone()
            };
            let expr = close(
                &interpret(&model, f, &args)?,
                &inputs,
                &model,
                &mut vec![],
                &mut 100_000,
                0,
            )?;
            let vars = inputs
                .iter()
                .cloned()
                .zip(h.params.iter().map(|(n, _)| n.clone()))
                .collect::<Vec<_>>();
            let mut body = decode(&expr, &vars, &mut 100_000, 0)?;
            for name in h.abstractions.iter().rev() {
                body = term(TermNode::Abstraction {
                    var_name: name.clone(),
                    body,
                });
            }
            terms.push(body);
            let different = f.apply(&refs(&args)).ne(&expr);
            differences.push(if inputs.is_empty() {
                different
            } else {
                exists_const(&refs(&inputs), &[], &different)
            });
        }
        candidates.push(terms);
        solver.assert(Bool::or(&differences.iter().collect::<Vec<_>>()));
    }
    Ok(SearchEnd::Limit)
}
/// Enumerate complete product candidates and block their interpreted functions,
/// never individual hole models. Distinguish an exhausted solver from a budget
/// or unsupported decoding path. A result is not yet a checked program.
pub fn search_joint_z3(problem: &SolverProblem, max_models: usize, timeout_ms: u32) -> JointSearch {
    z3::with_z3_config(&Config::new(), || {
        let mut candidates = vec![];
        let end = run(problem, max_models, timeout_ms, &mut candidates).unwrap_or_else(|reason| {
            if reason.contains("resource limit") || reason.contains("depth limit") {
                SearchEnd::ResourceLimit
            } else {
                SearchEnd::Unsupported { reason }
            }
        });
        JointSearch { candidates, end }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ast::{Liquid, Literal},
        synthesis_problem::{SolverClause, SolverHole},
    };
    #[test]
    fn model_tables_preserve_two_formal_inputs_and_entry_overrides() {
        z3::with_z3_config(&Config::new(), || {
            let f = FuncDecl::new("f", &[&Sort::int(), &Sort::int()], &Sort::int());
            let a = Int::fresh_const("a");
            let b = Int::fresh_const("b");
            let solver = Solver::new();
            let guard = Bool::and(&[&a.eq(1), &b.eq(2)]);
            let expected = guard.ite(&Int::from_i64(99), &Int::from_i64(11));
            solver.assert(forall_const(
                &[&a, &b],
                &[],
                &f.apply(&[&a, &b]).as_int().unwrap().eq(expected),
            ));
            assert_eq!(solver.check(), SatResult::Sat);
            let model = solver.get_model().unwrap();
            let args = vec![Dynamic::from_ast(&a), Dynamic::from_ast(&b)];
            let expr = interpret(&model, &f, &args).unwrap();
            let expr = close(&expr, &args, &model, &mut vec![], &mut 10000, 0).unwrap();
            for (a, b, value) in [(1, 2, 99), (2, 1, 11), (0, 0, 11)] {
                let v0 = Dynamic::from_ast(&Int::from_i64(a));
                let v1 = Dynamic::from_ast(&Int::from_i64(b));
                let evaluated = expr
                    .substitute(&[(&args[0], &v0), (&args[1], &v1)])
                    .simplify();
                assert_eq!(evaluated.as_int().unwrap().as_i64(), Some(value));
            }
        });
    }
    #[test]
    fn genuine_no_model_limit_timeout_and_resource_are_distinct() {
        let h = SolverHole {
            name: Name::new("h", 11),
            symbol: Name::new("joint_h", 12),
            params: vec![],
            abstractions: vec![],
            base: Type::builtin("Int"),
        };
        let problem = SolverProblem {
            holes: vec![h],
            clauses: vec![SolverClause {
                variables: vec![],
                premise: Liquid::literal(Literal::Bool(true)),
                conclusion: Liquid::literal(Literal::Bool(false)),
            }],
        };
        assert!(matches!(
            search_joint_z3(&problem, 1, 1000).end,
            SearchEnd::Unsat
        ));
        assert!(matches!(
            search_joint_z3(&problem, 1, 0).end,
            SearchEnd::Timeout
        ));
        assert!(matches!(
            search_joint_z3(&problem, 0, 1000).end,
            SearchEnd::Limit
        ));
        assert!(matches!(
            search_joint_z3(&problem, 65, 1000).end,
            SearchEnd::ResourceLimit
        ));
    }
}
