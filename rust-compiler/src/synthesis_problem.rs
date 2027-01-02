//! First-order whole-program synthesis obligations, independently
//! verified by the ordinary compiler. This constructs a search problem;
//! it is not a solver result, proof, or completed program.
use crate::{
    ast::{
        CoreValue, DecimalInt, Liquid, LiquidNode, Literal, Term, TermNode, Type, TypeNode,
        default_location,
    },
    core_bind::populate_mutual_companions,
    core_check::Checker,
    core_liquid::{liquefy, substitute_term},
    core_typing::{TypingContext, abstraction, app},
    decorators::Metadata,
    entailment::entailment_context,
    inductives::ConstructorRegistry,
    name::{FreshCounter, Name},
    smt_prepare::{Scope, flatten_prepared},
    smt_reflect::{ReflectionPreparation, prepare_reflection},
    theorem_completion::{get_holes, identify_holes},
    vc_display::simplify_expr,
    vcs::{Constraint, ConstraintNode},
};
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

const MAX_DEFS: usize = 512;
const MAX_HOLES: usize = 64;
const MAX_PARAMS: usize = 64;

#[derive(Debug)]
pub enum ProblemError {
    Unsupported(String),
    ResourceLimit,
}
type Result<T> = std::result::Result<T, ProblemError>;
fn bad(e: impl std::fmt::Debug) -> ProblemError {
    ProblemError::Unsupported(format!("{e:?}"))
}
fn typing_error(e: crate::core_typing::TypingError) -> ProblemError {
    if e == crate::core_typing::TypingError::ResourceLimit {
        ProblemError::ResourceLimit
    } else {
        bad(e)
    }
}
fn proof_error(e: crate::theorem_completion::ProofError) -> ProblemError {
    if matches!(e, crate::theorem_completion::ProofError::ResourceLimit) {
        ProblemError::ResourceLimit
    } else {
        bad(e)
    }
}
fn liquid_error(e: crate::core_liquid::CoreLiquidError) -> ProblemError {
    if e == crate::core_liquid::CoreLiquidError::ResourceLimit {
        ProblemError::ResourceLimit
    } else {
        bad(e)
    }
}
fn check_error(e: crate::core_check::CheckError) -> ProblemError {
    if matches!(
        e,
        crate::core_check::CheckError::Typing(crate::core_typing::TypingError::ResourceLimit)
    ) {
        ProblemError::ResourceLimit
    } else {
        bad(e)
    }
}
fn display_error(e: crate::vc_display::DisplayError) -> ProblemError {
    if e == crate::vc_display::DisplayError::ResourceLimit {
        ProblemError::ResourceLimit
    } else {
        bad(e)
    }
}
fn unsupported(s: &str) -> ProblemError {
    ProblemError::Unsupported(s.into())
}

/// A hole's exact owning definition and checked lexical judgment.
pub struct HoleSpec {
    pub name: Name,
    pub function: Name,
    pub ty: Type,
    pub ctx: TypingContext,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SolverHole {
    pub name: Name,
    pub symbol: Name,
    pub params: Vec<(Name, Type)>,
    pub abstractions: Vec<Name>,
    pub base: Type,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SolverClause {
    pub variables: Vec<(Name, Type)>,
    pub premise: Liquid,
    pub conclusion: Liquid,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SolverProblem {
    pub holes: Vec<SolverHole>,
    pub clauses: Vec<SolverClause>,
}

fn base_type(ty: &Type) -> Result<Type> {
    let base = match &*ty.node {
        TypeNode::Refined { base, .. } => base,
        _ => ty,
    };
    if ["Int", "Bool", "Float"]
        .iter()
        .any(|name| base.source_eq(&Type::builtin(name)))
    {
        Ok(base.clone())
    } else {
        Err(unsupported("joint solver requires Int, Bool or Float"))
    }
}
fn term(node: TermNode) -> Term {
    Term::new(node, default_location())
}
fn var(n: &Name) -> Term {
    term(TermNode::Var { name: n.clone() })
}
fn int(n: i64) -> Term {
    term(TermNode::Literal {
        literal: CoreValue::Int(DecimalInt(n.into())),
        ty: Type::builtin("Int"),
    })
}
fn bool_liquid(value: bool) -> Liquid {
    Liquid::literal(Literal::Bool(value))
}
fn refined(n: Name, base: Type, predicate: Liquid) -> Type {
    Type::new(
        TypeNode::Refined {
            name: n,
            base,
            refinement: predicate,
        },
        default_location(),
    )
}
fn conjunction(left: Constraint, right: Constraint) -> Constraint {
    Constraint::new(ConstraintNode::Conjunction {
        left,
        right,
        loc: None,
    })
}

/// Preserve the original bindings and remove only the synthetic main
/// placeholder at the tail. A bound user ?main is not this placeholder.
pub fn without_main_placeholder(program: &Term) -> Result<Term> {
    let mut spine = vec![];
    let mut current = program;
    loop {
        if spine.len() >= MAX_DEFS {
            return Err(ProblemError::ResourceLimit);
        }
        match &*current.node {
            TermNode::Let { body, .. } | TermNode::Rec { body, .. } => {
                spine.push(current);
                current = body;
            }
            _ => break,
        }
    }
    if !matches!(&*current.node,TermNode::Hole{name} if *name==Name::new("main",0)) {
        return Ok(program.clone());
    }
    let mut tail = int(1);
    for outer in spine.into_iter().rev() {
        let mut node = (*outer.node).clone();
        match &mut node {
            TermNode::Let { body, .. } | TermNode::Rec { body, .. } => *body = tail,
            _ => unreachable!(),
        }
        tail = Term::new(node, outer.loc.clone());
    }
    Ok(tail)
}

/// Raw source entrypoint targets, without consuming fresh identifiers.
/// Empty synthetic main at the end of the spine is not a body target.
pub fn raw_hole_targets(program: &Term) -> Result<Vec<(Name, Vec<Name>)>> {
    raw_hole_targets_without_main(&without_main_placeholder(program)?)
}

fn raw_hole_targets_without_main(program: &Term) -> Result<Vec<(Name, Vec<Name>)>> {
    let mut current = program;
    let mut targets = vec![];
    let mut provided = HashSet::new();
    let mut definitions = 0;
    while let TermNode::Rec {
        var_name,
        var_value,
        body,
        ..
    } = &*current.node
    {
        definitions += 1;
        if definitions > MAX_DEFS {
            return Err(ProblemError::ResourceLimit);
        }
        let holes = get_holes(var_value).map_err(proof_error)?;
        if !holes.is_empty() {
            provided.extend(holes.iter().cloned());
            if provided.len() > MAX_HOLES {
                return Err(ProblemError::ResourceLimit);
            }
            targets.push((var_name.clone(), holes));
        }
        current = body;
    }
    let present = get_holes(program)
        .map_err(proof_error)?
        .into_iter()
        .collect::<HashSet<_>>();
    if provided != present {
        return Err(unsupported(
            "joint search requires every program hole in target list",
        ));
    }
    Ok(targets)
}

/// Source entrypoint target ordering (first hole occurrence, last
/// owner when repeated), using the existing refined hole judgment.
/// This is the raw lexical scope before grammar component preparation.
pub fn hole_specs(
    ctx: &TypingContext,
    program: &Term,
    expected: &Type,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout: u32,
) -> Result<Vec<HoleSpec>> {
    let program = without_main_placeholder(program)?;
    let mut order = vec![];
    let mut owners = HashMap::new();
    for (owner, holes) in raw_hole_targets_without_main(&program)? {
        for hole in holes {
            if !owners.contains_key(&hole) {
                order.push(hole.clone());
            }
            owners.insert(hole, owner.clone());
        }
    }
    let mut judgments =
        identify_holes(ctx, &program, expected, fresh, registry, timeout).map_err(proof_error)?;
    order
        .into_iter()
        .map(|name| {
            let j = judgments
                .remove(&name)
                .ok_or_else(|| unsupported("missing checked hole judgment"))?;
            let function = owners
                .remove(&name)
                .ok_or_else(|| unsupported("missing hole owner"))?;
            Ok(HoleSpec {
                name,
                function,
                ty: j.expected,
                ctx: j.context,
            })
        })
        .collect()
}

fn wrap(schema: &SolverHole, mut value: Term) -> Term {
    for name in schema.abstractions.iter().rev() {
        value = term(TermNode::Abstraction {
            var_name: name.clone(),
            body: value,
        });
    }
    value
}
fn symbolic_value(schema: &SolverHole) -> Term {
    let args: Vec<_> = if schema.params.is_empty() {
        vec![int(0)]
    } else {
        schema.params.iter().map(|(name, _)| var(name)).collect()
    };
    wrap(
        schema,
        args.into_iter().fold(var(&schema.symbol), |fun, arg| {
            term(TermNode::Application { fun, arg })
        }),
    )
}
fn true_return(ty: &Type, fresh: &mut FreshCounter, depth: usize) -> Result<Type> {
    if depth > MAX_PARAMS {
        return Err(ProblemError::ResourceLimit);
    }
    if let TypeNode::Abstraction {
        var_name,
        var_type,
        result,
        multiplicity,
    } = &*ty.node
    {
        return Ok(Type::new(
            TypeNode::Abstraction {
                var_name: var_name.clone(),
                var_type: var_type.clone(),
                result: true_return(result, fresh, depth + 1)?,
                multiplicity: *multiplicity,
            },
            ty.loc.clone(),
        ));
    }
    if !base_type(ty)?.source_eq(&Type::builtin("Bool")) {
        return Err(unsupported("joint solver properties must return Bool"));
    }
    let name = Name::new("property_result", fresh.fresh());
    Ok(refined(
        name.clone(),
        Type::builtin("Bool"),
        Liquid::variable(name),
    ))
}
fn strengthen(
    program: &Term,
    properties: &HashSet<Name>,
    fresh: &mut FreshCounter,
    depth: usize,
) -> Result<Term> {
    if depth > MAX_DEFS {
        return Err(ProblemError::ResourceLimit);
    }
    let mut node = (*program.node).clone();
    match &mut node {
        TermNode::Rec {
            var_name,
            var_type,
            body,
            ..
        } => {
            // Source dataclasses.replace evaluates its body keyword before var_type.
            *body = strengthen(body, properties, fresh, depth + 1)?;
            if properties.contains(var_name) {
                *var_type = true_return(var_type, fresh, 0)?;
            }
        }
        TermNode::Let { body, .. } => *body = strengthen(body, properties, fresh, depth + 1)?,
        _ => return Ok(program.clone()),
    }
    Ok(Term::new(node, program.loc.clone()))
}
fn check_liquid(t: &Liquid, symbols: &HashSet<Name>) -> Result<()> {
    let mut stack = vec![t];
    let mut work = 100_000usize;
    while let Some(t) = stack.pop() {
        work = work.checked_sub(1).ok_or(ProblemError::ResourceLimit)?;
        match &*t.node {
            LiquidNode::App { fun, args } => {
                if !symbols.contains(fun)
                    && !matches!(
                        fun.pretty(),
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
                {
                    return Err(unsupported("joint solver cannot translate function"));
                }
                stack.extend(args);
            }
            LiquidNode::Var { .. }
            | LiquidNode::Literal {
                literal: Literal::Bool(_) | Literal::Int(_) | Literal::Float(_),
            } => (),
            _ => return Err(unsupported("joint solver cannot translate predicate")),
        }
    }
    Ok(())
}
type Reflection = (Name, Type, Vec<Name>, Liquid);
fn reflect_obligation(mut obligation: Constraint, reflections: &[Reflection]) -> Constraint {
    for (name, ty, params, body) in reflections.iter().rev() {
        obligation = Constraint::new(ConstraintNode::Reflected {
            name: name.clone(),
            ty: ty.clone(),
            params: params.clone(),
            body: body.clone(),
            seq: obligation,
        });
    }
    obligation
}
fn check(
    ctx: &TypingContext,
    value: &Term,
    declared: &Type,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout: u32,
) -> Result<Constraint> {
    let mut checker = Checker::new(fresh, registry).with_native_entailment(timeout);
    checker.exact_application_identities = true;
    let goal = checker.check(ctx, value, declared).map_err(check_error)?;
    entailment_context(ctx, goal, fresh, registry).map_err(typing_error)
}

#[derive(Clone, Copy, Debug)]
pub struct ProblemOptions {
    pub lexical_only: bool,
    pub timeout_ms: u32,
}

/// Construct native first-order shared unknowns and logical clauses.
/// The caller provides checked hole contexts. No solver acceptance is
/// inferred from constructing this object.
pub fn build_solver_problem(
    ctx: &TypingContext,
    program: &Term,
    holes: &[HoleSpec],
    metadata: &Metadata,
    options: ProblemOptions,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
) -> Result<SolverProblem> {
    let ProblemOptions {
        lexical_only,
        timeout_ms: timeout,
    } = options;
    if holes.len() > MAX_HOLES {
        return Err(ProblemError::ResourceLimit);
    }
    let program = without_main_placeholder(program)?;
    let mut globals = ctx
        .scope
        .entries()
        .iter()
        .map(|b| b.name().value())
        .collect::<HashSet<_>>();
    let mut occupied = globals.clone();
    let mut cur = &program;
    let mut defs = 0;
    while let TermNode::Let { var_name, body, .. } | TermNode::Rec { var_name, body, .. } =
        &*cur.node
    {
        defs += 1;
        if defs > MAX_DEFS {
            return Err(ProblemError::ResourceLimit);
        }
        occupied.insert(var_name.clone());
        if lexical_only {
            globals.insert(var_name.clone());
        }
        cur = body;
    }
    for hole in holes {
        occupied.insert(hole.name.clone());
        occupied.extend(hole.ctx.scope.entries().iter().map(|b| b.name().value()));
        let mut ty = &hole.ty;
        for _ in 0..MAX_PARAMS {
            let TypeNode::Abstraction {
                var_name, result, ..
            } = &*ty.node
            else {
                break;
            };
            occupied.insert(var_name.clone());
            ty = result;
        }
    }
    let mut schemas = vec![];
    let mut symbolic = program.clone();
    let mut symbolic_ctx = ctx.snapshot();
    let mut signatures = vec![];
    let mut names = HashSet::new();
    for hole in holes {
        if !names.insert(hole.name.clone()) {
            return Err(unsupported("duplicate hole specification"));
        }
        let mut params = hole
            .ctx
            .concrete_vars()
            .into_iter()
            .filter_map(|(n, ty)| {
                if globals.contains(&n) {
                    None
                } else {
                    base_type(&ty).ok().map(|b| (n, b))
                }
            })
            .collect::<Vec<_>>();
        let mut abstractions = vec![];
        let mut ty = &hole.ty;
        while let TypeNode::Abstraction {
            var_name,
            var_type,
            result,
            ..
        } = &*ty.node
        {
            if params.len() >= MAX_PARAMS {
                return Err(ProblemError::ResourceLimit);
            }
            params.push((var_name.clone(), base_type(var_type)?));
            abstractions.push(var_name.clone());
            ty = result;
        }
        if params.len() > MAX_PARAMS {
            return Err(ProblemError::ResourceLimit);
        }
        let base = base_type(ty)?;
        let symbol = Name::new(&format!("joint_{}", hole.name.pretty()), fresh.fresh());
        if !occupied.insert(symbol.clone()) {
            return Err(unsupported(
                "joint solver fresh symbol collides with existing binding",
            ));
        }
        let schema = SolverHole {
            name: hole.name.clone(),
            symbol: symbol.clone(),
            params,
            abstractions,
            base: base.clone(),
        };
        let declarations = if schema.params.is_empty() {
            let dummy = Name::new("unused", fresh.fresh());
            if !occupied.insert(dummy.clone()) {
                return Err(unsupported(
                    "joint solver fresh dummy collides with existing binding",
                ));
            }
            vec![(dummy, Type::builtin("Int"))]
        } else {
            schema.params.clone()
        };
        let signature = declarations
            .into_iter()
            .rev()
            .fold(base, |r, (n, t)| abstraction(n, t, r));
        symbolic_ctx = symbolic_ctx.with_var(symbol, signature.clone());
        symbolic = substitute_term(&symbolic, &symbolic_value(&schema), &hole.name)
            .map_err(liquid_error)?;
        signatures.push(signature);
        schemas.push(schema);
    }
    let mut properties = HashSet::new();
    for (name, entry) in &metadata.functions {
        if entry.property.is_some() {
            properties.insert(name.clone());
        }
        if let Some(examples) = &entry.examples {
            properties.extend(examples.iter().map(|ex| ex.function.clone()));
        }
    }
    symbolic = populate_mutual_companions(&strengthen(&symbolic, &properties, fresh, 0)?);
    let mut constraints = Constraint::truth(true);
    let mut prefix = symbolic_ctx.snapshot();
    let mut reflections = vec![];
    let mut current = &symbolic;
    let mut defs = 0;
    let symbols = schemas
        .iter()
        .map(|s| s.symbol.clone())
        .collect::<HashSet<_>>();
    while let TermNode::Let { .. } | TermNode::Rec { .. } = &*current.node {
        defs += 1;
        if defs > MAX_DEFS {
            return Err(ProblemError::ResourceLimit);
        }
        let TermNode::Rec {
            var_name,
            var_type,
            var_value,
            body,
            ..
        } = &*current.node
        else {
            return Err(unsupported(
                "joint solver requires typed top-level definitions",
            ));
        };
        let mut expr = var_value;
        let mut actual_params = vec![];
        while let TermNode::Abstraction { var_name, body } = &*expr.node {
            if actual_params.len() >= MAX_PARAMS {
                return Err(ProblemError::ResourceLimit);
            }
            actual_params.push(var_name.clone());
            expr = body;
        }
        let logical = liquefy(expr, registry).map_err(liquid_error)?;
        if properties.contains(var_name) {
            let mut allowed = symbols.clone();
            allowed.extend(reflections.iter().map(|r: &Reflection| r.0.clone()));
            check_liquid(
                logical.as_ref().ok_or_else(|| {
                    unsupported("joint solver cannot translate native property/example")
                })?,
                &allowed,
            )?;
        }
        let obligation = check(&prefix, var_value, var_type, fresh, registry, timeout)?;
        constraints = conjunction(constraints, reflect_obligation(obligation, &reflections));
        if matches!(&*var_type.node, TypeNode::Abstraction { .. }) {
            if let Some(mut logical) = logical {
                let mut formal = vec![];
                let mut ty = var_type;
                while let TypeNode::Abstraction {
                    var_name, result, ..
                } = &*ty.node
                {
                    formal.push(var_name.clone());
                    ty = result;
                }
                if formal.len() == actual_params.len() {
                    for (old, new) in actual_params.iter().zip(&formal) {
                        logical = logical
                            .substitute(&Liquid::variable(new.clone()), old)
                            .map_err(bad)?;
                    }
                    reflections.push((var_name.clone(), var_type.clone(), formal, logical));
                }
            }
            prefix = prefix.with_var(var_name.clone(), var_type.clone());
        } else if let (Some(logical), Ok(base)) = (logical, base_type(var_type)) {
            let binder = Name::new("bound_value", fresh.fresh());
            let mut equality = app(
                Name::new("==", 0),
                vec![Liquid::variable(binder.clone()), logical],
            );
            if let TypeNode::Refined {
                name, refinement, ..
            } = &*var_type.node
            {
                let pred = refinement
                    .substitute(&Liquid::variable(binder.clone()), name)
                    .map_err(bad)?;
                equality = app(Name::new("&&", 0), vec![equality, pred]);
            }
            prefix = prefix.with_var(var_name.clone(), refined(binder, base, equality));
        } else {
            prefix = prefix.with_var(var_name.clone(), var_type.clone());
        }
        current = body;
    }
    // A hole's scope is independent of the particular symbolic global
    // values in the prefix obligations. Add every original hole contract
    // with all shared unknown declarations, not specialized constants.
    for (hole, schema) in holes.iter().zip(&schemas) {
        let mut local = hole.ctx.snapshot();
        for (generated, signature) in schemas.iter().zip(&signatures) {
            local = local.with_var(generated.symbol.clone(), signature.clone());
        }
        let obligation = check(
            &local,
            &symbolic_value(schema),
            &hole.ty,
            fresh,
            registry,
            timeout,
        )?;
        constraints = conjunction(constraints, reflect_obligation(obligation, &reflections));
    }
    let mut clauses = vec![];
    for clause in
        flatten_prepared(&constraints, Scope::default(), fresh, registry).map_err(typing_error)?
    {
        let ReflectionPreparation::Acyclic(clause) =
            prepare_reflection(clause).map_err(typing_error)?
        else {
            return Err(unsupported("guarded reflection in joint synthesis problem"));
        };
        let conclusion = simplify_expr(&clause.conclusion).map_err(display_error)?;
        if conclusion.source_eq(&bool_liquid(true)) {
            continue;
        }
        let premise = simplify_expr(&clause.premise()).map_err(display_error)?;
        check_liquid(&premise, &symbols)?;
        check_liquid(&conclusion, &symbols)?;
        let mut free = premise
            .free_vars()
            .into_iter()
            .chain(conclusion.free_vars())
            .collect::<HashSet<_>>()
            .into_iter()
            .collect::<Vec<_>>();
        free.sort_by_key(ToString::to_string);
        if free
            .windows(2)
            .any(|p| p[0].to_string() == p[1].to_string())
        {
            return Err(unsupported(
                "joint solver ambiguous rendered variable identity",
            ));
        }
        let variables = free
            .into_iter()
            .filter_map(|n| {
                clause
                    .scope
                    .variables
                    .get(&n.to_string())
                    .map(|ty| (n, base_type(ty)))
            })
            .map(|(n, t)| Ok((n, t?)))
            .collect::<Result<Vec<_>>>()?;
        clauses.push(SolverClause {
            variables,
            premise,
            conclusion,
        });
    }
    Ok(SolverProblem {
        holes: schemas,
        clauses,
    })
}

/// Complete a candidate privately. No caller receives an executable program
/// unless independent validation has passed.
fn complete_candidate(program: &Term, model: (&SolverProblem, &[Term])) -> Result<Term> {
    let (problem, candidate) = model;
    if candidate.len() != problem.holes.len() {
        return Err(unsupported("joint candidate has wrong arity"));
    }
    let mut program = without_main_placeholder(program)?;
    let names = get_holes(&program)
        .map_err(proof_error)?
        .into_iter()
        .collect::<HashSet<_>>();
    let schemas = problem
        .holes
        .iter()
        .map(|h| h.name.clone())
        .collect::<HashSet<_>>();
    if names != schemas || schemas.len() != candidate.len() {
        return Err(unsupported(
            "joint candidate does not cover exactly the program holes",
        ));
    }
    for (hole, value) in problem.holes.iter().zip(candidate) {
        if !get_holes(value).map_err(proof_error)?.is_empty() {
            return Err(unsupported("joint candidate contains unresolved holes"));
        }
        program = substitute_term(&program, value, &hole.name).map_err(liquid_error)?;
    }
    if !get_holes(&program).map_err(proof_error)?.is_empty() {
        return Err(unsupported("joint candidate left unresolved program holes"));
    }
    Ok(populate_mutual_companions(&program))
}

fn check_completed(
    ctx: &TypingContext,
    program: &Term,
    expected: &Type,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> crate::verification_driver::CheckedCore {
    crate::verification_driver::CheckedCore::check(
        ctx,
        program,
        expected,
        fresh,
        registry,
        crate::verification_driver::CheckOptions {
            timeout_ms,
            source_path: None,
            strict_decidable: false,
        },
    )
}

/// Independent ordinary compiler refinement/ownership report, not a
/// logical witness or runtime specification check.
pub fn validate_candidate(
    ctx: &TypingContext,
    program: &Term,
    expected: &Type,
    model: (&SolverProblem, &[Term]),
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> Result<crate::verification_driver::CheckedCore> {
    let completed = complete_candidate(program, model)?;
    Ok(check_completed(
        ctx, &completed, expected, fresh, registry, timeout_ms,
    ))
}

#[derive(Debug, Serialize)]
pub struct CandidateCheck {
    pub check: std::result::Result<crate::verification_driver::CheckedCore, String>,
    pub witness: crate::smt_solver::WitnessCheck,
    pub logical_and_type_checked: bool,
    pub bounded_cnf: crate::bounded_cnf::CnfCheck,
    pub property_plan: crate::property_sampling::PropertyPlan,
    pub property_runtime: crate::runtime::PropertyRuntimeReport,
    /// All currently supported satisfaction gates passed; not backend cutover.
    pub satisfaction_checked: bool,
    pub runtime: crate::runtime::RuntimeSpecReport,
}

/// Run runtime validation only after both independent logical and original
/// program checks have passed. On failure retain evidence but never execute
/// the candidate. A passed runtime report only covers the current supported
/// satisfaction seam, not arbitrary objectives or full backend search.
pub fn check_candidate(
    ctx: &TypingContext,
    program: &Term,
    expected: &Type,
    model: (&SolverProblem, &[Term], &Metadata),
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> CandidateCheck {
    let plan =
        crate::property_sampling::prepare(ctx, program, model.2, registry, fresh, timeout_ms);
    check_candidate_with_plan(
        ctx,
        program,
        expected,
        (model, &plan),
        fresh,
        registry,
        timeout_ms,
    )
}

fn check_candidate_with_plan(
    ctx: &TypingContext,
    program: &Term,
    expected: &Type,
    prepared: (
        (&SolverProblem, &[Term], &Metadata),
        &crate::property_sampling::PropertyPlan,
    ),
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> CandidateCheck {
    let ((problem, candidate, metadata), plan) = prepared;
    let witness = crate::smt_solver::verify_joint_witness(problem, candidate, timeout_ms, registry);
    let completed = complete_candidate(program, (problem, candidate));
    let check = completed
        .as_ref()
        .map(|complete| check_completed(ctx, complete, expected, fresh, registry, timeout_ms))
        .map_err(|e| format!("{e:?}"));
    let logical_and_type_checked =
        witness.proved() && check.as_ref().is_ok_and(|report| report.accepted());
    let bounded_cnf = if logical_and_type_checked {
        crate::bounded_cnf::check_program(
            completed.as_ref().expect("checked completed candidate"),
            metadata,
        )
    } else {
        crate::bounded_cnf::CnfCheck::skipped(
            "independent logical or whole-program validation failed",
        )
    };
    let prepared = matches!(plan, crate::property_sampling::PropertyPlan::Ready { .. });
    let verified = logical_and_type_checked && bounded_cnf.passed();
    let runtime = if verified && prepared {
        crate::runtime::check_runtime(
            program,
            completed.as_ref().expect("checked completed candidate"),
            metadata,
            registry,
            timeout_ms,
        )
    } else {
        crate::runtime::RuntimeSpecReport::skipped(
            "independent logical, whole-program, bounded-CNF validation or property preparation failed",
        )
    };
    let property_runtime = if verified && !prepared {
        // Report explicit preparation rejection without evaluating any candidate code.
        crate::runtime::check_properties(
            program,
            completed.as_ref().expect("checked candidate"),
            plan,
            registry,
            timeout_ms,
        )
    } else if verified
        && matches!(
            &runtime.end,
            crate::runtime::RuntimeSpecEnd::Passed
                | crate::runtime::RuntimeSpecEnd::Rejected {
                    kind: crate::decorators::GoalKind::Example | crate::decorators::GoalKind::Csv,
                    ..
                }
        )
    {
        // Source bundles numerical and sampled checks, so a finite nonzero
        // example/CSV score doesn't suppress the independently evaluated property.
        // But failed requirements and runtime errors do short-circuit.
        crate::runtime::check_properties(
            program,
            completed.as_ref().expect("checked candidate"),
            plan,
            registry,
            timeout_ms,
        )
    } else {
        crate::runtime::PropertyRuntimeReport::skipped(
            "prior candidate gate did not permit property execution",
        )
    };
    let satisfaction_checked = verified && runtime.passed() && property_runtime.passed();
    CandidateCheck {
        check,
        witness,
        logical_and_type_checked,
        bounded_cnf,
        property_plan: plan.clone(),
        property_runtime,
        satisfaction_checked,
        runtime,
    }
}

#[derive(Debug, Serialize)]
pub struct CheckedSearch {
    pub problem: SolverProblem,
    pub search: crate::smt_solver::JointSearch,
    /// One actual whole-program refinement/ownership report per candidate.
    pub checks: Vec<std::result::Result<crate::verification_driver::CheckedCore, String>>,
    pub witnesses: Vec<crate::smt_solver::WitnessCheck>,
    /// Both independent logical and whole-program checks must pass.
    pub logical_and_type_checked: Vec<bool>,
    pub bounded_cnf: Vec<crate::bounded_cnf::CnfCheck>,
    /// Fixed corpus is prepared once using the original sketch, not per model.
    pub property_plan: crate::property_sampling::PropertyPlan,
    pub property_runtime: Vec<crate::runtime::PropertyRuntimeReport>,
    pub satisfaction_checked: Vec<bool>,
    /// Executed scalar example/require reports, or explicit rejection,
    /// unsupported/skip. No public backend acceptance/cutover yet.
    pub runtime: Vec<crate::runtime::RuntimeSpecReport>,
}
pub fn checked_search(
    ctx: &TypingContext,
    program: &Term,
    expected: &Type,
    problem_and_metadata: (SolverProblem, &Metadata),
    limits: (usize, u32),
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
) -> CheckedSearch {
    let (problem, metadata) = problem_and_metadata;
    let (max_models, timeout_ms) = limits;
    let plan =
        crate::property_sampling::prepare(ctx, program, metadata, registry, fresh, timeout_ms);
    let search = crate::smt_solver::search_joint_z3(&problem, max_models, timeout_ms);
    let mut checks = vec![];
    let mut witnesses = vec![];
    let mut logical_and_type_checked = vec![];
    let mut bounded_cnf = vec![];
    let mut runtime = vec![];
    let mut property_runtime = vec![];
    let mut satisfaction_checked = vec![];
    for candidate in &search.candidates {
        let evidence = check_candidate_with_plan(
            ctx,
            program,
            expected,
            ((&problem, candidate, metadata), &plan),
            fresh,
            registry,
            timeout_ms,
        );
        checks.push(evidence.check);
        witnesses.push(evidence.witness);
        logical_and_type_checked.push(evidence.logical_and_type_checked);
        bounded_cnf.push(evidence.bounded_cnf);
        runtime.push(evidence.runtime);
        property_runtime.push(evidence.property_runtime);
        satisfaction_checked.push(evidence.satisfaction_checked);
    }
    CheckedSearch {
        problem,
        search,
        checks,
        witnesses,
        logical_and_type_checked,
        bounded_cnf,
        property_plan: plan,
        property_runtime,
        satisfaction_checked,
        runtime,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::multiplicity::Multiplicity;

    fn rec(name: &Name, ty: Type, value: Term, body: Term) -> Term {
        term(TermNode::Rec {
            var_name: name.clone(),
            var_type: ty,
            var_value: value,
            body,
            multiplicity: Multiplicity::Omega,
            decreasing_by: vec![],
            mutual_group_id: None,
            companions: vec![],
        })
    }
    fn hole(name: &Name) -> Term {
        term(TermNode::Hole { name: name.clone() })
    }

    #[test]
    fn shared_global_unknowns_and_original_hole_scopes_both_reach_actual_vcs() {
        let f = Name::new("f", 101);
        let g = Name::new("g", 102);
        let h = Name::new("h", 103);
        let k = Name::new("k", 104);
        let v = Name::new("v", 105);
        let bool_ty = Type::builtin("Bool");
        let equal = Name::new("==", 0);
        let signature = abstraction(
            Name::new("a", 201),
            bool_ty.clone(),
            abstraction(Name::new("b", 202), bool_ty.clone(), bool_ty.clone()),
        );
        let ctx = TypingContext::new(vec![]).with_var(equal.clone(), signature);
        let program = rec(
            &f,
            bool_ty.clone(),
            hole(&h),
            rec(
                &g,
                refined(
                    v.clone(),
                    bool_ty.clone(),
                    app(
                        equal,
                        vec![Liquid::variable(v.clone()), Liquid::variable(f.clone())],
                    ),
                ),
                hole(&k),
                hole(&Name::new("main", 0)),
            ),
        );
        let mut fresh = FreshCounter::default();
        let registry = ConstructorRegistry::default();
        let top = Type::new(TypeNode::Top, default_location());
        let holes = hole_specs(&ctx, &program, &top, &mut fresh, &registry, 1000).unwrap();
        assert_eq!(
            holes.iter().map(|h| h.name.clone()).collect::<Vec<_>>(),
            vec![h.clone(), k.clone()]
        );
        assert_eq!(holes[0].function, f);
        assert_eq!(holes[1].function, g);
        let problem = build_solver_problem(
            &ctx,
            &program,
            &holes,
            &Metadata::default(),
            ProblemOptions {
                lexical_only: true,
                timeout_ms: 1000,
            },
            &mut fresh,
            &registry,
        )
        .unwrap();
        assert_eq!(problem.holes.len(), 2);
        assert!(problem.holes.iter().all(|h| h.params.is_empty()));
        let first = &problem.holes[0].symbol;
        let second = &problem.holes[1].symbol;
        assert_ne!(first, second);
        let symbols = |cl: &SolverClause| {
            cl.premise
                .free_vars()
                .into_iter()
                .chain(cl.conclusion.free_vars())
                .collect::<HashSet<_>>()
        };
        assert!(problem.clauses.iter().any(|c| {
            let s = symbols(c);
            s.contains(first) && s.contains(second)
        }));
        assert!(problem.clauses.iter().any(|c| {
            let s = symbols(c);
            !s.contains(first)
                && s.contains(second)
                && c.variables.iter().any(|(n, _)| n.pretty() == "f")
        }));
        // Building constraints is not a completion. The original source
        // still has its exact holes; nothing is executed or assumed solved.
        assert_eq!(
            get_holes(&program).unwrap(),
            vec![h, k, Name::new("main", 0)]
        );
    }

    #[test]
    fn actual_candidate_validation_rejects_wrong_contract_and_open_bundle() {
        let h = Name::new("hole", 104);
        let v = Name::new("v", 105);
        let ctx = TypingContext::new(vec![]);
        let program = rec(
            &Name::new("f", 101),
            refined(v.clone(), Type::builtin("Bool"), Liquid::variable(v)),
            hole(&h),
            hole(&Name::new("main", 0)),
        );
        let top = Type::new(TypeNode::Top, default_location());
        let registry = ConstructorRegistry::default();
        let mut fresh = FreshCounter::default();
        let holes = hole_specs(&ctx, &program, &top, &mut fresh, &registry, 1000).unwrap();
        let problem = build_solver_problem(
            &ctx,
            &program,
            &holes,
            &Metadata::default(),
            ProblemOptions {
                lexical_only: true,
                timeout_ms: 1000,
            },
            &mut fresh,
            &registry,
        )
        .unwrap();
        let search = crate::smt_solver::search_joint_z3(&problem, 3, 1000);
        assert!(matches!(search.end, crate::smt_solver::SearchEnd::Unsat));
        assert_eq!(search.candidates.len(), 1);
        assert!(
            validate_candidate(
                &ctx,
                &program,
                &top,
                (&problem, &search.candidates[0]),
                &mut fresh,
                &registry,
                1000
            )
            .unwrap()
            .accepted()
        );
        let wrong = term(TermNode::Literal {
            literal: CoreValue::Bool(false),
            ty: Type::builtin("Bool"),
        });
        assert!(
            !validate_candidate(
                &ctx,
                &program,
                &top,
                (&problem, &[wrong]),
                &mut fresh,
                &registry,
                1000
            )
            .unwrap()
            .accepted()
        );
        assert!(
            validate_candidate(
                &ctx,
                &program,
                &top,
                (&problem, &[hole(&Name::new("main", 500))]),
                &mut fresh,
                &registry,
                1000
            )
            .is_err()
        );
        assert!(
            validate_candidate(
                &ctx,
                &program,
                &top,
                (&problem, &[]),
                &mut fresh,
                &registry,
                1000
            )
            .is_err()
        );
        assert_eq!(get_holes(&program).unwrap(), vec![h, Name::new("main", 0)]);
    }

    #[test]
    fn only_exact_synthetic_tail_is_removed_and_missing_target_is_rejected() {
        let n = Name::new("main", 400);
        let term = hole(&n);
        assert_eq!(without_main_placeholder(&term).unwrap(), term);
        let synthetic = hole(&Name::new("main", 0));
        assert_eq!(without_main_placeholder(&synthetic).unwrap(), int(1));
        assert!(
            hole_specs(
                &TypingContext::new(vec![]),
                &term,
                &Type::new(TypeNode::Top, default_location()),
                &mut FreshCounter::default(),
                &ConstructorRegistry::default(),
                1000
            )
            .is_err()
        );
    }
}
