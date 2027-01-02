//! Source Synquid weakest predicate assignments: start at True, strengthen
//! only predicates in a violated premise, enumerate syntactically minimal
//! sufficient sets using actual tracked SMT cores and MARCO, retain
//! semantically incomparable weakest alternatives. This is separate from
//! the ordinary refinement verifier's greatest/strongest-assignment loop.
use crate::{
    ast::{Liquid, LiquidNode, Literal, Type, TypeNode, default_location},
    core_typing::{TypingContext, app},
    horn_solver::{Assignment, apply_assignment},
    inductives::ConstructorRegistry,
    liquid_typing::{LiquidContext, check, lower_abstraction_type, lower_context},
    name::{FreshCounter, Name},
    qualifiers::{Key, candidate_key},
    search_walk::WalkError,
    smt_prepare::Scope,
    smt_solver::{
        ScalarSearchFormulas, Verdict, prepare_model_clauses, scalar_search_constraint,
        search_counterexample_disjunctions, verify,
    },
    vcs::{Constraint, ConstraintNode},
};
use serde::{Deserialize, Serialize};
use std::{
    collections::{HashMap, HashSet},
    time::{Duration, Instant},
};
use z3::{Params, SatResult, Solver, ast::Bool};

type Result<T> = std::result::Result<T, WalkError>;
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Status {
    Valid,
    Invalid,
    Unknown,
    Unsupported,
    #[serde(rename = "qualifiers exhausted")]
    Exhausted,
    #[serde(rename = "inconsistent context")]
    Inconsistent,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Predicate {
    pub occurrence: Liquid,
    pub qualifiers: Vec<Liquid>,
    pub nonempty: Constraint,
}
impl Predicate {
    fn name(&self) -> Result<&Name> {
        if let LiquidNode::Horn { name, .. } = &*self.occurrence.node {
            Ok(name)
        } else {
            Err("not a Horn occurrence".to_string().into())
        }
    }
}
#[derive(Clone, Debug, Serialize)]
pub struct Solutions {
    pub assignments: Vec<Assignment>,
    pub status: Status,
}
#[derive(Default, Serialize, Clone, Debug)]
pub struct SearchStats {
    pub solver_queries: usize,
    pub unsat_cores: usize,
}
fn truth() -> Liquid {
    Liquid::literal(Literal::Bool(true))
}
fn logical_sort(ty: &Type) -> Type {
    match &*ty.node {
        TypeNode::Refined { base, .. } => logical_sort(base),
        TypeNode::Constructor { name, args, .. }
            if args.is_empty() && name.pretty().chars().next().is_some_and(char::is_lowercase) =>
        {
            Type::new(TypeNode::Var { name: name.clone() }, default_location())
        }
        TypeNode::Constructor { name, args, .. } => Type::new(
            TypeNode::Constructor {
                name: name.clone(),
                args: args.iter().map(logical_sort).collect(),
                refinements: vec![],
            },
            default_location(),
        ),
        _ => ty.clone(),
    }
}
fn clone_lc(ctx: &LiquidContext) -> LiquidContext {
    LiquidContext {
        known_types: ctx.known_types.clone(),
        variables: ctx.variables.clone(),
        functions: ctx.functions.clone(),
        implicit_evidence: ctx.implicit_evidence.clone(),
    }
}
fn well_sorted(c: &Constraint, lc: &LiquidContext, depth: usize) -> bool {
    if depth > 512 {
        return false;
    }
    match &*c.0 {
        ConstraintNode::Liquid { expr, .. } => {
            check(lc, expr, &Type::builtin("Bool")).unwrap_or(false)
        }
        ConstraintNode::Conjunction { left, right, .. } => {
            well_sorted(left, lc, depth + 1) && well_sorted(right, lc, depth + 1)
        }
        ConstraintNode::Implication {
            name,
            base,
            pred,
            seq,
            ..
        } => {
            if matches!(*base.node, TypeNode::Top) {
                return false;
            }
            let mut local = clone_lc(lc);
            local.variables.insert(name.clone(), logical_sort(base));
            check(&local, pred, &Type::builtin("Bool")).unwrap_or(false)
                && well_sorted(seq, &local, depth + 1)
        }
        ConstraintNode::Uninterpreted { name, ty, seq, .. }
        | ConstraintNode::Reflected { name, ty, seq, .. } => {
            let Ok(ts) = lower_abstraction_type(ty) else {
                return false;
            };
            let mut local = clone_lc(lc);
            local
                .functions
                .insert(name.clone(), ts.iter().map(logical_sort).collect());
            well_sorted(seq, &local, depth + 1)
        }
        ConstraintNode::TypeVariable { name, seq } => {
            let mut local = clone_lc(lc);
            local.known_types.push(Type::new(
                TypeNode::Constructor {
                    name: name.clone(),
                    args: vec![],
                    refinements: vec![],
                },
                default_location(),
            ));
            well_sorted(seq, &local, depth + 1)
        }
    }
}
struct Query<'a> {
    registry: &'a ConstructorRegistry,
    fresh: &'a mut FreshCounter,
    deadline: Instant,
    liquid: LiquidContext,
    cache: HashMap<Constraint, Status>,
    stats: SearchStats,
}
impl Query<'_> {
    fn timeout(&self) -> Option<u32> {
        let now = Instant::now();
        (now < self.deadline).then(|| {
            self.deadline
                .saturating_duration_since(now)
                .as_millis()
                .clamp(1, u32::MAX as u128) as u32
        })
    }
    fn valid(&mut self, c: &Constraint) -> Status {
        let Some(ms) = self.timeout() else {
            return Status::Unknown;
        };
        if let Some(s) = self.cache.get(c) {
            return *s;
        }
        if !well_sorted(c, &self.liquid, 0) {
            return Status::Unsupported;
        }
        self.stats.solver_queries += 1;
        let s = match verify(c, Scope::default(), self.fresh, self.registry, ms) {
            Verdict::Valid => Status::Valid,
            Verdict::Invalid { .. } => Status::Invalid,
            Verdict::Unknown { .. } => Status::Unknown,
            Verdict::Unsupported { .. } => Status::Unsupported,
        };
        if self.timeout().is_none() {
            return Status::Unknown;
        }
        if matches!(s, Status::Valid | Status::Invalid) && self.cache.len() < 4096 {
            self.cache.insert(c.clone(), s);
        }
        s
    }
    fn formulas(&mut self, cs: &[Constraint]) -> Result<Vec<Bool>> {
        let Some(ms) = self.timeout() else {
            return Err(WalkError::Timeout);
        };
        let groups = cs
            .iter()
            .map(|c| prepare_model_clauses(c, self.fresh, self.registry, ms))
            .collect::<std::result::Result<Vec<_>, _>>()?;
        Ok(search_counterexample_disjunctions(&groups, self.registry)?)
    }
    fn configure(&self, solver: &Solver) -> std::result::Result<(), Status> {
        let ms = self.timeout().ok_or(Status::Unknown)?;
        let mut p = Params::new();
        p.set_u32("timeout", ms);
        solver.set_params(&p).map_err(|_| Status::Unsupported)
    }
}
fn with_seq(c: &Constraint, seq: Constraint) -> Result<Constraint> {
    Ok(Constraint::new(match &*c.0 {
        ConstraintNode::Implication {
            name,
            base,
            pred,
            loc,
            ..
        } => ConstraintNode::Implication {
            name: name.clone(),
            base: base.clone(),
            pred: pred.clone(),
            seq,
            loc: loc.clone(),
        },
        ConstraintNode::Uninterpreted {
            name,
            ty,
            is_refinement,
            ..
        } => ConstraintNode::Uninterpreted {
            name: name.clone(),
            ty: ty.clone(),
            is_refinement: *is_refinement,
            seq,
        },
        ConstraintNode::Reflected {
            name,
            ty,
            params,
            body,
            ..
        } => ConstraintNode::Reflected {
            name: name.clone(),
            ty: ty.clone(),
            params: params.clone(),
            body: body.clone(),
            seq,
        },
        ConstraintNode::TypeVariable { name, .. } => ConstraintNode::TypeVariable {
            name: name.clone(),
            seq,
        },
        _ => return Err("unexpected constraint wrapper".to_string().into()),
    }))
}
fn split(c: &Constraint, depth: usize, out: &mut Vec<Constraint>) -> Result<()> {
    if depth > 512 || out.len() >= 4096 {
        return Err(WalkError::ResourceLimit);
    }
    match &*c.0 {
        ConstraintNode::Liquid { .. } => out.push(c.clone()),
        ConstraintNode::Conjunction { left, right, .. } => {
            split(left, depth + 1, out)?;
            split(right, depth + 1, out)?;
        }
        ConstraintNode::Implication { seq, .. }
        | ConstraintNode::Reflected { seq, .. }
        | ConstraintNode::Uninterpreted { seq, .. } => {
            let mut leaves = vec![];
            split(seq, depth + 1, &mut leaves)?;
            for leaf in leaves {
                out.push(with_seq(c, leaf)?);
            }
        }
        _ => return Err("unsupported source Horn split".to_string().into()),
    }
    Ok(())
}
fn applied(a: &Assignment, c: &Constraint) -> Result<Constraint> {
    apply_assignment(a, c).map_err(|e| format!("{e:?}").into())
}
fn transform_head(c: &Constraint, a: Option<&Assignment>, depth: usize) -> Result<Constraint> {
    if depth > 512 {
        return Err(WalkError::ResourceLimit);
    }
    match &*c.0 {
        ConstraintNode::Liquid { .. } => {
            if let Some(a) = a {
                applied(a, c)
            } else {
                Ok(Constraint::truth(false))
            }
        }
        ConstraintNode::Conjunction { left, right, loc } => {
            Ok(Constraint::new(ConstraintNode::Conjunction {
                left: transform_head(left, a, depth + 1)?,
                right: transform_head(right, a, depth + 1)?,
                loc: loc.clone(),
            }))
        }
        ConstraintNode::Implication { seq, .. }
        | ConstraintNode::Reflected { seq, .. }
        | ConstraintNode::Uninterpreted { seq, .. } => {
            with_seq(c, transform_head(seq, a, depth + 1)?)
        }
        _ => Err("unsupported source Horn head transformation"
            .to_string()
            .into()),
    }
}
fn negative_holes(c: &Constraint) -> HashSet<Name> {
    let mut out = HashSet::new();
    let mut c = c;
    loop {
        match &*c.0 {
            ConstraintNode::Implication { pred, seq, .. } => {
                let mut stack = vec![pred];
                while let Some(t) = stack.pop() {
                    match &*t.node {
                        LiquidNode::Horn { name, .. } => {
                            out.insert(name.clone());
                        }
                        LiquidNode::App { args, .. } => stack.extend(args),
                        _ => {}
                    }
                }
                c = seq;
            }
            ConstraintNode::Reflected { seq, .. } | ConstraintNode::Uninterpreted { seq, .. } => {
                c = seq
            }
            _ => break,
        }
    }
    out
}
fn add(a: &mut Assignment, n: &Name, q: Liquid) {
    if let Some((_, qs)) = a.iter_mut().find(|(k, _)| k == n) {
        qs.push(q);
    } else {
        a.push((n.clone(), vec![q]));
    }
}
fn values<'a>(a: &'a Assignment, n: &Name) -> &'a [Liquid] {
    a.iter()
        .find(|(k, _)| k == n)
        .map(|(_, qs)| qs.as_slice())
        .unwrap_or_default()
}
fn same_values(a: &[Liquid], b: &[Liquid]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(a, b)| a.source_eq(b))
}
type Choice = (Name, Liquid);
struct StrengtheningOracle {
    solver: Solver,
    premises: Solver,
    bits: Vec<Bool>,
    last_core: Vec<usize>,
}
impl StrengtheningOracle {
    fn new(
        frozen: &Constraint,
        assignment: &Assignment,
        choices: &[Choice],
        query: &mut Query<'_>,
    ) -> Result<Self> {
        let mut symbolic = assignment.clone();
        let mut names = vec![];
        for (name, q) in choices {
            let selector = Name::new("_sq_select", query.fresh.fresh());
            add(
                &mut symbolic,
                name,
                app(
                    Name::new("-->", 0),
                    vec![Liquid::variable(selector.clone()), q.clone()],
                ),
            );
            names.push(selector);
        }
        let mut constraint = applied(&symbolic, frozen)?;
        for name in &names {
            constraint = Constraint::new(ConstraintNode::Implication {
                name: name.clone(),
                base: Type::builtin("Bool"),
                pred: truth(),
                seq: constraint,
                loc: None,
            });
        }
        let premises = transform_head(&constraint, None, 0)?;
        let forms = query.formulas(&[constraint, premises])?;
        let solver = Solver::new();
        solver.assert(&forms[0]);
        let premises = Solver::new();
        premises.assert(&forms[1]);
        Ok(Self {
            solver,
            premises,
            bits: names
                .iter()
                .map(|n| Bool::new_const(n.to_string()))
                .collect(),
            last_core: vec![],
        })
    }
    fn call(&mut self, indices: &[usize], query: &mut Query<'_>) -> Status {
        if let Err(s) = query.configure(&self.solver) {
            return s;
        }
        query.stats.solver_queries += 1;
        let assumptions: Vec<_> = indices.iter().map(|&i| self.bits[i].clone()).collect();
        match self.solver.check_assumptions(&assumptions) {
            SatResult::Unsat => {
                let core = self.solver.get_unsat_core();
                self.last_core = indices
                    .iter()
                    .copied()
                    .filter(|&i| core.contains(&self.bits[i]))
                    .collect();
                query.stats.unsat_cores += 1;
                Status::Valid
            }
            SatResult::Sat => Status::Invalid,
            SatResult::Unknown => Status::Unknown,
        }
    }
    fn consistent(&self, indices: &[usize], query: &mut Query<'_>) -> Status {
        if let Err(s) = query.configure(&self.premises) {
            return s;
        }
        query.stats.solver_queries += 1;
        let assumptions: Vec<_> = indices.iter().map(|&i| self.bits[i].clone()).collect();
        match self.premises.check_assumptions(&assumptions) {
            SatResult::Sat => Status::Valid,
            SatResult::Unsat => Status::Inconsistent,
            SatResult::Unknown => Status::Unknown,
        }
    }
}
/// The tracked UNSAT core belongs to the exact assumption set whose
/// definitive answer was cached, not to the solver's most recent check.
/// Returning that previously obtained core avoids repeating a valid query
/// merely to recover its core (the source rechecks when it does not retain
/// the core alongside the answer).
struct CachedStrengthening {
    status: Status,
    core: Option<Vec<usize>>,
}
fn cached_call(
    oracle: &mut StrengtheningOracle,
    indices: &[usize],
    query: &mut Query<'_>,
    cache: &mut HashMap<Vec<usize>, CachedStrengthening>,
    max: Option<usize>,
) -> Status {
    if let Some(entry) = cache.get(indices) {
        return entry.status;
    }
    if max.is_some_and(|n| cache.len() >= n) || cache.len() >= 100_000 {
        return Status::Unknown;
    }
    // Every selector is a positive assumption. SAT of a superset is a
    // real witness for every subset; an actual tracked UNSAT core proves
    // every superset containing it. Reuse these conclusive facts only in
    // unconstrained-check-count mode, keeping source bounded-check order.
    // The MARCO map still visits and blocks the exact same classes of seeds.
    if max.is_none() {
        let subset =
            |small: &[usize], large: &[usize]| small.iter().all(|i| large.binary_search(i).is_ok());
        let core = cache
            .values()
            .filter_map(|entry| entry.core.as_ref())
            .filter(|core| subset(core, indices))
            .min_by(|a, b| a.len().cmp(&b.len()).then_with(|| a.cmp(b)))
            .cloned();
        if let Some(core) = core {
            cache.insert(
                indices.to_vec(),
                CachedStrengthening {
                    status: Status::Valid,
                    core: Some(core),
                },
            );
            return Status::Valid;
        }
        if cache
            .iter()
            .any(|(known, entry)| entry.status == Status::Invalid && subset(indices, known))
        {
            cache.insert(
                indices.to_vec(),
                CachedStrengthening {
                    status: Status::Invalid,
                    core: None,
                },
            );
            return Status::Invalid;
        }
    }
    let s = oracle.call(indices, query);
    cache.insert(
        indices.to_vec(),
        CachedStrengthening {
            status: s,
            core: (s == Status::Valid).then(|| oracle.last_core.clone()),
        },
    );
    s
}
fn minimal_subsets(
    count: usize,
    oracle: &mut StrengtheningOracle,
    query: &mut Query<'_>,
    max: Option<usize>,
) -> (Vec<Vec<usize>>, Status) {
    let selector = Solver::new();
    let bits: Vec<_> = (0..count)
        .map(|i| Bool::new_const(format!("select_{i}")))
        .collect();
    let mut found = vec![];
    let mut cache = HashMap::new();
    loop {
        if let Err(s) = query.configure(&selector) {
            return (found, s);
        }
        match selector.check() {
            SatResult::Unsat => return (found, Status::Valid),
            SatResult::Unknown => return (found, Status::Unknown),
            SatResult::Sat => {}
        }
        let Some(model) = selector.get_model() else {
            return (found, Status::Unsupported);
        };
        let mut seed: Vec<_> = bits
            .iter()
            .enumerate()
            .filter(|(_, b)| model.eval(*b, true).and_then(|b| b.as_bool()) == Some(true))
            .map(|(i, _)| i)
            .collect();
        match cached_call(oracle, &seed, query, &mut cache, max) {
            Status::Valid => {
                if max.is_some() {
                    if oracle.call(&seed, query) == Status::Valid {
                        seed = oracle.last_core.clone();
                    }
                } else if let Some(core) = cache.get(&seed).and_then(|entry| entry.core.as_ref()) {
                    seed = core.clone();
                }
                for i in seed.clone() {
                    let trial: Vec<_> = seed.iter().copied().filter(|j| j != &i).collect();
                    match cached_call(oracle, &trial, query, &mut cache, max) {
                        Status::Valid => seed = trial,
                        Status::Invalid => {}
                        s => return (found, s),
                    }
                }
                match oracle.consistent(&seed, query) {
                    Status::Valid => found.push(seed.clone()),
                    Status::Inconsistent => {}
                    s => return (found, s),
                }
                let block: Vec<_> = seed.iter().map(|&i| bits[i].not()).collect();
                selector.assert(Bool::or(&block.iter().collect::<Vec<_>>()));
            }
            Status::Invalid => {
                for i in 0..count {
                    if seed.contains(&i) {
                        continue;
                    }
                    let mut trial = seed.clone();
                    trial.push(i);
                    trial.sort_unstable();
                    match cached_call(oracle, &trial, query, &mut cache, max) {
                        Status::Invalid => seed = trial,
                        Status::Valid => {}
                        s => return (found, s),
                    }
                }
                let block: Vec<_> = bits
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| !seed.contains(i))
                    .map(|(_, b)| b)
                    .collect();
                selector.assert(Bool::or(&block));
            }
            s => return (found, s),
        }
    }
}
fn implies(
    left: &Assignment,
    right: &Assignment,
    predicates: &[Predicate],
    query: &mut Query<'_>,
) -> Result<bool> {
    for predicate in predicates {
        let n = predicate.name()?;
        if same_values(values(left, n), values(right, n)) {
            continue;
        }
        if query.timeout().is_none() {
            return Ok(false);
        }
        let comparison = z3::with_z3_config(&z3::Config::new(), || -> Result<bool> {
            let formulas = query.formulas(&[
                applied(left, &predicate.nonempty)?,
                applied(right, &predicate.nonempty)?,
            ])?;
            let solver = Solver::new();
            if query.configure(&solver).is_err() {
                return Ok(false);
            }
            query.stats.solver_queries += 1;
            Ok(
                solver.check_assumptions(&[formulas[0].clone(), formulas[1].not()])
                    == SatResult::Unsat,
            )
        })?;
        if !comparison {
            return Ok(false);
        }
    }
    Ok(true)
}
/// Source minimization uses one solver and one formula cache for each pass.
/// Restrict the reuse to plain scalar constraints; nominal and reflected
/// declarations retain the independent pair translation path.
fn scalar_semantic_minima(
    assignments: &[Assignment],
    predicates: &[Predicate],
    query: &mut Query<'_>,
) -> Result<Vec<Assignment>> {
    z3::with_z3_config(&z3::Config::new(), || {
        let solver = Solver::new();
        let translator = ScalarSearchFormulas::new();
        let mut formulas: HashMap<(Name, Assignment), Bool> = HashMap::new();
        let mut compare = |left: &Assignment, right: &Assignment| -> Result<bool> {
            for predicate in predicates {
                let name = predicate.name()?;
                if same_values(values(left, name), values(right, name)) {
                    continue;
                }
                let mut terms = vec![];
                for assignment in [left, right] {
                    let k = (name.clone(), assignment.clone());
                    let value = if let Some(value) = formulas.get(&k) {
                        value.clone()
                    } else {
                        let Some(ms) = query.timeout() else {
                            return Ok(false);
                        };
                        let vc = applied(assignment, &predicate.nonempty)?;
                        let clauses = prepare_model_clauses(&vc, query.fresh, query.registry, ms)?;
                        let value = translator.formula(&clauses, query.registry)?;
                        if formulas.len() < 4096 {
                            formulas.insert(k, value.clone());
                        }
                        value
                    };
                    terms.push(value);
                }
                if query.configure(&solver).is_err() {
                    return Ok(false);
                }
                query.stats.solver_queries += 1;
                if solver.check_assumptions(&[terms[0].clone(), terms[1].not()]) != SatResult::Unsat
                {
                    return Ok(false);
                }
            }
            Ok(true)
        };
        minimize_with(assignments, &mut compare)
    })
}
fn minimize_with(
    assignments: &[Assignment],
    comparison: &mut impl FnMut(&Assignment, &Assignment) -> Result<bool>,
) -> Result<Vec<Assignment>> {
    let mut minimal: Vec<Assignment> = vec![];
    for a in assignments {
        let mut dominant = false;
        for b in &minimal {
            if comparison(a, b)? {
                dominant = true;
                break;
            }
        }
        if dominant {
            continue;
        }
        let mut remaining = vec![];
        for b in minimal {
            if !comparison(&b, a)? {
                remaining.push(b);
            }
        }
        remaining.push(a.clone());
        minimal = remaining;
    }
    Ok(minimal)
}
fn semantic_minima(
    assignments: Vec<Assignment>,
    predicates: &[Predicate],
    query: &mut Query<'_>,
) -> Vec<Assignment> {
    if assignments.len() < 2 {
        return assignments;
    }
    let solve = if predicates
        .iter()
        .all(|p| scalar_search_constraint(&p.nonempty, 0))
    {
        scalar_semantic_minima(&assignments, predicates, query)
    } else {
        minimize_with(&assignments, &mut |a, b| implies(a, b, predicates, query))
    };
    solve.unwrap_or(assignments)
}

type AssignmentKey = Vec<(Name, Vec<Key>)>;
fn key(a: &Assignment) -> Result<AssignmentKey> {
    let mut pairs = a.iter().collect::<Vec<_>>();
    pairs.sort_by_cached_key(|(n, _)| n.to_string());
    pairs
        .into_iter()
        .map(|(n, qs)| {
            Ok((
                n.clone(),
                qs.iter()
                    .map(candidate_key)
                    .collect::<std::result::Result<Vec<_>, _>>()
                    .map_err(|e| format!("{e:?}"))?,
            ))
        })
        .collect()
}
fn logical_context(ctx: Option<&TypingContext>) -> Result<LiquidContext> {
    let mut lc = if let Some(ctx) = ctx {
        lower_context(ctx, None, None).map_err(|e| format!("{e:?}"))?
    } else {
        LiquidContext::default()
    };
    lc.variables = lc
        .variables
        .into_iter()
        .map(|(n, t)| (n, logical_sort(&t)))
        .collect();
    let mut functions: HashMap<_, _> = crate::horn_solver::prelude().into_iter().collect();
    functions.extend(lc.functions);
    lc.functions = functions
        .into_iter()
        .map(|(n, ts)| (n, ts.iter().map(logical_sort).collect()))
        .collect();
    Ok(lc)
}
/// Actual source three-valued query for a concrete fully applied VC.
pub(crate) fn search_validity(
    ctx: &TypingContext,
    c: &Constraint,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> Result<Status> {
    let mut query = Query {
        registry,
        fresh,
        deadline: Instant::now() + Duration::from_millis(timeout_ms.into()),
        liquid: logical_context(Some(ctx))?,
        cache: HashMap::new(),
        stats: SearchStats::default(),
    };
    Ok(query.valid(c))
}

/// Source weakest_assignments. Expose status separately from any retained
/// prefix on interruption. INVALID, UNKNOWN, UNSUPPORTED, EXHAUSTED do not
/// grant a guard or a proof.
#[allow(clippy::too_many_arguments)]
pub fn weakest_assignments(
    ctx: Option<&TypingContext>,
    constraints: &[Constraint],
    predicates: &[Predicate],
    initial: &[Assignment],
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
    max_checks: Option<usize>,
) -> Result<(Solutions, SearchStats)> {
    let lc = logical_context(ctx)?;
    let mut query = Query {
        registry,
        fresh,
        deadline: Instant::now() + Duration::from_millis(timeout_ms.into()),
        liquid: lc,
        cache: HashMap::new(),
        stats: SearchStats::default(),
    };
    let mut clauses = vec![];
    for c in constraints {
        split(c, 0, &mut clauses)?;
    }
    let empty: Assignment = predicates
        .iter()
        .map(|p| Ok((p.name()?.clone(), vec![])))
        .collect::<Result<_>>()?;
    let mut todo = vec![];
    for a in initial {
        let mut merged = empty.clone();
        for (n, qs) in a {
            if let Some((_, old)) = merged.iter_mut().find(|(k, _)| k == n) {
                *old = qs.clone();
            } else {
                merged.push((n.clone(), qs.clone()));
            }
        }
        todo.push(merged);
    }
    let mut solutions = vec![];
    let mut visited = HashSet::new();
    let mut incomplete = None;
    'search: while let Some(a) = todo.pop() {
        if !visited.insert(key(&a)?) {
            continue;
        }
        if max_checks.is_some_and(|n| visited.len() > n)
            || visited.len() > 100_000
            || query.timeout().is_none()
        {
            incomplete = Some(Status::Unknown);
            break;
        }
        for predicate in predicates {
            let result = query.valid(&applied(&a, &predicate.nonempty)?);
            if result != Status::Invalid {
                if result != Status::Valid {
                    incomplete = Some(result);
                }
                continue 'search;
            }
        }
        for clause in &clauses {
            let status = query.valid(&applied(&a, clause)?);
            if status == Status::Valid {
                continue;
            }
            if status != Status::Invalid {
                incomplete = Some(status);
                continue 'search;
            }
            let mut negative: Vec<_> = negative_holes(clause).into_iter().collect();
            negative.sort_by_cached_key(|n| n.to_string());
            let mut choices = vec![];
            for n in negative {
                if let Some(p) = predicates.iter().find(|p| p.name().is_ok_and(|k| k == &n)) {
                    for q in &p.qualifiers {
                        if !values(&a, &n).iter().any(|b| q.source_eq(b)) {
                            choices.push((n.clone(), q.clone()));
                        }
                    }
                }
            }
            if choices.len() > 4096 {
                return Err(WalkError::ResourceLimit);
            }
            let frozen = transform_head(clause, Some(&a), 0)?;
            let (subsets, status) = z3::with_z3_config(&z3::Config::new(), || {
                match StrengtheningOracle::new(&frozen, &a, &choices, &mut query) {
                    Ok(mut oracle) => {
                        minimal_subsets(choices.len(), &mut oracle, &mut query, max_checks)
                    }
                    Err(WalkError::Timeout) => (vec![], Status::Unknown),
                    Err(_) => (vec![], Status::Unsupported),
                }
            });
            if status != Status::Valid {
                incomplete = Some(status);
            }
            let alternatives = subsets
                .into_iter()
                .filter(|s| !s.is_empty())
                .map(|s| {
                    let mut next = a.clone();
                    for i in s {
                        let (n, q) = &choices[i];
                        add(&mut next, n, q.clone());
                    }
                    next
                })
                .collect();
            todo.extend(semantic_minima(alternatives, predicates, &mut query));
            continue 'search;
        }
        solutions.push(a);
    }
    let status = incomplete.unwrap_or(if solutions.is_empty() {
        Status::Exhausted
    } else {
        Status::Valid
    });
    let assignments = semantic_minima(solutions, predicates, &mut query);
    Ok((
        Solutions {
            assignments,
            status,
        },
        query.stats,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::DecimalInt;
    fn int(n: i64) -> Liquid {
        Liquid::literal(Literal::Int(DecimalInt(n.into())))
    }
    fn cmp(op: &str, a: Liquid, b: Liquid) -> Liquid {
        app(Name::new(op, 0), vec![a, b])
    }
    fn forall(name: Name, pred: Liquid, head: Liquid) -> Constraint {
        Constraint::new(ConstraintNode::Implication {
            name,
            base: Type::builtin("Int"),
            pred,
            seq: Constraint::liquid(head, None),
            loc: None,
        })
    }
    #[test]
    fn cached_cores_stay_attached_to_the_assumptions_that_proved_them() {
        let x = Name::new("x", 910);
        let n = Name::new("k", 911);
        let arg = Liquid::variable(Name::new("arg_0", 0));
        let occurrence = Liquid::new(
            LiquidNode::Horn {
                name: n.clone(),
                argtypes: vec![(Liquid::variable(x.clone()), Type::builtin("Int"))],
            },
            Some(default_location()),
        );
        let positive = cmp(">", arg.clone(), int(0));
        let negative = cmp("<", arg, int(0));
        let constraint = forall(
            x.clone(),
            occurrence,
            cmp("!=", Liquid::variable(x), int(0)),
        );
        let choices = vec![(n.clone(), positive), (n.clone(), negative)];
        let assignment = vec![(n, vec![])];
        let registry = ConstructorRegistry::default();
        let mut fresh = FreshCounter::default();
        let mut query = Query {
            registry: &registry,
            fresh: &mut fresh,
            deadline: Instant::now() + Duration::from_secs(5),
            liquid: logical_context(None).unwrap(),
            cache: HashMap::new(),
            stats: SearchStats::default(),
        };
        z3::with_z3_config(&z3::Config::new(), || {
            let mut oracle =
                StrengtheningOracle::new(&constraint, &assignment, &choices, &mut query).unwrap();
            let mut cache = HashMap::new();
            assert_eq!(
                cached_call(&mut oracle, &[0], &mut query, &mut cache, None),
                Status::Valid
            );
            assert_eq!(
                cached_call(&mut oracle, &[1], &mut query, &mut cache, None),
                Status::Valid
            );
            assert_eq!(oracle.last_core, vec![1]);
            assert_eq!(cache[&vec![0]].core, Some(vec![0]));
            assert_eq!(cache[&vec![1]].core, Some(vec![1]));
            let old_queries = query.stats.solver_queries;
            assert_eq!(
                cached_call(&mut oracle, &[0], &mut query, &mut cache, None),
                Status::Valid
            );
            assert_eq!(query.stats.solver_queries, old_queries);
            assert_eq!(oracle.last_core, vec![1]);
            assert_eq!(cache[&vec![0]].core, Some(vec![0]));
            // Both cores prove the superset; deterministic smallest
            // tracked core is reused and does not check the solver again.
            assert_eq!(
                cached_call(&mut oracle, &[0, 1], &mut query, &mut cache, None),
                Status::Valid
            );
            assert_eq!(query.stats.solver_queries, old_queries);
            assert_eq!(cache[&vec![0, 1]].core, Some(vec![0]));
        });
    }

    #[test]
    fn scalar_semantic_comparisons_reuse_unit_without_assumption_leaks() {
        let x = Name::new("x", 910);
        let n = Name::new("k", 911);
        let arg = Liquid::variable(Name::new("arg_0", 0));
        let occurrence = Liquid::new(
            LiquidNode::Horn {
                name: n.clone(),
                argtypes: vec![(Liquid::variable(x.clone()), Type::builtin("Int"))],
            },
            Some(default_location()),
        );
        let positive = cmp(">", arg.clone(), int(0));
        let nonnegative = cmp(">=", arg.clone(), int(0));
        let negative = cmp("<", arg, int(0));
        let nonempty = Constraint::new(ConstraintNode::Implication {
            name: Name::new("unit", 0),
            base: Type::builtin("Unit"),
            pred: truth(),
            seq: forall(x, truth(), app(Name::new("!", 0), vec![occurrence.clone()])),
            loc: None,
        });
        let p = Predicate {
            occurrence,
            qualifiers: vec![positive.clone(), nonnegative.clone(), negative.clone()],
            nonempty,
        };
        let vals = vec![
            vec![(n.clone(), vec![positive])],
            vec![(n.clone(), vec![negative.clone()])],
            vec![(n.clone(), vec![nonnegative.clone()])],
        ];
        let registry = ConstructorRegistry::default();
        let mut fresh = FreshCounter::default();
        let mut query = Query {
            registry: &registry,
            fresh: &mut fresh,
            deadline: Instant::now() + Duration::from_secs(5),
            liquid: logical_context(None).unwrap(),
            cache: HashMap::new(),
            stats: SearchStats::default(),
        };
        let result = scalar_semantic_minima(&vals, &[p], &mut query).unwrap();
        assert_eq!(
            result,
            vec![
                vec![(n.clone(), vec![negative])],
                vec![(n, vec![nonnegative])]
            ]
        );
    }

    #[test]
    fn actual_mus_independent_alternatives_and_budget_status() {
        let x = Name::new("x", 910);
        let n = Name::new("k", 911);
        let a = Liquid::variable(Name::new("arg_0", 0));
        let occurrence = Liquid::new(
            LiquidNode::Horn {
                name: n.clone(),
                argtypes: vec![(Liquid::variable(x.clone()), Type::builtin("Int"))],
            },
            Some(default_location()),
        );
        let p = Predicate {
            occurrence: occurrence.clone(),
            qualifiers: vec![cmp(">", a.clone(), int(0)), cmp("<", a, int(0))],
            nonempty: forall(
                x.clone(),
                truth(),
                app(Name::new("!", 0), vec![occurrence.clone()]),
            ),
        };
        let c = forall(
            x.clone(),
            occurrence,
            cmp("!=", Liquid::variable(x), int(0)),
        );
        let ctx = TypingContext::new(vec![]);
        let registry = ConstructorRegistry::default();
        let initial = vec![vec![]];
        let (solutions, stats) = weakest_assignments(
            Some(&ctx),
            std::slice::from_ref(&c),
            std::slice::from_ref(&p),
            &initial,
            &mut FreshCounter::default(),
            &registry,
            5000,
            None,
        )
        .unwrap();
        assert_eq!(solutions.status, Status::Valid);
        assert_eq!(solutions.assignments.len(), 2);
        assert!(stats.unsat_cores > 0);
        let (interrupted, _) = weakest_assignments(
            Some(&ctx),
            &[c],
            &[p],
            &initial,
            &mut FreshCounter::default(),
            &registry,
            5000,
            Some(0),
        )
        .unwrap();
        assert_eq!(interrupted.status, Status::Unknown);
        assert!(interrupted.assignments.is_empty());
    }
}
