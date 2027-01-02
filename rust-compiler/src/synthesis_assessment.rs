//! Source-shaped preparation and completed-candidate assessment. The
//! surrounding grammar scheduler and linked checker are separate concerns.
use crate::{
    ast::{CoreValue, Liquid, LiquidNode, Term, TermNode, Type, TypeNode},
    core_typing::TypingContext,
    decorators::{Goal, GoalLength},
    inductives::ConstructorRegistry,
    kind::Kind,
    location::Location,
    multiplicity::Multiplicity,
    name::{FreshCounter, Name},
    property_sampling::PythonRandom,
    search_components::is_constructor,
    search_walk::{SketchCheck, WalkError},
    search_worklist::{Child, Partial, edges, term_at},
};
use num_bigint::BigInt;
use serde::Serialize;
use std::{
    cell::RefCell,
    collections::{BTreeMap, HashMap},
    sync::Arc,
    time::{Duration, Instant},
};

type Result<T> = std::result::Result<T, WalkError>;
const MAX_DEPTH: usize = 256;
const MAX_NODES: usize = 100_000;
const MAX_KEY_BYTES: usize = 4 * 1024 * 1024;
fn tick(work: &mut usize, depth: usize) -> Result<()> {
    if depth > MAX_DEPTH || *work == 0 {
        return Err(WalkError::ResourceLimit);
    }
    *work -= 1;
    Ok(())
}
fn sharing_loc() -> Location {
    Location::Synthesized {
        reason: "constructor sharing".into(),
    }
}
fn spine(mut term: &Term) -> Result<(&Term, Vec<&Term>)> {
    let mut args = vec![];
    while let TermNode::Application { fun, arg } = &*term.node {
        if args.len() >= MAX_DEPTH {
            return Err(WalkError::ResourceLimit);
        }
        args.push(arg);
        term = fun;
    }
    args.reverse();
    Ok((term, args))
}
fn data_tree(
    term: &Term,
    registry: &ConstructorRegistry,
    work: &mut usize,
    depth: usize,
) -> Result<bool> {
    tick(work, depth)?;
    if matches!(&*term.node, TermNode::Literal { .. } | TermNode::Var { .. }) {
        return Ok(true);
    }
    if !is_constructor(term, registry) {
        return Ok(false);
    }
    for arg in spine(term)?.1 {
        if !data_tree(arg, registry, work, depth + 1)? {
            return Ok(false);
        }
    }
    Ok(true)
}
fn bind_data(value: Term, bindings: &mut Vec<(Name, Term)>, fresh: &mut FreshCounter) -> Term {
    let name = Name::new("_data", fresh.fresh());
    bindings.push((name.clone(), value));
    Term::new(TermNode::Var { name }, sharing_loc())
}
fn share_tree(
    term: &Term,
    registry: &ConstructorRegistry,
    bindings: &mut Vec<(Name, Term)>,
    fresh: &mut FreshCounter,
    work: &mut usize,
    depth: usize,
) -> Result<Term> {
    tick(work, depth)?;
    let (head, args) = spine(term)?;
    let mut head = head.clone();
    for arg in args {
        let arg = if is_constructor(arg, registry) {
            let mut atomic = &head;
            while let TermNode::TypeApplication { body, .. }
            | TermNode::RefinementApplication { body, .. } = &*atomic.node
            {
                atomic = body;
            }
            if !matches!(&*atomic.node, TermNode::Var { .. }) {
                // Earlier curried application must execute before nested argument.
                head = bind_data(head, bindings, fresh);
            }
            let value = share_tree(arg, registry, bindings, fresh, work, depth + 1)?;
            bind_data(value, bindings, fresh)
        } else {
            arg.clone()
        };
        head = Term::new(TermNode::Application { fun: head, arg }, term.loc.clone());
    }
    Ok(head)
}
fn bind_constructor_arguments_inner(
    term: &Term,
    registry: &ConstructorRegistry,
    fresh: &mut FreshCounter,
    work: &mut usize,
) -> Result<Term> {
    if !is_constructor(term, registry) || !data_tree(term, registry, work, 0)? {
        return Ok(term.clone());
    }
    let mut bindings = vec![];
    let mut result = share_tree(term, registry, &mut bindings, fresh, work, 0)?;
    if bindings.is_empty() {
        return Ok(term.clone());
    }
    for (var_name, var_value) in bindings.into_iter().rev() {
        result = Term::new(
            TermNode::Let {
                var_name,
                var_value,
                body: result,
                multiplicity: Multiplicity::Omega,
            },
            sharing_loc(),
        );
    }
    Ok(result)
}
/// The returned node shares the original Arc when no binding was inserted.
pub fn bind_constructor_arguments(
    term: &Term,
    registry: &ConstructorRegistry,
    fresh: &mut FreshCounter,
) -> Result<Term> {
    let mut work = MAX_NODES;
    bind_constructor_arguments_inner(term, registry, fresh, &mut work)
}

fn prepare_inner(
    term: &Term,
    registry: &ConstructorRegistry,
    fresh: &mut FreshCounter,
    work: &mut usize,
    depth: usize,
) -> Result<Term> {
    tick(work, depth)?;
    let shared = bind_constructor_arguments_inner(term, registry, fresh, work)?;
    if !Arc::ptr_eq(&shared.node, &term.node) {
        return Ok(shared);
    }
    let mut node = (*term.node).clone();
    let mut changed = false;
    let mut update = |child: &mut Term| -> Result<()> {
        let next = prepare_inner(child, registry, fresh, work, depth + 1)?;
        if !Arc::ptr_eq(&next.node, &child.node) {
            changed = true;
            *child = next;
        }
        Ok(())
    };
    match &mut node {
        TermNode::Annotation { expr, .. } => update(expr)?,
        TermNode::Application { fun, arg } => {
            update(fun)?;
            update(arg)?;
        }
        TermNode::Let {
            var_value, body, ..
        }
        | TermNode::Rec {
            var_value, body, ..
        } => {
            update(var_value)?;
            update(body)?;
        }
        TermNode::If {
            cond,
            then,
            otherwise,
        } => {
            update(cond)?;
            update(then)?;
            update(otherwise)?;
        }
        TermNode::Abstraction { body, .. }
        | TermNode::TypeAbstraction { body, .. }
        | TermNode::RefinementAbstraction { body, .. }
        | TermNode::TypeApplication { body, .. }
        | TermNode::RefinementApplication { body, .. } => update(body)?,
        _ => {}
    }
    Ok(if changed {
        Term::new(node, term.loc.clone())
    } else {
        term.clone()
    })
}
/// Validation-only recursive sharing, retaining original arm/lambda scope.
pub fn prepare_candidate(
    term: &Term,
    registry: &ConstructorRegistry,
    fresh: &mut FreshCounter,
) -> Result<Term> {
    let mut work = MAX_NODES;
    prepare_inner(term, registry, fresh, &mut work, 0)
}

/// Bound all nested typed payloads before serializing. Bypassing the
/// cache for a large term does not reject the candidate.
struct KeyWalk {
    work: usize,
}
impl KeyWalk {
    fn kind(&mut self, kind: &Kind, depth: usize) -> Result<()> {
        tick(&mut self.work, depth)?;
        if let Kind::Arrow(a, b) = kind {
            self.kind(a, depth + 1)?;
            self.kind(b, depth + 1)?;
        }
        Ok(())
    }
    fn value(&mut self, value: &CoreValue, depth: usize) -> Result<()> {
        tick(&mut self.work, depth)?;
        if let CoreValue::Array(items) = value {
            for item in items {
                self.value(item, depth + 1)?;
            }
        }
        Ok(())
    }
    fn liquid(&mut self, value: &Liquid, depth: usize) -> Result<()> {
        tick(&mut self.work, depth)?;
        match &*value.node {
            LiquidNode::App { args, .. } => {
                for arg in args {
                    self.liquid(arg, depth + 1)?;
                }
            }
            LiquidNode::Horn { argtypes, .. } => {
                for (arg, ty) in argtypes {
                    self.liquid(arg, depth + 1)?;
                    self.ty(ty, depth + 1)?;
                }
            }
            _ => {}
        }
        Ok(())
    }
    fn ty(&mut self, ty: &Type, depth: usize) -> Result<()> {
        tick(&mut self.work, depth)?;
        match &*ty.node {
            TypeNode::Abstraction {
                var_type, result, ..
            } => {
                self.ty(var_type, depth + 1)?;
                self.ty(result, depth + 1)?;
            }
            TypeNode::Refined {
                base, refinement, ..
            } => {
                self.ty(base, depth + 1)?;
                self.liquid(refinement, depth + 1)?;
            }
            TypeNode::Polymorphism { kind, body, .. } => {
                self.kind(kind, depth + 1)?;
                self.ty(body, depth + 1)?;
            }
            TypeNode::RefinementPolymorphism { sort, body, .. } => {
                self.ty(sort, depth + 1)?;
                self.ty(body, depth + 1)?;
            }
            TypeNode::Constructor {
                args, refinements, ..
            } => {
                for arg in args {
                    self.ty(arg, depth + 1)?;
                }
                for pred in refinements {
                    self.liquid(&pred.body, depth + 1)?;
                }
            }
            TypeNode::Existential { binders, body } => {
                for (_, ty) in binders {
                    self.ty(ty, depth + 1)?;
                }
                self.ty(body, depth + 1)?;
            }
            _ => {}
        }
        Ok(())
    }
    fn term(&mut self, term: &Term, depth: usize) -> Result<()> {
        tick(&mut self.work, depth)?;
        match &*term.node {
            TermNode::Literal { literal, ty } => {
                self.value(literal, depth + 1)?;
                self.ty(ty, depth + 1)?;
            }
            TermNode::Annotation { expr, ty } => {
                self.term(expr, depth + 1)?;
                self.ty(ty, depth + 1)?;
            }
            TermNode::Application { fun, arg } => {
                self.term(fun, depth + 1)?;
                self.term(arg, depth + 1)?;
            }
            TermNode::Let {
                var_value, body, ..
            } => {
                self.term(var_value, depth + 1)?;
                self.term(body, depth + 1)?;
            }
            TermNode::Rec {
                var_type,
                var_value,
                body,
                decreasing_by,
                companions,
                ..
            } => {
                self.ty(var_type, depth + 1)?;
                self.term(var_value, depth + 1)?;
                self.term(body, depth + 1)?;
                for metric in decreasing_by {
                    self.term(metric, depth + 1)?;
                }
                for member in companions {
                    self.ty(&member.ty, depth + 1)?;
                    for metric in &member.decreasing_by {
                        self.term(metric, depth + 1)?;
                    }
                    if let Some(value) = &member.value {
                        self.term(value, depth + 1)?;
                    }
                }
            }
            TermNode::If {
                cond,
                then,
                otherwise,
            } => {
                self.term(cond, depth + 1)?;
                self.term(then, depth + 1)?;
                self.term(otherwise, depth + 1)?;
            }
            TermNode::Abstraction { body, .. } => self.term(body, depth + 1)?,
            TermNode::TypeAbstraction { kind, body, .. } => {
                self.kind(kind, depth + 1)?;
                self.term(body, depth + 1)?;
            }
            TermNode::RefinementAbstraction { sort, body, .. } => {
                self.ty(sort, depth + 1)?;
                self.term(body, depth + 1)?;
            }
            TermNode::TypeApplication { body, ty } => {
                self.term(body, depth + 1)?;
                self.ty(ty, depth + 1)?;
            }
            TermNode::RefinementApplication { body, refinement } => {
                self.term(body, depth + 1)?;
                self.term(refinement, depth + 1)?;
            }
            _ => {}
        }
        Ok(())
    }
}
/// Source _typed_key ignores locations only; exact types, identity,
/// annotation and IEEE literal bits are retained. Unlike source_eq,
/// this is a safe proof/assessment identity for represented core terms.
pub fn typed_key(term: &Term) -> Option<String> {
    KeyWalk { work: MAX_NODES }.term(term, 0).ok()?;
    fn strip(value: &mut serde_json::Value) {
        match value {
            serde_json::Value::Object(obj) => {
                obj.remove("loc");
                for v in obj.values_mut() {
                    strip(v);
                }
            }
            serde_json::Value::Array(items) => {
                for v in items {
                    strip(v);
                }
            }
            _ => {}
        }
    }
    let mut value = serde_json::to_value(term).ok()?;
    strip(&mut value);
    let key = serde_json::to_string(&value).ok()?;
    (key.len() <= MAX_KEY_BYTES).then_some(key)
}

#[derive(Clone, Default, Debug, Serialize)]
pub struct CacheStats {
    pub duplicates_skipped: usize,
    pub dedup_bypassed: usize,
}
struct CompletedCache {
    capacity: Option<usize>,
    touch: u64,
    keys: HashMap<Arc<str>, u64>,
    order: BTreeMap<u64, Arc<str>>,
    stats: CacheStats,
}
impl CompletedCache {
    fn new(capacity: Option<usize>) -> Result<Self> {
        if capacity == Some(0) {
            return Err(WalkError::Unsupported {
                reason: "candidate deduplication capacity must be positive".into(),
            });
        }
        Ok(Self {
            capacity,
            touch: 0,
            keys: HashMap::new(),
            order: BTreeMap::new(),
            stats: CacheStats::default(),
        })
    }
    fn touch(&mut self, key: Arc<str>) -> Result<()> {
        self.touch = self.touch.checked_add(1).ok_or(WalkError::ResourceLimit)?;
        if let Some(old) = self.keys.insert(key.clone(), self.touch) {
            self.order.remove(&old);
        }
        self.order.insert(self.touch, key);
        if self
            .capacity
            .is_some_and(|capacity| self.keys.len() > capacity)
            && let Some((_, key)) = self.order.pop_first()
        {
            self.keys.remove(&key);
        }
        Ok(())
    }
    fn inspect(&mut self, term: &Term) -> Result<(Option<Arc<str>>, bool)> {
        if self.capacity.is_none() {
            return Ok((None, false));
        }
        let Some(key) = typed_key(term).map(Arc::<str>::from) else {
            self.stats.dedup_bypassed += 1;
            return Ok((None, false));
        };
        if self.keys.contains_key(&key) {
            self.touch(key)?;
            self.stats.duplicates_skipped += 1;
            Ok((None, true))
        } else {
            Ok((Some(key), false))
        }
    }
    fn remember(&mut self, key: Option<Arc<str>>) -> Result<()> {
        if let Some(key) = key {
            self.touch(key)?;
        }
        Ok(())
    }
}

/// Static expression fitness counts expression children, not type fields,
/// location, termination measures or mutual companion metadata.
pub fn expression_size(term: &Term) -> Result<usize> {
    let mut pending = vec![term];
    let mut work = MAX_NODES;
    let mut count = 0;
    while let Some(term) = pending.pop() {
        tick(&mut work, 0)?;
        if matches!(&*term.node, TermNode::Hole { .. }) {
            return Err(WalkError::Unsupported {
                reason: "cannot measure an unresolved hole".into(),
            });
        }
        count += 1;
        pending.extend(edges(term).into_iter().map(|(_, child)| child));
    }
    Ok(count)
}

fn definition_value<'a>(mut t: &'a Term, function: &Name) -> Result<&'a Term> {
    for _ in 0..MAX_NODES {
        match &*t.node {
            TermNode::Let {
                var_name,
                var_value,
                body,
                ..
            }
            | TermNode::Rec {
                var_name,
                var_value,
                body,
                ..
            } => {
                if var_name == function {
                    return Ok(var_value);
                }
                t = body;
            }
            _ => {
                return Err(WalkError::Unsupported {
                    reason: format!("size objective cannot find definition {function}"),
                });
            }
        }
    }
    Err(WalkError::ResourceLimit)
}
/// Source make_size_evaluator captures original paths in one definition
/// and measures only the actual replacement expressions on completed code.
pub struct SizePlan {
    function: Name,
    paths: Vec<Vec<Child>>,
}
impl SizePlan {
    pub fn new(program: &Term, function: &Name) -> Result<Self> {
        let mut paths = vec![];
        let mut pending = vec![(definition_value(program, function)?, vec![])];
        let mut work = MAX_NODES;
        while let Some((term, path)) = pending.pop() {
            tick(&mut work, path.len())?;
            if matches!(&*term.node, TermNode::Hole { .. }) {
                paths.push(path);
            } else {
                for (edge, child) in edges(term) {
                    let mut next = path.clone();
                    next.push(edge);
                    pending.push((child, next));
                }
            }
        }
        Ok(Self {
            function: function.clone(),
            paths,
        })
    }
    pub fn score(&self, completed: &Term) -> Result<f64> {
        let value = definition_value(completed, &self.function)?;
        let mut total = 0usize;
        for path in &self.paths {
            total = total
                .checked_add(expression_size(term_at(value, path)?)?)
                .ok_or(WalkError::ResourceLimit)?;
        }
        Ok(total as f64)
    }
}
pub fn minimize_flags(goals: &[Goal]) -> Result<Vec<bool>> {
    let mut out = vec![];
    for goal in goals {
        let n = match &goal.length {
            GoalLength::Boolean(b) => usize::from(*b),
            GoalLength::Integer(n) if n.0.sign() == num_bigint::Sign::Minus => 0,
            GoalLength::Integer(n) => {
                usize::try_from(&n.0).map_err(|_| WalkError::ResourceLimit)?
            }
        };
        if out.len().saturating_add(n) > MAX_NODES {
            return Err(WalkError::ResourceLimit);
        }
        out.extend(std::iter::repeat_n(goal.minimize, n));
    }
    Ok(out)
}

#[derive(Clone, Debug)]
pub struct ParetoEntry<T = Term> {
    pub score: Vec<f64>,
    pub term: T,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DimensionError;
pub fn dominates(
    a: &[f64],
    b: &[f64],
    minimize: &[bool],
) -> std::result::Result<bool, DimensionError> {
    if a.len() != b.len() || a.len() != minimize.len() {
        return Err(DimensionError);
    }
    let pairs = a.iter().zip(b).zip(minimize);
    let no_worse = pairs
        .clone()
        .all(|((x, y), min)| if *min { x <= y } else { x >= y });
    let better = pairs
        .clone()
        .any(|((x, y), min)| if *min { x < y } else { x > y });
    Ok(no_worse && better)
}
pub struct ParetoArchive<T = Term> {
    minimize: Vec<bool>,
    front: Vec<ParetoEntry<T>>,
}
impl<T: Clone> ParetoArchive<T> {
    pub fn new(minimize: Vec<bool>) -> Self {
        Self {
            minimize,
            front: vec![],
        }
    }
    pub fn front(&self) -> &[ParetoEntry<T>] {
        &self.front
    }
    pub fn update(
        &mut self,
        score: Vec<f64>,
        term: T,
    ) -> std::result::Result<bool, DimensionError> {
        if score.len() != self.minimize.len() {
            return Err(DimensionError);
        }
        if !score.iter().all(|v| v.is_finite()) {
            return Ok(false);
        }
        for old in &self.front {
            if old.score == score || dominates(&old.score, &score, &self.minimize)? {
                return Ok(false);
            }
        }
        self.front.retain(|old| {
            !dominates(&score, &old.score, &self.minimize).expect("equal archive dimensions")
        });
        self.front.push(ParetoEntry { score, term });
        Ok(true)
    }
    pub fn pick(&self, seed: &BigInt) -> Result<Option<T>> {
        if self.front.is_empty() {
            return Ok(None);
        }
        let mut rng = PythonRandom::new(seed)?;
        let idx =
            rng.randbelow(u32::try_from(self.front.len()).map_err(|_| WalkError::ResourceLimit)?)?;
        Ok(Some(self.front[idx].term.clone()))
    }
}

/// Whole-program verifier evidence is definitive only when it contains
/// no unknown/unsupported solver result or unverified/resource diagnostic.
pub fn verification_observation(
    report: &crate::verification_driver::CheckedCore,
) -> Observed<bool> {
    use crate::{smt_solver::Verdict, verification_driver::Diagnostic};
    let conclusive = !report.diagnostics.iter().any(|d| match d {
        Diagnostic::Unverified { .. } => true,
        Diagnostic::Refinement { verdict, .. } => matches!(
            verdict,
            Verdict::Unknown { .. } | Verdict::Unsupported { .. }
        ),
        Diagnostic::Core { error, .. } => {
            error.contains("ResourceLimit")
                || error.contains("Timeout")
                || error.contains("Unsupported")
        }
        _ => false,
    });
    Observed {
        value: report.accepted(),
        conclusive,
    }
}

/// A callback reports whether its result is definitive. Unknown solver or
/// evaluation evidence must not be memoized as a definitive rejection.
pub struct Observed<T> {
    pub value: T,
    pub conclusive: bool,
}
#[derive(Debug)]
pub enum AssessmentFault {
    Invalid,
    Hard(WalkError),
}
pub type Validator<'a> = dyn FnMut(
        &Term,
        &mut FreshCounter,
        &ConstructorRegistry,
        u32,
    ) -> std::result::Result<Observed<bool>, AssessmentFault>
    + 'a;
pub type Fitness<'a> = dyn FnMut(
        &Term,
        &mut FreshCounter,
        &ConstructorRegistry,
        u32,
    ) -> std::result::Result<Observed<Vec<f64>>, AssessmentFault>
    + 'a;
#[derive(Debug, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum AssessmentOutcome {
    Incomplete,
    Duplicate,
    OwnershipRejected,
    Invalid,
    Accepted {
        term: Term,
    },
    Scored {
        term: Term,
        score_bits: Vec<String>,
        joined: bool,
    },
}
pub struct AssessmentState {
    cache: CompletedCache,
    archive: ParetoArchive,
    has_goals: bool,
    deadline: Instant,
}
impl AssessmentState {
    pub fn new(
        has_goals: bool,
        minimize: Vec<bool>,
        capacity: Option<usize>,
        timeout_ms: u32,
    ) -> Result<Self> {
        Ok(Self {
            cache: CompletedCache::new(capacity)?,
            archive: ParetoArchive::new(minimize),
            has_goals,
            deadline: Instant::now() + Duration::from_millis(timeout_ms.into()),
        })
    }
    pub fn stats(&self) -> &CacheStats {
        &self.cache.stats
    }
    pub fn archive(&self) -> &ParetoArchive {
        &self.archive
    }
    fn remaining(&self) -> Result<u32> {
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
    #[allow(clippy::too_many_arguments)]
    pub fn assess(
        &mut self,
        partial: &Partial,
        ctx: &TypingContext,
        fresh: &mut FreshCounter,
        registry: &ConstructorRegistry,
        check: Option<&SketchCheck<'_>>,
        validate: &mut Validator<'_>,
        evaluate: &mut Fitness<'_>,
    ) -> Result<AssessmentOutcome> {
        self.remaining()?;
        if !partial.holes.is_empty() {
            return Ok(AssessmentOutcome::Incomplete);
        }
        let (key, duplicate) = self.cache.inspect(&partial.term)?;
        if duplicate {
            return Ok(AssessmentOutcome::Duplicate);
        }
        let feasible = |state: &Partial| match check {
            Some(check) => check(&state.term),
            None => Ok(state.qtt_feasible(ctx)?),
        };
        if !feasible(partial)? {
            self.cache.remember(key)?;
            return Ok(AssessmentOutcome::OwnershipRejected);
        }
        let shared = bind_constructor_arguments(&partial.term, registry, fresh)?;
        if !Arc::ptr_eq(&shared.node, &partial.term.node)
            && !feasible(&Partial {
                term: shared.clone(),
                ..partial.clone()
            })?
        {
            self.cache.remember(key)?;
            return Ok(AssessmentOutcome::OwnershipRejected);
        }
        let validation = match validate(&shared, fresh, registry, self.remaining()?) {
            Ok(value) => value,
            Err(AssessmentFault::Invalid) => return Ok(AssessmentOutcome::Invalid),
            Err(AssessmentFault::Hard(error)) => return Err(error),
        };
        if !validation.value {
            if validation.conclusive {
                self.cache.remember(key)?;
            }
            return Ok(AssessmentOutcome::Invalid);
        }
        if !self.has_goals {
            // Source first valid solution returns before remembering key.
            return Ok(AssessmentOutcome::Accepted { term: shared });
        }
        let score = match evaluate(&shared, fresh, registry, self.remaining()?) {
            Ok(value) => value,
            Err(AssessmentFault::Invalid) => return Ok(AssessmentOutcome::Invalid),
            Err(AssessmentFault::Hard(error)) => return Err(error),
        };
        let bits = score
            .value
            .iter()
            .map(|v| v.to_bits().to_string())
            .collect();
        let joined = match self.archive.update(score.value, shared.clone()) {
            Ok(joined) => joined,
            Err(_) => return Ok(AssessmentOutcome::Invalid),
        };
        if validation.conclusive && score.conclusive {
            self.cache.remember(key)?;
        }
        Ok(AssessmentOutcome::Scored {
            term: shared,
            score_bits: bits,
            joined,
        })
    }
}

#[derive(Debug, Serialize)]
pub struct ArchiveResult<T = Term> {
    pub score_bits: Vec<String>,
    pub term: T,
}
impl<T: Clone> ParetoArchive<T> {
    pub fn report(&self) -> Vec<ArchiveResult<T>> {
        self.front
            .iter()
            .map(|entry| ArchiveResult {
                score_bits: entry
                    .score
                    .iter()
                    .map(|s| s.to_bits().to_string())
                    .collect(),
                term: entry.term.clone(),
            })
            .collect()
    }
}
#[derive(Debug, Serialize)]
pub struct DriverReport {
    pub assessed: usize,
    pub selected: Option<Term>,
    pub archive: Vec<ArchiveResult>,
}
/// Source native_search.drive_candidates: distinct from TDSyn assessment
/// cache. Always assesses one pull, with first valid early success when
/// there are no objective components. Ordinary fitness errors are invalid
/// observations, dimension mismatch is explicit, hard errors propagate.
pub fn drive_candidates<I, V, E>(
    candidates: I,
    minimize: Vec<bool>,
    budget: Duration,
    seed: &BigInt,
    mut validate: V,
    mut evaluate: E,
) -> Result<DriverReport>
where
    I: IntoIterator<Item = Result<Term>>,
    V: FnMut(&Term) -> Result<bool>,
    E: FnMut(&Term) -> std::result::Result<Vec<f64>, AssessmentFault>,
{
    let start = Instant::now();
    let mut assessed = 0usize;
    let mut archive = ParetoArchive::new(minimize);
    for candidate in candidates {
        let term = candidate?;
        assessed = assessed.checked_add(1).ok_or(WalkError::ResourceLimit)?;
        if validate(&term)? {
            if archive.minimize.is_empty() {
                return Ok(DriverReport {
                    assessed,
                    selected: Some(term),
                    archive: vec![],
                });
            }
            match evaluate(&term) {
                Ok(score) => {
                    archive
                        .update(score, term)
                        .map_err(|_| WalkError::Unsupported {
                            reason:
                                "fitness vectors and objective directions must have equal lengths"
                                    .into(),
                        })?;
                }
                Err(AssessmentFault::Invalid) => {}
                Err(AssessmentFault::Hard(error)) => return Err(error),
            }
        }
        if start.elapsed() >= budget {
            break;
        }
    }
    Ok(DriverReport {
        assessed,
        selected: archive.pick(seed)?,
        archive: archive.report(),
    })
}

#[derive(Debug, Serialize)]
pub struct AssessmentReport {
    pub events: Vec<AssessmentOutcome>,
    pub archive: Vec<ArchiveResult>,
    pub selected: Option<Term>,
    pub cache: CacheStats,
}
impl AssessmentState {
    pub fn finish(
        &self,
        events: Vec<AssessmentOutcome>,
        seed: &BigInt,
    ) -> Result<AssessmentReport> {
        let early = events.iter().find_map(|e| {
            if let AssessmentOutcome::Accepted { term } = e {
                Some(term.clone())
            } else {
                None
            }
        });
        let selected = if early.is_some() {
            early
        } else {
            self.archive.pick(seed)?
        };
        Ok(AssessmentReport {
            events,
            archive: self.archive.report(),
            selected,
            cache: self.cache.stats.clone(),
        })
    }
}

pub(crate) fn runtime_fitness_setup(end: crate::runtime::RuntimeSpecEnd) -> WalkError {
    use crate::runtime::RuntimeSpecEnd;
    match end {
        RuntimeSpecEnd::ResourceLimit => WalkError::ResourceLimit,
        RuntimeSpecEnd::Timeout => WalkError::Timeout,
        RuntimeSpecEnd::Unsupported { reason } | RuntimeSpecEnd::Skipped { reason } => {
            WalkError::Unsupported { reason }
        }
        other => WalkError::Unsupported {
            reason: format!("fitness setup failed: {other:?}"),
        },
    }
}
pub(crate) fn runtime_fitness_fault(end: crate::runtime::RuntimeSpecEnd) -> AssessmentFault {
    use crate::runtime::RuntimeSpecEnd;
    match end {
        RuntimeSpecEnd::Rejected { .. } | RuntimeSpecEnd::Error { .. } => AssessmentFault::Invalid,
        other => AssessmentFault::Hard(runtime_fitness_setup(other)),
    }
}

/// Source-quality local goals after member-only property preparation. Ordinary
/// single-target dispatch may include additional benchmark goals; a mutual
/// member must not inherit the unrelated sibling's objectives.
pub fn linked_goals(
    metadata: &crate::decorators::Metadata,
    owner: &Name,
    corpora: &[crate::property_sampling::PropertyCorpus],
    include_other_benchmarks: bool,
) -> Vec<Goal> {
    let mut goals = metadata
        .get(owner)
        .and_then(|m| m.goals.clone())
        .unwrap_or_default();
    if include_other_benchmarks {
        for (_, meta) in &metadata.functions {
            for goal in meta.goals.as_deref().unwrap_or_default() {
                if goal.kind != crate::decorators::GoalKind::Size && !goals.contains(goal) {
                    goals.push(goal.clone());
                }
            }
        }
    }
    goals.extend(corpora.iter().map(|corpus| Goal {
        minimize: true,
        length: crate::decorators::GoalLength::Integer(crate::ast::DecimalInt(1.into())),
        function: corpus.name.clone(),
        kind: crate::decorators::GoalKind::Property,
    }));
    goals
}

/// Actual single linked site, shared by explicit assessment and full
/// grammar search. Runtime fitness owns problem-local prefix state.
pub(crate) struct LinkedAssessment<'registry> {
    pub program: Term,
    pub context: TypingContext,
    pub site: crate::synthesis_problem::HoleSpec,
    pub metadata: crate::decorators::Metadata,
    pub has_goals: bool,
    pub minimize: Vec<bool>,
    pub(crate) guarded: bool,
    pub(crate) bounded: bool,
    proof_cache: RefCell<crate::joint_assessment::TypeCache>,
    fitness: RefCell<crate::runtime::BundledFitness<'registry>>,
}
impl<'registry> LinkedAssessment<'registry> {
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn new(
        program: Term,
        context: TypingContext,
        site: crate::synthesis_problem::HoleSpec,
        metadata: crate::decorators::Metadata,
        property_plan: crate::property_sampling::PropertyPlan,
        registry: &'registry ConstructorRegistry,
        timeout_ms: u32,
        include_other_benchmarks: bool,
    ) -> Result<Self> {
        use crate::property_sampling::PropertyPlan;
        let corpora = match property_plan {
            PropertyPlan::Ready { corpora } => corpora,
            PropertyPlan::Unsupported { reason } => return Err(WalkError::Unsupported { reason }),
            PropertyPlan::ResourceLimit => return Err(WalkError::ResourceLimit),
            PropertyPlan::Timeout => return Err(WalkError::Timeout),
        };
        let goals = linked_goals(
            &metadata,
            &site.function,
            &corpora,
            include_other_benchmarks,
        );
        let has_goals = !goals.is_empty();
        let bounded = metadata
            .functions
            .iter()
            .any(|(_, m)| m.bounded_cnf.is_some());
        let guarded = bounded
            || goals
                .iter()
                .any(|g| g.kind == crate::decorators::GoalKind::Require);
        let minimize = minimize_flags(&goals)?;
        let fitness = crate::runtime::BundledFitness::with_properties(
            &program,
            &site.function,
            &goals,
            &corpora,
            registry,
            timeout_ms,
        )
        .map_err(runtime_fitness_setup)?;
        Ok(Self {
            program,
            context,
            site,
            metadata,
            has_goals,
            minimize,
            guarded,
            bounded,
            proof_cache: RefCell::new(crate::joint_assessment::TypeCache::default()),
            fitness: RefCell::new(fitness),
        })
    }
    fn replacements(&self, term: &Term) -> HashMap<Name, Term> {
        HashMap::from([(self.site.name.clone(), term.clone())])
    }
    fn replace(&self, term: &Term) -> std::result::Result<Term, String> {
        crate::search_worklist::substitute_holes_map(&self.program, &self.replacements(term))
    }
    pub(crate) fn gate(&self, term: &Term) -> Result<bool> {
        crate::search_walk::linked_feasible(&self.program, &self.context, &self.replacements(term))
    }
    pub(crate) fn validate(
        &self,
        candidate: &Term,
        fresh: &mut FreshCounter,
        registry: &ConstructorRegistry,
        ms: u32,
    ) -> std::result::Result<Observed<bool>, AssessmentFault> {
        let completed = self
            .replace(candidate)
            .map_err(|reason| AssessmentFault::Hard(reason.into()))?;
        if !crate::bounded_cnf::check_program(&completed, &self.metadata).passed() {
            return Ok(Observed {
                value: false,
                conclusive: true,
            });
        }
        let prepared =
            prepare_candidate(candidate, registry, fresh).map_err(AssessmentFault::Hard)?;
        let checking = self
            .replace(&prepared)
            .map_err(|reason| AssessmentFault::Hard(reason.into()))?;
        let top = Type::new(TypeNode::Top, crate::ast::default_location());
        let report = crate::verification_driver::CheckedCore::check(
            &self.context,
            &checking,
            &top,
            fresh,
            registry,
            crate::verification_driver::CheckOptions {
                timeout_ms: ms,
                source_path: None,
                strict_decidable: false,
            },
        );
        Ok(verification_observation(&report))
    }
    /// The public wrapper's checked validator: whole unprepared QTT/CNF,
    /// problem-local typed proof cache, then the separate mandatory runtime
    /// requirements. Unknown proof results never become definitive cache hits.
    pub(crate) fn validate_public(
        &self,
        candidate: &Term,
        fresh: &mut FreshCounter,
        registry: &ConstructorRegistry,
        ms: u32,
    ) -> std::result::Result<Observed<bool>, AssessmentFault> {
        use crate::bounded_cnf::CnfCheckEnd;
        let reject = || Observed {
            value: false,
            conclusive: true,
        };
        let completed = self
            .replace(candidate)
            .map_err(|reason| AssessmentFault::Hard(reason.into()))?;
        if !self.gate(candidate).map_err(AssessmentFault::Hard)? {
            return Ok(reject());
        }
        match crate::bounded_cnf::check_program(&completed, &self.metadata).end {
            CnfCheckEnd::Passed => {}
            CnfCheckEnd::Rejected { .. } => return Ok(reject()),
            CnfCheckEnd::ResourceLimit { .. } => {
                return Err(AssessmentFault::Hard(WalkError::ResourceLimit));
            }
            CnfCheckEnd::Skipped { reason } => {
                return Err(AssessmentFault::Hard(WalkError::Unsupported { reason }));
            }
        }
        let key = typed_key(&completed);
        let cached = self.proof_cache.borrow_mut().lookup(&key);
        let observed = if let Some(value) = cached {
            Observed {
                value,
                conclusive: true,
            }
        } else {
            let prepared =
                prepare_candidate(candidate, registry, fresh).map_err(AssessmentFault::Hard)?;
            let checking = self
                .replace(&prepared)
                .map_err(|reason| AssessmentFault::Hard(reason.into()))?;
            let report = crate::verification_driver::CheckedCore::check(
                &self.context,
                &checking,
                &Type::new(TypeNode::Top, crate::ast::default_location()),
                fresh,
                registry,
                crate::verification_driver::CheckOptions {
                    timeout_ms: ms,
                    source_path: None,
                    strict_decidable: false,
                },
            );
            let observed = verification_observation(&report);
            self.proof_cache
                .borrow_mut()
                .remember(key, observed.value, observed.conclusive);
            observed
        };
        if !observed.value || !observed.conclusive {
            return Ok(Observed {
                value: false,
                conclusive: observed.conclusive,
            });
        }
        use crate::runtime::RuntimeSpecEnd;
        match self.fitness.borrow_mut().check_requirements(&completed, ms) {
            Ok(()) => Ok(observed),
            Err(RuntimeSpecEnd::Rejected { .. }) => Ok(reject()),
            // Source EvaluationPool counts ERROR as inconclusive. The
            // TDSyn completion cache must not remember it as a definitive
            // rejection, even if the last-candidate helper cache retains it.
            Err(RuntimeSpecEnd::Error { .. }) => Ok(Observed {
                value: false,
                conclusive: false,
            }),
            Err(error) => Err(AssessmentFault::Hard(runtime_fitness_setup(error))),
        }
    }

    pub(crate) fn finish_public_selection(
        &self,
        components: &crate::synthesis_typeclasses::TypeclassComponents,
        report: &mut AssessmentReport,
        fresh: &mut FreshCounter,
        registry: &ConstructorRegistry,
        timeout_ms: u32,
    ) -> Result<()> {
        if let Some(candidate) = report.selected.take() {
            let expanded = components.expand(&candidate)?;
            // Bounded CNF and mandatory checks are enforced at scoring and
            // again on the selected result; aliases also require rechecking.
            if self.guarded || !components.definitions.is_empty() {
                let observed = match self.validate_public(&expanded, fresh, registry, timeout_ms) {
                    Ok(value) => value,
                    Err(AssessmentFault::Hard(error)) => return Err(error),
                    Err(AssessmentFault::Invalid) => Observed {
                        value: false,
                        conclusive: true,
                    },
                };
                if !observed.conclusive {
                    return Err(WalkError::Unsupported {
                        reason: "TDSyn final validation inconclusive".into(),
                    });
                }
                if !observed.value {
                    if self.bounded {
                        return Err(WalkError::Unsupported {
                            reason:
                                "returned candidate violates its type, @bounded_cnf or @require"
                                    .into(),
                        });
                    }
                    return Ok(());
                }
            }
            report.selected = Some(crate::synthesis_typeclasses::simplify_boolean_conditionals(
                &expanded,
            )?);
        }
        Ok(())
    }
    /// Raw grammar cache, events and archive remain observable, but the
    /// chosen product must be expanded and validated on the original scope.
    pub(crate) fn finish_typeclass_selection(
        &self,
        components: &crate::synthesis_typeclasses::TypeclassComponents,
        report: &mut AssessmentReport,
        fresh: &mut FreshCounter,
        registry: &ConstructorRegistry,
        timeout_ms: u32,
    ) -> Result<()> {
        if !components.definitions.is_empty()
            && let Some(candidate) = report.selected.take()
        {
            let expanded = components.expand(&candidate)?;
            match self.validate(&expanded, fresh, registry, timeout_ms) {
                Ok(observed) if observed.value => {
                    report.selected = Some(
                        crate::synthesis_typeclasses::simplify_boolean_conditionals(&expanded)?,
                    )
                }
                Ok(observed) if !observed.conclusive => {
                    return Err(WalkError::Unsupported {
                        reason: "typeclass final validation inconclusive".into(),
                    });
                }
                Ok(_) | Err(AssessmentFault::Invalid) => {}
                Err(AssessmentFault::Hard(error)) => return Err(error),
            }
        }
        Ok(())
    }
    pub(crate) fn evaluate(
        &self,
        candidate: &Term,
        ms: u32,
    ) -> std::result::Result<Observed<Vec<f64>>, AssessmentFault> {
        let completed = self
            .replace(candidate)
            .map_err(|reason| AssessmentFault::Hard(reason.into()))?;
        let score = self
            .fitness
            .borrow_mut()
            .evaluate_scores(&completed, ms)
            .map_err(runtime_fitness_fault)?;
        Ok(Observed {
            value: score,
            conclusive: true,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::default_location;
    fn integer(n: i64) -> Term {
        Term::new(
            TermNode::Literal {
                literal: CoreValue::Int(crate::ast::DecimalInt(n.into())),
                ty: Type::builtin("Int"),
            },
            default_location(),
        )
    }
    fn var(n: &Name) -> Term {
        Term::new(TermNode::Var { name: n.clone() }, default_location())
    }
    fn app(fun: Term, arg: Term) -> Term {
        Term::new(TermNode::Application { fun, arg }, default_location())
    }
    fn bind(name: Name, value: Term, body: Term) -> Term {
        Term::new(
            TermNode::Let {
                var_name: name,
                var_value: value,
                body,
                multiplicity: Multiplicity::Omega,
            },
            default_location(),
        )
    }
    #[test]
    fn typed_assessment_identity_ignores_only_locations() {
        let a = integer(1);
        let b = Term::new((*a.node).clone(), sharing_loc());
        assert_eq!(typed_key(&a), typed_key(&b));
        let annotated = |ty| {
            Term::new(
                TermNode::Annotation {
                    expr: a.clone(),
                    ty,
                },
                default_location(),
            )
        };
        assert_ne!(
            typed_key(&annotated(Type::builtin("Int"))),
            typed_key(&annotated(Type::builtin("Bool")))
        );
        let boolean = Term::new(
            TermNode::Literal {
                literal: CoreValue::Bool(true),
                ty: Type::builtin("Int"),
            },
            default_location(),
        );
        assert_ne!(typed_key(&boolean), typed_key(&a));
        let floating = |bits| {
            Term::new(
                TermNode::Literal {
                    literal: CoreValue::Float(bits),
                    ty: Type::builtin("Float"),
                },
                default_location(),
            )
        };
        assert_ne!(
            typed_key(&floating(0)),
            typed_key(&floating((-0.0f64).to_bits()))
        );
    }
    #[test]
    fn constructor_sharing_keeps_prior_curried_application_before_nested_argument() {
        let mut registry = ConstructorRegistry::default();
        registry
            .groups
            .insert("Box".into(), vec!["Box_make".into(), "Box_empty".into()]);
        registry
            .groups
            .insert("Pair".into(), vec!["Pair_make".into()]);
        let make = var(&Name::new("Box_make", 800));
        let nested = app(make.clone(), integer(1));
        let pair = app(
            app(var(&Name::new("Pair_make", 801)), integer(0)),
            nested.clone(),
        );
        let mut fresh = FreshCounter::default();
        let shared = bind_constructor_arguments(&pair, &registry, &mut fresh).unwrap();
        let TermNode::Let {
            var_value, body, ..
        } = &*shared.node
        else {
            panic!("first curried binding")
        };
        assert!(var_value.source_eq(&app(var(&Name::new("Pair_make", 801)), integer(0))));
        let TermNode::Let { var_value, .. } = &*body.node else {
            panic!("nested data binding")
        };
        assert!(var_value.source_eq(&nested));
        assert!(Arc::ptr_eq(
            &nested.node,
            &bind_constructor_arguments(&nested, &registry, &mut fresh)
                .unwrap()
                .node
        ));
    }
    #[test]
    fn pareto_retains_first_duplicate_and_mixed_direction_tradeoffs() {
        let mut front = ParetoArchive::new(vec![true, false]);
        assert!(front.update(vec![1.0, 2.0], integer(1)).unwrap());
        assert!(front.update(vec![2.0, 3.0], integer(2)).unwrap());
        assert!(!front.update(vec![2.0, 3.0], integer(3)).unwrap());
        assert!(front.update(vec![0.0, 2.0], integer(4)).unwrap());
        assert!(!front.update(vec![f64::NAN, 0.0], integer(5)).unwrap());
        assert!(front.update(vec![1.0], integer(6)).is_err());
        assert!(front.front()[0].term.source_eq(&integer(2)));
        assert!(front.front()[1].term.source_eq(&integer(4)));
    }
    #[test]
    fn size_only_charges_original_hole_paths() {
        let function = Name::new("f", 801);
        let h = Name::new("h", 802);
        let fixed = var(&Name::new("+", 0));
        let original = bind(
            function.clone(),
            app(
                fixed.clone(),
                Term::new(TermNode::Hole { name: h }, default_location()),
            ),
            integer(0),
        );
        let filled = bind(function.clone(), app(fixed, integer(1)), integer(0));
        let plan = SizePlan::new(&original, &function).unwrap();
        assert_eq!(plan.score(&filled).unwrap(), 1.0);
    }
    #[test]
    fn uncertain_assessment_is_not_cached_but_definitive_rejection_is() {
        let ctx = TypingContext::new(vec![]);
        let reg = ConstructorRegistry::default();
        let mut fresh = FreshCounter::default();
        let term = integer(1);
        let partial = Partial {
            term,
            holes: vec![],
            depth: 0,
            constraints: vec![],
            expected_type: None,
        };
        let mut engine = AssessmentState::new(false, vec![], Some(2), 5000).unwrap();
        let count = std::cell::Cell::new(0);
        let mut valid = |_: &Term, _: &mut FreshCounter, _: &ConstructorRegistry, _: u32| {
            count.set(count.get() + 1);
            Ok(Observed {
                value: false,
                conclusive: count.get() > 1,
            })
        };
        let mut score = |_: &Term, _: &mut FreshCounter, _: &ConstructorRegistry, _: u32| {
            panic!("invalid candidate has no fitness")
        };
        for _ in 0..2 {
            assert!(matches!(
                engine
                    .assess(
                        &partial, &ctx, &mut fresh, &reg, None, &mut valid, &mut score
                    )
                    .unwrap(),
                AssessmentOutcome::Invalid
            ));
        }
        assert!(matches!(
            engine
                .assess(
                    &partial, &ctx, &mut fresh, &reg, None, &mut valid, &mut score
                )
                .unwrap(),
            AssessmentOutcome::Duplicate
        ));
        assert_eq!(count.get(), 2);
    }
}
