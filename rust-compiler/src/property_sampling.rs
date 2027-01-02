//! Deterministic property corpus preparation for the source's minimal
//! scalar grammar and SMT leaf completion. Do not silently substitute
//! arbitrary samples for unimplemented grammar expansions.
use crate::{
    ast::{CoreValue, Literal, Term, TermNode, Type, TypeNode, default_location},
    bindings::BinderData,
    core_typing::{TypingContext, TypingError},
    core_value_substitute::substitution_in_type,
    decorators::Metadata,
    inductives::ConstructorRegistry,
    literal_models::{LiteralHole, has_refinement, solve_literals_with_status},
    name::{FreshCounter, Name},
    search_components::SkipPolicy,
    search_walk::{
        self, EnumerationOptions, EnumerativeStream, InputPull, LazyWalker, OneStepAction,
        OneStepInputStream, TdInputMode, TdInputStream, WalkError, WalkInitial, WalkOptions,
        WalkOutcome,
    },
    search_worklist::{Partial, closed_scalar_expansions},
    theorem_completion::get_holes,
    verification_driver::{CheckOptions, CheckedCore},
};
use num_bigint::{BigInt, Sign};
use serde::Serialize;
use std::{
    collections::{HashMap, HashSet},
    time::{Duration, Instant},
};

const MAX_SAMPLES: usize = 1024;
const MAX_INPUTS: usize = 16_384;
const MAX_DEFS: usize = 512;

#[derive(Clone, Debug, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum PreparationError {
    Unsupported { reason: String },
    ResourceLimit,
    Timeout,
}
type Result<T> = std::result::Result<T, PreparationError>;
fn unsupported(reason: impl Into<String>) -> PreparationError {
    PreparationError::Unsupported {
        reason: reason.into(),
    }
}
fn check_time(deadline: Instant) -> Result<()> {
    if Instant::now() >= deadline {
        Err(PreparationError::Timeout)
    } else {
        Ok(())
    }
}

// CPython random.Random integer-seed MT19937. This is the deterministic
// sampling stream, not a random Rust replacement with different choices.
#[derive(Clone)]
pub(crate) struct PythonRandom {
    state: [u32; 624],
    index: usize,
}
impl PythonRandom {
    pub(crate) fn new(seed: &BigInt) -> Result<Self> {
        let (_, mut words) = seed.to_u32_digits();
        if words.len() > 4096 {
            return Err(PreparationError::ResourceLimit);
        }
        if words.is_empty() {
            words.push(0);
        }
        let mut state = [0u32; 624];
        state[0] = 19650218;
        for i in 1..624 {
            state[i] = 1812433253u32
                .wrapping_mul(state[i - 1] ^ (state[i - 1] >> 30))
                .wrapping_add(i as u32);
        }
        let (mut i, mut j) = (1, 0);
        for _ in 0..624.max(words.len()) {
            state[i] = (state[i] ^ (state[i - 1] ^ (state[i - 1] >> 30)).wrapping_mul(1664525))
                .wrapping_add(words[j])
                .wrapping_add(j as u32);
            i += 1;
            j += 1;
            if i >= 624 {
                state[0] = state[623];
                i = 1;
            }
            if j >= words.len() {
                j = 0;
            }
        }
        for _ in 0..623 {
            state[i] = (state[i] ^ (state[i - 1] ^ (state[i - 1] >> 30)).wrapping_mul(1566083941))
                .wrapping_sub(i as u32);
            i += 1;
            if i >= 624 {
                state[0] = state[623];
                i = 1;
            }
        }
        state[0] = 0x80000000;
        Ok(Self { state, index: 624 })
    }
    fn next(&mut self) -> u32 {
        if self.index >= 624 {
            for i in 0..624 {
                let y = (self.state[i] & 0x80000000) | (self.state[(i + 1) % 624] & 0x7fffffff);
                self.state[i] = self.state[(i + 397) % 624]
                    ^ (y >> 1)
                    ^ if y & 1 == 1 { 0x9908b0df } else { 0 };
            }
            self.index = 0;
        }
        let mut y = self.state[self.index];
        self.index += 1;
        y ^= y >> 11;
        y ^= (y << 7) & 0x9d2c5680;
        y ^= (y << 15) & 0xefc60000;
        y ^= y >> 18;
        y
    }
    pub(crate) fn randbelow(&mut self, n: u32) -> Result<usize> {
        if n == 0 {
            return Err(unsupported("empty property input production list"));
        }
        let bits = 32 - n.leading_zeros();
        for _ in 0..1024 {
            let r = self.next() >> (32 - bits);
            if r < n {
                return Ok(r as usize);
            }
        }
        Err(PreparationError::ResourceLimit)
    }
    /// The exact 53-bit CPython random() stream; two MT words, not
    /// integer selection rescaled to a float.
    pub(crate) fn random(&mut self) -> f64 {
        let a = u64::from(self.next() >> 5);
        let b = u64::from(self.next() >> 6);
        ((a << 26) + b) as f64 / 9_007_199_254_740_992.0
    }

    pub(crate) fn shuffle<T>(&mut self, items: &mut [T]) -> Result<()> {
        for i in (1..items.len()).rev() {
            let n = u32::try_from(i + 1).map_err(|_| PreparationError::ResourceLimit)?;
            let j = self.randbelow(n)?;
            items.swap(i, j);
        }
        Ok(())
    }
}
fn scalar_domain(ty: &Type) -> Result<()> {
    if ["Int", "Bool", "Float", "String"]
        .iter()
        .any(|name| ty.source_eq(&Type::builtin(name)))
    {
        Ok(())
    } else {
        Err(unsupported(
            "non-scalar property input grammar is not ported",
        ))
    }
}
fn term(value: CoreValue, ty: &Type) -> Term {
    Term::new(
        TermNode::Literal {
            literal: value,
            ty: ty.clone(),
        },
        default_location(),
    )
}

/// One source TypeSampler per distinct specialised argument type. The
/// minimal generation context is intentionally different from the full
/// validation context; source solver models are proposals, never proofs.
struct ScalarSampler {
    random: PythonRandom,
    ty: Type,
    initial: Partial,
    terminals: Option<Vec<Term>>,
    no_models_proved: bool,
    singleton_model: Option<Term>,
    verified: HashSet<CoreValue>,
    rejected: HashSet<CoreValue>,
}
fn remaining_ms(deadline: Instant) -> Result<u32> {
    check_time(deadline)?;
    Ok(deadline
        .saturating_duration_since(Instant::now())
        .as_millis()
        .clamp(1, u32::MAX as u128) as u32)
}
impl ScalarSampler {
    fn new(ty: &Type, seed: &BigInt, fresh: &mut FreshCounter) -> Result<Self> {
        let base = ty.base();
        scalar_domain(&base)?;
        if !matches!(
            &*ty.node,
            TypeNode::Constructor { .. } | TypeNode::Refined { .. }
        ) {
            return Err(unsupported(
                "non-scalar property input grammar is not ported",
            ));
        }
        Ok(Self {
            random: PythonRandom::new(seed)?,
            ty: ty.clone(),
            initial: Partial::leaf(LiteralHole::new(
                Name::new("tdsyn_hole", fresh.fresh()),
                ty.clone(),
            )),
            terminals: None,
            no_models_proved: false,
            singleton_model: None,
            verified: HashSet::new(),
            rejected: HashSet::new(),
        })
    }

    fn sample(
        &mut self,
        ctx: &TypingContext,
        generation_ctx: &TypingContext,
        registry: &ConstructorRegistry,
        fresh: &mut FreshCounter,
        deadline: Instant,
    ) -> Result<Term> {
        for _ in 0..64 {
            let available = remaining_ms(deadline)?;
            // sample_one first tries literal_completions. Repeat the query
            // under the same typed hole except when actual exhaustion proves
            // zero or one possible witness in the fixed context. A nonempty result consumes
            // exactly one choice, not a singleton-hole draw.
            let rows = if let Some(value) = &self.singleton_model {
                vec![vec![(
                    self.initial.holes[0].hole.name.clone(),
                    value.clone(),
                )]]
            } else if has_refinement(&self.ty) && !self.no_models_proved {
                match solve_literals_with_status(
                    generation_ctx,
                    std::slice::from_ref(&self.initial.holes[0].hole),
                    5,
                    fresh,
                    registry,
                    available,
                ) {
                    Ok(completion) => {
                        self.no_models_proved = completion.proved_unsat;
                        // Actual blocking UNSAT establishes that the one
                        // returned witness is the only solver choice in
                        // this fixed typed hole. No cache for nonunique/
                        // bounded/unknown/failed extraction results.
                        if completion.proved_exhausted
                            && completion.rows.len() == 1
                            && completion.rows[0].len() == 1
                        {
                            self.singleton_model = Some(completion.rows[0][0].1.clone());
                        }
                        completion.rows
                    }
                    Err(e) if e.contains("resource limit") || e.contains("ResourceLimit") => {
                        return Err(PreparationError::ResourceLimit);
                    }
                    // Source solve_literals handles unsupported translation
                    // by letting the actual grammar try ordinary productions.
                    Err(_) => vec![],
                }
            } else {
                vec![]
            };
            check_time(deadline)?;
            let input = if !rows.is_empty() {
                let row = &rows[self.random.randbelow(rows.len() as u32)?];
                row.first()
                    .ok_or_else(|| unsupported("empty literal model"))?
                    .1
                    .clone()
            } else {
                // Source sample_one chooses the singleton hole even if it
                // gets stuck, then prefers complete terminal expansions.
                self.random.randbelow(1)?;
                if self.terminals.is_none() {
                    let alternatives = closed_scalar_expansions(
                        generation_ctx,
                        &self.initial,
                        &self.initial.holes[0],
                        fresh,
                        registry,
                    )
                    .map_err(|e| {
                        if e.contains("resource limit") || e.contains("ResourceLimit") {
                            PreparationError::ResourceLimit
                        } else {
                            unsupported(format!("scalar grammar expansion unavailable: {e}"))
                        }
                    })?;
                    self.terminals = Some(
                        alternatives
                            .into_iter()
                            .filter(|p| p.holes.is_empty())
                            .map(|p| p.term)
                            .collect(),
                    );
                }
                check_time(deadline)?;
                let choices = self
                    .terminals
                    .as_ref()
                    .expect("prepared terminal expansions");
                if choices.is_empty() {
                    return Err(unsupported(
                        "no closed scalar grammar expansion; nonterminal fallback is not ported",
                    ));
                }
                choices[self.random.randbelow(choices.len() as u32)?].clone()
            };
            let TermNode::Literal { literal, .. } = &*input.node else {
                return Err(unsupported("non-literal scalar input proposal"));
            };
            if self.rejected.contains(literal) {
                continue;
            }
            if !self.verified.contains(literal) {
                let available = remaining_ms(deadline)?;
                let check = CheckedCore::check(
                    ctx,
                    &input,
                    &self.ty,
                    fresh,
                    registry,
                    CheckOptions {
                        timeout_ms: available,
                        source_path: None,
                        strict_decidable: false,
                    },
                );
                check_time(deadline)?;
                if !check.accepted() {
                    // A fixed closed literal with a genuinely falsified
                    // obligation remains invalid in this exact type and
                    // context. UNKNOWN/resource/unsupported are never
                    // reused as a rejection. RNG still draws each attempt.
                    if check.diagnostics.iter().any(|d| {
                        matches!(
                            d,
                            crate::verification_driver::Diagnostic::Refinement {
                                verdict: crate::smt_solver::Verdict::Invalid { .. },
                                ..
                            }
                        )
                    }) {
                        self.rejected.insert(literal.clone());
                    }
                    continue;
                }
                let validated = Term::new(
                    TermNode::Let {
                        var_name: Name::new("__pbt_input", 0),
                        var_value: input.clone(),
                        body: term(CoreValue::Bool(true), &Type::builtin("Bool")),
                        multiplicity: crate::multiplicity::Multiplicity::Omega,
                    },
                    default_location(),
                );
                let mut evaluator = crate::runtime::Evaluator::new(registry);
                if !matches!(
                    evaluator.evaluate(&validated).as_deref(),
                    Ok(crate::runtime::RuntimeValue::Bool(true))
                ) {
                    continue;
                }
                check_time(deadline)?;
                self.verified.insert(literal.clone());
            }
            return Ok(input);
        }
        Err(unsupported(
            "property input sampler exhausted 64 checked attempts",
        ))
    }
}

impl From<WalkError> for PreparationError {
    fn from(error: WalkError) -> Self {
        match error {
            WalkError::ResourceLimit => Self::ResourceLimit,
            WalkError::Timeout => Self::Timeout,
            WalkError::Unsupported { reason } => Self::Unsupported { reason },
        }
    }
}

/// Actual source TypeSampler for non-scalar input types. Reuse its
/// initialized lexical context, original partial and RNG across attempts.
struct AdtSampler {
    walker: LazyWalker,
    ty: Type,
    initial: WalkInitial,
    ctx: TypingContext,
    policy: SkipPolicy,
}
impl AdtSampler {
    fn new(
        ctx: &TypingContext,
        ty: &Type,
        seed: &BigInt,
        policy: &SkipPolicy,
        fresh: &mut FreshCounter,
        registry: &ConstructorRegistry,
    ) -> Result<Self> {
        let ctx = ctx.property_context(&HashSet::new(), &[]);
        let initial = search_walk::initial_partial(&ctx, ty, false, fresh, registry)?;
        Ok(Self {
            walker: LazyWalker::new(seed)?,
            ty: ty.clone(),
            initial,
            ctx,
            policy: policy.clone(),
        })
    }
    fn sample(
        &mut self,
        validation_ctx: &TypingContext,
        validator: &mut InputValidator,
        registry: &ConstructorRegistry,
        fresh: &mut FreshCounter,
        deadline: Instant,
    ) -> Result<Term> {
        for preference in [None, Some(true)] {
            for _ in 0..64 {
                let report = match self.walker.sample_initial(
                    &self.ctx,
                    &self.initial,
                    &self.policy,
                    fresh,
                    registry,
                    WalkOptions {
                        timeout_ms: remaining_ms(deadline)?,
                        ..Default::default()
                    },
                    preference,
                ) {
                    Ok(report) => report,
                    Err(WalkError::Unsupported { .. }) => continue,
                    Err(error) => return Err(error.into()),
                };
                let WalkOutcome::Complete { term } = report.outcome else {
                    continue;
                };
                if !get_holes(&term)
                    .map_err(|_| PreparationError::ResourceLimit)?
                    .is_empty()
                {
                    continue;
                }
                let check = CheckedCore::check(
                    validation_ctx,
                    &term,
                    &self.ty,
                    fresh,
                    registry,
                    CheckOptions {
                        timeout_ms: remaining_ms(deadline)?,
                        source_path: None,
                        strict_decidable: false,
                    },
                );
                check_time(deadline)?;
                if check.accepted() && validator.valid(&term, registry, deadline)? {
                    return Ok(term);
                }
            }
        }
        Err(unsupported(
            "property input sampler exhausted 128 checked ADT attempts",
        ))
    }
}
enum InputSampler {
    Scalar(Box<ScalarSampler>),
    Adt(Box<AdtSampler>),
}

/// Each configured nondefault backend owns a persistent candidate stream
/// for this exact specialised type. The default random backend retains
/// its independent initialized partial and RNG. Selecting another
/// backend for one property trial never restarts either stream.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum InputBackend {
    RandomSearch,
    Enumerative,
    #[serde(rename = "tdsyn")]
    TdSyn,
    #[serde(rename = "tdsyn_enumerative")]
    TdSynEnumerative,
    #[serde(rename = "tdsyn_random")]
    TdSynRandom,
    #[serde(rename = "tdsyn_backward")]
    TdSynBackward,
    BackwardAbs,
    BackwardLit,
    BackwardClose,
    BackwardApp,
    BackwardIf,
    ForwardClose,
    ForwardLetApp,
    ForwardLetIf,
    ForwardLetTapp,
    ForwardLetAbs,
    ForwardLetTabs,
}
impl InputBackend {
    fn source_name(self) -> &'static str {
        match self {
            Self::RandomSearch => "random_search",
            Self::Enumerative => "enumerative",
            Self::TdSyn => "tdsyn",
            Self::TdSynEnumerative => "tdsyn_enumerative",
            Self::TdSynRandom => "tdsyn_random",
            Self::TdSynBackward => "tdsyn_backward",
            Self::BackwardAbs => "backward_abs",
            Self::BackwardLit => "backward_lit",
            Self::BackwardClose => "backward_close",
            Self::BackwardApp => "backward_app",
            Self::BackwardIf => "backward_if",
            Self::ForwardClose => "forward_close",
            Self::ForwardLetApp => "forward_let_app",
            Self::ForwardLetIf => "forward_let_if",
            Self::ForwardLetTapp => "forward_let_tapp",
            Self::ForwardLetAbs => "forward_let_abs",
            Self::ForwardLetTabs => "forward_let_tabs",
        }
    }
}
enum BackendStream {
    Enumerative(Box<EnumerativeStream>),
    TdSyn(Box<TdInputStream>),
    OneStep(Box<OneStepInputStream>),
}
struct StreamSampler {
    engine: LazyWalker,
    stream: BackendStream,
    context: TypingContext,
    ty: Type,
    policy: SkipPolicy,
    attempts: usize,
    backend: InputBackend,
}
impl StreamSampler {
    #[allow(clippy::too_many_arguments)]
    fn new(
        ctx: &TypingContext,
        ty: &Type,
        seed: &BigInt,
        policy: &SkipPolicy,
        fresh: &mut FreshCounter,
        registry: &ConstructorRegistry,
        deadline: Instant,
        backend: InputBackend,
    ) -> Result<Self> {
        let context = ctx.property_context(&HashSet::new(), &[]);
        let mut engine = LazyWalker::new(seed)?;
        let options = EnumerationOptions {
            max_depth: 5,
            max_expansions: Some(4096),
            max_worklist: Some(4096),
            budget: None,
            timeout_ms: remaining_ms(deadline)?,
        };
        let stream = match backend {
            InputBackend::Enumerative => {
                let initial = search_walk::initial_partial(&context, ty, false, fresh, registry)?;
                BackendStream::Enumerative(Box::new(EnumerativeStream::new(
                    &context, initial, options, None,
                )?))
            }
            InputBackend::TdSyn
            | InputBackend::TdSynEnumerative
            | InputBackend::TdSynRandom
            | InputBackend::TdSynBackward => {
                let mode = match backend {
                    InputBackend::TdSynRandom => TdInputMode::Random,
                    InputBackend::TdSynBackward => TdInputMode::Backward,
                    _ => TdInputMode::Both,
                };
                let initial = search_walk::initial_partial(&context, ty, false, fresh, registry)?;
                BackendStream::TdSyn(Box::new(TdInputStream::new(
                    &context, initial, mode, options, None,
                )?))
            }
            InputBackend::RandomSearch => {
                return Err(unsupported("random search uses its own sampler"));
            }
            action => BackendStream::OneStep(Box::new(OneStepInputStream::new(
                &mut engine,
                &context,
                ty,
                policy,
                fresh,
                registry,
                OneStepAction::from_name(action.source_name())
                    .ok_or_else(|| unsupported("unknown named input action"))?,
                options,
            )?)),
        };
        Ok(Self {
            engine,
            stream,
            context,
            ty: ty.clone(),
            policy: policy.clone(),
            backend,
            attempts: if scalar_domain(&ty.base()).is_ok() {
                64
            } else {
                128
            },
        })
    }

    fn sample(
        &mut self,
        validation_ctx: &TypingContext,
        validator: &mut InputValidator,
        registry: &ConstructorRegistry,
        fresh: &mut FreshCounter,
        deadline: Instant,
    ) -> Result<Term> {
        for _ in 0..self.attempts {
            check_time(deadline)?;
            let pull = match &mut self.stream {
                BackendStream::Enumerative(stream) => match stream.next_candidate(
                    &mut self.engine,
                    &self.context,
                    &self.policy,
                    fresh,
                    registry,
                    None,
                )? {
                    Some(term) => InputPull::Candidate(Some(term)),
                    None => InputPull::End,
                },
                BackendStream::OneStep(stream) => stream.next_candidate(
                    &mut self.engine,
                    &self.context,
                    &self.policy,
                    fresh,
                    registry,
                    None,
                )?,
                BackendStream::TdSyn(stream) => stream.next_candidate(
                    &mut self.engine,
                    &self.context,
                    &self.policy,
                    fresh,
                    registry,
                    None,
                )?,
            };
            let term = match pull {
                InputPull::Candidate(Some(term)) => term,
                InputPull::Candidate(None) => continue,
                InputPull::End => {
                    return Err(unsupported(format!(
                        "PBT {} exhausted its bounded candidate stream",
                        self.backend.source_name()
                    )));
                }
            };
            if !get_holes(&term)
                .map_err(|_| PreparationError::ResourceLimit)?
                .is_empty()
            {
                continue;
            }
            let check = CheckedCore::check(
                validation_ctx,
                &term,
                &self.ty,
                fresh,
                registry,
                CheckOptions {
                    timeout_ms: remaining_ms(deadline)?,
                    source_path: None,
                    strict_decidable: false,
                },
            );
            check_time(deadline)?;
            if check.accepted() && validator.valid(&term, registry, deadline)? {
                return Ok(term);
            }
        }
        Err(unsupported(format!(
            "PBT {} failed to produce a checked input within its bounded attempts",
            self.backend.source_name()
        )))
    }
}

/// Source _input_validator includes only runtime bindings needed by the
/// proposed input. Preserve the actual recursive declaration (including
/// mutual-group information) when replacing its body.
struct InputValidator<'a> {
    bindings: Vec<(&'a Name, &'a Term)>,
    dependencies: HashMap<Name, HashSet<Name>>,
    cache: HashMap<Term, bool>,
}
impl<'a> InputValidator<'a> {
    fn new(mut program: &'a Term) -> Result<Self> {
        let mut bindings = vec![];
        let mut dependencies = HashMap::new();
        loop {
            if bindings.len() >= MAX_DEFS {
                return Err(PreparationError::ResourceLimit);
            }
            match &*program.node {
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
                    bindings.push((var_name, program));
                    dependencies.insert(var_name.clone(), references(var_value)?);
                    program = body;
                }
                TermNode::Annotation { expr, .. } => program = expr,
                _ => break,
            }
        }
        Ok(Self {
            bindings,
            dependencies,
            cache: HashMap::new(),
        })
    }
    fn valid(
        &mut self,
        input: &Term,
        registry: &ConstructorRegistry,
        deadline: Instant,
    ) -> Result<bool> {
        if let Some(ok) = self.cache.get(input) {
            return Ok(*ok);
        }
        let mut needed = references(input)?;
        let mut pending = needed.iter().cloned().collect::<Vec<_>>();
        let mut work = 100_000usize;
        while let Some(name) = pending.pop() {
            work = work.checked_sub(1).ok_or(PreparationError::ResourceLimit)?;
            if let Some(dependencies) = self.dependencies.get(&name) {
                for dep in dependencies {
                    if needed.insert(dep.clone()) {
                        pending.push(dep.clone());
                    }
                }
            }
        }
        let mut program = Term::new(
            TermNode::Let {
                var_name: Name::new("__pbt_input", 0),
                var_value: input.clone(),
                body: term(CoreValue::Bool(true), &Type::builtin("Bool")),
                multiplicity: crate::multiplicity::Multiplicity::Omega,
            },
            default_location(),
        );
        for (name, binding) in self.bindings.iter().rev() {
            if !needed.contains(*name) {
                continue;
            }
            let mut node = (*binding.node).clone();
            match &mut node {
                TermNode::Rec { body, .. } | TermNode::Let { body, .. } => *body = program,
                _ => unreachable!("only top-level executable bindings collected"),
            }
            program = Term::new(node, binding.loc.clone());
        }
        check_time(deadline)?;
        let limit = deadline.min(Instant::now() + Duration::from_secs(5));
        let result = crate::runtime::Evaluator::new(registry).evaluate_until(&program, limit);
        check_time(deadline)?;
        let ok = matches!(
            result.as_deref(),
            Ok(crate::runtime::RuntimeValue::Bool(true))
        );
        // A timeout or fuel budget is not a proof of permanent invalidity.
        if !matches!(
            result,
            Err(crate::runtime::RuntimeError::Timeout | crate::runtime::RuntimeError::ResourceLimit)
        ) {
            self.cache.insert(input.clone(), ok);
        }
        Ok(ok)
    }
}

/// Standalone scalar sampler, through the same actual generator used by
/// property preparation. Retain the source stream for unconstrained types.
pub fn scalar_samples(
    ctx: &TypingContext,
    ty: &Type,
    seed: &BigInt,
    count: usize,
    registry: &ConstructorRegistry,
    fresh: &mut FreshCounter,
    timeout_ms: u32,
) -> Result<Vec<Term>> {
    if count > MAX_SAMPLES {
        return Err(PreparationError::ResourceLimit);
    }
    let deadline = Instant::now() + Duration::from_millis(timeout_ms.into());
    let generation_ctx = TypingContext::new(vec![]);
    let mut sampler = ScalarSampler::new(ty, seed, fresh)?;
    (0..count)
        .map(|_| sampler.sample(ctx, &generation_ctx, registry, fresh, deadline))
        .collect()
}

#[derive(Clone, Debug, Serialize, serde::Deserialize)]
pub struct PropertyCorpus {
    pub name: Name,
    pub args: Vec<(Name, Type)>,
    pub cases: Vec<Vec<Term>>,
    /// Actual specialised types at the input validation boundary.
    pub case_types: Vec<Vec<Type>>,
}
#[derive(Clone, Debug, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum PropertyPlan {
    Ready { corpora: Vec<PropertyCorpus> },
    Unsupported { reason: String },
    ResourceLimit,
    Timeout,
}
impl PropertyPlan {
    pub fn from_error(e: PreparationError) -> Self {
        match e {
            PreparationError::Unsupported { reason } => Self::Unsupported { reason },
            PreparationError::ResourceLimit => Self::ResourceLimit,
            PreparationError::Timeout => Self::Timeout,
        }
    }
    pub fn empty() -> Self {
        Self::Ready { corpora: vec![] }
    }
}
pub(crate) fn references(term: &Term) -> Result<HashSet<Name>> {
    let mut pending = vec![term];
    let mut refs = HashSet::new();
    let mut remaining = 100_000usize;
    while let Some(t) = pending.pop() {
        remaining = remaining
            .checked_sub(1)
            .ok_or(PreparationError::ResourceLimit)?;
        match &*t.node {
            TermNode::Var { name } => {
                refs.insert(name.clone());
            }
            TermNode::Application { fun, arg } => pending.extend([fun, arg]),
            TermNode::Let {
                var_value, body, ..
            }
            | TermNode::Rec {
                var_value, body, ..
            } => pending.extend([var_value, body]),
            TermNode::If {
                cond,
                then,
                otherwise,
            } => pending.extend([cond, then, otherwise]),
            TermNode::Abstraction { body, .. }
            | TermNode::TypeAbstraction { body, .. }
            | TermNode::RefinementAbstraction { body, .. }
            | TermNode::TypeApplication { body, .. } => pending.push(body),
            TermNode::Annotation { expr, .. } => pending.push(expr),
            TermNode::RefinementApplication { body, refinement } => {
                pending.extend([body, refinement])
            }
            _ => {}
        }
    }
    Ok(refs)
}
struct Definition<'a> {
    name: &'a Name,
    ty: &'a Type,
    value: &'a Term,
}
fn definitions(mut term: &Term) -> Result<Vec<Definition<'_>>> {
    let mut result = vec![];
    let mut steps = 0;
    loop {
        steps += 1;
        if steps > MAX_DEFS {
            return Err(PreparationError::ResourceLimit);
        }
        match &*term.node {
            TermNode::Rec {
                var_name,
                var_type,
                var_value,
                body,
                ..
            } => {
                result.push(Definition {
                    name: var_name,
                    ty: var_type,
                    value: var_value,
                });
                term = body;
            }
            TermNode::Let { body, .. } => term = body,
            TermNode::Annotation { expr, .. } => term = expr,
            _ => return Ok(result),
        }
    }
}
fn dependency_closure(
    name: &Name,
    by_name: &HashMap<Name, HashSet<Name>>,
) -> Result<HashSet<Name>> {
    let mut pending = vec![name.clone()];
    let mut seen = HashSet::new();
    let mut remaining = 100_000usize;
    while let Some(n) = pending.pop() {
        remaining = remaining
            .checked_sub(1)
            .ok_or(PreparationError::ResourceLimit)?;
        if seen.insert(n.clone())
            && let Some(refs) = by_name.get(&n)
        {
            pending.extend(refs.iter().filter(|n| !seen.contains(*n)).cloned());
        }
    }
    Ok(seen)
}
fn sample_count(samples: Option<&Literal>) -> Result<usize> {
    let n = match samples {
        None | Some(Literal::Bool(false)) => 100.into(),
        Some(Literal::Bool(true)) => 1.into(),
        Some(Literal::Int(n)) if n.0.sign() == Sign::NoSign => 100.into(),
        Some(Literal::Int(n)) => n.0.clone(),
        _ => return Err(unsupported("invalid property sample count")),
    };
    if n.sign() == Sign::Minus {
        return Err(unsupported("property has no input cases"));
    }
    let n = usize::try_from(n).map_err(|_| PreparationError::ResourceLimit)?;
    if n > MAX_SAMPLES {
        return Err(PreparationError::ResourceLimit);
    }
    Ok(n)
}
/// Select only actual properties reaching an open target, preserving source
/// text-based property metadata matching and exact dependency identities.
pub fn prepare(
    ctx: &TypingContext,
    program: &Term,
    metadata: &Metadata,
    registry: &ConstructorRegistry,
    fresh: &FreshCounter,
    timeout_ms: u32,
) -> PropertyPlan {
    prepare_with_backends(
        ctx,
        program,
        metadata,
        registry,
        fresh,
        timeout_ms,
        &[InputBackend::RandomSearch],
    )
}

pub fn prepare_with_backends(
    ctx: &TypingContext,
    program: &Term,
    metadata: &Metadata,
    registry: &ConstructorRegistry,
    fresh: &FreshCounter,
    timeout_ms: u32,
    backends: &[InputBackend],
) -> PropertyPlan {
    prepare_selected(
        ctx,
        program,
        metadata,
        registry,
        fresh,
        timeout_ms,
        backends,
        PropertyScope::OpenTargets,
    )
}

// Source run_properties checks every declared property, even when the
// completed program has no open targets. Source explicitly reports malformed
// (polymorphic or non-Bool) properties as skipped, not as tested successes.
enum PropertyScope<'a> {
    OpenTargets,
    Targets {
        selected: &'a HashSet<Name>,
        originally_open: &'a HashSet<Name>,
    },
    All {
        skipped: &'a mut Vec<Name>,
    },
}

/// Source property_corpora_for_targets: the owner set is independent of
/// the currently open holes in a partially filled mutual sketch. Exclude
/// all other originally open owners, even if they now hold concrete stubs.
pub struct TargetPropertyScope<'a> {
    pub selected: &'a HashSet<Name>,
    pub originally_open: &'a HashSet<Name>,
}
pub fn prepare_for_targets(
    ctx: &TypingContext,
    program: &Term,
    metadata: &Metadata,
    registry: &ConstructorRegistry,
    fresh: &FreshCounter,
    timeout_ms: u32,
    targets: TargetPropertyScope<'_>,
) -> PropertyPlan {
    prepare_selected(
        ctx,
        program,
        metadata,
        registry,
        fresh,
        timeout_ms,
        &[InputBackend::RandomSearch],
        PropertyScope::Targets {
            selected: targets.selected,
            originally_open: targets.originally_open,
        },
    )
}

// Source _top_level_values includes Let definitions as dependency
// intermediates even though only Rec definitions declare properties.
fn all_value_references(mut program: &Term) -> Result<HashMap<Name, HashSet<Name>>> {
    let mut values = HashMap::new();
    for _ in 0..MAX_DEFS {
        match &*program.node {
            TermNode::Rec {
                var_name,
                var_value,
                body,
                ..
            }
            | TermNode::Let {
                var_name,
                var_value,
                body,
                ..
            } => {
                values.insert(var_name.clone(), references(var_value)?);
                program = body;
            }
            TermNode::Annotation { expr, .. } => program = expr,
            _ => return Ok(values),
        }
    }
    Err(PreparationError::ResourceLimit)
}

pub(crate) fn prepare_all(
    ctx: &TypingContext,
    program: &Term,
    metadata: &Metadata,
    registry: &ConstructorRegistry,
    fresh: &FreshCounter,
    timeout_ms: u32,
) -> (PropertyPlan, Vec<Name>) {
    let mut skipped = vec![];
    let plan = prepare_selected(
        ctx,
        program,
        metadata,
        registry,
        fresh,
        timeout_ms,
        &[InputBackend::RandomSearch],
        PropertyScope::All {
            skipped: &mut skipped,
        },
    );
    (plan, skipped)
}

#[allow(clippy::too_many_arguments)]
fn prepare_selected(
    ctx: &TypingContext,
    program: &Term,
    metadata: &Metadata,
    registry: &ConstructorRegistry,
    fresh: &FreshCounter,
    timeout_ms: u32,
    backends: &[InputBackend],
    mut scope: PropertyScope<'_>,
) -> PropertyPlan {
    if backends.is_empty() {
        return PropertyPlan::from_error(unsupported("PBT input backend list is empty"));
    }
    if !metadata.functions.iter().any(|(_, m)| m.property.is_some()) {
        return PropertyPlan::empty();
    }
    let mut local_fresh = FreshCounter::default();
    local_fresh.advance_to(fresh.count());
    let deadline = Instant::now() + Duration::from_millis(timeout_ms.into());
    let r = (|| -> Result<Vec<PropertyCorpus>> {
        let defs = definitions(program)?;
        let mut targets = HashSet::new();
        let by_name = all_value_references(program)?;
        for d in &defs {
            check_time(deadline)?;
            if matches!(scope, PropertyScope::OpenTargets)
                && !get_holes(d.value)
                    .map_err(|_| PreparationError::ResourceLimit)?
                    .is_empty()
            {
                targets.insert(d.name.clone());
            }
        }
        let originally_open = match &scope {
            PropertyScope::Targets {
                selected,
                originally_open,
            } => {
                targets = (*selected).clone();
                (*originally_open).clone()
            }
            _ => targets.clone(),
        };
        let other_targets = originally_open
            .difference(&targets)
            .cloned()
            .collect::<HashSet<_>>();
        let config = metadata
            .functions
            .iter()
            .filter_map(|(n, m)| m.property.as_ref().map(|p| (n.pretty(), p)))
            .collect::<HashMap<_, _>>();
        let mut seen = HashSet::new();
        let mut impacted = vec![];
        for d in &defs {
            let Some(p) = config.get(d.name.pretty()) else {
                continue;
            };
            if !seen.insert(d.name.pretty()) {
                continue;
            }
            let deps = dependency_closure(d.name, &by_name)?;
            if !matches!(scope, PropertyScope::All { .. }) && deps.is_disjoint(&targets) {
                continue;
            }
            if matches!(
                &*d.ty.node,
                TypeNode::Polymorphism { .. } | TypeNode::RefinementPolymorphism { .. }
            ) {
                if let PropertyScope::All { skipped } = &mut scope {
                    skipped.push(d.name.clone());
                    continue;
                }
                return Err(unsupported(format!(
                    "Cannot check property {}: polymorphic properties are not yet supported",
                    d.name
                )));
            }
            let mut ty = d.ty;
            let mut args = vec![];
            while let TypeNode::Abstraction {
                var_name,
                var_type,
                result,
                ..
            } = &*ty.node
            {
                if args.len() >= 64 {
                    return Err(PreparationError::ResourceLimit);
                }
                args.push((var_name.clone(), var_type.clone()));
                ty = result;
            }
            if !ty.source_eq(&Type::builtin("Bool")) {
                if let PropertyScope::All { skipped } = &mut scope {
                    skipped.push(d.name.clone());
                    continue;
                }
                return Err(unsupported(format!(
                    "Cannot check property {}: return type must be Bool",
                    d.name
                )));
            }
            // The source checks malformed properties reaching this target
            // before excluding runnable cross-owner properties. Defer sample
            // counts for runnable properties until all malformed skips are
            // checked. Otherwise an irrelevant oversized corpus could mask
            // a real malformed property or trigger an unnecessary guard.
            if deps.is_disjoint(&other_targets) {
                impacted.push((d.name.clone(), args, p.samples.as_ref()));
            }
        }
        let mut unavailable = originally_open;
        loop {
            let added = by_name
                .iter()
                .filter(|(name, refs)| {
                    !unavailable.contains(*name) && !refs.is_disjoint(&unavailable)
                })
                .map(|(name, _)| name.clone())
                .collect::<Vec<_>>();
            if added.is_empty() {
                break;
            }
            unavailable.extend(added);
            check_time(deadline)?;
        }
        let values = defs
            .iter()
            .map(|d| (d.name.clone(), d.ty.clone()))
            .collect::<Vec<_>>();
        let adt_ctx = ctx.property_context(&unavailable, &values);
        let executable = adt_ctx
            .scope
            .entries()
            .iter()
            .filter(|b| matches!(b.data(), BinderData::Variable(_)))
            .map(|b| b.name().value())
            .collect::<HashSet<_>>();
        let logical_only = adt_ctx
            .scope
            .entries()
            .iter()
            .filter(|b| {
                matches!(b.data(), BinderData::Uninterpreted(_))
                    && !executable.contains(&b.name().value())
            })
            .map(|b| b.name().value())
            .collect::<Vec<_>>();
        let mut validator = InputValidator::new(program)?;
        let mut corpora = vec![];
        type Cases = (Vec<Vec<Term>>, Vec<Vec<Type>>);
        let mut cached: Vec<(Vec<Type>, usize, Cases)> = vec![];
        let mut cells = 0usize;
        for (name, args, count) in impacted {
            let count = sample_count(count)?;
            cells = cells
                .checked_add(
                    count
                        .checked_mul(args.len().max(1))
                        .ok_or(PreparationError::ResourceLimit)?,
                )
                .ok_or(PreparationError::ResourceLimit)?;
            if cells > MAX_INPUTS {
                return Err(PreparationError::ResourceLimit);
            }
            let types = args.iter().map(|(_, ty)| ty.clone()).collect::<Vec<_>>();
            let all_scalar = backends == [InputBackend::RandomSearch]
                && types.iter().all(|ty| scalar_domain(&ty.base()).is_ok());
            let policy = SkipPolicy {
                target: name.clone(),
                recursion: metadata
                    .get(&name)
                    .and_then(|m| m.recursion)
                    .unwrap_or(false),
                unavailable: logical_only.clone(),
            };
            let (cases, case_types) = if all_scalar
                && let Some((_, _, cases)) =
                    cached.iter().find(|(t, c, _)| t == &types && *c == count)
            {
                cases.clone()
            } else {
                let generation_ctx = TypingContext::new(vec![]);
                // Per-property sampler reuse keyed by original argument
                // position and exact specialised type. Generate left-to-right
                // so later constraints refer to actual earlier literals.
                let mut samplers: HashMap<(usize, Type), InputSampler> = HashMap::new();
                let mut stream_samplers: HashMap<(usize, Type, InputBackend), StreamSampler> =
                    HashMap::new();
                let mut cases = Vec::with_capacity(count);
                let mut case_types = Vec::with_capacity(count);
                for trial in 0..count {
                    let backend = backends[trial % backends.len()];
                    let mut case = Vec::with_capacity(args.len());
                    let mut specialised = Vec::with_capacity(args.len());
                    for (idx, (_, original)) in args.iter().enumerate() {
                        check_time(deadline)?;
                        let mut ty = original.clone();
                        for ((prev, _), value) in args.iter().zip(&case) {
                            ty = substitution_in_type(&ty, value, prev, &mut local_fresh, registry)
                                .map_err(|e| match e {
                                    TypingError::ResourceLimit => PreparationError::ResourceLimit,
                                    _ => unsupported(format!(
                                        "property dependency substitution failed: {e:?}"
                                    )),
                                })?;
                        }
                        let key = (idx, ty.clone());
                        let sampler =
                            match samplers.entry(key.clone()) {
                                std::collections::hash_map::Entry::Occupied(e) => e.into_mut(),
                                std::collections::hash_map::Entry::Vacant(e) => {
                                    let seed = BigInt::from(idx * 7919);
                                    if scalar_domain(&ty.base()).is_ok() {
                                        e.insert(InputSampler::Scalar(Box::new(
                                            ScalarSampler::new(&ty, &seed, &mut local_fresh)?,
                                        )))
                                    } else {
                                        e.insert(InputSampler::Adt(Box::new(AdtSampler::new(
                                            &adt_ctx,
                                            &ty,
                                            &seed,
                                            &policy,
                                            &mut local_fresh,
                                            registry,
                                        )?)))
                                    }
                                }
                            };
                        let term = match backend {
                            InputBackend::RandomSearch => match sampler {
                                InputSampler::Scalar(sampler) => sampler.sample(
                                    &adt_ctx,
                                    &generation_ctx,
                                    registry,
                                    &mut local_fresh,
                                    deadline,
                                )?,
                                InputSampler::Adt(sampler) => sampler.sample(
                                    &adt_ctx,
                                    &mut validator,
                                    registry,
                                    &mut local_fresh,
                                    deadline,
                                )?,
                            },
                            backend => {
                                let sampler = match stream_samplers.entry((key.0, key.1, backend)) {
                                    std::collections::hash_map::Entry::Occupied(e) => e.into_mut(),
                                    std::collections::hash_map::Entry::Vacant(e) => {
                                        let ctx = if scalar_domain(&ty.base()).is_ok() {
                                            &generation_ctx
                                        } else {
                                            &adt_ctx
                                        };
                                        e.insert(StreamSampler::new(
                                            ctx,
                                            &ty,
                                            &BigInt::from(idx * 7919),
                                            &policy,
                                            &mut local_fresh,
                                            registry,
                                            deadline,
                                            backend,
                                        )?)
                                    }
                                };
                                sampler.sample(
                                    &adt_ctx,
                                    &mut validator,
                                    registry,
                                    &mut local_fresh,
                                    deadline,
                                )?
                            }
                        };
                        case.push(term);
                        specialised.push(ty);
                    }
                    cases.push(case);
                    case_types.push(specialised);
                }
                if cases.is_empty() {
                    return Err(unsupported(format!(
                        "Cannot check property {name}: no input cases could be generated"
                    )));
                }
                if all_scalar {
                    cached.push((types, count, (cases.clone(), case_types.clone())));
                }
                (cases, case_types)
            };
            corpora.push(PropertyCorpus {
                name,
                args,
                cases,
                case_types,
            });
        }
        check_time(deadline)?;
        Ok(corpora)
    })();
    match r {
        Ok(corpora) => PropertyPlan::Ready { corpora },
        Err(e) => PropertyPlan::from_error(e),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn member_selection_walks_let_alias_and_excludes_filled_sibling() {
        use crate::{ast::DecimalInt, decorators::Property, multiplicity::Multiplicity};
        let f = Name::new("f", 801);
        let sibling = Name::new("g", 802);
        let alias = Name::new("alias", 803);
        let direct = Name::new("direct", 804);
        let cross = Name::new("cross", 805);
        let int = Type::builtin("Int");
        let boolean = Type::builtin("Bool");
        let variable = |n: &Name| Term::new(TermNode::Var { name: n.clone() }, default_location());
        let value = term(CoreValue::Int(DecimalInt(0.into())), &int);
        let rec = |n: &Name, ty: Type, v: Term, body: Term| {
            Term::new(
                TermNode::Rec {
                    var_name: n.clone(),
                    var_type: ty,
                    var_value: v,
                    body,
                    multiplicity: Multiplicity::Omega,
                    decreasing_by: vec![],
                    mutual_group_id: None,
                    companions: vec![],
                },
                default_location(),
            )
        };
        let let_in = |name: &Name, val: Term, body: Term| {
            Term::new(
                TermNode::Let {
                    var_name: name.clone(),
                    var_value: val,
                    body,
                    multiplicity: Multiplicity::Omega,
                },
                default_location(),
            )
        };
        let pvalue = Term::new(
            TermNode::If {
                cond: variable(&alias),
                then: variable(&f),
                otherwise: variable(&sibling),
            },
            default_location(),
        );
        // These are dependency inventory fixtures, not a typed runtime query.
        let program = rec(
            &f,
            int.clone(),
            value.clone(),
            rec(
                &sibling,
                int,
                value.clone(),
                let_in(
                    &alias,
                    variable(&f),
                    rec(
                        &direct,
                        boolean.clone(),
                        variable(&alias),
                        rec(&cross, boolean, pvalue, value),
                    ),
                ),
            ),
        );
        let mut metadata = Metadata::default();
        for n in [&direct, &cross] {
            metadata.entry(n).property = Some(Property {
                samples: Some(Literal::Int(DecimalInt(2.into()))),
            });
        }
        let targets = HashSet::from([f.clone()]);
        let originally_open = HashSet::from([f, sibling]);
        let reg = ConstructorRegistry::default();
        let PropertyPlan::Ready { corpora } = prepare_for_targets(
            &TypingContext::new(vec![]),
            &program,
            &metadata,
            &reg,
            &FreshCounter::default(),
            1000,
            TargetPropertyScope {
                selected: &targets,
                originally_open: &originally_open,
            },
        ) else {
            panic!("expected explicit member plan")
        };
        assert_eq!(corpora.len(), 1);
        assert_eq!(corpora[0].name, direct);
        assert_eq!(corpora[0].cases.len(), 2);
    }

    #[test]
    fn input_validation_checks_dependency_slice_not_unrelated_sketch() {
        let reg = ConstructorRegistry::default();
        let integer = Type::builtin("Int");
        let value = |n: i64| term(CoreValue::Int(crate::ast::DecimalInt(n.into())), &integer);
        let var = |text, id| {
            Term::new(
                TermNode::Var {
                    name: Name::new(text, id),
                },
                default_location(),
            )
        };
        let application =
            |fun, arg| Term::new(TermNode::Application { fun, arg }, default_location());
        let let_in = |text, id, var_value, body| {
            Term::new(
                TermNode::Let {
                    var_name: Name::new(text, id),
                    var_value,
                    body,
                    multiplicity: crate::multiplicity::Multiplicity::Omega,
                },
                default_location(),
            )
        };
        let hole = Term::new(
            TermNode::Hole {
                name: Name::new("unfinished", 901),
            },
            default_location(),
        );
        let division = application(application(var("/", 0), value(1)), value(0));
        let program = let_in(
            "ok",
            902,
            value(7),
            let_in(
                "alias",
                903,
                var("ok", 902),
                let_in("bad", 904, division, let_in("open", 905, hole, value(0))),
            ),
        );
        let mut validator = InputValidator::new(&program).unwrap();
        let deadline = Instant::now() + Duration::from_secs(2);
        // Actual native execution of the slice; unrelated invalid and
        // open declarations must not enter the accepted input program.
        assert!(validator.valid(&var("alias", 903), &reg, deadline).unwrap());
        assert!(!validator.valid(&var("bad", 904), &reg, deadline).unwrap());
        assert!(!validator.valid(&var("open", 905), &reg, deadline).unwrap());
        assert!(
            !validator
                .valid(&var("missing", 906), &reg, deadline)
                .unwrap()
        );
    }

    #[test]
    fn property_scope_excludes_only_unavailable_executable_bindings() {
        use crate::bindings::Binder;
        use crate::bindings::SharedName;
        let x = Name::new("x", 910);
        let y = Name::new("y", 911);
        let ctx = TypingContext::new(vec![
            Binder::new(
                SharedName::new(x.clone()),
                BinderData::Variable(Type::builtin("Int")),
            ),
            Binder::new(
                SharedName::new(x.clone()),
                BinderData::Uninterpreted(Type::builtin("Int")),
            ),
        ]);
        let filtered = ctx.property_context(
            &HashSet::from([x.clone()]),
            &[
                (x.clone(), Type::builtin("Int")),
                (y.clone(), Type::builtin("Bool")),
            ],
        );
        let entries = filtered.scope.entries();
        assert!(
            !entries
                .iter()
                .any(|b| b.name().value() == x && matches!(b.data(), BinderData::Variable(_)))
        );
        assert!(
            entries
                .iter()
                .any(|b| b.name().value() == x && matches!(b.data(), BinderData::Uninterpreted(_)))
        );
        assert!(
            entries
                .iter()
                .any(|b| b.name().value() == y && matches!(b.data(), BinderData::Variable(_)))
        );
    }

    #[test]
    fn exact_python_choice_stream_and_negative_seed() {
        let mut a = PythonRandom::new(&0.into()).unwrap();
        let domain: Vec<_> = (-2..=10).collect();
        let values = (0..10)
            .map(|_| {
                a.randbelow(1).unwrap();
                domain[a.randbelow(13).unwrap()]
            })
            .collect::<Vec<_>>();
        assert_eq!(values, vec![10, -2, 6, 4, 5, 7, 6, 2, 10, 7]);
        let mut a = PythonRandom::new(&(-7919).into()).unwrap();
        let mut b = PythonRandom::new(&7919.into()).unwrap();
        for _ in 0..1000 {
            assert_eq!(a.next(), b.next());
        }
    }
}
