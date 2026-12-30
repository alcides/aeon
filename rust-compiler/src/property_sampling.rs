//! Deterministic property corpus preparation for the source's minimal
//! unrefined scalar grammar. Do not silently substitute arbitrary samples
//! for dependent, refined, ADT, or alternative-backend generation.
use crate::{
    ast::{CoreValue, DecimalInt, Literal, Term, TermNode, Type, TypeNode, default_location},
    core_typing::TypingContext,
    decorators::Metadata,
    inductives::ConstructorRegistry,
    name::{FreshCounter, Name},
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
struct PythonRandom {
    state: [u32; 624],
    index: usize,
}
impl PythonRandom {
    fn new(seed: &BigInt) -> Result<Self> {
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
    fn randbelow(&mut self, n: u32) -> Result<usize> {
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
}
fn domain(ty: &Type) -> Result<Vec<CoreValue>> {
    if ty.source_eq(&Type::builtin("Int")) {
        Ok((-2..=10)
            .map(|v| CoreValue::Int(DecimalInt(v.into())))
            .collect())
    } else if ty.source_eq(&Type::builtin("Bool")) {
        Ok(vec![CoreValue::Bool(true), CoreValue::Bool(false)])
    } else if ty.source_eq(&Type::builtin("Float")) {
        Ok([-1.0f64, -0.5, 0.0, 0.5, 1.0, 2.0]
            .into_iter()
            .map(|v| CoreValue::Float(v.to_bits()))
            .collect())
    } else if ty.source_eq(&Type::builtin("String")) {
        Ok(["", "a", "b", "hello", " "]
            .into_iter()
            .map(|v| CoreValue::String(v.into()))
            .collect())
    } else {
        Err(unsupported(
            "refined, dependent or non-scalar property input grammar is not ported",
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

/// The source's minimal-context random walk starts with one leaf. For
/// unrefined scalars SMT literal completion returns no models, and the
/// actual closed backward terminals are the list above. The first
/// choice of the singleton hole still consumes RNG bits; the second
/// choice selects a terminal. No fake generator or source subprocess.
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
    sample_until(ctx, ty, seed, count, registry, fresh, deadline)
}
fn sample_until(
    ctx: &TypingContext,
    ty: &Type,
    seed: &BigInt,
    count: usize,
    registry: &ConstructorRegistry,
    fresh: &mut FreshCounter,
    deadline: Instant,
) -> Result<Vec<Term>> {
    let candidates = domain(ty)?;
    let mut random = PythonRandom::new(seed)?;
    let mut verified = HashSet::new();
    let mut samples = vec![];
    for _ in 0..count {
        let mut accepted = None;
        for _ in 0..64 {
            check_time(deadline)?;
            random.randbelow(1)?;
            let index = random.randbelow(candidates.len() as u32)?;
            let input = term(candidates[index].clone(), ty);
            if !verified.contains(&index) {
                let available = deadline
                    .saturating_duration_since(Instant::now())
                    .as_millis()
                    .clamp(1, u32::MAX as u128) as u32;
                // TypeSampler checks the complete proposal. These terms are
                // closed literal values, so no open target can enter their
                // runtime input-validator dependency closure.
                let check = CheckedCore::check(
                    ctx,
                    &input,
                    ty,
                    fresh,
                    registry,
                    CheckOptions {
                        timeout_ms: available,
                        source_path: None,
                        strict_decidable: false,
                    },
                );
                if !check.accepted() {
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
                verified.insert(index);
            }
            accepted = Some(input);
            break;
        }
        samples.push(
            accepted.ok_or_else(|| {
                unsupported("property input sampler exhausted 64 checked attempts")
            })?,
        );
    }
    Ok(samples)
}

#[derive(Clone, Debug, Serialize)]
pub struct PropertyCorpus {
    pub name: Name,
    pub args: Vec<(Name, Type)>,
    pub cases: Vec<Vec<Term>>,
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
fn references(term: &Term) -> Result<HashSet<Name>> {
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
    if !metadata.functions.iter().any(|(_, m)| m.property.is_some()) {
        return PropertyPlan::empty();
    }
    let mut local_fresh = FreshCounter::default();
    local_fresh.advance_to(fresh.count());
    let deadline = Instant::now() + Duration::from_millis(timeout_ms.into());
    let r = (|| -> Result<Vec<PropertyCorpus>> {
        let defs = definitions(program)?;
        let mut targets = HashSet::new();
        let mut by_name = HashMap::new();
        for d in &defs {
            check_time(deadline)?;
            if !get_holes(d.value)
                .map_err(|_| PreparationError::ResourceLimit)?
                .is_empty()
            {
                targets.insert(d.name.clone());
            }
            by_name.insert(d.name.clone(), references(d.value)?);
        }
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
            if dependency_closure(d.name, &by_name)?.is_disjoint(&targets) {
                continue;
            }
            if matches!(
                &*d.ty.node,
                TypeNode::Polymorphism { .. } | TypeNode::RefinementPolymorphism { .. }
            ) {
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
                return Err(unsupported(format!(
                    "Cannot check property {}: return type must be Bool",
                    d.name
                )));
            }
            impacted.push((d.name.clone(), args, sample_count(p.samples.as_ref())?));
        }
        let mut corpora = vec![];
        let mut cached: Vec<(Vec<Type>, usize, Vec<Vec<Term>>)> = vec![];
        let mut cells = 0usize;
        for (name, args, count) in impacted {
            // Fixed corpus only contains closed scalar literals: no
            // unavailable target/helper can enter the input context.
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
            let cases = if let Some((_, _, cases)) =
                cached.iter().find(|(t, c, _)| t == &types && *c == count)
            {
                cases.clone()
            } else {
                let mut cases = vec![vec![]; count];
                for (idx, ty) in types.iter().enumerate() {
                    let samples = sample_until(
                        ctx,
                        ty,
                        &BigInt::from(idx * 7919),
                        count,
                        registry,
                        &mut local_fresh,
                        deadline,
                    )?;
                    for (case, sample) in cases.iter_mut().zip(samples) {
                        case.push(sample);
                    }
                }
                if cases.is_empty() {
                    return Err(unsupported(format!(
                        "Cannot check property {name}: no input cases could be generated"
                    )));
                }
                cached.push((types, count, cases.clone()));
                cases
            };
            corpora.push(PropertyCorpus { name, args, cases });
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
