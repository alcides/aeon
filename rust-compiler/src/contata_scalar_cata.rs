//! Native scalar fragment of Contata's actual CATA denotation and search.
//! Every candidate sees the complete ground specification, but each member
//! is selected independently under an existential model. This is NOT a
//! whole-program acceptance proof or the public Contata adapter.
use crate::contata_version_space::{
    Body, BodyNode, DslType, MemberSig, ScalarInput, SpaceError, SpaceOptions, VersionSpace,
    scalar_observation_inputs,
};
use num_bigint::BigInt;
use serde::Serialize;
use std::{
    collections::HashMap,
    str::FromStr,
    time::{Duration, Instant},
};
use z3::{
    FuncDecl, Params, SatResult, Solver, Sort,
    ast::{Ast, Bool, Dynamic, Int},
};

const MAX_EXAMPLES: usize = 4096;
const MAX_TRIALS: usize = 100_000;
const MAX_ASSERTIONS: usize = 3_000_000;

#[derive(Clone, Copy, Debug, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum CataError {
    UnsupportedSignature,
    InvalidMembers,
    InvalidExamples,
    UnsupportedShape,
    SortError,
    ResourceLimit,
    Timeout,
    SolverUnknown,
    SolverConfiguration,
}
impl From<SpaceError> for CataError {
    fn from(value: SpaceError) -> Self {
        match value {
            SpaceError::UnsupportedSignature => Self::UnsupportedSignature,
            SpaceError::InvalidMembers => Self::InvalidMembers,
            SpaceError::ResourceLimit => Self::ResourceLimit,
            SpaceError::Timeout => Self::Timeout,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Example {
    pub member: String,
    pub arg: ScalarInput,
    pub out: ScalarInput,
}
#[derive(Clone, Debug)]
pub struct CataResult {
    /// Source member order (not a hash iteration or a topological sort).
    pub bodies: Vec<(String, Body)>,
}
struct Signature {
    arg: DslType,
    decl: FuncDecl,
}
pub struct Denoter {
    ufs: HashMap<String, Signature>,
}

fn sort(ty: DslType) -> Result<Sort, CataError> {
    match ty {
        DslType::Int => Ok(Sort::int()),
        DslType::Bool => Ok(Sort::bool()),
        DslType::List => Err(CataError::UnsupportedSignature),
    }
}
fn int(n: &BigInt) -> Result<Int, CataError> {
    Int::from_str(&n.to_string()).map_err(|_| CataError::ResourceLimit)
}
fn value(v: &ScalarInput) -> Result<Dynamic, CataError> {
    match v {
        ScalarInput::Int(n) if n.bits() <= 16_384 => Ok(int(n)?.into()),
        ScalarInput::Int(_) => Err(CataError::ResourceLimit),
        ScalarInput::Bool(b) => Ok(Bool::from_bool(*b).into()),
    }
}
// Z3Py IntSort.cast(BoolRef) is If(bool, 1, 0). BoolSort.cast(IntRef)
// is a sort error, not a nonzero test.
fn as_arithmetic(v: &Dynamic) -> Result<Int, CataError> {
    if let Some(i) = v.as_int() {
        Ok(i)
    } else if let Some(b) = v.as_bool() {
        Ok(b.ite(&Int::from_i64(1), &Int::from_i64(0)))
    } else {
        Err(CataError::SortError)
    }
}
fn align(a: Dynamic, b: Dynamic) -> Result<(Dynamic, Dynamic), CataError> {
    if (a.as_bool().is_some() && b.as_bool().is_some())
        || (a.as_int().is_some() && b.as_int().is_some())
    {
        Ok((a, b))
    } else {
        Ok((as_arithmetic(&a)?.into(), as_arithmetic(&b)?.into()))
    }
}
fn equal(a: Dynamic, b: Dynamic) -> Result<Bool, CataError> {
    let (a, b) = align(a, b)?;
    Ok(a.eq(&b))
}

impl Denoter {
    pub fn new(members: &[MemberSig]) -> Result<Self, CataError> {
        if members.is_empty() || members.len() > 32 {
            return Err(if members.is_empty() {
                CataError::InvalidMembers
            } else {
                CataError::ResourceLimit
            });
        }
        let mut ufs = HashMap::new();
        for m in members {
            // Names colliding with generated builtins/atoms or duplicate
            // declarations need identity-aware adapter binding, not silently
            // interpreting one declaration as another.
            if m.name.is_empty()
                || m.name.trim() != m.name
                || m.name.contains('\0')
                || matches!(
                    m.name.as_str(),
                    "x" | "nil"
                        | "head"
                        | "tail"
                        | "isEmpty"
                        | "cons"
                        | "append"
                        | "+"
                        | "-"
                        | "=="
                        | "<"
                        | "<="
                        | ">"
                        | ">="
                )
                || ufs.contains_key(&m.name)
            {
                return Err(CataError::InvalidMembers);
            }
            let domain = sort(m.arg_type)?;
            let range = sort(m.ret_type)?;
            ufs.insert(
                m.name.clone(),
                Signature {
                    arg: m.arg_type,
                    decl: FuncDecl::new(m.name.as_str(), &[&domain], &range),
                },
            );
        }
        Ok(Self { ufs })
    }
    fn app(&self, name: &str, arg: Dynamic) -> Result<Dynamic, CataError> {
        let sig = self.ufs.get(name).ok_or(CataError::InvalidExamples)?;
        let arg: Dynamic = match sig.arg {
            DslType::Int => as_arithmetic(&arg)?.into(),
            DslType::Bool => arg.as_bool().ok_or(CataError::SortError)?.into(),
            DslType::List => return Err(CataError::UnsupportedSignature),
        };
        Ok(sig.decl.apply(&[&arg as &dyn Ast]))
    }

    pub fn denote(&self, body: &Body, input: &ScalarInput) -> Result<Dynamic, CataError> {
        match body.node() {
            BodyNode::Int(n) => Ok(int(n)?.into()),
            BodyNode::Bool(b) => Ok(Bool::from_bool(*b).into()),
            BodyNode::Var(name) if name == "x" => value(input),
            // A standalone List constant is intentionally outside this
            // scalar expression fragment. nil itself is still interpreted
            // structurally in isEmpty/head/tail.
            BodyNode::Var(_) => Err(CataError::UnsupportedShape),
            BodyNode::If(c, t, e) => {
                match c.concrete_bool(input) {
                    Some(true) => return self.denote(t, input),
                    Some(false) => return self.denote(e, input),
                    None => {}
                }
                // Evaluate both branches before the symbolic Z3 If cast;
                // ValueError from an invalid recursive branch skips a body.
                let guard = self.denote(c, input)?;
                let a = self.denote(t, input)?;
                let b = self.denote(e, input)?;
                let guard = guard.as_bool().ok_or(CataError::SortError)?;
                let (a, b) = align(a, b)?;
                Ok(guard.ite(&a, &b))
            }
            BodyNode::App(n, a) if n == "isEmpty" && a.len() == 1 => {
                if matches!(a[0].node(), BodyNode::Var(n) if n == "nil") {
                    Ok(Bool::from_bool(true).into())
                } else {
                    Err(CataError::UnsupportedShape)
                }
            }
            BodyNode::App(n, a) if a.len() == 1 && (n == "head" || n == "tail") => {
                // In the scalar version space no nonempty concrete List can
                // arise, so both destructors reject nil/nonconcrete inputs.
                Err(CataError::UnsupportedShape)
            }
            BodyNode::App(n, a) if a.len() == 1 && self.ufs.contains_key(n) => {
                let smaller = a[0]
                    .concrete_int(input)
                    .ok_or(CataError::UnsupportedShape)?;
                let current = match input {
                    ScalarInput::Int(i) => i.clone(),
                    ScalarInput::Bool(b) => BigInt::from(u8::from(*b)),
                };
                if smaller < BigInt::from(0) || smaller >= current {
                    return Err(CataError::UnsupportedShape);
                }
                // A direct Bool x could retain Bool in source _concrete_int,
                // but x cannot be strictly smaller than itself. All other
                // concrete successful arguments here are actual Int values.
                self.app(n, int(&smaller)?.into())
            }
            BodyNode::App(n, a) if a.len() == 2 => {
                let l = self.denote(&a[0], input)?;
                let r = self.denote(&a[1], input)?;
                if n == "==" {
                    return Ok(equal(l, r)?.into());
                }
                let lb = l.as_bool().is_some();
                let rb = r.as_bool().is_some();
                // Z3Py supports Bool+Bool via numeric Ifs, but not Bool-Bool
                // or ordering two BoolRefs. Mixed Bool/Int is numeric.
                if lb && rb && n != "+" {
                    return Err(CataError::SortError);
                }
                let l = as_arithmetic(&l)?;
                let r = as_arithmetic(&r)?;
                Ok(match n.as_str() {
                    "+" => Int::add(&[&l, &r]).into(),
                    "-" => Int::sub(&[&l, &r]).into(),
                    "<" if lb => r.gt(&l).into(),
                    "<=" if lb => r.ge(&l).into(),
                    ">" if lb => r.lt(&l).into(),
                    ">=" if lb => r.le(&l).into(),
                    "<" => l.lt(&r).into(),
                    "<=" => l.le(&r).into(),
                    ">" => l.gt(&r).into(),
                    ">=" => l.ge(&r).into(),
                    _ => return Err(CataError::UnsupportedShape),
                })
            }
            _ => Err(CataError::UnsupportedShape),
        }
    }
    fn fact(&self, example: &Example) -> Result<Bool, CataError> {
        equal(
            self.app(&example.member, value(&example.arg)?)?,
            value(&example.out)?,
        )
    }
}
fn remaining(deadline: Instant) -> Result<Duration, CataError> {
    let time = deadline.saturating_duration_since(Instant::now());
    if time.is_zero() {
        Err(CataError::Timeout)
    } else {
        Ok(time)
    }
}

/// Search the actual native candidate stream independently for each member.
/// Only unsupported shapes are skipped, as source ValueError is. A sort
/// problem, timeout, unknown or resource bound is never reported as a
/// successful synthesis or a proven exhausted search.
pub fn synthesize_group(
    members: &[MemberSig],
    examples: &[Example],
    max_size: usize,
    merge_observations: bool,
    timeout: Duration,
    mut accept_candidate: impl FnMut(&str, &Body) -> bool,
    mut on_candidate: impl FnMut(&str, &Body),
) -> Result<Option<CataResult>, CataError> {
    if examples.len() > MAX_EXAMPLES || max_size > 4 {
        return Err(CataError::ResourceLimit);
    }
    let deadline = Instant::now()
        .checked_add(timeout)
        .ok_or(CataError::ResourceLimit)?;
    remaining(deadline)?;
    let denoter = Denoter::new(members)?;
    let spec = examples
        .iter()
        .map(|e| denoter.fact(e))
        .collect::<Result<Vec<_>, _>>()?;
    let inputs =
        scalar_observation_inputs(&examples.iter().map(|e| e.arg.clone()).collect::<Vec<_>>());
    let mut bodies = vec![];
    let mut trials = 0usize;
    let mut assertions = 0usize;
    for member in members {
        let mexs: Vec<_> = examples
            .iter()
            .filter(|e| e.member == member.name)
            .collect();
        let mut space = VersionSpace::new(
            members.to_vec(),
            member.ret_type,
            inputs.clone(),
            SpaceOptions {
                max_size,
                merge_observations,
                ..Default::default()
            },
            remaining(deadline)?,
        )?;
        let mut chosen = None;
        while let Some(body) = space.next_body()? {
            remaining(deadline)?;
            trials += 1;
            if trials > MAX_TRIALS {
                return Err(CataError::ResourceLimit);
            }
            if mexs.is_empty() {
                continue;
            }
            assertions = assertions.saturating_add(spec.len() + mexs.len());
            if assertions > MAX_ASSERTIONS {
                return Err(CataError::ResourceLimit);
            }
            let solver = Solver::new();
            for s in &spec {
                solver.assert(s);
            }
            let mut unsupported = false;
            for e in &mexs {
                remaining(deadline)?;
                match denoter.denote(&body, &e.arg) {
                    Ok(ast) => solver.assert(equal(ast, value(&e.out)?)?),
                    Err(CataError::UnsupportedShape) => {
                        unsupported = true;
                        break;
                    }
                    Err(e) => return Err(e),
                }
            }
            if unsupported {
                continue;
            }
            let mut p = Params::new();
            p.set_u32(
                "timeout",
                remaining(deadline)?.as_millis().clamp(1, u32::MAX.into()) as u32,
            );
            solver
                .set_params(&p)
                .map_err(|_| CataError::SolverConfiguration)?;
            let result = solver.check();
            remaining(deadline)?;
            match result {
                SatResult::Unsat => {}
                SatResult::Unknown => return Err(CataError::SolverUnknown),
                SatResult::Sat => {
                    if accept_candidate(&member.name, &body) {
                        on_candidate(&member.name, &body);
                        remaining(deadline)?;
                        chosen = Some(body);
                        break;
                    }
                }
            }
        }
        remaining(deadline)?;
        let Some(body) = chosen else { return Ok(None) };
        bodies.push((member.name.clone(), body));
    }
    Ok(Some(CataResult { bodies }))
}

#[cfg(test)]
mod tests {
    use super::*;
    fn member(name: &str, a: DslType, b: DslType) -> MemberSig {
        MemberSig {
            name: name.into(),
            arg_type: a,
            ret_type: b,
        }
    }
    fn example(name: &str, a: i64, v: i64) -> Example {
        Example {
            member: name.into(),
            arg: ScalarInput::Int(a.into()),
            out: ScalarInput::Int(v.into()),
        }
    }

    #[test]
    fn cata_callback_rejection_and_order() {
        let members = [
            member("f", DslType::Int, DslType::Int),
            member("g", DslType::Int, DslType::Int),
        ];
        let examples = [example("f", 0, 0), example("g", 0, 0)];
        let mut counts = HashMap::new();
        let mut callbacks = vec![];
        let r = synthesize_group(
            &members,
            &examples,
            0,
            true,
            Duration::from_secs(3),
            |n, b| {
                callbacks.push((n.to_owned(), b.syntax().to_owned()));
                let c = counts.entry(n.to_owned()).or_insert(0);
                *c += 1;
                *c > 1
            },
            |_, _| {},
        )
        .unwrap()
        .unwrap();
        assert_eq!(
            callbacks,
            vec![
                ("f".into(), "x".into()),
                ("f".into(), "0".into()),
                ("g".into(), "x".into()),
                ("g".into(), "0".into())
            ]
        );
        assert_eq!(
            r.bodies
                .iter()
                .map(|(n, b)| (n.as_str(), b.syntax()))
                .collect::<Vec<_>>(),
            vec![("f", "0"), ("g", "0")]
        );
    }

    #[test]
    fn contradictory_sibling_prevents_first_member_acceptance() {
        let members = [
            member("f", DslType::Int, DslType::Int),
            member("g", DslType::Int, DslType::Int),
        ];
        let examples = [example("f", 0, 0), example("g", 0, 0), example("g", 0, 1)];
        let r = synthesize_group(
            &members,
            &examples,
            0,
            true,
            Duration::from_secs(3),
            |_, _| panic!("contradiction accepted"),
            |_, _| panic!("contradiction emitted"),
        )
        .unwrap();
        assert!(r.is_none());
    }

    #[test]
    fn native_guards_are_not_exhaustion() {
        let members = [member("f", DslType::Int, DslType::Int)];
        let examples = [example("f", 0, 0)];
        let r = synthesize_group(
            &members,
            &examples,
            4,
            true,
            Duration::ZERO,
            |_, _| panic!("timeout accepted"),
            |_, _| panic!("timeout emitted"),
        );
        assert_eq!(r.unwrap_err(), CataError::Timeout);
        let r = synthesize_group(
            &members,
            &examples,
            5,
            true,
            Duration::from_secs(1),
            |_, _| true,
            |_, _| {},
        );
        assert_eq!(r.unwrap_err(), CataError::ResourceLimit);
        let r = Denoter::new(&[member("head", DslType::Int, DslType::Int)]);
        assert!(matches!(r, Err(CataError::InvalidMembers)));
    }
}
