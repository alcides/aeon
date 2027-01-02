//! Owner-local executable PBE probe. Build the actual lexical prefix once,
//! then evaluate open terms with exact parameter identities, as in the source
//! entrypoint's _pbe_probe. Values never stand in for proof judgments.
use super::{Env, Evaluator, RuntimeError, RuntimeValue, Value, literal, val};
use crate::{
    ast::{Literal, Term, TermNode, default_location},
    decorators::GroundValue,
    inductives::ConstructorRegistry,
    name::Name,
};
use serde::Serialize;
use std::{
    rc::{Rc, Weak},
    time::Instant,
};

#[derive(Debug, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum ProbeError {
    Error { category: String, reason: String },
    Timeout,
    ResourceLimit,
    Unsupported { reason: String },
}
type Result<T> = std::result::Result<T, ProbeError>;
impl From<RuntimeError> for ProbeError {
    fn from(e: RuntimeError) -> Self {
        match e {
            RuntimeError::Timeout => Self::Timeout,
            RuntimeError::ResourceLimit => Self::ResourceLimit,
            RuntimeError::UnsupportedNative(reason) => Self::Unsupported { reason },
            e => Self::Error {
                category: e.category().into(),
                reason: format!("{e:?}"),
            },
        }
    }
}
fn unsupported(reason: impl Into<String>) -> ProbeError {
    ProbeError::Unsupported {
        reason: reason.into(),
    }
}

// Keep Constructive tuples and scalar identity, not legacy flattened Lists.
// Legacy flattened lists cannot be presumed to be executable ADT values.
fn input(
    value: &GroundValue,
    registry: &ConstructorRegistry,
    fuel: &mut usize,
    depth: usize,
) -> Result<Value> {
    *fuel = fuel.checked_sub(1).ok_or(ProbeError::ResourceLimit)?;
    if depth > 128 {
        return Err(ProbeError::ResourceLimit);
    }
    Ok(match value {
        GroundValue::Scalar(v) => literal(&v.clone().into()),
        GroundValue::Constructor { tag, arguments } => {
            if registry
                .constructor_fields(tag)
                .is_none_or(|fields| fields.len() != arguments.len())
            {
                return Err(unsupported(
                    "unregistered or wrong-arity constructive input",
                ));
            }
            let mut fields = vec![val(RuntimeValue::String(tag.clone()))];
            for v in arguments {
                fields.push(input(v, registry, fuel, depth + 1)?);
            }
            val(RuntimeValue::Tuple(fields))
        }
        _ => {
            return Err(unsupported(
                "legacy flattened list is not a constructive PBE value",
            ));
        }
    })
}

pub(crate) fn validate_pbe_value(
    value: &GroundValue,
    registry: &ConstructorRegistry,
    fuel: &mut usize,
) -> Result<()> {
    input(value, registry, fuel, 0).map(|_| ())
}

fn output(
    value: &RuntimeValue,
    registry: &ConstructorRegistry,
    fuel: &mut usize,
    depth: usize,
) -> Result<GroundValue> {
    *fuel = fuel.checked_sub(1).ok_or(ProbeError::ResourceLimit)?;
    if depth > 128 {
        return Err(ProbeError::ResourceLimit);
    }
    if let Some(v) = value.scalar().and_then(|v| v.scalar()) {
        return Ok(GroundValue::Scalar(v));
    }
    let RuntimeValue::Tuple(values) = value else {
        return Err(unsupported("non-ground PBE output"));
    };
    let Some((tag, fields)) = values.split_first() else {
        return Err(unsupported("empty tuple PBE output"));
    };
    let RuntimeValue::String(tag) = &**tag else {
        return Err(unsupported("non-constructor tuple PBE output"));
    };
    if registry
        .constructor_fields(tag)
        .is_none_or(|expected| expected.len() != fields.len())
    {
        return Err(unsupported(
            "unregistered or wrong-arity constructive output",
        ));
    }
    Ok(GroundValue::Constructor {
        tag: tag.clone(),
        arguments: fields
            .iter()
            .map(|v| output(v, registry, fuel, depth + 1))
            .collect::<Result<_>>()?,
    })
}

/// Type-sensitive exact row comparison (the source checks value schemas
/// before comparing); f64 equality follows Python's float equality rather
/// than its serialization bits. A different type never becomes a label.
pub(crate) fn exact_value(a: &GroundValue, b: &GroundValue) -> bool {
    match (a, b) {
        (GroundValue::Scalar(Literal::Float(a)), GroundValue::Scalar(Literal::Float(b))) => {
            f64::from_bits(*a) == f64::from_bits(*b)
        }
        (GroundValue::Scalar(a), GroundValue::Scalar(b)) => a == b,
        (
            GroundValue::Constructor {
                tag: a,
                arguments: x,
            },
            GroundValue::Constructor {
                tag: b,
                arguments: y,
            },
        ) => a == b && x.len() == y.len() && x.iter().zip(y).all(|(a, b)| exact_value(a, b)),
        _ => false,
    }
}

#[derive(Debug, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum ProbeObservation {
    Ground { value: GroundValue },
    Callable,
}

/// A real closure captured by one PBE evaluator. The handle cannot be
/// applied by a different evaluator, even if its environment index matches.
pub struct PbeCallable {
    value: Value,
    env: Env,
    owner: Weak<()>,
}
pub struct PbeProbe<'a> {
    evaluator: Evaluator<'a>,
    registry: &'a ConstructorRegistry,
    params: Vec<Name>,
    env: Env,
    deadline: Instant,
    token: Rc<()>,
    pub evaluated_bindings: Vec<Name>,
}
impl<'a> PbeProbe<'a> {
    pub fn new(
        program: &Term,
        owner: &Name,
        params: &[Name],
        registry: &'a ConstructorRegistry,
        deadline: Instant,
    ) -> Result<Self> {
        let mut s = Self {
            evaluator: Evaluator::new(registry),
            registry,
            params: params.to_vec(),
            env: 0,
            deadline,
            token: Rc::new(()),
            evaluated_bindings: vec![],
        };
        s.evaluator.deadline = Some(deadline);
        let mut t = program;
        loop {
            s.remaining_ms()?;
            let (name, body) = match &*t.node {
                TermNode::Let { var_name, body, .. } | TermNode::Rec { var_name, body, .. } => {
                    (var_name, body)
                }
                _ => return Err(unsupported("owner not in linked PBE prefix")),
            };
            if name == owner {
                break;
            }
            if s.evaluated_bindings.len() >= 512 {
                return Err(ProbeError::ResourceLimit);
            }
            let mut node = (*t.node).clone();
            let tail = Term::new(TermNode::Var { name: name.clone() }, default_location());
            match &mut node {
                TermNode::Let { body, .. } | TermNode::Rec { body, .. } => *body = tail,
                _ => unreachable!(),
            }
            // Singleton Rec with its own tail, exactly as source. Never
            // execute owner or suffix, even if they contain objective calls.
            let bound = s
                .evaluator
                .eval(&Term::new(node, t.loc.clone()), s.env, 0)?;
            s.env = s.evaluator.child(s.env, name.clone(), bound)?;
            s.evaluated_bindings.push(name.clone());
            t = body;
        }
        Ok(s)
    }
    pub fn remaining_ms(&self) -> Result<u32> {
        let now = Instant::now();
        if now >= self.deadline {
            return Err(ProbeError::Timeout);
        }
        Ok((self.deadline - now).as_millis().clamp(1, u32::MAX.into()) as u32)
    }
    pub fn output(&self) -> &str {
        &self.evaluator.output
    }
    fn eval_open(&mut self, term: &Term, inputs: &[GroundValue]) -> Result<(Value, Env)> {
        self.remaining_ms()?;
        // Independent source evaluate_deterministically calls each have
        // their own evaluation allowance. Keep the existing per-execution
        // native fuel ceiling, shared absolute deadline and storage bound.
        self.evaluator.fuel = 1_000_000;
        let mut env = self.env;
        let mut fuel = 100_000;
        for (name, value) in self.params.iter().zip(inputs) {
            let v = input(value, self.registry, &mut fuel, 0)?;
            env = self.evaluator.child(env, name.clone(), v)?;
        }
        let value = self.evaluator.eval(term, env, 0)?;
        self.remaining_ms()?;
        Ok((value, env))
    }
    fn apply_observation(
        &mut self,
        mut value: Value,
        env: Env,
        arguments: &[GroundValue],
    ) -> Result<ProbeObservation> {
        let mut fuel = 100_000;
        for arg in arguments {
            let v = input(arg, self.registry, &mut fuel, 0)?;
            value = self.evaluator.apply(value, v, env, 0)?;
        }
        self.remaining_ms()?;
        if matches!(&*value, RuntimeValue::Callable(_)) {
            return Ok(ProbeObservation::Callable);
        }
        let value = output(&value, self.registry, &mut fuel, 0)?;
        self.remaining_ms()?;
        Ok(ProbeObservation::Ground { value })
    }
    /// Raw probe follows source zip semantics. The example candidate gate
    /// enforces full consistent rows before invoking it. Additional applied
    /// arguments are actual calls through the returned runtime closure.
    pub fn observe(
        &mut self,
        term: &Term,
        inputs: &[GroundValue],
        arguments: &[GroundValue],
    ) -> Result<ProbeObservation> {
        let (value, env) = self.eval_open(term, inputs)?;
        self.apply_observation(value, env, arguments)
    }
    /// Source BUSTLE evaluates an operation head once on its first row and
    /// repeatedly calls that actual function. Retain the lexical closure,
    /// not its printed name or a re-evaluation of the head.
    pub fn bind_callable(&mut self, term: &Term, inputs: &[GroundValue]) -> Result<PbeCallable> {
        let (value, env) = self.eval_open(term, inputs)?;
        if !matches!(&*value, RuntimeValue::Callable(_)) {
            return Err(unsupported("PBE operation head is not callable"));
        }
        Ok(PbeCallable {
            value,
            env,
            owner: Rc::downgrade(&self.token),
        })
    }
    pub fn call_bound(
        &mut self,
        callable: &PbeCallable,
        arguments: &[GroundValue],
    ) -> Result<ProbeObservation> {
        self.remaining_ms()?;
        if !Weak::ptr_eq(&callable.owner, &Rc::downgrade(&self.token)) {
            return Err(unsupported("PBE callable belongs to another probe"));
        }
        self.evaluator.fuel = 1_000_000;
        self.apply_observation(callable.value.clone(), callable.env, arguments)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ast::{CoreValue, Type},
        multiplicity::Multiplicity,
    };
    use std::time::Duration;

    #[test]
    fn operation_closure_has_exact_session_and_captures_row() {
        let reg = ConstructorRegistry::default();
        let owner = Name::new("f", 1);
        let x = Name::new("x", 2);
        let y = Name::new("x", 3);
        let unit = Term::new(
            TermNode::Literal {
                literal: CoreValue::Unit,
                ty: Type::builtin("Unit"),
            },
            default_location(),
        );
        let program = Term::new(
            TermNode::Let {
                var_name: owner.clone(),
                var_value: unit.clone(),
                body: unit,
                multiplicity: Multiplicity::Omega,
            },
            default_location(),
        );
        let closure = Term::new(
            TermNode::Abstraction {
                var_name: y,
                body: Term::new(TermNode::Var { name: x.clone() }, default_location()),
            },
            default_location(),
        );
        let deadline = Instant::now() + Duration::from_secs(2);
        let mut a =
            PbeProbe::new(&program, &owner, std::slice::from_ref(&x), &reg, deadline).unwrap();
        let mut b =
            PbeProbe::new(&program, &owner, std::slice::from_ref(&x), &reg, deadline).unwrap();
        let value = |v: i64| GroundValue::Scalar(Literal::Int(crate::ast::DecimalInt(v.into())));
        let f = a.bind_callable(&closure, &[value(7)]).unwrap();
        let other = a.bind_callable(&closure, &[value(99)]).unwrap();
        assert!(
            matches!(a.call_bound(&f,&[value(0)]).unwrap(),ProbeObservation::Ground{value:v} if v==value(7))
        );
        assert!(
            matches!(a.call_bound(&other,&[value(0)]).unwrap(),ProbeObservation::Ground{value:v} if v==value(99))
        );
        assert!(
            matches!(a.call_bound(&f,&[value(1)]).unwrap(),ProbeObservation::Ground{value:v} if v==value(7))
        );
        assert!(matches!(
            b.call_bound(&f, &[value(0)]),
            Err(ProbeError::Unsupported { .. })
        ));
    }
}
