//! Typed model numerals, not parsing a textual counterexample.
//! The pinned Z3 crate exposes only i64 rationals; the small raw API
//! boundary below borrows live ASTs and immediately copies typed values.
use crate::ast::{DecimalInt, Literal};
use num_bigint::{BigInt, BigUint, Sign};
use std::ffi::CStr;
use z3::{
    Model,
    ast::{Ast, Dynamic, Int, Real},
};
use z3_sys::*;
type Result<T> = std::result::Result<T, String>;

pub(crate) fn numeral(a: &dyn Ast) -> Result<String> {
    let c = a.get_ctx().get_z3_context();
    let ast = a.get_z3_ast();
    // SAFETY: both handles come from the same live typed AST. Require a
    // numeral before invoking Z3_get_numeral_string. Copy while valid,
    // before any further Z3 call can invalidate the returned buffer.
    unsafe {
        if Z3_get_ast_kind(c, ast) != Z3_ast_kind::Numeral {
            return Err("not a rational numeral".into());
        }
        let ptr = Z3_get_numeral_string(c, ast);
        if ptr.is_null() {
            return Err("missing numeral".into());
        }
        let s = CStr::from_ptr(ptr).to_str().map_err(|e| e.to_string())?;
        if s.len() > 300_000 {
            return Err("numeral resource limit".into());
        }
        Ok(s.to_owned())
    }
}
/// A diagnostic rendering of a live exact solver value. Rational numerals
/// remain mathematical rationals (never rounded to binary64); opaque
/// algebraic/datatype/array values retain the solver AST rendering.
pub(crate) fn diagnostic_value(value: &Dynamic) -> String {
    if let Some(b) = value.as_bool().and_then(|b| b.as_bool()) {
        return if b { "True" } else { "False" }.into();
    }
    if (value.as_int().is_some() || value.as_real().is_some())
        && let Ok(n) = numeral(value)
    {
        return n;
    }
    value.to_string()
}
fn exact_ratio(a: &Real) -> Result<f64> {
    let s = numeral(a)?;
    let (n, d) = s.split_once('/').unwrap_or((&s, "1"));
    rational_to_float(
        n.parse().map_err(|_| "invalid numerator")?,
        d.parse().map_err(|_| "invalid denominator")?,
    )
}
/// Round the mathematical ratio directly to binary64 (ties to even),
/// including subnormal values and signed underflow. Never cast the
/// numerator and denominator independently to floating point.
pub(crate) fn rational_to_float(mut n: BigInt, mut d: BigInt) -> Result<f64> {
    if d.sign() == Sign::NoSign {
        return Err("zero denominator".into());
    }
    if d.sign() == Sign::Minus {
        n = -n;
        d = -d;
    }
    let sign = if n.sign() == Sign::Minus {
        1u64 << 63
    } else {
        0
    };
    let n = n.magnitude();
    let d = d.magnitude();
    if n.bits() == 0 {
        return Ok(0.0);
    }
    let mut exponent = (n.bits() as i64) - (d.bits() as i64);
    if exponent > 1024 {
        return Err("model outside finite Float range".into());
    }
    if exponent < -1075 {
        return Ok(f64::from_bits(sign));
    }
    let below = if exponent >= 0 {
        n < &(d << exponent as usize)
    } else {
        &(n << (-exponent) as usize) < d
    };
    if below {
        exponent -= 1;
    }
    if exponent > 1023 {
        return Err("model outside finite Float range".into());
    }
    if exponent < -1075 {
        return Ok(f64::from_bits(sign));
    }
    let subnormal = exponent < -1022;
    let scale = if subnormal { 1074 } else { 52 - exponent };
    let (numerator, denominator) = if scale >= 0 {
        (n << scale as usize, d.clone())
    } else {
        (n.clone(), d << (-scale) as usize)
    };
    let mut q = &numerator / &denominator;
    let remainder = numerator % &denominator;
    let twice = remainder << 1usize;
    if twice > denominator || (twice == denominator && q.bit(0)) {
        q += BigUint::from(1u8);
    }
    let mut mantissa = q.to_u64_digits().first().copied().unwrap_or(0);
    if q.bits() > 54 {
        return Err("internal Float rounding overflow".into());
    }
    if subnormal {
        return Ok(f64::from_bits(sign | mantissa));
    }
    if mantissa == 1u64 << 53 {
        mantissa >>= 1;
        exponent += 1;
    }
    if exponent > 1023 {
        return Err("model outside finite Float range".into());
    }
    let exponent_bits = ((exponent + 1023) as u64) << 52;
    Ok(f64::from_bits(
        sign | exponent_bits | (mantissa & ((1u64 << 52) - 1)),
    ))
}
fn model_float(a: &Real) -> Result<f64> {
    let ctx = a.get_ctx();
    let c = ctx.get_z3_context();
    let ast = a.get_z3_ast();
    // SAFETY: a is a live Real in its own context. Bounds are requested
    // only for algebraic values and wrapped immediately to own their refs.
    if !unsafe { Z3_is_algebraic_number(c, ast) } {
        return exact_ratio(a);
    }
    let mut precision = 16;
    while precision <= 4096 {
        let lower = unsafe {
            Real::wrap(
                ctx,
                Z3_get_algebraic_number_lower(c, ast, precision)
                    .ok_or("missing algebraic lower bound")?,
            )
        };
        let upper = unsafe {
            Real::wrap(
                ctx,
                Z3_get_algebraic_number_upper(c, ast, precision)
                    .ok_or("missing algebraic upper bound")?,
            )
        };
        let lo = exact_ratio(&lower)?;
        let hi = exact_ratio(&upper)?;
        if lo == hi {
            return Ok(lo);
        }
        precision *= 2;
    }
    Err("algebraic Float rounding resource limit".into())
}
pub(crate) fn extract(model: &Model, a: &Dynamic) -> Result<Literal> {
    if let Some(i) = a.as_int() {
        return Ok(Literal::Int(DecimalInt(
            numeral(&i)?.parse().map_err(|_| "invalid integer model")?,
        )));
    }
    if let Some(b) = a.as_bool() {
        return b
            .as_bool()
            .map(Literal::Bool)
            .ok_or("non-concrete Bool".into());
    }
    if let Some(r) = a.as_real() {
        return Ok(Literal::from_float(model_float(&r)?));
    }
    if a.as_string().is_some() {
        return extract_string(model, a, 65_536);
    }
    Err("unsupported literal model sort".into())
}
/// Refinement samples refuse algebraic reals rather than approximating
/// them (the general literal-mutator model extractor keeps its old behavior).
pub(crate) fn extract_rational_float(a: &Dynamic) -> Result<Literal> {
    let r = a.as_real().ok_or("expected Float model")?;
    exact_ratio(&r).map(Literal::from_float).map_err(|reason| {
        if reason == "not a rational numeral" {
            "Cannot decode a non-rational Float example".into()
        } else {
            reason
        }
    })
}

/// Typed Unicode code-point extraction with the caller's original limit.
pub(crate) fn extract_string(model: &Model, a: &Dynamic, limit: u64) -> Result<Literal> {
    let s = a.as_string().ok_or("expected String model")?;
    let ctx = s.get_ctx();
    let c = ctx.get_z3_context();
    // SAFETY: s is a live Z3 String (a sequence); length and character
    // code are typed integer ASTs, immediately wrapped in its context.
    let len = unsafe {
        Int::wrap(
            ctx,
            Z3_mk_seq_length(c, s.get_z3_ast()).ok_or("missing string length")?,
        )
    };
    let len = model
        .eval(&len, true)
        .and_then(|v| v.as_u64())
        .ok_or("non-concrete String length")?;
    if len > limit {
        return Err(if limit == 256 {
            "Generated string exceeds the 256-character example limit"
        } else {
            "String witness resource limit"
        }
        .into());
    }
    let mut out = String::new();
    for i in 0..len {
        let ch = s.substr(i, 1);
        let code = unsafe {
            Int::wrap(
                ctx,
                Z3_mk_string_to_code(c, ch.get_z3_ast()).ok_or("missing string code")?,
            )
        };
        let code = model
            .eval(&code, true)
            .and_then(|v| v.as_u64())
            .and_then(|v| u32::try_from(v).ok())
            .and_then(char::from_u32)
            .ok_or("non-scalar String code")?;
        out.push(code);
    }
    Ok(Literal::String(out))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exact_rational_rounding_and_boundaries() {
        let pow = |e: usize| BigInt::from(1u8) << e;
        assert_eq!(rational_to_float(1.into(), pow(1074)).unwrap().to_bits(), 1);
        assert_eq!(
            rational_to_float((-1).into(), pow(1075)).unwrap().to_bits(),
            1 << 63
        );
        assert_eq!(rational_to_float(3.into(), pow(1075)).unwrap().to_bits(), 2);
        assert_eq!(rational_to_float(pow(53) + 1, pow(53)).unwrap(), 1.0);
        let big = BigInt::from(10u8).pow(500);
        assert_eq!(rational_to_float(&big + 1, big).unwrap(), 1.0);
        assert!(rational_to_float(pow(1024), 1.into()).is_err());
    }
}
