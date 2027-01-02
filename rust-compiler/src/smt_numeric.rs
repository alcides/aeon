//! Python numeric literals remain host values until the source coerces them
//! into Z3. In particular a Float literal denotes its shortest decimal, not
//! the exact binary rational, once it crosses that boundary.
use num_bigint::{BigInt, Sign};
use std::cmp::Ordering;
use z3::ast::Real;

#[derive(Clone, Debug)]
pub(crate) enum HostNumber {
    Int(BigInt),
    Float(f64),
}
impl HostNumber {
    pub(crate) fn float(&self) -> Result<f64, String> {
        match self {
            Self::Float(v) => Ok(*v),
            Self::Int(v) => {
                let f = v.to_string().parse::<f64>().map_err(|e| e.to_string())?;
                if f.is_finite() {
                    Ok(f)
                } else {
                    Err("integer too large to convert to Float".into())
                }
            }
        }
    }
    pub(crate) fn arithmetic(&self, op: &str, rhs: &Self) -> Result<Self, String> {
        if let (Self::Int(a), Self::Int(b)) = (self, rhs) {
            let bits = if op == "*" {
                a.bits().saturating_add(b.bits())
            } else {
                a.bits().max(b.bits()).saturating_add(1)
            };
            if bits > 1_000_000 {
                return Err("host integer arithmetic resource limit".into());
            }
            return Ok(Self::Int(match op {
                "+" => a + b,
                "-" => a - b,
                "*" => a * b,
                _ => return Err("not host arithmetic".into()),
            }));
        }
        let a = self.float()?;
        let b = rhs.float()?;
        Ok(Self::Float(match op {
            "+" => a + b,
            "-" => a - b,
            "*" => a * b,
            _ => return Err("not host arithmetic".into()),
        }))
    }
    pub(crate) fn compare(&self, rhs: &Self) -> Option<Ordering> {
        match (self, rhs) {
            (Self::Int(a), Self::Int(b)) => Some(a.cmp(b)),
            (Self::Float(a), Self::Float(b)) => a.partial_cmp(b),
            (Self::Int(a), Self::Float(b)) => int_float_cmp(a, *b),
            (Self::Float(a), Self::Int(b)) => int_float_cmp(b, *a).map(Ordering::reverse),
        }
    }
}
fn int_float_cmp(n: &BigInt, v: f64) -> Option<Ordering> {
    if v.is_nan() {
        return None;
    }
    if v.is_infinite() {
        return Some(if v.is_sign_positive() {
            Ordering::Less
        } else {
            Ordering::Greater
        });
    }
    let (a, b) = binary_ratio(v);
    Some((n * b).cmp(&a))
}
// Finite f64 exact rational, used only to select Python's ties-to-even
// shortest decimal and to implement Python's exact mixed int comparison.
fn binary_ratio(v: f64) -> (BigInt, BigInt) {
    let bits = v.to_bits();
    let biased = ((bits >> 52) & 0x7ff) as i32;
    let fraction = bits & ((1u64 << 52) - 1);
    let (m, exp) = if biased == 0 {
        (fraction, -1074)
    } else {
        (fraction | (1u64 << 52), biased - 1023 - 52)
    };
    let mut m = BigInt::from(m);
    if v.is_sign_negative() {
        m = -m;
    }
    if exp >= 0 {
        (m << exp as usize, BigInt::from(1))
    } else {
        (m, BigInt::from(1) << (-exp) as usize)
    }
}
fn pow10(n: u32) -> BigInt {
    BigInt::from(10).pow(n)
}
fn decimal_ratio(v: f64) -> Result<(BigInt, BigInt), String> {
    if !v.is_finite() {
        return Err("non-finite Float cannot be coerced to SMT Real".into());
    }
    // Rust's shortest-roundtrip formatter identifies the precision. Select
    // the nearest coefficient at that precision, ties to even (Python repr).
    // This also avoids feeding scientific notation into a Z3 numeral parser.
    let s = format!("{:?}", v.abs());
    let (mantissa, exp) = s.split_once('e').map_or((s.as_str(), 0), |(m, e)| {
        (m, e.parse::<i32>().expect("finite f64 exponent"))
    });
    let frac = mantissa.split_once('.').map_or(0, |(_, f)| f.len() as i32);
    let mut digits = mantissa.replace('.', "");
    let mut exp = exp - frac;
    while digits.len() > 1 && digits.ends_with('0') {
        digits.pop();
        exp += 1;
    }
    let (mut n, mut d) = binary_ratio(v.abs());
    if exp >= 0 {
        d *= pow10(exp as u32);
    } else {
        n *= pow10((-exp) as u32);
    }
    let mut q = &n / &d;
    let twice_rem = (&n % &d) * 2;
    if twice_rem > d || (twice_rem == d && (&q % 2u8).sign() != Sign::NoSign) {
        q += 1;
    }
    // At powers of two the two adjacent IEEE spacings can differ: the
    // closest decimal may fall outside the narrower rounding interval.
    // In that case retain the formatter's known roundtrip coefficient.
    if format!("{q}e{exp}").parse::<f64>().ok() != Some(v.abs()) {
        q = digits
            .parse::<BigInt>()
            .map_err(|_| "invalid shortest Float coefficient")?;
    }
    if v.is_sign_negative() {
        q = -q;
    }
    Ok(if exp >= 0 {
        (q * pow10(exp as u32), BigInt::from(1))
    } else {
        (q, pow10((-exp) as u32))
    })
}
pub(crate) fn real(v: f64) -> Result<Real, String> {
    let (n, d) = decimal_ratio(v)?;
    Real::from_rational_str(&n.to_string(), &d.to_string())
        .ok_or_else(|| "invalid Real numeral".into())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn shortest_decimal_not_binary_ratio() {
        assert_eq!(decimal_ratio(0.1).unwrap(), (1.into(), 10.into()));
        assert_eq!(decimal_ratio(-0.0).unwrap().0, 0.into());
        assert_eq!(decimal_ratio(1e23).unwrap(), (pow10(23), 1.into()));
        let asymmetric = f64::from_bits(6u64 << 52); // 2^-1017
        assert_eq!(
            decimal_ratio(asymmetric).unwrap(),
            (BigInt::from(7120236347223045u64), pow10(322))
        );
        assert_eq!(
            decimal_ratio(f64::from_bits(1)).unwrap(),
            (5.into(), pow10(324))
        );
        assert!(decimal_ratio(f64::INFINITY).is_err());
        assert_eq!(
            int_float_cmp(&BigInt::from(9007199254740993i64), 9007199254740992.0),
            Some(Ordering::Greater)
        );
    }
}
