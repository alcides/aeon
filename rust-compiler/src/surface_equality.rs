//! Legacy alpha comparison. Intentionally not Rust structural Eq: the source
//! ignores quantities on arrows and lets, but checks annotations here.
use crate::{ast::Literal, name::Name, surface_ast::*};
use num_bigint::BigInt;
use std::collections::HashMap;
pub type Renaming = HashMap<Name, Name>;
fn rename<E>(map: &Renaming, a: &Name, b: &Name, f: impl FnOnce(&Renaming) -> E) -> E {
    let mut m = map.clone();
    m.insert(a.clone(), b.clone());
    f(&m)
}
fn names(map: &Renaming, a: &Name, b: &Name) -> bool {
    map.get(a).unwrap_or(a) == b
}
fn float_as_integer(bits: u64) -> Option<BigInt> {
    let exponent = ((bits >> 52) & 0x7ff) as i32;
    if exponent == 0x7ff {
        return None;
    }
    if bits & 0x7fffffffffffffff == 0 {
        return Some(0.into());
    }
    if exponent == 0 {
        return None;
    }
    let mantissa = (bits & 0x000fffffffffffff) | (1 << 52);
    let shift = exponent - 1023 - 52;
    let integer = if shift >= 0 {
        BigInt::from(mantissa) << shift as usize
    } else {
        let s = (-shift) as u32;
        if s >= 64 || mantissa & ((1u64 << s) - 1) != 0 {
            return None;
        }
        BigInt::from(mantissa >> s)
    };
    Some(if bits >> 63 == 0 { integer } else { -integer })
}
pub(crate) fn literal_equal(a: &Literal, b: &Literal) -> bool {
    use Literal::*;
    match (a, b) {
        (Float(a), Float(b)) => f64::from_bits(*a) == f64::from_bits(*b),
        (Float(a), Int(b)) | (Int(b), Float(a)) => float_as_integer(*a).is_some_and(|x| x == b.0),
        (Float(a), Bool(b)) | (Bool(b), Float(a)) => {
            float_as_integer(*a).is_some_and(|x| x == BigInt::from(u8::from(*b)))
        }
        (Bool(a), Int(b)) | (Int(b), Bool(a)) => BigInt::from(u8::from(*a)) == b.0,
        _ => a == b,
    }
}
pub fn type_equality(a: &SType, b: &SType, map: &Renaming) -> bool {
    use STypeNode::*;
    match (&*a.node, &*b.node) {
        (STypeVar { name: a }, STypeVar { name: b }) => names(map, a, b),
        (
            SRefinedType {
                name: a,
                ty: at,
                refinement: ar,
            },
            SRefinedType {
                name: b,
                ty: bt,
                refinement: br,
            },
        ) => rename(map, a, b, |m| {
            type_equality(at, bt, m) && term_equality(ar, br, m)
        }),
        (
            SAbstractionType {
                var_name: a,
                var_type: at,
                ty: ar,
                ..
            },
            SAbstractionType {
                var_name: b,
                var_type: bt,
                ty: br,
                ..
            },
        ) => type_equality(at, bt, map) && rename(map, a, b, |m| type_equality(ar, br, m)),
        (
            STypeConstructor {
                name: a,
                args: aa,
                refinements: ar,
            },
            STypeConstructor {
                name: b,
                args: ba,
                refinements: br,
            },
        ) => {
            a == b
                && aa.len() == ba.len()
                && ar.len() == br.len()
                && aa.iter().zip(ba).all(|(a, b)| type_equality(a, b, map))
                && ar.iter().zip(br).all(|(a, b)| term_equality(a, b, map))
        }
        (
            STypePolymorphism {
                name: a,
                kind: ak,
                body: ab,
            },
            STypePolymorphism {
                name: b,
                kind: bk,
                body: bb,
            },
        ) => ak == bk && rename(map, a, b, |m| type_equality(ab, bb, m)),
        (
            SRefinementPolymorphism {
                name: a,
                sort: as_,
                body: ab,
            },
            SRefinementPolymorphism {
                name: b,
                sort: bs,
                body: bb,
            },
        ) => type_equality(as_, bs, map) && rename(map, a, b, |m| type_equality(ab, bb, m)),
        _ => false,
    }
}
pub fn term_equality(a: &STerm, b: &STerm, map: &Renaming) -> bool {
    use STermNode::*;
    match (&*a.node, &*b.node) {
        (SVar { name: a }, SVar { name: b })
        | (SHole { name: a }, SHole { name: b })
        | (SImplicitRefinementHole { name: a }, SImplicitRefinementHole { name: b }) => {
            names(map, a, b)
        }
        (SBy { steps: a }, SBy { steps: b }) => a == b,
        (SLiteral { value: a, ty: at }, SLiteral { value: b, ty: bt }) => {
            literal_equal(a, b) && at.source_eq(bt)
        }
        (SApplication { fun: a, arg: aa }, SApplication { fun: b, arg: ba }) => {
            term_equality(a, b, map) && term_equality(aa, ba, map)
        }
        (
            SAbstraction {
                var_name: a,
                body: ab,
            },
            SAbstraction {
                var_name: b,
                body: bb,
            },
        ) => rename(map, a, b, |m| term_equality(ab, bb, m)),
        (
            SLet {
                var_name: a,
                var_value: av,
                body: ab,
                ..
            },
            SLet {
                var_name: b,
                var_value: bv,
                body: bb,
                ..
            },
        ) => {
            av.as_ref()
                .zip(bv.as_ref())
                .is_some_and(|(x, y)| term_equality(x, y, map))
                && rename(map, a, b, |m| term_equality(ab, bb, m))
        }
        (
            SRec {
                var_name: a,
                var_type: at,
                var_value: av,
                body: ab,
                decreasing_by: ad,
                ..
            },
            SRec {
                var_name: b,
                var_type: bt,
                var_value: bv,
                body: bb,
                decreasing_by: bd,
                ..
            },
        ) => rename(map, a, b, |m| {
            term_equality(av, bv, m)
                && type_equality(at, bt, map)
                && term_equality(ab, bb, m)
                && ad.len() == bd.len()
                && ad.iter().zip(bd).all(|(x, y)| term_equality(x, y, m))
        }),
        (SAnnotation { expr: a, ty: at }, SAnnotation { expr: b, ty: bt })
        | (STypeApplication { body: a, ty: at }, STypeApplication { body: b, ty: bt }) => {
            term_equality(a, b, map) && type_equality(at, bt, map)
        }
        (
            SIf {
                cond: a,
                then: at,
                otherwise: ao,
            },
            SIf {
                cond: b,
                then: bt,
                otherwise: bo,
            },
        ) => term_equality(a, b, map) && term_equality(at, bt, map) && term_equality(ao, bo, map),
        (
            STypeAbstraction {
                name: a,
                kind: ak,
                body: ab,
            },
            STypeAbstraction {
                name: b,
                kind: bk,
                body: bb,
            },
        ) => ak == bk && rename(map, a, b, |m| term_equality(ab, bb, m)),
        (
            SRefinementAbstraction {
                name: a,
                sort: as_,
                body: ab,
            },
            SRefinementAbstraction {
                name: b,
                sort: bs,
                body: bb,
            },
        ) => type_equality(as_, bs, map) && rename(map, a, b, |m| term_equality(ab, bb, m)),
        (
            SRefinementApplication {
                body: a,
                refinement: ar,
            },
            SRefinementApplication {
                body: b,
                refinement: br,
            },
        ) => term_equality(a, b, map) && term_equality(ar, br, map),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ast::{DecimalInt, default_location},
        name::FreshCounter,
        surface_transform::{parse_expression, parse_type},
    };
    #[test]
    fn alpha_equality_separate_from_location_and_quantity_equality() {
        let mut fresh = FreshCounter::default();
        let a = parse_type("(1 x:Int)->{v:Int|v>x}", "a.ae", &mut fresh).unwrap();
        let b = parse_type("(borrow y:Int)->{w:Int|w>y}", "b.ae", &mut fresh).unwrap();
        assert!(type_equality(&a, &b, &Renaming::new()));
        assert!(!a.source_eq(&b));
        let a = parse_expression("fun x => x", "a.ae", &mut fresh).unwrap();
        let b = parse_expression("fun y => y", "b.ae", &mut fresh).unwrap();
        assert!(term_equality(&a, &b, &Renaming::new()));
    }
    #[test]
    fn literal_numeric_comparison_is_exact() {
        let ty = SType::builtin("Int");
        let a = STerm::new(
            STermNode::SLiteral {
                value: Literal::Int(DecimalInt(BigInt::from(1u8) << 100)),
                ty: ty.clone(),
            },
            default_location(),
        );
        let b = STerm::new(
            STermNode::SLiteral {
                value: Literal::from_float(2f64.powi(100)),
                ty: ty.clone(),
            },
            default_location(),
        );
        assert!(term_equality(&a, &b, &Renaming::new()));
        let c = STerm::new(
            STermNode::SLiteral {
                value: Literal::Int(DecimalInt((BigInt::from(1u8) << 100) + 1)),
                ty,
            },
            default_location(),
        );
        assert!(!term_equality(&b, &c, &Renaming::new()));
    }
}
