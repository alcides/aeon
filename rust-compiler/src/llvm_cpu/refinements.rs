//! Representable integer refinement facts, and the interval operations used
//! by the scalar machine-arithmetic safety gate. No SMT/mathematical fact
//! is an LLVM promise until machine values have established it.
use crate::{
    ast::{Liquid, LiquidNode, Literal, Type, TypeNode},
    name::Name,
};
use num_bigint::BigInt;
use std::collections::HashMap;

use super::{MAX_NODES, Scalar};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Range {
    pub lo: i128,
    pub hi: i128, // inclusive; LLVM range attributes use exclusive endpoints
}

impl Range {
    pub fn full(ty: Scalar) -> Option<Self> {
        let bits = match ty {
            Scalar::I32 => 32,
            Scalar::I64 => 64,
            _ => return None,
        };
        Some(Self {
            lo: -(1_i128 << (bits - 1)),
            hi: (1_i128 << (bits - 1)) - 1,
        })
    }
    pub fn point(n: i128) -> Self {
        Self { lo: n, hi: n }
    }
    pub fn contains(self, n: i128) -> bool {
        self.lo <= n && n <= self.hi
    }
    pub fn fits(self, bounds: Self) -> bool {
        bounds.contains(self.lo) && bounds.contains(self.hi)
    }
    pub fn intersect(self, other: Self) -> Option<Self> {
        let range = Self {
            lo: self.lo.max(other.lo),
            hi: self.hi.min(other.hi),
        };
        (range.lo <= range.hi).then_some(range)
    }
    pub fn union(self, other: Self) -> Self {
        Self {
            lo: self.lo.min(other.lo),
            hi: self.hi.max(other.hi),
        }
    }
    // Operands are restricted to signed i64 (or narrower) before these
    // operations. Their sums, products and signed quotient fit i128.
    pub fn add(self, b: Self) -> Self {
        Self {
            lo: self.lo + b.lo,
            hi: self.hi + b.hi,
        }
    }
    pub fn sub(self, b: Self) -> Self {
        Self {
            lo: self.lo - b.hi,
            hi: self.hi - b.lo,
        }
    }
    pub fn mul(self, b: Self) -> Self {
        let products = [
            self.lo * b.lo,
            self.lo * b.hi,
            self.hi * b.lo,
            self.hi * b.hi,
        ];
        Self {
            lo: *products.iter().min().unwrap(),
            hi: *products.iter().max().unwrap(),
        }
    }
    pub fn div(self, b: Self) -> Option<Self> {
        if b.contains(0) {
            return None;
        }
        fn floor(a: i128, b: i128) -> i128 {
            let q = a / b;
            let r = a % b;
            if r != 0 && (a < 0) != (b < 0) {
                q - 1
            } else {
                q
            }
        }
        let quotients = [
            floor(self.lo, b.lo),
            floor(self.lo, b.hi),
            floor(self.hi, b.lo),
            floor(self.hi, b.hi),
        ];
        Some(Self {
            lo: *quotients.iter().min().unwrap(),
            hi: *quotients.iter().max().unwrap(),
        })
    }
    pub fn rem(self, b: Self) -> Option<Self> {
        if b.contains(0) {
            None
        } else if b.lo > 0 {
            Some(Self {
                lo: 0,
                hi: b.hi - 1,
            })
        } else {
            Some(Self {
                lo: b.lo + 1,
                hi: 0,
            })
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Compare {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}
impl Compare {
    pub(super) fn from(name: &Name) -> Option<Self> {
        // Only the checked primitive identity, not a shadowed function
        // sharing the printed operator name, is a machine comparison.
        if name.id() != &BigInt::from(0) {
            return None;
        }
        Self::from_text(name.pretty())
    }
    fn from_text(text: &str) -> Option<Self> {
        Some(match text {
            "==" => Self::Eq,
            "!=" => Self::Ne,
            "<" => Self::Lt,
            "<=" => Self::Le,
            ">" => Self::Gt,
            ">=" => Self::Ge,
            _ => return None,
        })
    }
    pub fn ir(self) -> &'static str {
        match self {
            Self::Eq => "eq",
            Self::Ne => "ne",
            Self::Lt => "slt",
            Self::Le => "sle",
            Self::Gt => "sgt",
            Self::Ge => "sge",
        }
    }
    pub(super) fn inverse(self) -> Self {
        match self {
            Self::Eq => Self::Ne,
            Self::Ne => Self::Eq,
            Self::Lt => Self::Ge,
            Self::Le => Self::Gt,
            Self::Gt => Self::Le,
            Self::Ge => Self::Lt,
        }
    }
    fn reverse(self) -> Self {
        match self {
            Self::Lt => Self::Gt,
            Self::Le => Self::Ge,
            Self::Gt => Self::Lt,
            Self::Ge => Self::Le,
            x => x,
        }
    }
    pub fn proves(self, a: Range, b: Range) -> bool {
        match self {
            Self::Eq => a.lo == a.hi && b.lo == b.hi && a.lo == b.lo,
            Self::Ne => a.hi < b.lo || b.hi < a.lo,
            Self::Lt => a.hi < b.lo,
            Self::Le => a.hi <= b.lo,
            Self::Gt => a.lo > b.hi,
            Self::Ge => a.lo >= b.hi,
        }
    }
}

#[derive(Clone, Debug)]
pub(super) enum Operand {
    Var(Name),
    Int(i128),
}
#[derive(Clone, Debug)]
pub(super) struct Atom {
    pub op: Compare,
    pub left: Operand,
    pub right: Operand,
}
fn operand(liquid: &Liquid, names: &HashMap<Name, Name>) -> Option<Operand> {
    match &*liquid.node {
        LiquidNode::Var { name } => Some(Operand::Var(names.get(name).unwrap_or(name).clone())),
        LiquidNode::Literal {
            literal: Literal::Int(n),
        } => Some(Operand::Int(i128::try_from(&n.0).ok()?)),
        _ => None,
    }
}

/// Source emit_predicate: retain supported positive conjuncts, never
/// extract facts from OR/NOT, arithmetic, floating comparisons, or calls.
/// A bound on work prevents malformed/deep predicates becoming a second
/// unbounded traversal of the checked source.
pub(super) fn atoms(predicate: &Liquid, names: &HashMap<Name, Name>) -> Vec<Atom> {
    collect_atoms(predicate, names, true)
}

/// The read-only source range helper compares operator spellings, even
/// for raw constructed names and nonbinary conjunctions. Preserve this
/// source helper quirk separately from the checked codegen identity gate.
pub(super) fn source_range_atoms(predicate: &Liquid) -> Vec<Atom> {
    collect_atoms(predicate, &HashMap::new(), false)
}

fn collect_atoms(predicate: &Liquid, names: &HashMap<Name, Name>, strict: bool) -> Vec<Atom> {
    let mut pending = vec![predicate];
    let mut out = vec![];
    let mut work = MAX_NODES;
    while let Some(node) = pending.pop() {
        let Some(next) = work.checked_sub(1) else {
            return vec![];
        };
        work = next;
        let LiquidNode::App { fun, args } = &*node.node else {
            continue;
        };
        if fun.pretty() == "&&" && (!strict || (fun.id() == &BigInt::from(0) && args.len() == 2)) {
            if args.len().saturating_add(pending.len()) > MAX_NODES {
                return vec![];
            }
            pending.extend(args.iter().rev());
            continue;
        }
        if let [a, b] = args.as_slice()
            && let (Some(op), Some(left), Some(right)) = (
                if strict {
                    Compare::from(fun)
                } else {
                    Compare::from_text(fun.pretty())
                },
                operand(a, names),
                operand(b, names),
            )
        {
            // At least one machine variable is required, matching source.
            if matches!(left, Operand::Var(_)) || matches!(right, Operand::Var(_)) {
                out.push(Atom { op, left, right });
            }
        }
    }
    out
}

/// Source parameter_facts: map the declaration's dependent binders and
/// refinement binder onto the actual flattened lambda parameter identity.
pub(super) fn parameter_atoms(mut ty: &Type, args: &[Name]) -> Vec<Atom> {
    let mut names = HashMap::new();
    let mut facts = vec![];
    for arg in args {
        let TypeNode::Abstraction {
            var_name,
            var_type,
            result,
            ..
        } = &*ty.node
        else {
            break;
        };
        if let TypeNode::Refined {
            name, refinement, ..
        } = &*var_type.node
        {
            let mut local = names.clone();
            local.insert(name.clone(), arg.clone());
            // The refinement's binder shadows the declaration's binder.
            facts.extend(atoms(refinement, &local));
            if facts.len() > MAX_NODES {
                return vec![];
            }
        }
        names.insert(var_name.clone(), arg.clone());
        ty = result;
    }
    facts
}

/// Source integer_range: signed representable literals only, positive
/// conjuncts, reversed comparisons, nonempty informative intervals.
/// A contradictory or uninformative refinement is no usable range.
pub(super) fn range_for(facts: &[Atom], binder: &Name, full: Range) -> Option<Range> {
    let mut result = full;
    for fact in facts {
        let (op, n) = match (&fact.left, &fact.right) {
            (Operand::Var(v), Operand::Int(n)) if v == binder => (fact.op, *n),
            (Operand::Int(n), Operand::Var(v)) if v == binder => (fact.op.reverse(), *n),
            _ => continue,
        };
        if !full.contains(n) {
            continue;
        }
        let bound = match op {
            Compare::Eq => Range::point(n),
            Compare::Ne => continue,
            Compare::Lt => Range {
                lo: full.lo,
                hi: n - 1,
            },
            Compare::Le => Range { lo: full.lo, hi: n },
            Compare::Gt => Range {
                lo: n + 1,
                hi: full.hi,
            },
            Compare::Ge => Range { lo: n, hi: full.hi },
        };
        result = result.intersect(bound)?;
    }
    (result != full).then_some(result)
}
