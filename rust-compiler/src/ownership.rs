//! Ownership shape of values and curried results. These facts are not a
//! linearity verdict: the ordered QTT usage checker consumes them separately.
use crate::{
    ast::{Type, TypeNode},
    multiplicity::Multiplicity as M,
    name::Name,
};
use serde::{Deserialize, Serialize};
use std::collections::HashSet;

pub type Roots = HashSet<Name>;

pub fn unwrapped(mut ty: Option<&Type>) -> Option<&Type> {
    while let Some(t) = ty {
        ty = match &*t.node {
            TypeNode::Existential { body, .. }
            | TypeNode::Polymorphism { body, .. }
            | TypeNode::RefinementPolymorphism { body, .. } => Some(body),
            TypeNode::Refined { base, .. } => Some(base),
            _ => return ty,
        };
    }
    None
}

pub fn can_retain(ty: Option<&Type>) -> bool {
    !unwrapped(ty).is_some_and(|t| {
        ["Bool", "Float", "Int", "String", "Unit"]
            .iter()
            .any(|name| t.source_eq(&Type::builtin(name)))
    })
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Ownership {
    pub owned: bool,
    pub result: Option<Box<Ownership>>,
    pub borrows: Roots,
    pub parameter: Option<Name>,
}
impl Ownership {
    pub fn retaining(mut self) -> Self {
        self.owned = true;
        self
    }
    pub fn substitute(mut self, name: Option<&Name>, roots: &Roots) -> Self {
        if name.is_some_and(|name| self.borrows.remove(name)) {
            self.borrows.extend(roots.iter().cloned());
        }
        self.result = self
            .result
            .map(|result| Box::new(result.substitute(name, roots)));
        self
    }
    pub fn borrowing(mut self, roots: &Roots) -> Self {
        self.result = self.result.map(|result| {
            if result.result.is_some() {
                Box::new(result.borrowing(roots))
            } else {
                result
            }
        });
        self.borrows.extend(roots.iter().cloned());
        self
    }
    pub fn merge(mut self, mut other: Self) -> Self {
        if let (Some(left), Some(right)) = (&self.parameter, &other.parameter)
            && left != right
        {
            let right = right.clone();
            other = other.substitute(Some(&right), &Roots::from([left.clone()]));
        }
        self.owned |= other.owned;
        self.borrows.extend(other.borrows);
        self.parameter = self.parameter.or(other.parameter);
        self.result = match (self.result, other.result) {
            (Some(left), Some(right)) => Some(Box::new(left.merge(*right))),
            (left, right) => left.or(right),
        };
        self
    }
    pub fn has_ownership(&self) -> bool {
        self.owned || self.result.as_deref().is_some_and(Self::has_ownership)
    }
}

pub struct Shapes<'a> {
    pub linear_types: &'a Roots,
}
impl Shapes<'_> {
    pub fn from_type(&self, ty: Option<&Type>, linear: bool) -> Ownership {
        let plain = unwrapped(ty);
        let owned = linear
            || plain.is_some_and(|ty| {
                matches!(&*ty.node,
            TypeNode::Constructor { name, .. } if self.linear_types.contains(name))
            });
        let mut shape = Ownership {
            owned,
            ..Ownership::default()
        };
        if let Some(TypeNode::Abstraction {
            var_name,
            result,
            multiplicity,
            ..
        }) = plain.map(|ty| &*ty.node)
        {
            shape.result = Some(Box::new(self.from_type(
                Some(result),
                can_retain(Some(result)) && (linear || *multiplicity == M::One),
            )));
            shape.parameter = Some(var_name.clone());
        }
        shape
    }
    pub fn external_type(&self, ty: Option<&Type>) -> Ownership {
        let mut shape = self.from_type(ty, false);
        if let Some(TypeNode::Abstraction {
            var_name, result, ..
        }) = unwrapped(ty).map(|ty| &*ty.node)
        {
            shape.result = Some(Box::new(
                self.from_type(Some(result), can_retain(Some(result))),
            ));
            shape.parameter = Some(var_name.clone());
        }
        shape
    }
    pub fn recursive_shape(&self, mut value: Ownership, ty: Option<&Type>) -> Ownership {
        if let Some(TypeNode::Abstraction {
            var_name, result, ..
        }) = unwrapped(ty).map(|t| &*t.node)
        {
            let inner = value
                .result
                .take()
                .map_or_else(|| self.from_type(Some(result), false), |inner| *inner);
            value.result = Some(Box::new(self.recursive_shape(inner, Some(result))));
            value.parameter = value.parameter.or_else(|| Some(var_name.clone()));
            return value;
        }
        let owned = value.has_ownership();
        let mut nested = value.result.take();
        while let Some(inner) = nested {
            value.borrows.extend(inner.borrows);
            nested = inner.result;
        }
        Ownership {
            owned,
            borrows: value.borrows,
            ..Ownership::default()
        }
    }
    pub fn specialize(&self, mut value: Ownership, ty: Option<&Type>) -> Ownership {
        if let Some(TypeNode::Abstraction {
            var_name, result, ..
        }) = unwrapped(ty).map(|t| &*t.node)
        {
            let inner = value.result.take().map_or_else(
                || self.from_type(Some(result), value.owned && can_retain(Some(result))),
                |inner| *inner,
            );
            value.result = Some(Box::new(if can_retain(Some(result)) {
                self.specialize(inner, Some(result))
            } else {
                Ownership::default()
            }));
            value.parameter = value.parameter.or_else(|| Some(var_name.clone()));
        }
        value
    }
    pub fn fits(&self, mut value: &Ownership, ty: Option<&Type>, quantity: M) -> bool {
        if quantity == M::Zero {
            return true;
        }
        let linear = matches!(quantity, M::One | M::Polymorphic);
        let shape = self.from_type(ty, linear);
        let mut expected = &shape;
        loop {
            if value.owned && !expected.owned {
                return false;
            }
            let Some(inner) = value.result.as_deref() else {
                return true;
            };
            let Some(expected_inner) = expected.result.as_deref() else {
                return linear || !inner.has_ownership();
            };
            value = inner;
            expected = expected_inner;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::default_location;
    #[test]
    fn shape_distinguishes_external_and_generic_closure_results() {
        let r = Type::builtin("Resource");
        let linear_types = Roots::from([Name::new("Resource", 0)]);
        let shapes = Shapes {
            linear_types: &linear_types,
        };
        let f = Type::new(
            TypeNode::Abstraction {
                var_name: Name::new("x", 1),
                var_type: r,
                result: Type::builtin("List"),
                multiplicity: M::Omega,
            },
            default_location(),
        );
        assert!(!shapes.from_type(Some(&f), false).has_ownership());
        assert!(shapes.external_type(Some(&f)).has_ownership());
        assert!(!shapes.fits(&shapes.external_type(Some(&f)), Some(&f), M::Omega));
        assert!(shapes.fits(&shapes.external_type(Some(&f)), Some(&f), M::One));
    }
    #[test]
    fn merge_aligns_formal_loans_and_recursive_opaque_results_collapse() {
        let a = Name::new("a", 1);
        let b = Name::new("b", 2);
        let left = Ownership {
            parameter: Some(a.clone()),
            ..Ownership::default()
        };
        let right = Ownership {
            parameter: Some(b.clone()),
            result: Some(Box::new(Ownership {
                owned: true,
                borrows: Roots::from([b]),
                ..Ownership::default()
            })),
            ..Ownership::default()
        };
        let merged = left.merge(right);
        let linear_types = Roots::new();
        let shapes = Shapes {
            linear_types: &linear_types,
        };
        let collapsed = shapes.recursive_shape(merged, None);
        assert!(collapsed.owned);
        assert_eq!(collapsed.borrows, Roots::from([a]));
        assert!(collapsed.result.is_none());
    }
}
