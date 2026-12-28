//! Ordered QTT usage algebra. Borrow accesses are not semiring operands;
//! holes retain a lower bound, and opaque FFI is a distinct sticky sentinel.
use crate::{
    multiplicity::{Multiplicity as M, MultiplicityError},
    name::Name,
};
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "tag", rename_all = "snake_case")]
pub enum Moves {
    Exact { mult: M },
    Mismatch { then_uses: usize, else_uses: usize },
    Bottom,
    Deferred { minimum: M },
}
impl Moves {
    pub const ZERO: Self = Self::Exact { mult: M::Zero };
    pub const ONE: Self = Self::Exact { mult: M::One };
    pub fn minimum(self) -> Self {
        match self {
            Self::Deferred { minimum } => Self::Exact { mult: minimum },
            x => x,
        }
    }
    fn consuming(self) -> bool {
        matches!(
            self.minimum(),
            Self::Exact {
                mult: M::One | M::Polymorphic | M::Omega
            }
        )
    }
    fn sequence(self, rhs: Self) -> Result<Self, MultiplicityError> {
        use Moves::*;
        Ok(match (self, rhs) {
            (Bottom, _) | (_, Bottom) => Bottom,
            (m @ Mismatch { .. }, _) | (_, m @ Mismatch { .. }) => m,
            (Exact { mult: a }, Exact { mult: b }) => Exact {
                mult: a.combine_usage(b)?,
            },
            (Deferred { minimum: a }, Exact { mult: b })
            | (Exact { mult: a }, Deferred { minimum: b })
            | (Deferred { minimum: a }, Deferred { minimum: b }) => Deferred {
                minimum: a.combine_usage(b)?,
            },
        })
    }
    fn scale(self, scale: M) -> Result<Self, MultiplicityError> {
        Ok(match self {
            Self::Exact { mult } => Self::Exact {
                mult: scale.scale_usage(mult)?,
            },
            Self::Deferred { minimum } => Self::Deferred {
                minimum: scale.scale_usage(minimum)?,
            },
            other => other,
        })
    }
    fn branch(
        self,
        rhs: Self,
        then_uses: usize,
        else_uses: usize,
    ) -> Result<Self, MultiplicityError> {
        use Moves::*;
        fn rank(m: M) -> Result<u8, MultiplicityError> {
            match m {
                M::Zero => Ok(0),
                M::One | M::Polymorphic => Ok(1),
                M::Omega => Ok(2),
                M::Borrow => Err(MultiplicityError::BorrowIsOrderedAccess),
            }
        }
        let mismatch = Mismatch {
            then_uses,
            else_uses,
        };
        Ok(match (self, rhs) {
            (Bottom, _) | (_, Bottom) => Bottom,
            (m @ Mismatch { .. }, _) | (_, m @ Mismatch { .. }) => m,
            (Deferred { minimum: a }, Deferred { minimum: b }) => Deferred {
                minimum: if rank(a)? >= rank(b)? { a } else { b },
            },
            (Deferred { minimum: a }, Exact { mult: b })
            | (Exact { mult: b }, Deferred { minimum: a }) => {
                if rank(a)? <= rank(b)? {
                    Exact { mult: b }
                } else {
                    mismatch
                }
            }
            (a, b) if a == b => a,
            _ => mismatch,
        })
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ReadAccess {
    pub after_move: bool,
    pub captured: bool,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Usage {
    pub moves: Moves,
    pub read: Option<ReadAccess>,
}
impl Usage {
    pub const ZERO: Self = Self::moves(Moves::ZERO);
    pub const ONE: Self = Self::moves(Moves::ONE);
    pub const READ: Self = Self {
        moves: Moves::ZERO,
        read: Some(ReadAccess {
            after_move: false,
            captured: false,
        }),
    };
    pub const fn moves(moves: Moves) -> Self {
        Self { moves, read: None }
    }
    pub fn sequence(self, rhs: Self) -> Result<Self, MultiplicityError> {
        let read = if self.read.is_some() || rhs.read.is_some() {
            Some(ReadAccess {
                after_move: self.read.is_some_and(|r| r.after_move)
                    || rhs.read.is_some_and(|r| r.after_move)
                    || (rhs.read.is_some() && self.moves.consuming()),
                captured: self.read.is_some_and(|r| r.captured)
                    || rhs.read.is_some_and(|r| r.captured),
            })
        } else {
            None
        };
        Ok(Self {
            moves: self.moves.sequence(rhs.moves)?,
            read,
        })
    }
    pub fn scale(self, scale: M) -> Result<Self, MultiplicityError> {
        Ok(Self {
            moves: self.moves.scale(scale)?,
            read: self.read,
        })
    }
    pub fn branch(
        self,
        rhs: Self,
        then_uses: usize,
        else_uses: usize,
    ) -> Result<Self, MultiplicityError> {
        let read = match (self.read, rhs.read) {
            (Some(a), Some(b)) => Some(ReadAccess {
                after_move: a.after_move || b.after_move,
                captured: a.captured || b.captured,
            }),
            (a, b) => a.or(b),
        };
        Ok(Self {
            moves: self.moves.branch(rhs.moves, then_uses, else_uses)?,
            read,
        })
    }
    pub fn closure_capture(self) -> Self {
        let Some(access) = self.read else { return self };
        if self.moves == Moves::ONE && !access.after_move && !access.captured {
            return Self::ONE;
        }
        if self.moves != Moves::ZERO || access.after_move {
            return Self {
                read: Some(ReadAccess {
                    captured: true,
                    ..access
                }),
                ..self
            };
        }
        self
    }
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Tally {
    pub uses: HashMap<Name, Usage>,
    pub counts: HashMap<Name, usize>,
}
impl Tally {
    pub fn one(name: Name, usage: Usage, count: usize) -> Self {
        Self {
            uses: HashMap::from([(name.clone(), usage)]),
            counts: HashMap::from([(name, count)]),
        }
    }
    pub fn usage(&self, n: &Name) -> Usage {
        self.uses.get(n).copied().unwrap_or(Usage::ZERO)
    }
    pub fn count(&self, n: &Name) -> usize {
        self.counts.get(n).copied().unwrap_or(0)
    }
    pub fn sequence(mut self, rhs: Self) -> Result<Self, MultiplicityError> {
        for (name, value) in rhs.uses {
            let value = self.usage(&name).sequence(value)?;
            self.uses.insert(name, value);
        }
        for (name, count) in rhs.counts {
            *self.counts.entry(name).or_default() += count;
        }
        Ok(self)
    }
    pub fn scale(mut self, scale: M) -> Result<Self, MultiplicityError> {
        match scale {
            M::One | M::Polymorphic => {}
            M::Zero => {
                for use_ in self.uses.values_mut() {
                    if *use_ != Usage::moves(Moves::Bottom) {
                        *use_ = Usage::ZERO;
                    }
                }
                for count in self.counts.values_mut() {
                    *count = 0;
                }
            }
            _ => {
                for use_ in self.uses.values_mut() {
                    *use_ = use_.scale(scale)?;
                }
            }
        }
        Ok(self)
    }
    pub fn branch(self, rhs: Self) -> Result<Self, MultiplicityError> {
        let mut out = Self::default();
        for name in self
            .uses
            .keys()
            .chain(rhs.uses.keys())
            .collect::<HashSet<_>>()
        {
            out.uses.insert(
                name.clone(),
                self.usage(name)
                    .branch(rhs.usage(name), self.count(name), rhs.count(name))?,
            );
        }
        for name in self
            .counts
            .keys()
            .chain(rhs.counts.keys())
            .collect::<HashSet<_>>()
        {
            out.counts
                .insert(name.clone(), self.count(name).max(rhs.count(name)));
        }
        Ok(out)
    }
    pub fn drop_name(mut self, name: &Name) -> Self {
        self.uses.remove(name);
        self.counts.remove(name);
        self
    }
    pub fn alias(mut self, name: &Name, target: &Name) -> Result<Self, MultiplicityError> {
        if name == target {
            return Ok(self.drop_name(name));
        }
        let usage = self.usage(name);
        let count = self.count(name);
        self = self.drop_name(name);
        if usage != Usage::ZERO {
            let new = self.usage(target).sequence(usage)?;
            self.uses.insert(target.clone(), new);
            *self.counts.entry(target.clone()).or_default() += count;
        }
        Ok(self)
    }
}

/// The exact usage-level binder diagnostic, without inventing syntax or
/// source locations. The AST visitor attaches the relevant binder/use sites.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "tag", rename_all = "snake_case")]
pub enum Violation {
    BorrowAfterMove,
    BorrowCapture,
    BorrowTransfer,
    Erased { use_locations: bool },
    Branch { then_uses: usize, else_uses: usize },
    Unused,
    Duplicated { actual_uses: usize, scaled: bool },
}
pub fn binder_violation(mult: M, usage: Usage, count: usize) -> Option<Violation> {
    use Violation::*;
    if matches!(mult, M::Omega | M::Polymorphic) {
        return None;
    }
    if let Some(read) = usage.read {
        if read.after_move {
            return Some(BorrowAfterMove);
        }
        if read.captured {
            return Some(BorrowCapture);
        }
        if mult == M::Zero {
            return Some(Erased {
                use_locations: false,
            });
        }
    }
    if mult == M::Borrow {
        return if matches!(usage.moves.minimum(), Moves::ZERO | Moves::Bottom) {
            None
        } else {
            Some(BorrowTransfer)
        };
    }
    if matches!(
        usage.moves,
        Moves::Bottom | Moves::Deferred { minimum: M::Zero }
    ) {
        return None;
    }
    if let Moves::Mismatch {
        then_uses,
        else_uses,
    } = usage.moves
    {
        return Some(if mult == M::Zero {
            Erased {
                use_locations: true,
            }
        } else {
            Branch {
                then_uses,
                else_uses,
            }
        });
    }
    let moves = usage.moves.minimum();
    if mult == M::Zero {
        return (moves != Moves::ZERO).then_some(Erased {
            use_locations: true,
        });
    }
    match moves {
        Moves::ZERO => Some(Unused),
        Moves::Exact { mult: M::Omega } => Some(Duplicated {
            actual_uses: count.max(1),
            scaled: count < 2,
        }),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn reads_do_not_discharge_linear_use_and_order_survives() {
        assert_eq!(
            binder_violation(M::One, Usage::READ, 1),
            Some(Violation::Unused)
        );
        assert_eq!(
            binder_violation(M::One, Usage::READ.sequence(Usage::ONE).unwrap(), 2),
            None
        );
        assert_eq!(
            binder_violation(M::One, Usage::ONE.sequence(Usage::READ).unwrap(), 2),
            Some(Violation::BorrowAfterMove)
        );
        assert_eq!(
            Usage::READ.sequence(Usage::ONE).unwrap().closure_capture(),
            Usage::ONE
        );
    }
    #[test]
    fn erased_tally_and_hole_bounds_are_distinct_from_ffi_bottom() {
        let n = Name::new("n", 1);
        let read_bottom = Usage {
            moves: Moves::Bottom,
            ..Usage::READ
        };
        assert_eq!(
            Tally::one(n.clone(), read_bottom, 1)
                .scale(M::Zero)
                .unwrap()
                .usage(&n),
            Usage::ZERO
        );
        assert_eq!(
            Tally::one(n.clone(), Usage::moves(Moves::Bottom), 1)
                .scale(M::Zero)
                .unwrap()
                .usage(&n),
            Usage::moves(Moves::Bottom)
        );
        assert_eq!(
            binder_violation(
                M::One,
                Usage::moves(Moves::Deferred { minimum: M::Omega }),
                1
            ),
            Some(Violation::Duplicated {
                actual_uses: 1,
                scaled: true
            })
        );
    }
}
