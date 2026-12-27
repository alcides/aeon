//! Aeon's quantitative type theory semiring and non-semiring markers.
use std::{fmt, str::FromStr};

#[derive(serde::Serialize, serde::Deserialize, Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Multiplicity {
    Zero,
    One,
    Omega,
    Polymorphic,
    Borrow,
}

#[derive(Debug, Eq, PartialEq)]
pub enum MultiplicityError {
    BorrowIsOrderedAccess,
    UnknownToken(String),
}

impl fmt::Display for MultiplicityError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::BorrowIsOrderedAccess => {
                f.write_str("Borrowing is an ordered access, not a QTT multiplicity")
            }
            Self::UnknownToken(token) => write!(f, "Not a multiplicity token: {token:?}"),
        }
    }
}
impl std::error::Error for MultiplicityError {}

impl Multiplicity {
    pub const fn symbol(self) -> &'static str {
        match self {
            Self::Zero => "0",
            Self::One => "1",
            Self::Omega => "ω",
            Self::Polymorphic => "n",
            Self::Borrow => "borrow",
        }
    }

    pub fn combine_usage(self, other: Self) -> Result<Self, MultiplicityError> {
        use Multiplicity::*;
        match (self, other) {
            (Borrow, _) | (_, Borrow) => Err(MultiplicityError::BorrowIsOrderedAccess),
            (Zero, Polymorphic) | (Polymorphic, Zero) => Ok(One),
            (Zero, x) | (x, Zero) => Ok(x),
            _ => Ok(Omega),
        }
    }

    pub fn scale_usage(self, other: Self) -> Result<Self, MultiplicityError> {
        use Multiplicity::*;
        match (self, other) {
            (Borrow, _) | (_, Borrow) => Err(MultiplicityError::BorrowIsOrderedAccess),
            (Polymorphic, x) | (x, Polymorphic) => Ok(x),
            (Zero, _) | (_, Zero) => Ok(Zero),
            (One, x) | (x, One) => Ok(x),
            (Omega, Omega) => Ok(Omega),
        }
    }
}
impl fmt::Display for Multiplicity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.symbol())
    }
}
impl FromStr for Multiplicity {
    type Err = MultiplicityError;
    fn from_str(token: &str) -> Result<Self, Self::Err> {
        match token {
            "0" => Ok(Self::Zero),
            "1" => Ok(Self::One),
            "omega" | "ω" => Ok(Self::Omega),
            "n" => Ok(Self::Polymorphic),
            "borrow" => Ok(Self::Borrow),
            _ => Err(MultiplicityError::UnknownToken(token.into())),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::Multiplicity::*;
    #[test]
    fn borrow_is_never_an_arithmetic_operand() {
        for m in [Zero, One, Omega, Polymorphic, Borrow] {
            assert!(Borrow.combine_usage(m).is_err());
            assert!(m.scale_usage(Borrow).is_err());
        }
    }
    #[test]
    fn polymorphism_is_not_an_ordinary_semiring_multiplier() {
        assert_eq!(Zero.combine_usage(Polymorphic), Ok(One));
        assert_eq!(Polymorphic.scale_usage(Polymorphic), Ok(Polymorphic));
        assert_eq!(Polymorphic.scale_usage(Zero), Ok(Zero));
    }
}
