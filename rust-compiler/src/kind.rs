//! Kinding, including contravariant domains and covariant codomains.
use std::fmt;

#[derive(serde::Serialize, serde::Deserialize, Clone, Debug, Eq, Hash, PartialEq)]
pub enum Kind {
    Base,
    Star,
    Arrow(Box<Kind>, Box<Kind>),
}
impl Kind {
    pub fn arrow(domain: Self, codomain: Self) -> Self {
        Self::Arrow(Box::new(domain), Box::new(codomain))
    }
    pub fn compatible_with(&self, expected: &Self) -> bool {
        match (self, expected) {
            (Self::Arrow(a, b), Self::Arrow(c, d)) => c.compatible_with(a) && b.compatible_with(d),
            (Self::Base, Self::Star) => true,
            _ => self == expected,
        }
    }
    pub fn constructor_kind(parameters: impl DoubleEndedIterator<Item = Self>) -> Self {
        parameters.rev().fold(Self::Base, |result, parameter| {
            Self::arrow(parameter, result)
        })
    }
    pub fn to_source(&self) -> String {
        self.render(true)
    }
    fn render(&self, source: bool) -> String {
        match self {
            Self::Base => if source { "B" } else { "Β" }.into(),
            Self::Star => if source { "*" } else { "★" }.into(),
            Self::Arrow(domain, codomain) => {
                let left = domain.render(source);
                let right = codomain.render(source);
                if matches!(**domain, Self::Arrow(..)) {
                    format!("({left}) -> {right}")
                } else {
                    format!("{left} -> {right}")
                }
            }
        }
    }
}
impl fmt::Display for Kind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.render(false))
    }
}
#[cfg(test)]
mod tests {
    use super::Kind;
    use super::Kind::*;
    #[test]
    fn variance_and_associativity() {
        assert!(Base.compatible_with(&Star));
        assert!(!Star.compatible_with(&Base));
        assert!(Kind::arrow(Star, Base).compatible_with(&Kind::arrow(Base, Star)));
        assert!(!Kind::arrow(Base, Star).compatible_with(&Kind::arrow(Star, Base)));
        assert_eq!(
            Kind::arrow(Kind::arrow(Base, Star), Base).to_source(),
            "(B -> *) -> B"
        );
    }
}
