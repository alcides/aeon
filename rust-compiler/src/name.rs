//! Immutable identifier values. Shared mutable binder identities and rename
//! invalidation belong to the subsequent binding/context migration.
use crate::scripts::superscript;
use num_bigint::BigInt;
use std::{cmp::Ordering, fmt};

#[derive(serde::Serialize, serde::Deserialize, Clone, Debug, Eq, Hash, PartialEq)]
pub struct Name {
    #[serde(deserialize_with = "deserialize_name_text")]
    text: String,
    #[serde(with = "crate::decimal")]
    id: BigInt,
}

impl Name {
    pub fn new(text: &str, id: impl Into<BigInt>) -> Self {
        // Python str.strip also includes ASCII information separators, unlike
        // Rust char::is_whitespace. Both operate on Unicode scalar values here.
        Self {
            text: text
                .trim_matches(|c: char| c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&c))
                .into(),
            id: id.into(),
        }
    }
    pub fn unresolved(text: &str) -> Self {
        Self::new(text, -1)
    }
    pub fn pretty(&self) -> &str {
        &self.text
    }
    pub fn id(&self) -> &BigInt {
        &self.id
    }
    /// Python orders names only by id, even for textually different names.
    /// Keep this an explicit operation: it is not a total order consistent with Eq.
    pub fn compare_id(&self, other: &Self) -> Ordering {
        self.id.cmp(&other.id)
    }
}
impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.id == BigInt::from(0) {
            f.write_str(&self.text)
        } else if self.id == BigInt::from(-1) {
            write!(f, "{}?", self.text)
        } else {
            write!(f, "{}{}", self.text, superscript(&self.id.to_string()))
        }
    }
}

#[derive(Debug, Default)]
pub struct FreshCounter(BigInt);
impl FreshCounter {
    pub fn count(&self) -> &BigInt {
        &self.0
    }
    pub fn fresh(&mut self) -> BigInt {
        self.0 += 1;
        self.0.clone()
    }
}

fn deserialize_name_text<'de, D: serde::Deserializer<'de>>(d: D) -> Result<String, D::Error> {
    let text = <String as serde::Deserialize>::deserialize(d)?;
    Ok(Name::new(&text, 0).text)
}
