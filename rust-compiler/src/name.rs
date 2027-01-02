//! Immutable shared identifier values; binder mutation is mediated by
//! explicit SharedName handles in the binding-context layer.
use crate::scripts::superscript;
use num_bigint::BigInt;
use std::{cmp::Ordering, fmt, sync::Arc};

#[derive(serde::Serialize, serde::Deserialize, Clone, Debug, Eq, Hash, PartialEq)]
#[serde(transparent)]
pub struct Name(Arc<NameValue>);

#[derive(serde::Serialize, serde::Deserialize, Debug, Eq, Hash, PartialEq)]
struct NameValue {
    #[serde(deserialize_with = "deserialize_name_text")]
    text: String,
    #[serde(with = "crate::decimal")]
    id: BigInt,
}

impl Name {
    pub fn new(text: &str, id: impl Into<BigInt>) -> Self {
        // Python str.strip also includes ASCII information separators, unlike
        // Rust char::is_whitespace. Both operate on Unicode scalar values here.
        Self(Arc::new(NameValue {
            text: text
                .trim_matches(|c: char| c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&c))
                .into(),
            id: id.into(),
        }))
    }
    pub fn unresolved(text: &str) -> Self {
        Self::new(text, -1)
    }
    pub fn pretty(&self) -> &str {
        &self.0.text
    }
    pub fn id(&self) -> &BigInt {
        &self.0.id
    }
    /// Clones preserve the same immutable name identity; equal separately
    /// constructed values need not share an allocation.
    pub fn same_identity(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
    /// Python orders names only by id, even for textually different names.
    /// Keep this an explicit operation: it is not a total order consistent with Eq.
    pub fn compare_id(&self, other: &Self) -> Ordering {
        self.0.id.cmp(&other.0.id)
    }
}
impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.0.id == BigInt::from(0) {
            f.write_str(&self.0.text)
        } else if self.0.id == BigInt::from(-1) {
            write!(f, "{}?", self.0.text)
        } else {
            write!(f, "{}{}", self.0.text, superscript(&self.0.id.to_string()))
        }
    }
}

#[derive(Debug, Default)]
pub struct FreshCounter(BigInt);
impl FreshCounter {
    pub fn count(&self) -> &BigInt {
        &self.0
    }
    /// Restore the end of an authenticated compiler allocation interval.
    /// A cache hit must never roll back the compilation-local allocator.
    pub(crate) fn advance_to(&mut self, end: &BigInt) -> bool {
        if end < &self.0 {
            return false;
        }
        self.0 = end.clone();
        true
    }
    pub fn fresh(&mut self) -> BigInt {
        self.0 += 1;
        self.0.clone()
    }
}

fn deserialize_name_text<'de, D: serde::Deserializer<'de>>(d: D) -> Result<String, D::Error> {
    let text = <String as serde::Deserialize>::deserialize(d)?;
    Ok(Name::new(&text, 0).pretty().to_owned())
}
