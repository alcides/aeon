//! Source coordinates and synthesized origins, kept separate.
#[derive(serde::Serialize, serde::Deserialize, Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Position {
    pub line: usize,
    pub column: usize,
}
impl Position {
    pub const ZERO: Self = Self { line: 0, column: 0 };
}

#[derive(serde::Serialize, serde::Deserialize, Clone, Debug, Eq, Hash, PartialEq)]
pub enum Location {
    File {
        file: String,
        start: Position,
        end: Position,
    },
    Synthesized {
        reason: String,
    },
}
impl Location {
    pub fn start(&self) -> Position {
        match self {
            Self::File { start, .. } => *start,
            Self::Synthesized { .. } => Position::ZERO,
        }
    }
    pub fn end(&self) -> Position {
        match self {
            Self::File { end, .. } => *end,
            Self::Synthesized { .. } => Position::ZERO,
        }
    }
}
