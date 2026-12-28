//! Native full program-grammar parsing: proof layout, contextual scanning,
//! dot postlexing, LALR recognition and position-bearing syntax tree.
//! Semantic TreeToSugar actions live in surface_transform.
use crate::core_parser::{Cst, ParseError, Point, Table, parse_tree_with};
use crate::proof_layout;
use serde::{Deserialize, Serialize};
use std::sync::OnceLock;

#[derive(Deserialize)]
struct Tables {
    table: Table,
    tree_rules: Vec<TreeRule>,
    diagnostic_groups: Vec<(Vec<String>, String)>,
    #[serde(default)]
    nonprintable: Vec<(u32, u32)>,
    #[serde(default)]
    word: Vec<(u32, u32)>,
}
#[derive(Deserialize)]
struct TreeRule {
    inline: bool,
    flatten: Vec<usize>,
    placeholders: Vec<bool>,
}
static TABLES: OnceLock<Tables> = OnceLock::new();
fn tables() -> &'static Tables {
    TABLES.get_or_init(|| {
        serde_json::from_str(include_str!("generated/surface_tables.json"))
            .expect("generated surface tables")
    })
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SurfaceStart {
    Program,
    Expression,
    Type,
}
static EXPRESSION_TABLES: OnceLock<Tables> = OnceLock::new();
static TYPE_TABLES: OnceLock<Tables> = OnceLock::new();
fn tables_for(start: SurfaceStart) -> &'static Tables {
    match start {
        SurfaceStart::Program => tables(),
        SurfaceStart::Expression => EXPRESSION_TABLES.get_or_init(|| {
            serde_json::from_str(include_str!("generated/surface_expression_tables.json"))
                .expect("generated expression tables")
        }),
        SurfaceStart::Type => TYPE_TABLES.get_or_init(|| {
            serde_json::from_str(include_str!("generated/surface_type_tables.json"))
                .expect("generated type tables")
        }),
    }
}
fn contains_scalar(ranges: &[(u32, u32)], c: char) -> bool {
    let n = c as u32;
    let i = ranges.partition_point(|&(_, end)| end < n);
    ranges.get(i).is_some_and(|&(start, _)| start <= n)
}
pub(crate) fn python_word(c: char) -> bool {
    contains_scalar(&tables().word, c)
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
pub struct SourcePoint(pub usize, pub usize, pub usize);
impl From<Point> for SourcePoint {
    fn from(p: Point) -> Self {
        Self(p.line, p.column, p.offset)
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
pub struct Span(pub SourcePoint, pub SourcePoint);
#[derive(Debug)]
pub struct SyntaxNode {
    pub kind: SyntaxKind,
    pub children: Vec<usize>,
    pub span: Option<Span>,
    pub container: Option<Span>,
}
#[derive(Debug, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum SyntaxKind {
    Rule { name: String },
    Token { name: String, text: String },
    Missing,
}
/// Nodes own their text; their scalar coordinates index the layout-expanded
/// source. Children are arena indices, not recursive Rust allocations.
#[derive(Debug)]
pub struct ProgramSyntax {
    pub nodes: Vec<SyntaxNode>,
    pub root: usize,
}
#[derive(Serialize)]
pub struct SyntaxEntry<'a> {
    #[serde(flatten)]
    pub kind: &'a SyntaxKind,
    pub child_count: usize,
    pub span: Option<Span>,
    pub container: Option<Span>,
}
impl ProgramSyntax {
    /// Canonical preorder tree, independent of arena layout and without
    /// recursive serialization on large input.
    pub fn entries(&self) -> Vec<SyntaxEntry<'_>> {
        let mut result = vec![];
        let mut stack = vec![self.root];
        while let Some(i) = stack.pop() {
            let n = &self.nodes[i];
            result.push(SyntaxEntry {
                kind: &n.kind,
                child_count: n.children.len(),
                span: n.span,
                container: n.container,
            });
            stack.extend(n.children.iter().rev().copied());
        }
        result
    }
}
pub fn parse_program(source: &str) -> Result<ProgramSyntax, ParseError> {
    parse_syntax(source, SurfaceStart::Program)
}
pub fn parse_syntax(source: &str, start: SurfaceStart) -> Result<ProgramSyntax, ParseError> {
    let tables = tables_for(start);
    let t = &tables.table;
    let layout = proof_layout::expand(source);
    let raw = parse_tree_with(t, &layout, true)?;
    let mut arena: Vec<SyntaxNode> = vec![];
    let mut values: Vec<usize> = vec![];
    for item in raw.nodes {
        match item {
            Cst::Token(tok) => {
                let span = Some(Span(tok.point.into(), tok.end.into()));
                values.push(arena.len());
                arena.push(SyntaxNode {
                    kind: SyntaxKind::Token {
                        name: t.symbols[tok.kind].clone(),
                        text: tok.text.into(),
                    },
                    children: vec![],
                    span,
                    container: span,
                });
            }
            Cst::Node(rid, children) => {
                let rule = &t.rules[rid];
                let meta = &tables.tree_rules[rid];
                let first = children
                    .iter()
                    .find_map(|&x| arena[values[x]].container.map(|s| s.0));
                let last = children
                    .iter()
                    .rev()
                    .find_map(|&x| arena[values[x]].container.map(|s| s.1));
                let whole = first.zip(last).map(|(a, b)| Span(a, b));
                let mut filtered = vec![];
                let mut positions = meta.placeholders.iter().peekable();
                for (i, &raw_child) in children.iter().enumerate() {
                    while positions.next_if_eq(&&true).is_some() {
                        filtered.push(arena.len());
                        arena.push(SyntaxNode {
                            kind: SyntaxKind::Missing,
                            children: vec![],
                            span: None,
                            container: None,
                        });
                    }
                    positions.next();
                    if !rule.3.contains(&i) {
                        continue;
                    }
                    let child = values[raw_child];
                    if meta.flatten.contains(&i) {
                        filtered.append(&mut arena[child].children);
                    } else {
                        filtered.push(child);
                    }
                }
                for _ in positions.filter(|&&p| p) {
                    filtered.push(arena.len());
                    arena.push(SyntaxNode {
                        kind: SyntaxKind::Missing,
                        children: vec![],
                        span: None,
                        container: None,
                    });
                }
                if meta.inline && filtered.len() == 1 {
                    let child = filtered[0];
                    if matches!(arena[child].kind, SyntaxKind::Rule { .. }) && whole.is_some() {
                        if arena[child].span.is_none() {
                            arena[child].span = whole;
                        }
                        arena[child].container = whole;
                    }
                    values.push(child);
                } else {
                    values.push(arena.len());
                    arena.push(SyntaxNode {
                        kind: SyntaxKind::Rule {
                            name: rule.1.clone(),
                        },
                        children: filtered,
                        span: whole,
                        container: whole,
                    });
                }
            }
        }
    }
    Ok(ProgramSyntax {
        nodes: arena,
        root: values[raw.root],
    })
}

/// User-facing diagnostic using original (unexpanded) text, as in Aeon.
/// Grammar category starters are derived by the development generator.
#[derive(Debug, Serialize)]
pub struct SyntaxDiagnostic {
    pub message: String,
    pub location: crate::location::Location,
    pub source_line: String,
}
fn label(name: &str) -> Option<&'static str> {
    Some(match name {
        "ID" | "CNAME" => "a name",
        "QUALIFIED_ID" => "a qualified name",
        "MODULE_PATH" => "a module name",
        "TYPENAME" => "a type name",
        "INTLIT" => "an integer",
        "FLOATLIT" => "a number",
        "BOOLLIT" => "a Boolean",
        "ESCAPED_STRING" => "a quoted string",
        "HOLE" => "a synthesis hole",
        "DOT_ID" => "a constructor name",
        "METHOD_DOT" => "a method name",
        "OPSECTION" => "an operator in parentheses",
        "TACTIC_CMD" => "a proof tactic",
        "MULT" => "a multiplicity",
        "_ARROW" => "`->`",
        "_FATARROW" => "`=>`",
        "_PIPE" => "`|`",
        "_NEQ" => "`!=`",
        "_LE" => "`<=`",
        "_GE" => "`>=`",
        "$END" => "end of file",
        _ => return None,
    })
}
pub(crate) fn python_nonprintable(c: char) -> bool {
    contains_scalar(&tables().nonprintable, c)
}
fn repr_character(c: char) -> String {
    let value = match c {
        '\n' => "\\n".into(),
        '\r' => "\\r".into(),
        '\t' => "\\t".into(),
        '\\' => "\\\\".into(),
        '\'' => return "\"'\"".into(),
        c if python_nonprintable(c) => {
            let n = c as u32;
            if n <= 0xff {
                format!("\\x{n:02x}")
            } else if n <= 0xffff {
                format!("\\u{n:04x}")
            } else {
                format!("\\U{n:08x}")
            }
        }
        c => c.to_string(),
    };
    format!("'{value}'")
}
pub fn syntax_diagnostic(
    error: &ParseError,
    source: &str,
    filename: &str,
) -> Option<SyntaxDiagnostic> {
    syntax_diagnostic_for(error, source, filename, SurfaceStart::Program)
}
pub fn syntax_diagnostic_for(
    error: &ParseError,
    source: &str,
    filename: &str,
    start: SurfaceStart,
) -> Option<SyntaxDiagnostic> {
    use crate::location::{Location, Position};
    let context = error.surface_context.as_ref()?;
    let eof = error.token_type.as_deref() == Some("$END");
    let lines: Vec<&str> = source.split('\n').collect();
    let line = if eof {
        lines.len()
    } else {
        error.line.unwrap_or(1).max(1)
    };
    let line = if source.is_empty() {
        line
    } else {
        line.min(lines.len())
    };
    let source_line = lines.get(line - 1).copied().unwrap_or("");
    let width = source_line.chars().count() + 1;
    let column = if eof {
        width
    } else {
        error.column.unwrap_or(1).max(1)
    };
    let column = if source.is_empty() {
        column
    } else {
        column.min(width)
    };
    let expected: &[String] = if context.accepted.is_empty() {
        &error.expected
    } else {
        &context.accepted
    };
    let token = error
        .token
        .as_deref()
        .map(str::to_owned)
        .or_else(|| context.character.map(|c| c.to_string()))
        .unwrap_or_default();
    let found = if eof {
        "end of file".into()
    } else {
        format!("`{token}`")
    };
    let closers: Vec<_> = [("RPAR", ")"), ("RSQB", "]"), ("RBRACE", "}")]
        .into_iter()
        .filter(|(k, _)| expected.iter().any(|e| e == k))
        .collect();
    let tables = tables_for(start);
    let mut categories = Vec::new();
    for (starters, label) in &tables.diagnostic_groups {
        if starters.iter().all(|s| expected.contains(s)) && !categories.contains(&label.as_str()) {
            categories.push(label.as_str());
        }
    }
    let previous = &context.previous;
    let message = if error.category == "UnexpectedCharacters" {
        let repr = context.character.map(repr_character).unwrap_or_default();
        let mut message = format!("Unexpected character {repr}.");
        if token == "\"" {
            message.push_str(" The string is not closed or contains an invalid escape; check its closing quote and escapes.");
        }
        message
    } else if closers.len() == 1 && (eof || matches!(token.as_str(), ";" | ")" | "]" | "}")) {
        format!("Expected `{}` before {found}.", closers[0].1)
    } else if !categories.is_empty() {
        let after = if previous.is_empty() {
            String::new()
        } else {
            format!(" after `{previous}`")
        };
        format!(
            "Expected {}{after}, but found {found}.",
            categories.join(" or ")
        )
    } else {
        let mut choices = std::collections::BTreeSet::new();
        for name in expected {
            if let Some(value) = label(name) {
                choices.insert(value.to_owned());
            } else if let Some(value) = tables
                .table
                .symbols
                .iter()
                .position(|k| k == name)
                .and_then(|id| tables.table.literals.get(&id))
            {
                choices.insert(format!("`{value}`"));
            }
        }
        let mut msg = format!("Unexpected {found}.");
        if choices.is_empty() {
            msg.push_str(" Check the surrounding expression or declaration.");
        } else {
            msg.push_str(" Expected ");
            msg.push_str(
                &choices
                    .iter()
                    .take(5)
                    .cloned()
                    .collect::<Vec<_>>()
                    .join(", "),
            );
            msg.push_str(if choices.len() > 5 {
                ", or another valid continuation."
            } else {
                "."
            });
        }
        msg
    };
    let end = if eof {
        column
    } else {
        column
            + token
                .split('\n')
                .next()
                .unwrap_or("")
                .chars()
                .count()
                .max(1)
    };
    Some(SyntaxDiagnostic {
        message,
        location: Location::File {
            file: filename.into(),
            start: Position { line, column },
            end: Position { line, column: end },
        },
        source_line: source_line.into(),
    })
}
impl SyntaxDiagnostic {
    pub fn render(&self) -> String {
        let crate::location::Location::File { file, start, .. } = &self.location else {
            unreachable!("syntax diagnostic file location")
        };
        fn expanded(s: impl Iterator<Item = char>) -> String {
            let mut out = String::new();
            let mut column = 0;
            for c in s {
                if c == '\t' {
                    let width = 4 - column % 4;
                    out.extend(std::iter::repeat_n(' ', width));
                    column += width;
                } else {
                    out.push(c);
                    if matches!(c, '\n' | '\r') {
                        column = 0;
                    } else {
                        column += 1;
                    }
                }
            }
            out
        }
        let name = if file.is_empty() {
            String::new()
        } else {
            format!("{file}:")
        };
        let padding = expanded(self.source_line.chars().take(start.column - 1))
            .chars()
            .count();
        format!(
            ">>> Syntax error at {name}{}:{}:\n    {}\n    {}\n    {}^",
            start.line,
            start.column,
            self.message,
            expanded(self.source_line.chars()),
            " ".repeat(padding)
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn rule<'a>(tree: &'a ProgramSyntax, name: &str) -> &'a SyntaxNode {
        tree.nodes
            .iter()
            .find(|n| matches!(&n.kind,SyntaxKind::Rule{name:n} if n==name))
            .expect("rule")
    }
    #[test]
    fn method_dot_is_attached_not_constructor() {
        let attached = parse_program("def f:Int:= f 1.toString").unwrap();
        assert!(attached.entries().iter().any(|e|matches!(e.kind,SyntaxKind::Token {name,text} if name=="METHOD_DOT" && text==".toString")));
        let spaced = parse_program("def f:Int:= f .Ctor").unwrap();
        assert!(spaced.entries().iter().any(
            |e| matches!(e.kind,SyntaxKind::Token {name,text} if name=="DOT_ID" && text==".Ctor")
        ));
    }
    #[test]
    fn nested_spans_and_surface_left_association() {
        let tree = parse_program("def f:Int := (1 + 2) *\n  3").unwrap();
        let addition = rule(&tree, "binop_plus");
        let product = rule(&tree, "binop_mult");
        assert_eq!(
            addition.span,
            Some(Span(SourcePoint(1, 15, 14), SourcePoint(1, 20, 19)))
        );
        assert_eq!(
            product.span,
            Some(Span(SourcePoint(1, 14, 13), SourcePoint(2, 4, 26)))
        );
        let t = parse_program("def f:Int:=1-2-3").unwrap();
        let minus = t
            .entries()
            .iter()
            .filter(|e| matches!(e.kind,SyntaxKind::Rule{name} if name=="binop_minus"))
            .count();
        assert_eq!(minus, 2);
        let outer = t
            .nodes
            .iter()
            .rev()
            .find(|n| matches!(&n.kind,SyntaxKind::Rule{name} if name=="binop_minus"))
            .unwrap();
        assert!(
            matches!(&t.nodes[outer.children[0]].kind,SyntaxKind::Rule{name} if name=="binop_minus")
        );
    }
    #[test]
    fn proof_layout_and_optional_placeholder() {
        let layout = proof_layout::expand("theorem q : true := by\n  simp []\n");
        assert_eq!(layout, "theorem q : true := by (\n  simp [])\n");
        let tree = parse_program("theorem q : true := by\n  simp []\n").unwrap();
        assert!(
            tree.entries()
                .iter()
                .any(|e| matches!(e.kind, SyntaxKind::Missing))
        );
    }
    #[test]
    fn user_diagnostics_preserve_scalar_columns_and_eof() {
        let source = "def x:String := \"é😀\" +;";
        let error = parse_program(source).unwrap_err();
        let diag = syntax_diagnostic(&error, source, "test.ae").unwrap();
        assert_eq!(
            diag.message,
            "Expected an expression after `+`, but found `;`."
        );
        assert_eq!(
            diag.location.start(),
            crate::location::Position {
                line: 1,
                column: 23
            }
        );
        let source = "def f:Int :=\n\n";
        let error = parse_program(source).unwrap_err();
        let diag = syntax_diagnostic(&error, source, "test.ae").unwrap();
        assert_eq!(
            diag.location.start(),
            crate::location::Position { line: 3, column: 1 }
        );
        assert_eq!(diag.location.start(), diag.location.end());
    }
}
