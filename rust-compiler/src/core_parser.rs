//! Native table-driven lexer/parser for aeon/core/aeon_core.lark.
//! Tables encode the reference grammar's LALR conflict resolution and
//! contextual scanner sets. They are generated at development time, not at
//! runtime. No Python process or interpreter is used by this module.
use crate::{
    ast::{
        self, AstError, DecimalInt, Liquid, LiquidNode, Literal, Term, TermNode, Type, TypeNode,
    },
    kind::Kind,
    multiplicity::Multiplicity,
    name::Name,
};
use serde::{Deserialize, Serialize};
use std::{collections::BTreeMap, sync::OnceLock};

#[derive(Deserialize)]
struct TableSet {
    expression: Table,
    #[serde(rename = "type")]
    ty: Table,
}
#[derive(Deserialize)]
pub(crate) struct Table {
    pub(crate) symbols: Vec<String>,
    pub(crate) literals: BTreeMap<usize, String>,
    regex: BTreeMap<usize, String>,
    ignored: Vec<usize>,
    pub(crate) rules: Vec<Rule>,
    end: usize,
    root_lexer: usize,
    lexers: Vec<Lexer>,
    states: Vec<State>,
}
#[derive(Deserialize)]
pub(crate) struct Rule(
    pub(crate) usize,
    pub(crate) String,
    pub(crate) usize,
    pub(crate) Vec<usize>,
);
#[derive(Deserialize)]
struct Lexer(Vec<usize>, Vec<(usize, usize)>);
#[derive(Deserialize)]
struct State(usize, Vec<(usize, i32)>);
static TABLES: OnceLock<TableSet> = OnceLock::new();
fn tables() -> &'static TableSet {
    TABLES.get_or_init(|| {
        serde_json::from_str(include_str!("generated/core_tables.json"))
            .expect("generated core grammar tables")
    })
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct ParseError {
    pub category: &'static str,
    pub line: Option<usize>,
    pub column: Option<usize>,
    pub offset: Option<usize>,
    pub token: Option<Box<str>>,
    pub token_type: Option<Box<str>>,
    pub expected: Box<[String]>,
    #[serde(skip)]
    pub(crate) surface_context: Option<Box<SurfaceErrorContext>>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct SurfaceErrorContext {
    pub(crate) accepted: Vec<String>,
    pub(crate) previous: String,
    pub(crate) character: Option<char>,
}
impl ParseError {
    fn semantic(category: &'static str) -> Self {
        Self {
            category,
            line: None,
            column: None,
            offset: None,
            token: None,
            token_type: None,
            expected: Box::default(),
            surface_context: None,
        }
    }
    fn transform() -> Self {
        Self::semantic("VisitError")
    }
    fn resource() -> Self {
        Self::semantic("ResourceLimit")
    }
}
impl std::fmt::Display for ParseError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if let (Some(line), Some(col)) = (self.line, self.column) {
            write!(f, "{} at {line}:{col}", self.category)
        } else {
            f.write_str(self.category)
        }
    }
}
impl std::error::Error for ParseError {}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
pub(crate) struct Point {
    pub(crate) offset: usize,
    pub(crate) line: usize,
    pub(crate) column: usize,
}
impl Default for Point {
    fn default() -> Self {
        Self {
            offset: 0,
            line: 1,
            column: 1,
        }
    }
}
#[derive(Clone, Debug)]
pub(crate) struct Token<'a> {
    pub(crate) kind: usize,
    pub(crate) text: &'a str,
    pub(crate) point: Point,
    pub(crate) end: Point,
}
struct Cursor<'a> {
    source: &'a str,
    byte: usize,
    point: Point,
    last: Point,
}
impl<'a> Cursor<'a> {
    fn new(source: &'a str) -> Self {
        Self {
            source,
            byte: 0,
            point: Point::default(),
            last: Point::default(),
        }
    }
    fn rest(&self) -> &'a str {
        &self.source[self.byte..]
    }
    fn consume(&mut self, bytes: usize) {
        let s = &self.rest()[..bytes];
        for c in s.chars() {
            self.point.offset += 1;
            if c == '\n' {
                self.point.line += 1;
                self.point.column = 1;
            } else {
                self.point.column += 1;
            }
        }
        self.byte += bytes;
    }
}
fn digit_run(s: &[u8], start: usize) -> usize {
    let mut i = start;
    while s.get(i).is_some_and(u8::is_ascii_digit) {
        i += 1;
    }
    i
}
fn exponent(s: &[u8], start: usize) -> Option<usize> {
    if !matches!(s.get(start), Some(b'e' | b'E')) {
        return None;
    }
    let mut i = start + 1;
    if matches!(s.get(i), Some(b'+' | b'-')) {
        i += 1;
    }
    let end = digit_run(s, i);
    (end > i).then_some(end)
}
fn signed_float(s: &str) -> Option<usize> {
    let b = s.as_bytes();
    let i = usize::from(matches!(b.first(), Some(b'+' | b'-')));
    let d = digit_run(b, i);
    if d > i
        && let Some(end) = exponent(b, d)
    {
        return Some(end);
    }
    if b.get(d) != Some(&b'.') {
        return None;
    }
    let after = digit_run(b, d + 1);
    if d == i && after == d + 1 {
        return None;
    }
    Some(exponent(b, after).unwrap_or(after))
}
fn identifier(s: &str) -> Option<usize> {
    let b = s.as_bytes();
    if b.first()
        .is_some_and(|c| c.is_ascii_alphabetic() || *c == b'_')
    {
        let mut i = 1;
        while b
            .get(i)
            .is_some_and(|c| c.is_ascii_alphanumeric() || *c == b'_')
        {
            i += 1;
        }
        return Some(i);
    }
    if b.first() != Some(&b'(') {
        return None;
    }
    let mut i = 1;
    while i <= 3 && b.get(i).is_some_and(|c| b"+=><!*-&|".contains(c)) {
        i += 1;
    }
    if i > 1 && b.get(i) == Some(&b')') {
        Some(i + 1)
    } else {
        None
    }
}
fn quoted(s: &str) -> Option<usize> {
    if !s.starts_with('"') {
        return None;
    }
    let mut backslashes = 0;
    for (i, c) in s.char_indices().skip(1) {
        if c == '\n' {
            return None;
        }
        if c == '"' && backslashes % 2 == 0 {
            return Some(i + 1);
        }
        if c == '\\' {
            backslashes += 1;
        } else {
            backslashes = 0;
        }
    }
    None
}
fn whitespace(s: &str, python: bool) -> usize {
    s.char_indices()
        .take_while(|(_, c)| {
            if python {
                c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(c)
            } else {
                matches!(c, ' ' | '\t' | '\u{c}' | '\r' | '\n')
            }
        })
        .map(|(i, c)| i + c.len_utf8())
        .last()
        .unwrap_or(0)
}
fn alternatives(s: &str, values: &[&str]) -> Option<usize> {
    values.iter().find(|x| s.starts_with(**x)).map(|x| x.len())
}
fn ident_byte(c: u8) -> bool {
    c.is_ascii_alphanumeric() || c == b'_'
}
fn cname(s: &str) -> Option<usize> {
    let first = *s.as_bytes().first()?;
    if !(first.is_ascii_alphabetic() || first == b'_') {
        return None;
    }
    Some(s.bytes().take_while(|&b| ident_byte(b)).count())
}
fn dotted_name(s: &str, require_dot: bool) -> Option<usize> {
    let first = cname(s)?;
    let mut end = first;
    while let Some(n) = s[end..].strip_prefix('.').and_then(cname) {
        end += n + 1;
    }
    (!require_dot || end > first).then_some(end)
}
fn surface_identifier(s: &str) -> Option<usize> {
    if let Some(n) = cname(s) {
        return Some(n);
    }
    let b = s.as_bytes();
    if b.first() != Some(&b'(') {
        return None;
    }
    let mut i = 1;
    while i <= 3 && b.get(i).is_some_and(|c| b"+=><!*-&|$".contains(c)) {
        i += 1;
    }
    (i > 1 && b.get(i) == Some(&b')')).then_some(i + 1)
}
fn surface_float(s: &str) -> Option<usize> {
    let b = s.as_bytes();
    let i = usize::from(matches!(b.first(), Some(b'+' | b'-')));
    let d = digit_run(b, i);
    if b.get(d) == Some(&b'.') {
        let after = digit_run(b, d + 1);
        if after > d + 1 {
            return Some(exponent(b, after).unwrap_or(after));
        }
        if d > i {
            let end = exponent(b, after).unwrap_or(after);
            if !b.get(end).is_some_and(|&c| ident_byte(c) || c == b'.') {
                return Some(end);
            }
        }
        None
    } else if d > i {
        exponent(b, d)
    } else {
        None
    }
}
fn surface_mult(s: &str) -> Option<usize> {
    for word in ["borrow", "n"] {
        if let Some(rest) = s.strip_prefix(word) {
            let n = rest
                .bytes()
                .take_while(|&c| matches!(c, b' ' | b'\t'))
                .count();
            if n > 0
                && rest
                    .as_bytes()
                    .get(n)
                    .is_some_and(|&c| c.is_ascii_alphabetic() || c == b'_')
            {
                return Some(word.len());
            }
        }
    }
    alternatives(s, &["omega", "0", "1", "ω"])
}
fn match_len(t: &Table, id: usize, s: &str, surface: bool) -> Option<usize> {
    if let Some(lit) = t.literals.get(&id) {
        return s.starts_with(lit).then_some(lit.len());
    }
    // These are the only regex terminals in the source core grammar. The
    // generation check rejects changes to their patterns until this code is
    // updated; string matching is native even for the lookbehind pattern.
    if !t.regex.contains_key(&id) {
        return None;
    }
    match t.symbols[id].as_str() {
        "BOOLLIT" => ["false", "true"]
            .iter()
            .find(|x| {
                s.starts_with(**x)
                    && (!surface || !s.as_bytes().get(x.len()).is_some_and(|&c| ident_byte(c)))
            })
            .map(|x| x.len()),
        "MULT" => surface_mult(s),
        "FLOATLIT" => {
            if surface {
                surface_float(s)
            } else {
                signed_float(s)
            }
        }
        "ID" => {
            if surface {
                surface_identifier(s)
            } else {
                identifier(s)
            }
        }
        "CNAME" => cname(s),
        "TYPENAME" => {
            let n = s.bytes().take_while(u8::is_ascii_alphanumeric).count();
            (n > 0).then_some(n)
        }
        "MODULE_PATH" | "QUALIFIED_ID" => dotted_name(s, t.symbols[id] == "QUALIFIED_ID"),
        "DOT_ID" => cname(s.strip_prefix('.')?).map(|n| n + 1),
        "TACTIC_CMD" => alternatives(
            s,
            &[
                "choose_literal",
                "constructor",
                "assumption",
                "by_cases",
                "apply?",
                "split",
                "inst",
            ],
        ),
        "OPSECTION" => alternatives(
            s,
            &[
                "(==)", "(!=)", "(<=)", "(>=)", "(&&)", "(||)", "(=)", "(≠)", "(≤)", "(≥)", "(<)",
                "(>)", "(+)", "(-)", "(*)", "(/)", "(%)",
            ],
        ),
        "HOLE" => cname(s.strip_prefix('?')?).map(|n| n + 1),
        "_ARROW" => alternatives(s, &["->", "→"]),
        "_FATARROW" => alternatives(s, &["=>", "⇒", "↦"]),
        "_NEQ" => alternatives(s, &["!=", "≠"]),
        "_LE" => alternatives(s, &["<=", "≤"]),
        "_GE" => alternatives(s, &[">=", "≥"]),
        "ESCAPED_STRING" => quoted(s),
        "INTLIT" => {
            let n = digit_run(s.as_bytes(), 0);
            (n > 0).then_some(n)
        }
        "_PIPE" => {
            if s.starts_with("where") {
                Some(5)
            } else if s.starts_with('|') {
                Some(1)
            } else {
                None
            }
        }
        "WS" => {
            let n = whitespace(s, false);
            (n > 0).then_some(n)
        }
        "COMMENT" => {
            let n = whitespace(s, true);
            if s[n..].starts_with('#') && (!surface || !s[n..].starts_with("#[")) {
                Some(n + s[n..].find('\n').unwrap_or(s.len() - n))
            } else {
                None
            }
        }
        _ => None,
    }
}
fn scan<'a>(
    t: &Table,
    lexer: usize,
    c: &mut Cursor<'a>,
    surface: bool,
) -> Result<Option<Token<'a>>, Point> {
    let Lexer(order, unless) = &t.lexers[lexer];
    loop {
        let s = c.rest();
        if s.is_empty() {
            return Ok(None);
        }
        let Some((mut id, len)) = order
            .iter()
            .find_map(|&id| match_len(t, id, s, surface).map(|len| (id, len)))
        else {
            return Err(c.point);
        };
        let point = c.point;
        let text = &s[..len];
        c.consume(len);
        if t.ignored.contains(&id) {
            continue;
        }
        if let Some((_, literal)) = unless
            .iter()
            .find(|(re, lit)| *re == id && t.literals.get(lit).is_some_and(|val| val == text))
        {
            id = *literal;
        }
        c.last = point;
        return Ok(Some(Token {
            kind: id,
            text,
            point,
            end: c.point,
        }));
    }
}
fn expected_lexer(t: &Table, id: usize) -> Vec<String> {
    let mut out: Vec<_> = t.lexers[id]
        .0
        .iter()
        .filter(|x| !t.ignored.contains(x))
        .map(|x| t.symbols[*x].clone())
        .collect();
    if out.is_empty() {
        out.push("<END-OF-FILE>".into());
    }
    out.sort();
    out
}
fn is_upper(s: &str) -> bool {
    s.chars().any(char::is_uppercase) && !s.chars().any(char::is_lowercase)
}
fn expected_state(t: &Table, id: usize) -> Vec<String> {
    let mut out: Vec<_> = t.states[id]
        .1
        .iter()
        .filter(|(x, _)| is_upper(&t.symbols[*x]))
        .map(|(x, _)| t.symbols[*x].clone())
        .collect();
    out.sort();
    out
}
fn token_error(t: &Table, token: &Token<'_>, expected: Vec<String>) -> ParseError {
    ParseError {
        category: "UnexpectedToken",
        line: Some(token.point.line),
        column: Some(token.point.column),
        offset: Some(token.point.offset),
        token: Some(token.text.into()),
        token_type: Some(t.symbols[token.kind].as_str().into()),
        expected: expected.into_boxed_slice(),
        surface_context: None,
    }
}
#[derive(Debug)]
pub(crate) enum Cst<'a> {
    Token(Token<'a>),
    Node(usize, Vec<usize>),
}
pub(crate) struct Tree<'a> {
    pub(crate) nodes: Vec<Cst<'a>>,
    pub(crate) root: usize,
}
fn parse_tree<'a>(t: &Table, source: &'a str) -> Result<Tree<'a>, ParseError> {
    parse_tree_with(t, source, false)
}
// Lark's InteractiveParser.accepts() tests each terminal by feeding it
// without executing tree callbacks. Simulate only the LR state transitions.
fn accepts(t: &Table, stack: &[usize]) -> Vec<String> {
    let mut result = vec![];
    for &(id, _) in &t.states[*stack.last().expect("parse state")].1 {
        let name = &t.symbols[id];
        if !is_upper(name) {
            continue;
        }
        let mut states = stack.to_vec();
        for _ in 0..16384 {
            let state = *states.last().expect("parse state");
            let Some((_, action)) = t.states[state].1.iter().find(|(k, _)| *k == id) else {
                break;
            };
            if *action > 0 {
                result.push(name.clone());
                break;
            }
            let Rule(lhs, _, arity, _) = &t.rules[(-*action - 1) as usize];
            states.truncate(states.len() - arity);
            let goto = t.states[*states.last().expect("reduction state")]
                .1
                .iter()
                .find(|(k, _)| k == lhs)
                .expect("goto")
                .1;
            states.push(goto as usize - 1);
            if name == "$END" && goto as usize - 1 == t.end {
                result.push(name.clone());
                break;
            }
        }
    }
    result.sort();
    result
}
fn with_context(
    mut error: ParseError,
    table: &Table,
    stack: &[usize],
    previous: &str,
    character: Option<char>,
    surface: bool,
) -> ParseError {
    if surface {
        error.surface_context = Some(Box::new(SurfaceErrorContext {
            accepted: accepts(table, stack),
            previous: previous.into(),
            character,
        }));
    }
    error
}
pub(crate) fn parse_tree_with<'a>(
    t: &Table,
    source: &'a str,
    surface: bool,
) -> Result<Tree<'a>, ParseError> {
    let end_token = t
        .symbols
        .iter()
        .position(|x| x == "$END")
        .expect("end token");
    let mut c = Cursor::new(source);
    let mut states = vec![0usize];
    let mut values: Vec<usize> = vec![];
    let mut arena = Vec::new();
    let mut previous: Option<Token> = None;
    let method_dot = t.symbols.iter().position(|x| x == "METHOD_DOT");
    loop {
        let prior = previous.as_ref().map_or("", |t| t.text);
        let state = *states.last().expect("state stack");
        let lex = t.states[state].0;
        let mut token = match scan(t, lex, &mut c, surface) {
            Ok(Some(tok)) => tok,
            Ok(None) => Token {
                kind: end_token,
                text: "",
                point: c.last,
                end: c.last,
            },
            Err(point) => {
                let expected = expected_lexer(t, lex);
                match scan(t, t.root_lexer, &mut c, surface) {
                    Ok(Some(tok)) => {
                        return Err(with_context(
                            token_error(t, &tok, expected),
                            t,
                            &states,
                            prior,
                            None,
                            surface,
                        ));
                    }
                    _ => {
                        return Err(with_context(
                            ParseError {
                                category: "UnexpectedCharacters",
                                line: Some(point.line),
                                column: Some(point.column),
                                offset: Some(point.offset),
                                token: None,
                                token_type: None,
                                expected: expected.into_boxed_slice(),
                                surface_context: None,
                            },
                            t,
                            &states,
                            prior,
                            source.chars().nth(point.offset),
                            surface,
                        ));
                    }
                }
            }
        };
        if surface {
            if t.symbols[token.kind] == "DOT_ID"
                && previous.as_ref().is_some_and(|p| {
                    p.end.offset == token.point.offset
                        && matches!(
                            t.symbols[p.kind].as_str(),
                            "RPAR"
                                | "RSQB"
                                | "RBRACE"
                                | "INTLIT"
                                | "FLOATLIT"
                                | "BOOLLIT"
                                | "ESCAPED_STRING"
                                | "ID"
                                | "HOLE"
                                | "QUALIFIED_ID"
                                | "METHOD_DOT"
                        )
                })
            {
                token.kind = method_dot.expect("surface method dot");
            }
            previous = Some(token.clone());
        }
        loop {
            let state = *states.last().expect("state stack");
            let Some((_, action)) = t.states[state].1.iter().find(|(id, _)| *id == token.kind)
            else {
                return Err(with_context(
                    token_error(t, &token, expected_state(t, state)),
                    t,
                    &states,
                    prior,
                    None,
                    surface,
                ));
            };
            if *action > 0 {
                if token.kind == end_token {
                    return Err(with_context(
                        token_error(t, &token, expected_state(t, state)),
                        t,
                        &states,
                        prior,
                        None,
                        surface,
                    ));
                }
                if states.len() >= 16384 {
                    return Err(ParseError::resource());
                }
                states.push(*action as usize - 1);
                values.push(arena.len());
                arena.push(Cst::Token(token));
                break;
            }
            let rid = (-*action - 1) as usize;
            let Rule(lhs, _, arity, _) = &t.rules[rid];
            let children = values.split_off(values.len() - arity);
            states.truncate(states.len() - arity);
            let next = t.states[*states.last().expect("reduction stack")]
                .1
                .iter()
                .find(|(id, _)| id == lhs)
                .expect("goto")
                .1;
            states.push(next as usize - 1);
            values.push(arena.len());
            arena.push(Cst::Node(rid, children));
            if token.kind == end_token && *states.last().unwrap() == t.end {
                return Ok(Tree {
                    nodes: arena,
                    root: values.pop().expect("root node"),
                });
            }
            if states.len() > 16384 {
                return Err(ParseError::resource());
            }
        }
    }
}

fn integer(n: impl Into<num_bigint::BigInt>) -> Term {
    term(TermNode::Literal {
        literal: Literal::Int(DecimalInt(n.into())),
        ty: Type::builtin("Int"),
    })
}
fn term(node: TermNode) -> Term {
    Term::new(node, ast::default_location())
}
fn ty(node: TypeNode) -> Type {
    Type::new(node, ast::default_location())
}
fn var(name: Name) -> Term {
    term(TermNode::Var { name })
}
fn apply(fun: Term, arg: Term) -> Term {
    term(TermNode::Application { fun, arg })
}
fn binop(op: &str, left: Term, right: Term) -> Term {
    apply(apply(var(Name::new(op, 0)), left), right)
}

#[derive(Debug)]
enum Value {
    Token(String),
    Term(Term),
    Type(Type),
    Kind(Kind),
    Types(Vec<Type>),
}
impl Value {
    fn text(self) -> Result<String, ParseError> {
        if let Self::Token(x) = self {
            Ok(x)
        } else {
            Err(ParseError::transform())
        }
    }
    fn name(self) -> Result<Name, ParseError> {
        Ok(Name::unresolved(&self.text()?))
    }
    fn term(self) -> Result<Term, ParseError> {
        if let Self::Term(x) = self {
            Ok(x)
        } else {
            Err(ParseError::transform())
        }
    }
    fn ty(self) -> Result<Type, ParseError> {
        if let Self::Type(x) = self {
            Ok(x)
        } else {
            Err(ParseError::transform())
        }
    }
    fn kind(self) -> Result<Kind, ParseError> {
        if let Self::Kind(x) = self {
            Ok(x)
        } else {
            Err(ParseError::transform())
        }
    }
}
pub(crate) fn decode_string(s: &str) -> Result<String, ParseError> {
    let mut out = String::new();
    let mut chars = s[1..s.len() - 1].chars().peekable();
    while let Some(c) = chars.next() {
        if c != '\\' {
            if c == '\r' || c == '\0' {
                return Err(ParseError::transform());
            }
            out.push(c);
            continue;
        }
        let esc = chars.next().ok_or_else(ParseError::transform)?;
        match esc {
            '\\' | '\'' | '"' => out.push(esc),
            'a' => out.push('\x07'),
            'b' => out.push('\x08'),
            'f' => out.push('\x0c'),
            'n' => out.push('\n'),
            'r' => out.push('\r'),
            't' => out.push('\t'),
            'v' => out.push('\x0b'),
            '0'..='7' => {
                let mut n = esc.to_digit(8).unwrap();
                for _ in 0..2 {
                    if let Some(d) = chars.peek().and_then(|c| c.to_digit(8)) {
                        chars.next();
                        n = n * 8 + d
                    } else {
                        break;
                    }
                }
                out.push(char::from_u32(n).ok_or_else(ParseError::transform)?);
            }
            'x' | 'u' | 'U' => {
                let count = match esc {
                    'x' => 2,
                    'u' => 4,
                    _ => 8,
                };
                let mut n = 0u32;
                for _ in 0..count {
                    n = n
                        .checked_mul(16)
                        .and_then(|v| {
                            chars
                                .next()
                                .and_then(|c| c.to_digit(16))
                                .and_then(|d| v.checked_add(d))
                        })
                        .ok_or_else(ParseError::transform)?;
                }
                if n > 0x10ffff {
                    return Err(ParseError::transform());
                }
                out.push(
                    char::from_u32(n).ok_or_else(|| ParseError::semantic("UnsupportedScalar"))?,
                );
            }
            'N' => {
                if chars.next() != Some('{') {
                    return Err(ParseError::transform());
                }
                let mut name = String::new();
                loop {
                    match chars.next() {
                        Some('}') => break,
                        Some(c) => name.push(c),
                        None => return Err(ParseError::transform()),
                    }
                }
                out.push(unicode_names2::character(&name).ok_or_else(ParseError::transform)?);
            }
            '\r' => {
                if chars.peek() == Some(&'\n') {
                    chars.next();
                }
            }
            '\n' => {}
            _ => {
                out.push('\\');
                out.push(esc);
            }
        }
    }
    Ok(out)
}
fn transform(t: &Table, tree: Tree<'_>) -> Result<Value, ParseError> {
    // Reduction order is left-to-right bottom-up. Keep the CST in an arena so
    // long input need not recursively allocate/drop parse productions. Bound
    // semantic AST depth explicitly until the downstream operations are fully
    // iterative; distinguish this from a syntax rejection.
    let mut values: Vec<Option<Value>> = Vec::with_capacity(tree.nodes.len());
    let mut depths: Vec<usize> = Vec::with_capacity(tree.nodes.len());
    for node in tree.nodes {
        let (value, depth) = match node {
            Cst::Token(tok) => (Value::Token(tok.text.into()), 0),
            Cst::Node(rid, children) => {
                let Rule(_, alias, _, kept) = &t.rules[rid];
                let depth = 1 + children.iter().map(|&i| depths[i]).max().unwrap_or(0);
                if depth > 512 {
                    return Err(ParseError::resource());
                }
                let mut args = Vec::with_capacity(kept.len());
                for i in kept {
                    args.push(values[children[*i]].take().expect("tree value"));
                }
                (reduce(alias, args)?, depth)
            }
        };
        values.push(Some(value));
        depths.push(depth);
    }
    Ok(values[tree.root].take().expect("root tree value"))
}
fn reduce(alias: &str, args: Vec<Value>) -> Result<Value, ParseError> {
    let mut args = args.into_iter();
    macro_rules! next {
        () => {
            args.next().ok_or_else(ParseError::transform)?
        };
    }
    let result = match alias {
        "same" | "kind" => next!(),
        "__type_plus_0" => {
            let mut list = Vec::new();
            for a in args.by_ref() {
                match a {
                    Value::Types(ts) => list.extend(ts),
                    Value::Type(t) => list.push(t),
                    _ => return Err(ParseError::transform()),
                }
            }
            Value::Types(list)
        }
        "simple_t" => {
            let name = next!().text()?;
            Value::Type(match name.as_str() {
                "Top" => ty(TypeNode::Top),
                "Unit" | "Int" | "Bool" | "Float" | "String" => Type::builtin(&name),
                _ => ty(TypeNode::Var {
                    name: Name::unresolved(&name),
                }),
            })
        }
        "constructor_t" => {
            let name = next!().name()?;
            let Value::Types(types) = next!() else {
                return Err(ParseError::transform());
            };
            Value::Type(ty(TypeNode::Constructor {
                name,
                args: types,
                refinements: vec![],
            }))
        }
        "abstraction_t" => Value::Type(ty(TypeNode::Abstraction {
            var_name: next!().name()?,
            var_type: next!().ty()?,
            result: next!().ty()?,
            multiplicity: Multiplicity::Omega,
        })),
        "polymorphism_t" => Value::Type(ty(TypeNode::Polymorphism {
            name: next!().name()?,
            kind: next!().kind()?,
            body: next!().ty()?,
        })),
        "refined_t" => {
            let name = next!().name()?;
            let base = next!().ty()?;
            let predicate = next!().term()?;
            let l = liquefy(&predicate, 0)?
                .unwrap_or_else(|| Liquid::new(LiquidNode::Unliquefiable, None));
            Value::Type(ty(TypeNode::Refined {
                name,
                base,
                refinement: l,
            }))
        }
        "minus" => {
            let x = next!().term()?;
            let result = if let TermNode::Literal {
                literal: Literal::Int(n),
                ty: t,
            } = &*x.node
                && t.source_eq(&Type::builtin("Int"))
            {
                integer(-n.0.clone())
            } else {
                binop("-", integer(0), x)
            };
            Value::Term(result)
        }
        "let_e" => Value::Term(term(TermNode::Let {
            var_name: next!().name()?,
            var_value: next!().term()?,
            body: next!().term()?,
            multiplicity: Multiplicity::Omega,
        })),
        "rec_e" => Value::Term(term(TermNode::Rec {
            var_name: next!().name()?,
            var_type: next!().ty()?,
            var_value: next!().term()?,
            body: next!().term()?,
            decreasing_by: vec![],
            multiplicity: Multiplicity::Omega,
            mutual_group_id: None,
            companions: vec![],
        })),
        "if_e" => Value::Term(term(TermNode::If {
            cond: next!().term()?,
            then: next!().term()?,
            otherwise: next!().term()?,
        })),
        "nnot" => Value::Term(apply(var(Name::new("!", 0)), next!().term()?)),
        "abstraction_e" => Value::Term(term(TermNode::Abstraction {
            var_name: next!().name()?,
            body: next!().term()?,
        })),
        "tabstraction_e" => Value::Term(term(TermNode::TypeAbstraction {
            name: next!().name()?,
            kind: next!().kind()?,
            body: next!().term()?,
        })),
        "application_e" => Value::Term(apply(next!().term()?, next!().term()?)),
        "type_application_e" => Value::Term(term(TermNode::TypeApplication {
            body: next!().term()?,
            ty: next!().ty()?,
        })),
        "annotation" => Value::Term(term(TermNode::Annotation {
            expr: next!().term()?,
            ty: next!().ty()?,
        })),
        "int_lit" => Value::Term(integer(
            next!()
                .text()?
                .parse::<num_bigint::BigInt>()
                .map_err(|_| ParseError::transform())?,
        )),
        "float_lit" => Value::Term(term(TermNode::Literal {
            literal: Literal::from_float(
                next!()
                    .text()?
                    .parse()
                    .map_err(|_| ParseError::transform())?,
            ),
            ty: Type::builtin("Float"),
        })),
        "bool_lit" => Value::Term(term(TermNode::Literal {
            literal: Literal::Bool(next!().text()? == "true"),
            ty: Type::builtin("Bool"),
        })),
        "string_lit" => Value::Term(term(TermNode::Literal {
            literal: Literal::String(decode_string(&next!().text()?)?),
            ty: Type::builtin("String"),
        })),
        "var" => Value::Term(var(next!().name()?)),
        "hole" => Value::Term(term(TermNode::Hole {
            name: next!().name()?,
        })),
        "base_kind" => Value::Kind(Kind::Base),
        "star_kind" => Value::Kind(Kind::Star),
        "arrow_kind" => Value::Kind(Kind::arrow(next!().kind()?, next!().kind()?)),
        op if op.starts_with("binop_") => {
            let sym = match op {
                "binop_eq" => "==",
                "binop_neq" => "!=",
                "binop_and" => "&&",
                "binop_or" => "||",
                "binop_lt" => "<",
                "binop_le" => "<=",
                "binop_gt" => ">",
                "binop_ge" => ">=",
                "binop_imp" => "-->",
                "binop_plus" => "+",
                "binop_minus" => "-",
                "binop_mult" => "*",
                "binop_div" => "/",
                "binop_mod" => "%",
                _ => return Err(ParseError::transform()),
            };
            Value::Term(binop(sym, next!().term()?, next!().term()?))
        }
        _ => return Err(ParseError::transform()),
    };
    if args.next().is_some() {
        return Err(ParseError::transform());
    }
    Ok(result)
}
pub fn parse_term(source: &str) -> Result<Term, ParseError> {
    let t = &tables().expression;
    transform(t, parse_tree(t, source)?)?.term()
}
pub fn parse_type(source: &str) -> Result<Type, ParseError> {
    let t = &tables().ty;
    transform(t, parse_tree(t, source)?)?.ty()
}

// Standalone parser refinements use the source's term-to-liquid semantics in an
// empty constructor registry. Binding and registry-driven reflection are later
// compiler stages, not implicit Python calls here.
fn map_error(_: AstError) -> ParseError {
    ParseError::transform()
}
fn substitute(
    t: &Term,
    replacement: &Term,
    target: &Name,
    depth: usize,
) -> Result<Term, ParseError> {
    if depth > 512 {
        return Err(ParseError::resource());
    }
    use TermNode::*;
    let go = |x: &Term| substitute(x, replacement, target, depth + 1);
    let n = match &*t.node {
        Var { name } | Hole { name } => {
            return Ok(if name == target {
                replacement.clone()
            } else {
                t.clone()
            });
        }
        Literal { .. } | ImplicitRefinementHole { .. } => return Ok(t.clone()),
        Application { fun, arg } => Application {
            fun: go(fun)?,
            arg: go(arg)?,
        },
        Abstraction { var_name, body } => {
            if var_name == target {
                return Ok(t.clone());
            } else {
                Abstraction {
                    var_name: var_name.clone(),
                    body: go(body)?,
                }
            }
        }
        Let {
            var_name,
            var_value,
            body,
            multiplicity,
        } => {
            let (value, b) = if var_name == target {
                (var_value.clone(), body.clone())
            } else {
                (go(var_value)?, go(body)?)
            };
            Let {
                var_name: var_name.clone(),
                var_value: value,
                body: b,
                multiplicity: *multiplicity,
            }
        }
        Rec {
            var_name,
            var_type,
            var_value,
            body,
            decreasing_by,
            multiplicity,
            mutual_group_id,
            companions,
        } => {
            let (value, b) = if var_name == target {
                (var_value.clone(), body.clone())
            } else {
                (go(var_value)?, go(body)?)
            };
            Rec {
                var_name: var_name.clone(),
                var_type: var_type.clone(),
                var_value: value,
                body: b,
                decreasing_by: decreasing_by.clone(),
                multiplicity: *multiplicity,
                mutual_group_id: mutual_group_id.clone(),
                companions: companions.clone(),
            }
        }
        Annotation { expr, ty } => Annotation {
            expr: go(expr)?,
            ty: ty.clone(),
        },
        If {
            cond,
            then,
            otherwise,
        } => If {
            cond: go(cond)?,
            then: go(then)?,
            otherwise: go(otherwise)?,
        },
        TypeApplication { body, ty } => TypeApplication {
            body: go(body)?,
            ty: ty.clone(),
        },
        TypeAbstraction { name, kind, body } => TypeAbstraction {
            name: name.clone(),
            kind: kind.clone(),
            body: go(body)?,
        },
        RefinementAbstraction { name, sort, body } => RefinementAbstraction {
            name: name.clone(),
            sort: sort.clone(),
            body: go(body)?,
        },
        RefinementApplication { body, refinement } => RefinementApplication {
            body: go(body)?,
            refinement: go(refinement)?,
        },
    };
    Ok(Term::new(n, t.loc.clone()))
}
fn inline(t: &Term, depth: usize) -> Result<Term, ParseError> {
    if depth > 512 {
        return Err(ParseError::resource());
    }
    use TermNode::*;
    let go = |x: &Term| inline(x, depth + 1);
    let n = match &*t.node {
        Let {
            var_name,
            var_value,
            body,
            ..
        }
        | Rec {
            var_name,
            var_value,
            body,
            ..
        } => return go(&substitute(body, var_value, var_name, depth + 1)?),
        Application { fun, arg } => {
            let f = if let Annotation { expr, .. } = &*fun.node {
                expr
            } else {
                fun
            };
            if let Abstraction { var_name, body } = &*f.node {
                return go(&substitute(body, arg, var_name, depth + 1)?);
            }
            Application {
                fun: go(fun)?,
                arg: go(arg)?,
            }
        }
        Abstraction { var_name, body } => Abstraction {
            var_name: var_name.clone(),
            body: go(body)?,
        },
        If {
            cond,
            then,
            otherwise,
        } => If {
            cond: go(cond)?,
            then: go(then)?,
            otherwise: go(otherwise)?,
        },
        TypeApplication { body, ty } => {
            if let TypeAbstraction { name, body, .. } = &*body.node {
                return go(&substitute_type_in_term(body, ty, name, depth + 1)?);
            }
            TypeApplication {
                body: go(body)?,
                ty: ty.clone(),
            }
        }
        _ => return Ok(t.clone()),
    };
    Ok(Term::new(n, t.loc.clone()))
}
fn substitute_type(t: &Type, rep: &Type, name: &Name, depth: usize) -> Result<Type, ParseError> {
    if depth > 512 {
        return Err(ParseError::resource());
    }
    use TypeNode::*;
    let go = |x: &Type| substitute_type(x, rep, name, depth + 1);
    let n = match &*t.node {
        Var { name: n } => return Ok(if n == name { rep.clone() } else { t.clone() }),
        Refined {
            name,
            base,
            refinement,
        } => Refined {
            name: name.clone(),
            base: go(base)?,
            refinement: refinement.clone(),
        },
        Abstraction {
            var_name,
            var_type,
            result,
            multiplicity,
        } => Abstraction {
            var_name: var_name.clone(),
            var_type: go(var_type)?,
            result: go(result)?,
            multiplicity: *multiplicity,
        },
        Existential { binders, body } => Existential {
            binders: binders
                .iter()
                .map(|(n, t)| Ok((n.clone(), go(t)?)))
                .collect::<Result<_, ParseError>>()?,
            body: go(body)?,
        },
        Polymorphism {
            name: n,
            kind,
            body,
        } => {
            if n == name {
                return Ok(t.clone());
            } else {
                Polymorphism {
                    name: n.clone(),
                    kind: kind.clone(),
                    body: go(body)?,
                }
            }
        }
        RefinementPolymorphism {
            name: n,
            sort,
            body,
        } => RefinementPolymorphism {
            name: n.clone(),
            sort: go(sort)?,
            body: go(body)?,
        },
        Constructor {
            name: n,
            args,
            refinements,
        } => {
            let mut new_args = args.iter().map(go).collect::<Result<Vec<_>, _>>()?;
            let n = if n == name {
                let actual = rep.base();
                match &*actual.node {
                    Constructor { name, args, .. } => {
                        let mut prefix = args.clone();
                        prefix.append(&mut new_args);
                        new_args = prefix;
                        name.clone()
                    }
                    Var { name } => name.clone(),
                    _ => return Err(ParseError::transform()),
                }
            } else {
                n.clone()
            };
            Constructor {
                name: n,
                args: new_args,
                refinements: refinements.clone(),
            }
        }
        Top => return Err(ParseError::transform()),
    };
    Ok(Type::new(n, t.loc.clone()))
}
fn substitute_type_in_term(
    t: &Term,
    rep: &Type,
    name: &Name,
    depth: usize,
) -> Result<Term, ParseError> {
    if depth > 512 {
        return Err(ParseError::resource());
    }
    use TermNode::*;
    let go = |x: &Term| substitute_type_in_term(x, rep, name, depth + 1);
    let typ = |x: &Type| substitute_type(x, rep, name, depth + 1);
    let n = match &*t.node {
        Literal { .. } | Var { .. } | Hole { .. } | ImplicitRefinementHole { .. } => {
            return Ok(t.clone());
        }
        Application { fun, arg } => Application {
            fun: go(fun)?,
            arg: go(arg)?,
        },
        Abstraction { var_name, body } => Abstraction {
            var_name: var_name.clone(),
            body: go(body)?,
        },
        Let {
            var_name,
            var_value,
            body,
            multiplicity,
        } => Let {
            var_name: var_name.clone(),
            var_value: go(var_value)?,
            body: go(body)?,
            multiplicity: *multiplicity,
        },
        Rec {
            var_name,
            var_type,
            var_value,
            body,
            decreasing_by,
            multiplicity,
            mutual_group_id,
            companions,
        } => Rec {
            var_name: var_name.clone(),
            var_type: typ(var_type)?,
            var_value: go(var_value)?,
            body: go(body)?,
            decreasing_by: decreasing_by.clone(),
            multiplicity: *multiplicity,
            mutual_group_id: mutual_group_id.clone(),
            companions: companions.clone(),
        },
        Annotation { expr, ty } => Annotation {
            expr: go(expr)?,
            ty: typ(ty)?,
        },
        If {
            cond,
            then,
            otherwise,
        } => If {
            cond: go(cond)?,
            then: go(then)?,
            otherwise: go(otherwise)?,
        },
        TypeAbstraction {
            name: n,
            kind,
            body,
        } => TypeAbstraction {
            name: n.clone(),
            kind: kind.clone(),
            body: go(body)?,
        },
        TypeApplication { body, ty } => TypeApplication {
            body: go(body)?,
            ty: typ(ty)?,
        },
        RefinementApplication { body, refinement } => RefinementApplication {
            body: go(body)?,
            refinement: go(refinement)?,
        },
        RefinementAbstraction { name, sort, body } => RefinementAbstraction {
            name: name.clone(),
            sort: typ(sort)?,
            body: go(body)?,
        },
    };
    Ok(Term::new(n, t.loc.clone()))
}
fn liquefy(t: &Term, depth: usize) -> Result<Option<Liquid>, ParseError> {
    if depth > 512 {
        return Err(ParseError::resource());
    }
    let t = inline(t, depth + 1)?;
    let go = |x: &Term| liquefy(x, depth + 1);
    use TermNode::*;
    let loc = Some(t.loc.clone());
    let node = match &*t.node {
        Literal { literal, .. } => LiquidNode::Literal {
            literal: literal.clone(),
        },
        Var { name } => LiquidNode::Var { name: name.clone() },
        Hole { name } => LiquidNode::Horn {
            name: name.clone(),
            argtypes: vec![],
        },
        Application { .. } => {
            let mut args = vec![];
            let mut head = &t;
            loop {
                match &*head.node {
                    Application { fun, arg } => {
                        let Some(a) = go(arg)? else { return Ok(None) };
                        args.push(a);
                        head = fun;
                    }
                    TypeApplication { body, .. } | RefinementApplication { body, .. } => {
                        head = body
                    }
                    _ => break,
                }
            }
            args.reverse();
            let Some(l) = go(head)? else { return Ok(None) };
            if let LiquidNode::Var { name } = &*l.node {
                return Ok(Some(Liquid::new(
                    LiquidNode::App {
                        fun: name.clone(),
                        args,
                    },
                    l.loc.clone(),
                )));
            }
            return Ok(None);
        }
        TypeAbstraction { body, .. }
        | RefinementAbstraction { body, .. }
        | TypeApplication { body, .. }
        | RefinementApplication { body, .. } => return go(body),
        Annotation { expr, .. } => return go(expr),
        Let {
            var_name,
            var_value,
            body,
            ..
        }
        | Rec {
            var_name,
            var_value,
            body,
            ..
        } => {
            if let (Some(v), Some(b)) = (go(var_value)?, go(body)?) {
                return b.substitute(&v, var_name).map(Some).map_err(map_error);
            }
            return Ok(None);
        }
        If {
            cond,
            then,
            otherwise,
        } => {
            let (Some(c), Some(a), Some(b)) = (go(cond)?, go(then)?, go(otherwise)?) else {
                return Ok(None);
            };
            LiquidNode::App {
                fun: Name::new("ite", 0),
                args: vec![c, a, b],
            }
        }
        Abstraction { .. } => return Ok(None),
        ImplicitRefinementHole { .. } => return Err(ParseError::transform()),
    };
    Ok(Some(Liquid::new(node, loc)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn core_arithmetic_is_right_recursive() {
        let expected = binop("-", integer(10), binop("-", integer(3), integer(1)));
        assert_eq!(parse_term("10 - 3 - 1").unwrap(), expected);
        assert_eq!(
            parse_term("1 + 2 * 3").unwrap(),
            binop("+", integer(1), binop("*", integer(2), integer(3)))
        );
    }
    #[test]
    fn contextual_lexing_distinguishes_signed_float_from_integer_operator() {
        let float = term(TermNode::Literal {
            literal: Literal::from_float(-1.0),
            ty: Type::builtin("Float"),
        });
        assert_eq!(
            parse_term("f -1.0").unwrap(),
            apply(var(Name::unresolved("f")), float)
        );
        assert_eq!(
            parse_term("f -1").unwrap(),
            binop("-", var(Name::unresolved("f")), integer(1))
        );
        assert_eq!(parse_term("(+)").unwrap(), var(Name::unresolved("(+)")));
    }
    #[test]
    fn errors_report_codepoint_coordinates_and_eof_last_token() {
        let err = parse_term("\"é😀\" +").unwrap_err();
        assert_eq!(err.category, "UnexpectedToken");
        assert_eq!(err.offset, Some(5));
        assert_eq!(err.column, Some(6));
        assert_eq!(err.token_type.as_deref(), Some("$END"));
        let err = parse_term("let x = 1\n\n").unwrap_err();
        assert_eq!(
            (err.line, err.column, err.offset),
            (Some(1), Some(9), Some(8))
        );
    }
    #[test]
    fn nonliquid_refinement_is_explicitly_invalid_not_proven() {
        let t = parse_type("{x:Int | fun y => y}").unwrap();
        assert!(
            matches!(&*t.node,TypeNode::Refined{refinement,..} if matches!(*refinement.node,LiquidNode::Unliquefiable))
        );
        assert!(!t.valid());
    }
    #[test]
    fn named_and_standard_string_escapes() {
        let t = parse_term(r#""\N{GREEK SMALL LETTER ALPHA}\n\x41""#).unwrap();
        assert_eq!(
            t,
            term(TermNode::Literal {
                literal: Literal::String("α\nA".into()),
                ty: Type::builtin("String")
            })
        );
        assert_eq!(
            parse_term(r#""\uD800""#).unwrap_err().category,
            "UnsupportedScalar"
        );
    }
    #[test]
    fn resource_limit_is_not_a_syntax_rejection() {
        let s = format!("{}1{}", "(".repeat(2000), ")".repeat(2000));
        assert_eq!(parse_term(&s).unwrap_err().category, "ResourceLimit");
    }
}
