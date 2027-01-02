//! Native version of sugar/proof_layout.py. Delimiters are inserted only at
//! proof-block line ends; positions refer to the layout-expanded source.
fn whitespace(c: char) -> bool {
    c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&c)
}
fn lines(source: &str) -> Vec<&str> {
    let mut result = Vec::new();
    let mut start = 0;
    let mut iter = source.char_indices().peekable();
    while let Some((i, c)) = iter.next() {
        if matches!(
            c,
            '\n' | '\r'
                | '\u{b}'
                | '\u{c}'
                | '\u{1c}'
                | '\u{1d}'
                | '\u{1e}'
                | '\u{85}'
                | '\u{2028}'
                | '\u{2029}'
        ) {
            let mut end = i + c.len_utf8();
            if c == '\r' && iter.peek().is_some_and(|(_, c)| *c == '\n') {
                iter.next();
                end += 1;
            }
            result.push(&source[start..end]);
            start = end;
        }
    }
    if start < source.len() {
        result.push(&source[start..]);
    }
    result
}
fn comment(line: &str) -> (&str, &str) {
    let (mut quote, mut escape) = (false, false);
    for (i, c) in line.char_indices() {
        if escape {
            escape = false;
        } else if c == '\\' && quote {
            escape = true;
        } else if c == '"' {
            quote = !quote;
        } else if c == '#' && !quote && !line[i..].starts_with("#[") {
            return (&line[..i], &line[i..]);
        }
    }
    (line, "")
}
struct Line<'a> {
    code: String,
    comment: &'a str,
    ending: &'a str,
}
impl Line<'_> {
    fn append(&mut self, text: &str) {
        self.code
            .truncate(self.code.trim_end_matches(whitespace).len());
        self.code.push_str(text);
    }
}
/// Source-specific proof layout, not a general indentation lexer.
pub fn expand(source: &str) -> String {
    let mut result: Vec<Line> = vec![];
    let mut stack: Vec<(usize, Option<usize>)> = vec![];
    let mut previous: Option<usize> = None;
    for line in lines(source) {
        let ending = if line.ends_with('\n') { "\n" } else { "" };
        let (code, comment) = comment(line.trim_end_matches(['\r', '\n']));
        let stripped = code.trim_matches(whitespace);
        if !stripped.is_empty() {
            let indent = code.chars().take_while(|c| whitespace(*c)).count();
            while stack.last().is_some_and(|(parent, _)| indent <= *parent) {
                if let Some(i) = previous {
                    result[i].append(")");
                }
                stack.pop();
            }
            if let Some((_, body)) = stack.last_mut() {
                if body.is_none() {
                    *body = Some(indent);
                } else if *body == Some(indent)
                    && !stripped.starts_with('|')
                    && let Some(i) = previous
                {
                    let before = result[i].code.trim_end_matches(whitespace);
                    if !before.ends_with(';') && !before.ends_with("with") {
                        result[i].append(";");
                    }
                }
            }
            previous = Some(result.len());
            let opens = ["by", "calc"].iter().any(|suffix| {
                stripped.strip_suffix(suffix).is_some_and(|prefix| {
                    !prefix
                        .chars()
                        .next_back()
                        .is_some_and(crate::surface_parser::python_word)
                })
            }) || (!stack.is_empty() && stripped.ends_with("=>"));
            result.push(Line {
                code: code.into(),
                comment,
                ending,
            });
            if opens {
                result.last_mut().expect("line").append(" (");
                stack.push((indent, None));
            }
        } else {
            result.push(Line {
                code: code.into(),
                comment,
                ending,
            });
        }
    }
    while stack.pop().is_some() {
        if let Some(i) = previous {
            result[i].append(")");
        }
    }
    let mut output = String::new();
    for line in result {
        output.push_str(&line.code);
        if !line.comment.is_empty() && !line.code.is_empty() {
            output.push(' ');
        }
        output.push_str(line.comment);
        output.push_str(line.ending);
    }
    output
}
