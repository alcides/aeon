//! Test-only JSON-lines seam; no source-language delegation or fallback.
#[path = "port_probe/ast_probe.rs"]
mod ast_probe;

use aeon_compiler::{
    kind::Kind,
    location::{Location, Position},
    multiplicity::{Multiplicity, MultiplicityError},
    name::{FreshCounter, Name},
    persistent::{PersistentMap, PersistentSequence},
    scripts::{subscript, superscript},
};
use num_bigint::BigInt;
use serde::Deserialize;
use serde_json::{Value, json};
use std::io::{self, BufRead, Write};

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum KindInput {
    Base,
    Star,
    Arrow(Box<KindInput>, Box<KindInput>),
}
impl From<KindInput> for Kind {
    fn from(value: KindInput) -> Self {
        match value {
            KindInput::Base => Self::Base,
            KindInput::Star => Self::Star,
            KindInput::Arrow(a, b) => Self::arrow((*a).into(), (*b).into()),
        }
    }
}

#[derive(Deserialize)]
#[serde(tag = "op", rename_all = "snake_case")]
enum Request {
    ParseSurfaceAst {
        source: String,
        domain: Option<String>,
    },
    ParseSurface {
        source: String,
    },
    ProofLayout {
        source: String,
    },
    ParseCore {
        domain: String,
        source: String,
    },
    Ast {
        request: ast_probe::AstRequest,
    },
    Parse {
        token: String,
    },
    Add {
        a: String,
        b: String,
    },
    Mul {
        a: String,
        b: String,
    },
    Scripts {
        text: String,
    },
    Name {
        text: String,
        id: String,
        other_text: String,
        other_id: String,
    },
    Kind {
        actual: KindInput,
        expected: KindInput,
        parameters: Vec<KindInput>,
    },
    Fresh {
        count: usize,
    },
    FileLocation {
        file: String,
        start: [usize; 2],
        end: [usize; 2],
    },
    SynthesizedLocation {
        reason: String,
    },
    Seq {
        initial: Vec<i64>,
        updates: Vec<i64>,
    },
    Map {
        initial: Vec<(String, i64)>,
        updates: Vec<(String, i64)>,
        queries: Vec<String>,
    },
}
fn mult_result(result: Result<Multiplicity, MultiplicityError>) -> Value {
    match result {
        Ok(m) => json!({"value":m.symbol()}),
        Err(MultiplicityError::BorrowIsOrderedAccess) => {
            json!({"error":"ValueError","kind":"borrow"})
        }
        Err(MultiplicityError::UnknownToken(_)) => json!({"error":"ValueError","kind":"token"}),
    }
}
fn binary(
    a: &str,
    b: &str,
    op: impl FnOnce(Multiplicity, Multiplicity) -> Result<Multiplicity, MultiplicityError>,
) -> Value {
    mult_result(
        a.parse()
            .and_then(|left| b.parse().and_then(|right| op(left, right))),
    )
}
fn point(v: [usize; 2]) -> Position {
    Position {
        line: v[0],
        column: v[1],
    }
}
fn location_result(l: Location) -> Value {
    let (a, b) = (l.start(), l.end());
    json!({"start":[a.line,a.column],"end":[b.line,b.column]})
}
fn map_state(m: &PersistentMap<String, i64>, queries: &[String]) -> Value {
    json!({"items":m.keys().filter_map(|k|m.get(k).map(|v|(k,v))).collect::<Vec<_>>(),"len":m.len(),"queries":queries.iter().map(|k|m.get(k)).collect::<Vec<_>>()})
}
fn execute(request: Request) -> Result<Value, String> {
    Ok(match request {
        Request::ProofLayout { source } => {
            json!({"value":aeon_compiler::proof_layout::expand(&source)})
        }
        Request::ParseSurfaceAst { source, domain } => {
            use aeon_compiler::surface_parser::SurfaceStart;
            use aeon_compiler::surface_transform::{
                SurfaceError, parse_expression, parse_program, parse_type,
            };
            let mut fresh = FreshCounter::default();
            let start = match domain.as_deref().unwrap_or("program") {
                "program" => SurfaceStart::Program,
                "expression" => SurfaceStart::Expression,
                "type" => SurfaceStart::Type,
                _ => return Err("unknown surface start".into()),
            };
            let result = match start {
                SurfaceStart::Program => {
                    parse_program(&source, "test.ae", &mut fresh).map(|p| json!(p))
                }
                SurfaceStart::Expression => {
                    parse_expression(&source, "test.ae", &mut fresh).map(|p| json!(p))
                }
                SurfaceStart::Type => parse_type(&source, "test.ae", &mut fresh).map(|p| json!(p)),
            };
            // The test seam exposes allocation count without mutating production state.
            let count = fresh.count().to_string();
            match result {
                Ok(p) => json!({"ast":p,"fresh":count}),
                Err(SurfaceError::Semantic(e)) => json!({"semantic":e,"fresh":count}),
                Err(SurfaceError::Syntax(error)) => {
                    let diagnostic = aeon_compiler::surface_parser::syntax_diagnostic_for(
                        &error, &source, "test.ae", start,
                    );
                    let rendered = diagnostic.as_ref().map(|d| d.render());
                    json!({"syntax":{"error":error,"diagnostic":diagnostic,"rendered":rendered}})
                }
            }
        }
        Request::ParseSurface { source } => {
            match aeon_compiler::surface_parser::parse_program(&source) {
                Ok(tree) => json!({"value":tree.entries()}),
                Err(error) => {
                    let diagnostic = aeon_compiler::surface_parser::syntax_diagnostic(
                        &error, &source, "test.ae",
                    );
                    let rendered = diagnostic.as_ref().map(|d| d.render());
                    json!({"error":error,"diagnostic":diagnostic,"rendered":rendered})
                }
            }
        }
        Request::ParseCore { domain, source } => match domain.as_str() {
            "term" => aeon_compiler::core_parser::parse_term(&source)
                .map(|ast| json!({"ast":ast}))
                .unwrap_or_else(|e| json!({"error":e})),
            "type" => aeon_compiler::core_parser::parse_type(&source)
                .map(|ast| json!({"ast":ast}))
                .unwrap_or_else(|e| json!({"error":e})),
            _ => return Err("Unknown parser domain".into()),
        },
        Request::Ast { request } => request.run(),
        Request::Parse { token } => mult_result(token.parse()),
        Request::Add { a, b } => binary(&a, &b, Multiplicity::combine_usage),
        Request::Mul { a, b } => binary(&a, &b, Multiplicity::scale_usage),
        Request::Scripts { text } => json!({"super":superscript(&text),"sub":subscript(&text)}),
        Request::Name {
            text,
            id,
            other_text,
            other_id,
        } => {
            let a = Name::new(&text, id.parse::<BigInt>().map_err(|e| e.to_string())?);
            let b = Name::new(
                &other_text,
                other_id.parse::<BigInt>().map_err(|e| e.to_string())?,
            );
            json!({"str":a.to_string(),"pretty":a.pretty(),"eq":a==b,"lt":a.compare_id(&b).is_lt()})
        }
        Request::Kind {
            actual,
            expected,
            parameters,
        } => {
            let a = Kind::from(actual);
            let b = Kind::from(expected);
            let constructor = Kind::constructor_kind(parameters.into_iter().map(Kind::from));
            json!({"render":a.to_string(),"source":a.to_source(),"compatible":a.compatible_with(&b),"constructor":constructor.to_source()})
        }
        Request::Fresh { count } => {
            let mut counter = FreshCounter::default();
            json!(
                (0..count)
                    .map(|_| counter.fresh().to_string())
                    .collect::<Vec<_>>()
            )
        }
        Request::FileLocation { file, start, end } => location_result(Location::File {
            file,
            start: point(start),
            end: point(end),
        }),
        Request::SynthesizedLocation { reason } => {
            location_result(Location::Synthesized { reason })
        }
        Request::Seq { initial, updates } => {
            let mut seq: PersistentSequence<_> = initial.into_iter().collect();
            let original = seq.clone();
            for v in updates {
                seq = seq.append(v);
            }
            json!({"before":original.iter().collect::<Vec<_>>(),"after":seq.iter().collect::<Vec<_>>(),"len":seq.len()})
        }
        Request::Map {
            initial,
            updates,
            queries,
        } => {
            let mut map: PersistentMap<_, _> = initial.into_iter().collect();
            let original = map.clone();
            for (k, v) in updates {
                map = map.set(k, v);
            }
            json!({"before":map_state(&original,&queries),"after":map_state(&map,&queries)})
        }
    })
}
fn main() -> io::Result<()> {
    let stdin = io::stdin();
    let mut output = io::stdout().lock();
    for line in stdin.lock().lines() {
        let line = line?;
        let response = match serde_json::from_str::<Request>(&line) {
            Ok(request) => execute(request).unwrap_or_else(|e| json!({"probe_error":e})),
            Err(e) => json!({"probe_error":e.to_string()}),
        };
        serde_json::to_writer(&mut output, &response)?;
        writeln!(output)?;
    }
    Ok(())
}
