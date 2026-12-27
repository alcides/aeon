//! AST probe operations, deliberately not a source parser or compiler entrypoint.
use aeon_compiler::{
    ast::{AstError, Liquid, Predicate, Term, Type},
    name::{FreshCounter, Name},
};
use serde::Deserialize;
use serde_json::{Value, json};

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum AstRequest {
    SubstituteLiquid {
        value: Liquid,
        replacement: Liquid,
        name: Name,
    },
    ApplyPredicate {
        predicate: Predicate,
        args: Vec<Liquid>,
    },
    SubstitutePredicate {
        predicate: Predicate,
        replacement: Liquid,
        name: Name,
    },
    Liquid {
        a: Liquid,
        b: Liquid,
        render: bool,
    },
    Term {
        a: Term,
        b: Term,
        render: bool,
    },
    Type {
        a: Type,
        b: Type,
        render: bool,
        extra: Vec<(Name, Type)>,
    },
}
fn err(error: AstError) -> Value {
    json!({"error":match error {AstError::AssertionError=>"AssertionError",AstError::ValueError=>"ValueError"}})
}
impl AstRequest {
    pub fn run(self) -> Value {
        match self {
            Self::SubstituteLiquid {
                value,
                replacement,
                name,
            } => value
                .substitute(&replacement, &name)
                .map(|v| json!(v))
                .unwrap_or_else(err),
            Self::ApplyPredicate { predicate, args } => predicate
                .apply(&args, &mut FreshCounter::default())
                .map(|v| json!(v))
                .unwrap_or_else(err),
            Self::SubstitutePredicate {
                predicate,
                replacement,
                name,
            } => predicate
                .substitute(&replacement, &name, &mut FreshCounter::default())
                .map(|v| json!(v))
                .unwrap_or_else(err),
            Self::Liquid { a, b, render } => {
                if !a.valid() || !b.valid() {
                    return json!({"error":"AssertionError"});
                }
                json!({"a":a,"b":b,"eq":a.source_eq(&b),"free":a.free_vars(),"safe":a.safe_for_application(),"display":render.then(||a.to_string())})
            }
            Self::Term { a, b, render } => {
                if !a.valid() || !b.valid() {
                    return json!({"error":"AssertionError"});
                }
                json!({"a":a,"b":b,"eq":a.source_eq(&b),"display":render.then(||a.to_string())})
            }
            Self::Type {
                a,
                b,
                render,
                extra,
            } => {
                if !a.valid() || !b.valid() || extra.iter().any(|(_, t)| !t.valid()) {
                    return json!({"error":"AssertionError"});
                }
                let bare = a.is_bare().map(|b| json!(b)).unwrap_or_else(err);
                let vars = a
                    .type_vars()
                    .map(|s| {
                        let mut v: Vec<_> = s.into_iter().collect();
                        v.sort_by(|x, y| x.pretty().cmp(y.pretty()).then(x.compare_id(y)));
                        json!(v)
                    })
                    .unwrap_or_else(err);
                let parts = a
                    .extract_parts(&mut FreshCounter::default())
                    .map(|p| json!(p))
                    .unwrap_or_else(err);
                let predicate = a.as_predicate_type(&mut FreshCounter::default());
                json!({"a":a,"b":b,"eq":a.source_eq(&b),"display":render.then(||a.to_string()),"base":a.base(),"free":a.free_term_vars(),"vars":vars,"bare":bare,"parts":parts,"predicate":predicate,"unrefined":a.refined_to_unrefined(),"with_binders":a.clone().with_binders(extra)})
            }
        }
    }
}
