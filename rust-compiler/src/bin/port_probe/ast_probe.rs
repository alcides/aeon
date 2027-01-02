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
    LiftTerm {
        value: Term,
    },
    LiftType {
        value: Type,
    },
    LiftLiquid {
        value: Liquid,
    },
    LiftPredicate {
        value: Predicate,
    },
    BindCoreTerm {
        value: Term,
        incoming: Vec<(String, Name)>,
        populate: bool,
    },
    BindCoreType {
        value: Type,
        incoming: Vec<(String, Name)>,
    },
    BindCoreLiquid {
        value: Liquid,
        incoming: Vec<(String, Name)>,
    },
    PopulateMutual {
        value: Term,
    },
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
        use aeon_compiler::{core_bind, surface_bind::Renamings};
        let mut fresh = FreshCounter::default();
        match self {
            Self::LiftTerm { value } => lift_result(if value.valid() {
                aeon_compiler::lifting::lift(&value)
            } else {
                Err(aeon_compiler::lifting::LiftError::AssertionError)
            }),
            Self::LiftType { value } => lift_result(if value.valid() {
                aeon_compiler::lifting::lift_type(&value)
            } else {
                Err(aeon_compiler::lifting::LiftError::AssertionError)
            }),
            Self::LiftLiquid { value } => lift_result(if value.valid() {
                aeon_compiler::lifting::lift_liquid(&value)
            } else {
                Err(aeon_compiler::lifting::LiftError::AssertionError)
            }),
            Self::LiftPredicate { value } => lift_result(if value.body.valid() {
                aeon_compiler::lifting::lift_predicate(&value)
            } else {
                Err(aeon_compiler::lifting::LiftError::AssertionError)
            }),
            Self::BindCoreTerm {
                value,
                incoming,
                populate,
            } => {
                if !value.valid() {
                    return json!({"binding_error":"AssertionError","fresh":"0"});
                }
                match core_bind::bind_term(&value, &Renamings::from_entries(incoming), &mut fresh) {
                    Ok(t) => {
                        json!({"ast":if populate {core_bind::populate_mutual_companions(&t)} else {t},"fresh":fresh.count().to_string()})
                    }
                    Err(_) => {
                        json!({"binding_error":"AssertionError","fresh":fresh.count().to_string()})
                    }
                }
            }
            Self::BindCoreType { value, incoming } => {
                if !value.valid() {
                    return json!({"binding_error":"AssertionError","fresh":"0"});
                }
                match core_bind::bind_type(&value, &Renamings::from_entries(incoming), &mut fresh) {
                    Ok(t) => json!({"ast":t,"fresh":fresh.count().to_string()}),
                    Err(_) => {
                        json!({"binding_error":"AssertionError","fresh":fresh.count().to_string()})
                    }
                }
            }
            Self::BindCoreLiquid { value, incoming } => {
                if !value.valid() {
                    return json!({"binding_error":"AssertionError","fresh":"0"});
                }
                match core_bind::bind_liquid(&value, &Renamings::from_entries(incoming), &mut fresh)
                {
                    Ok(t) => json!({"ast":t,"fresh":fresh.count().to_string()}),
                    Err(_) => {
                        json!({"binding_error":"AssertionError","fresh":fresh.count().to_string()})
                    }
                }
            }
            Self::PopulateMutual { value } => {
                json!({"ast":core_bind::populate_mutual_companions(&value)})
            }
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

fn lift_result<T: serde::Serialize>(result: Result<T, aeon_compiler::lifting::LiftError>) -> Value {
    result.map(|v|json!({"value":v})).unwrap_or_else(|e|json!({"error":match e{aeon_compiler::lifting::LiftError::AssertionError=>"AssertionError",aeon_compiler::lifting::LiftError::ValueError=>"ValueError",aeon_compiler::lifting::LiftError::DeferredNativeArray=>"DeferredNativeArray"}}))
}
