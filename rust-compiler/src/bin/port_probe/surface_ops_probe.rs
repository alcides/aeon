use aeon_compiler::{
    name::Name,
    surface_analysis::get_type_vars,
    surface_ast::{STerm, SType},
    surface_equality::{term_equality, type_equality},
    surface_substitute::{self as sub, SubstitutionError, TypeParameter},
};
use serde::Deserialize;
use serde_json::{Value, json};
#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Op {
    Analyze {
        value: SType,
    },
    TypeEqual {
        a: SType,
        b: SType,
        rename: Vec<(Name, Name)>,
    },
    TermEqual {
        a: STerm,
        b: STerm,
        rename: Vec<(Name, Name)>,
    },
    Normalize {
        value: SType,
    },
    TypeInType {
        value: SType,
        replacement: SType,
        name: Name,
        by_text: bool,
    },
    TypeInTerm {
        value: STerm,
        replacement: SType,
        name: Name,
        by_text: bool,
    },
    ValueInType {
        value: SType,
        replacement: STerm,
        name: Name,
    },
    ValueInTerm {
        value: STerm,
        replacement: STerm,
        name: Name,
    },
    RefinementParam {
        value: SType,
        old: Name,
        new: Name,
    },
    AlignRefined {
        value: SType,
        name: Name,
    },
}
fn result<T: serde::Serialize>(r: Result<T, SubstitutionError>) -> Value {
    match r {
        Ok(v) => json!({"value":v}),
        Err(SubstitutionError::AssertionError | SubstitutionError::UnresolvedReplacement) => {
            json!({"error":"AssertionError"})
        }
        Err(SubstitutionError::ValueError(msg)) => json!({"error":"ValueError","message":msg}),
    }
}
fn selector(n: &Name, by_text: bool) -> TypeParameter<'_> {
    if by_text {
        TypeParameter::ByText(n.pretty())
    } else {
        TypeParameter::Exact(n)
    }
}
impl Op {
    pub fn run(self) -> Value {
        match self {
            Self::Analyze { value } => {
                let mut vars: Vec<_> = get_type_vars(&value)
                    .iter()
                    .map(|t| serde_json::to_value(t).expect("serializable type"))
                    .collect();
                vars.sort_by_key(Value::to_string);
                json!({"vars":vars,"display":value.to_string()})
            }
            Self::TypeEqual { a, b, rename } => {
                json!({"alpha":type_equality(&a,&b,&rename.into_iter().collect()),"source":a.source_eq(&b)})
            }
            Self::TermEqual { a, b, rename } => {
                json!({"alpha":term_equality(&a,&b,&rename.into_iter().collect()),"source":a.source_eq(&b)})
            }
            Self::Normalize { value } => result(sub::normalize(&value)),
            Self::TypeInType {
                value,
                replacement,
                name,
                by_text,
            } => result(sub::substitute_type(
                &value,
                &replacement,
                selector(&name, by_text),
            )),
            Self::TypeInTerm {
                value,
                replacement,
                name,
                by_text,
            } => result(sub::substitute_type_in_term(
                &value,
                &replacement,
                selector(&name, by_text),
            )),
            Self::ValueInType {
                value,
                replacement,
                name,
            } => result(sub::substitute_value_in_type(&value, &replacement, &name)),
            Self::ValueInTerm {
                value,
                replacement,
                name,
            } => result(sub::substitute_term(&value, &replacement, &name)),
            Self::RefinementParam { value, old, new } => {
                result(sub::substitute_refinement_parameter(&value, &old, &new))
            }
            Self::AlignRefined { value, name } => result(sub::align_refined_binder(&value, &name)),
        }
    }
}
