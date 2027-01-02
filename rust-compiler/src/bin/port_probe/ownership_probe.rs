use super::core_typing_probe::Entry;
use aeon_compiler::{
    ast::{Term, TermNode, Type},
    core_typing::TypingContext,
    multiplicity::Multiplicity as M,
    name::Name,
    ownership::{Ownership, Roots, Shapes, can_retain},
    ownership_facts::{Analysis, AnalysisError},
    qtt_usage::{Tally, Usage, binder_violation},
};
use serde::Deserialize;
use serde_json::{Value, json};

fn sorted(mut items: Vec<Value>) -> Vec<Value> {
    items.sort_by_key(Value::to_string);
    items
}
fn roots(value: &Roots) -> Vec<Value> {
    sorted(value.iter().map(|n| json!(n)).collect())
}
fn shape(value: &Ownership) -> Value {
    json!({"owned":value.owned,"result":value.result.as_deref().map(shape),"borrows":roots(&value.borrows),"parameter":value.parameter})
}
fn tally(value: &Tally) -> Value {
    json!({"uses":sorted(value.uses.iter().map(|(n,u)|json!([n,u])).collect()),"counts":sorted(value.counts.iter().map(|(n,c)|json!([n,c])).collect())})
}
#[derive(Deserialize)]
pub struct TallyInput {
    uses: Vec<(Name, Usage)>,
    counts: Vec<(Name, usize)>,
}
impl From<TallyInput> for Tally {
    fn from(t: TallyInput) -> Self {
        Self {
            uses: t.uses.into_iter().collect(),
            counts: t.counts.into_iter().collect(),
        }
    }
}
#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Request {
    Shape {
        linear_types: Roots,
        ty: Option<Type>,
        value: Ownership,
        other: Ownership,
        formal: Option<Name>,
        loans: Roots,
        quantity: M,
    },
    Usage {
        left: Usage,
        right: Usage,
        scale: M,
        quantity: M,
        count: usize,
        else_count: usize,
    },
    Tally {
        left: TallyInput,
        right: TallyInput,
        scale: M,
        alias: Name,
        target: Name,
    },
    Analyze {
        term: Term,
        entries: Option<Vec<Entry>>,
    },
}
fn error(e: AnalysisError) -> Value {
    let category = match e {
        AnalysisError::ResourceLimit => "ResourceLimit",
        AnalysisError::MissingOccurrence => "MissingOccurrence",
        AnalysisError::Multiplicity(_) => "ValueError",
        AnalysisError::Typing(e) => return super::core_typing_probe::error(e),
        AnalysisError::Substitution(_) => "SubstitutionError",
    };
    json!({"error":category})
}
fn analyze(term: &Term, ctx: Option<&TypingContext>, full: bool) -> Value {
    let a = match Analysis::infer(term, ctx) {
        Ok(a) => a,
        Err(e) => return error(e),
    };
    let t = match a.tally() {
        Ok(t) => t,
        Err(e) => return error(e),
    };
    let errors = match a.diagnostics() {
        Ok(d) => d,
        Err(e) => return error(e),
    };
    let mut result =
        json!({"tally":tally(&t),"diagnostics":sorted(errors.iter().map(|d|json!(d)).collect())});
    if full {
        fn walk(a: &Analysis, t: &Term, out: &mut Vec<Value>) {
            let f = a.facts.fact(t).expect("runtime fact exists");
            out.push(json!({"value":shape(&f.value),"ty":f.ty,"refs":roots(&f.references),"borrow_roots":roots(&a.facts.borrow_roots(t))}));
            use TermNode::*;
            match &*t.node {
                Annotation { expr, .. } => walk(a, expr, out),
                Application { fun, arg } => {
                    walk(a, fun, out);
                    walk(a, arg, out);
                }
                Abstraction { body, .. }
                | TypeApplication { body, .. }
                | RefinementApplication { body, .. }
                | TypeAbstraction { body, .. }
                | RefinementAbstraction { body, .. } => walk(a, body, out),
                Let {
                    var_value, body, ..
                }
                | Rec {
                    var_value, body, ..
                } => {
                    walk(a, var_value, out);
                    walk(a, body, out);
                }
                If {
                    cond,
                    then,
                    otherwise,
                } => {
                    walk(a, cond, out);
                    walk(a, then, out);
                    walk(a, otherwise, out);
                }
                _ => {}
            }
        }
        let mut facts = vec![];
        walk(&a, a.term(), &mut facts);
        result["facts"] = json!(facts);
        result["linear_types"] = json!(roots(&a.facts.linear_types));
        result["borrowed_functions"] = json!(roots(&a.facts.borrowed_functions));
        result["origins"] = json!(sorted(
            a.facts.origins.iter().map(|(n, o)| json!([n, o])).collect()
        ));
        result["recursive"] = json!(sorted(
            a.facts
                .recursive
                .iter()
                .map(|(n, o)| json!([n, shape(o)]))
                .collect()
        ));
        result["bindings"]=json!(sorted(a.facts.bindings.iter().map(|(n,b)|json!([n,{"ty":b.ty,"value":shape(&b.ownership),"quantity":b.quantity}])).collect()));
    }
    result
}
pub fn connected(entries: aeon_compiler::bindings::Scope<Type>, term: &Term) -> Value {
    json!({"stage":"linearity","result":analyze(term,Some(&TypingContext::from_initialized_scope(entries)),false)})
}
pub fn run(r: Request) -> Result<Value, String> {
    use Request::{Analyze, Shape};
    Ok(match r {
        Shape {
            linear_types,
            ty,
            value,
            other,
            formal,
            loans,
            quantity,
        } => {
            let s = Shapes {
                linear_types: &linear_types,
            };
            let ty = ty.as_ref();
            json!({"can_retain":can_retain(ty),"from_type":shape(&s.from_type(ty,false)),"linear":shape(&s.from_type(ty,true)),"external":shape(&s.external_type(ty)),"recursive":shape(&s.recursive_shape(value.clone(),ty)),"specialize":shape(&s.specialize(value.clone(),ty)),"fits":s.fits(&value,ty,quantity),"has":value.has_ownership(),"merge":shape(&value.clone().merge(other)),"substitute":shape(&value.clone().substitute(formal.as_ref(),&loans)),"borrowing":shape(&value.clone().borrowing(&loans)),"retaining":shape(&value.retaining())})
        }
        Request::Usage {
            left,
            right,
            scale,
            quantity,
            count,
            else_count,
        } => {
            let conv = |r: Result<Usage, _>| {
                r.map_or_else(|_| json!({"error":"ValueError"}), |u| json!(u))
            };
            json!({"add":conv(left.sequence(right)),"scale":conv(left.scale(scale)),"branch":conv(left.branch(right,count,else_count)),"binder":binder_violation(quantity,left,count)})
        }
        Request::Tally {
            left,
            right,
            scale,
            alias,
            target,
        } => {
            let (left, right): (Tally, Tally) = (left.into(), right.into());
            let conv = |r: Result<Tally, _>| {
                r.map_or_else(|_| json!({"error":"ValueError"}), |t| tally(&t))
            };
            json!({"add":conv(left.clone().sequence(right.clone())),"scale":conv(left.clone().scale(scale)),"branch":conv(left.clone().branch(right)),"alias":conv(left.clone().alias(&alias,&target)),"drop":tally(&left.drop_name(&alias))})
        }
        Analyze { term, entries } => {
            let ctx = entries.map(|entries| {
                TypingContext::new(entries.into_iter().map(Entry::binder).collect())
            });
            analyze(&term, ctx.as_ref(), true)
        }
    })
}
