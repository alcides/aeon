use super::inference_probe::{err, labels, state, wire};
use aeon_compiler::{
    elaborate_term::{Elaborator, Error, FirstPass, Scope, Term, TermNode},
    elaboration_types::{TypeGraph, TypeId, elaborate_foralls},
    import_interfaces::ElaborationScope,
    name::{FreshCounter, Name},
    surface_ast::{STerm, SType},
    surface_transform::{parse_expression, parse_type},
};
use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::HashMap;

fn term_wire(g: &TypeGraph, t: &Term, ids: &HashMap<TypeId, usize>) -> Value {
    let tm = |t| term_wire(g, t, ids);
    let ty = |t| wire(g, t, ids);
    use TermNode::*;
    let mut v = match &*t.node {
        Original(t) => return json!(t),
        Annotation(e, t) => json!({"tag":"SAnnotation","expr":tm(e),"type":ty(*t)}),
        Abstraction(n, b) => json!({"tag":"SAbstraction","var_name":n,"body":tm(b)}),
        Application(f, a) => json!({"tag":"SApplication","fun":tm(f),"arg":tm(a)}),
        TypeApplication(b, t) => json!({"tag":"STypeApplication","body":tm(b),"type":ty(*t)}),
        RefinementApplication(b, p) => {
            json!({"tag":"SRefinementApplication","body":tm(b),"refinement":tm(p)})
        }
        TypeAbstraction(n, k, b) => {
            json!({"tag":"STypeAbstraction","name":n,"kind":k,"body":tm(b)})
        }
        RefinementAbstraction(n, s, b) => {
            json!({"tag":"SRefinementAbstraction","name":n,"sort":ty(*s),"body":tm(b)})
        }
        InstanceHole(t) => json!({"tag":"SInstanceHole","class_type":ty(*t)}),
        Let(n, v, b, m) => {
            json!({"tag":"SLet","var_name":n,"var_value":tm(v),"body":tm(b),"multiplicity":m})
        }
        Rec {
            name,
            ty,
            value,
            body,
            decreasing_by,
            multiplicity,
            mutual_group_id,
            companions,
        } => {
            json!({"tag":"SRec","var_name":name,"var_type":ty,"var_value":tm(value),"body":tm(body),"decreasing_by":decreasing_by,"multiplicity":multiplicity,"mutual_group_id":mutual_group_id,"companions":companions})
        }
        If(c, t, e) => json!({"tag":"SIf","cond":tm(c),"then":tm(t),"otherwise":tm(e)}),
    };
    v["loc"] = json!(t.loc);
    v
}
fn error(g: &TypeGraph, e: Error, ids: &HashMap<TypeId, usize>) -> Value {
    match e {
        Error::Inference(e) => err(g, e, ids),
        Error::Unknown(t) => json!({"error":"UnificationUnknownTypeError","term":t}),
        Error::Method { method, base, loc } => {
            json!({"error":"MethodResolutionError","method":method,"base":base,"loc":loc})
        }
    }
}
#[derive(Deserialize)]
pub struct Request {
    source: String,
    #[serde(default)]
    bindings: Vec<(Name, String)>,
    expected: Option<String>,
    #[serde(default)]
    foralls: bool,
    #[serde(default)]
    spine: bool,
}
fn execute(
    e: &mut Elaborator<'_>,
    scope: &Scope,
    t: &STerm,
    expected: Option<TypeId>,
    spine: bool,
) -> Value {
    let mut errors = vec![];
    let result = if let Some(ty) = expected {
        if spine {
            e.check_program_spine(scope, t, ty).map(|p| match p {
                FirstPass::Ready(term) => (term, None),
                FirstPass::Rejected {
                    diagnostics,
                    diagnostic_term,
                } => {
                    errors = diagnostics;
                    (diagnostic_term, None)
                }
            })
        } else {
            e.check(scope, t, ty).map(|t| (t, None))
        }
    } else {
        e.synth(scope, t).map(|(t, ty)| (t, Some(ty)))
    };
    let ids = labels(&e.graph);
    let result = match result {
        Ok((t, ty)) => {
            json!({"term":term_wire(&e.graph,&t,&ids),"type":ty.map(|t|wire(&e.graph,t,&ids))})
        }
        Err(err) => error(&e.graph, err, &ids),
    };
    json!({"result":result,"errors":errors.into_iter().map(|err|error(&e.graph,err,&ids)).collect::<Vec<_>>(),"vars":state(&e.graph,&ids),"fresh":e.fresh.count().to_string()})
}
pub fn connected(scope: &ElaborationScope, t: &STerm, fresh: &mut FreshCounter) -> Value {
    let mut e = Elaborator::new(fresh);
    let scope = Scope::from_surface(scope, &mut e.graph);
    let t = match elaborate_foralls(t) {
        Ok(t) => t,
        Err(_) => return json!({"error":"AssertionError"}),
    };
    let expected = e.graph.import_surface(&SType::builtin("Top"));
    execute(&mut e, &scope, &t, Some(expected), true)
}
pub fn run(req: Request) -> Value {
    let mut fresh = FreshCounter::default();
    let mut bindings = vec![];
    for (name, source) in req.bindings {
        let Ok(ty) = parse_type(&source, "test.ae", &mut fresh) else {
            return json!({"error":"ParseError"});
        };
        bindings.push((name, ty));
    }
    let Ok(mut t) = parse_expression(&req.source, "test.ae", &mut fresh) else {
        return json!({"error":"ParseError"});
    };
    let expected = match req.expected {
        Some(source) => match parse_type(&source, "test.ae", &mut fresh) {
            Ok(t) => Some(t),
            Err(_) => return json!({"error":"ParseError"}),
        },
        None => None,
    };
    if req.foralls {
        t = match elaborate_foralls(&t) {
            Ok(t) => t,
            Err(_) => return json!({"error":"AssertionError"}),
        };
    }
    let mut e = Elaborator::new(&mut fresh);
    let mut scope = Scope::default();
    for (n, t) in bindings {
        scope = scope.with_var(n, e.graph.import_surface(&t));
    }
    let expected = expected.map(|t| e.graph.import_surface(&t));
    execute(&mut e, &scope, &t, expected, req.spine)
}
