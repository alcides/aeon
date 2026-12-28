use aeon_compiler::{
    ast::default_location,
    elaboration_types::{self as e, InferError, Node, TypeGraph, TypeId},
    kind::Kind,
    name::{FreshCounter, Name},
    surface_ast::STerm,
    surface_bind::{Renamings, bind_term},
    surface_transform::{parse_expression, parse_type},
};
use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::{HashMap, HashSet};
#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Spec {
    Type {
        source: String,
    },
    Var {
        name: Name,
        #[serde(default)]
        k: Option<Kind>,
        parameter: Option<String>,
        function: Option<String>,
    },
    Applied {
        head: usize,
        args: Vec<usize>,
    },
    Union {
        items: Vec<usize>,
    },
    Intersection {
        items: Vec<usize>,
    },
}
#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Step {
    Unify {
        sub: usize,
        sup: usize,
        source: Option<String>,
    },
    Bound {
        var: usize,
        upper: bool,
        ty: usize,
        source: Option<String>,
    },
    Constrain {
        var: usize,
        ty: usize,
    },
    Direction {
        ty: usize,
    },
    Substitute {
        ty: usize,
        alpha: Name,
        beta: usize,
        inst: bool,
    },
    Free {
        ty: usize,
        bound: bool,
    },
    Export {
        ty: usize,
    },
    Apply {
        head: usize,
        args: Vec<usize>,
    },
    Equal {
        left: usize,
        right: usize,
    },
    Resolve {
        ty: usize,
    },
    Replace {
        ty: usize,
    },
    Collapse {
        ty: usize,
    },
    Remove {
        ty: usize,
    },
    Merge {
        left: usize,
        right: usize,
    },
    Same {
        left: usize,
        right: usize,
    },
    BaseSubtype {
        sub: usize,
        sup: usize,
    },
}
#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Request {
    Graph {
        nodes: Vec<Spec>,
        steps: Vec<Step>,
        #[serde(default)]
        type_vars: HashSet<Name>,
    },
    Forall {
        source: String,
        bind: bool,
    },
}
pub(super) fn labels(g: &TypeGraph) -> HashMap<TypeId, usize> {
    g.variables()
        .enumerate()
        .map(|(i, (id, _))| (id, i))
        .collect()
}
pub(super) fn wire(g: &TypeGraph, id: TypeId, ids: &HashMap<TypeId, usize>) -> Value {
    if let Some(i) = ids.get(&id) {
        return json!({"uvar":i});
    }
    let n = g.node(id);
    let w = |t| wire(g, t, ids);
    let list = |ts: &[TypeId]| ts.iter().map(|t| w(*t)).collect::<Vec<_>>();
    use Node::*;
    let mut v = match &n.node {
        Var(name) => json!({"tag":"STypeVar","name":name}),
        Constructor {
            name,
            args,
            refinements,
        } => {
            json!({"tag":"STypeConstructor","name":name,"args":list(args),"refinements":refinements.iter().map(|p|super::elaborate_term_probe::term_wire(g,p,ids)).collect::<Vec<_>>()})
        }
        Refined {
            name,
            inner,
            predicate,
        } => {
            json!({"tag":"SRefinedType","name":name,"type":w(*inner),"refinement":super::elaborate_term_probe::term_wire(g,predicate,ids)})
        }
        Arrow {
            name,
            arg,
            result,
            quantity,
            instance,
        } => {
            json!({"tag":"SAbstractionType","var_name":name,"var_type":w(*arg),"type":w(*result),"multiplicity":quantity,"is_instance":instance})
        }
        Forall { name, kind, body } => {
            json!({"tag":"STypePolymorphism","name":name,"kind":kind,"body":w(*body)})
        }
        RForall { name, sort, body } => {
            json!({"tag":"SRefinementPolymorphism","name":name,"sort":w(*sort),"body":w(*body)})
        }
        Applied { head, args } => json!({"tag":"AppliedType","head":w(*head),"args":list(args)}),
        Union(items) => return json!({"tag":"Union","united":list(items)}),
        Intersection(items) => return json!({"tag":"Intersection","intersected":list(items)}),
        UVar(_) => unreachable!(),
    };
    v["loc"] = json!(n.loc);
    v
}
fn conflict_wire(
    g: &TypeGraph,
    c: &aeon_compiler::inference_resolution::Conflict,
    ids: &HashMap<TypeId, usize>,
) -> Value {
    json!({"requirements":c.requirements.iter().map(|(t,s)|json!([wire(g,*t,ids),s.as_ref().map(|t|super::elaborate_term_probe::term_wire(g,t,ids))])).collect::<Vec<_>>(),"parameter":c.parameter,"function":c.function})
}
pub(super) fn err(g: &TypeGraph, e: InferError, ids: &HashMap<TypeId, usize>) -> Value {
    let diagnostic = g.render_inference_error(&e);
    match e {
        InferError::Subtyping {
            sub,
            sup,
            source,
            context,
        } => {
            json!({"error":"UnificationSubtypingError","sub":wire(g,sub,ids),"sup":wire(g,sup,ids),"source":source.as_ref().map(|t|super::elaborate_term_probe::term_wire(g,t,ids)),"context":context.map(|c|conflict_wire(g,&c,ids)),"diagnostic":diagnostic})
        }
        InferError::PendingMethodResolution => json!({"error":"PendingMethodResolution"}),
        InferError::Conflict {
            first,
            second,
            resolved,
            context,
            source,
        } => {
            json!({"error":"UnificationFailedError","first":wire(g,first,ids),"second":wire(g,second,ids),"resolved":resolved.iter().map(|t|wire(g,*t,ids)).collect::<Vec<_>>(),"context":context.map(|c|json!({"requirements":c.requirements.iter().map(|(t,s)|json!([wire(g,*t,ids),s.as_ref().map(|t|super::elaborate_term_probe::term_wire(g,t,ids))])).collect::<Vec<_>>(),"parameter":c.parameter,"function":c.function})),"source":source.as_ref().map(|t|super::elaborate_term_probe::term_wire(g,t,ids)),"diagnostic":diagnostic})
        }
        InferError::InternalType => json!({"error":"InternalType"}),
        InferError::Assertion => json!({"error":"AssertionError"}),
        InferError::ResourceLimit => json!({"error":"ResourceLimit"}),
        InferError::Substitution(e) => json!({"error":e}),
    }
}
pub(super) fn state(g: &TypeGraph, ids: &HashMap<TypeId, usize>) -> Value {
    json!(g.variables().map(|(_,v)|{
        let bounds=|bs:&[e::Bound]|bs.iter().map(|b|json!([wire(g,b.ty,ids),b.source.as_ref().map(|t|super::elaborate_term_probe::term_wire(g,t,ids))])).collect::<Vec<_>>();
        json!({"name":v.name,"kind":v.kind,"parameter":v.parameter,"function":v.function,"lower":bounds(&v.lower),"upper":bounds(&v.upper)})
    }).collect::<Vec<_>>())
}
pub fn run(req: Request) -> Result<Value, String> {
    let mut fresh = FreshCounter::default();
    match req {
        Request::Forall { source, bind } => {
            let mut t = match parse_expression(&source, "test.ae", &mut fresh) {
                Ok(t) => t,
                Err(_) => return Ok(json!({"error":"ParseError"})),
            };
            if bind {
                t = bind_term(&t, &Renamings::default(), &mut fresh)
                    .map_err(|e| format!("{e:?}"))?;
            }
            let result = match e::elaborate_foralls(&t) {
                Ok(t) => json!({"term":t}),
                Err(_) => json!({"error":"AssertionError"}),
            };
            Ok(json!({"result":result,"fresh":fresh.count().to_string()}))
        }
        Request::Graph {
            nodes,
            steps,
            type_vars,
        } => {
            let mut g = TypeGraph::default();
            let mut ts = vec![];
            for s in nodes {
                let id = match s {
                    Spec::Type { source } => g.import_surface(
                        &parse_type(&source, "test.ae", &mut fresh).map_err(|e| e.to_string())?,
                    ),
                    Spec::Var {
                        name,
                        k,
                        parameter,
                        function,
                    } => g.variable(
                        name,
                        k,
                        parameter,
                        function
                            .map(|s| {
                                parse_expression(&s, "test.ae", &mut fresh)
                                    .map_err(|e| e.to_string())
                            })
                            .transpose()?,
                    ),
                    Spec::Applied { head, args } => g.allocate(
                        Node::Applied {
                            head: ts[head],
                            args: args.iter().map(|i| ts[*i]).collect(),
                        },
                        Some(aeon_compiler::location::Location::Synthesized {
                            reason: "constructor application".into(),
                        }),
                    ),
                    Spec::Union { items } => {
                        g.allocate(Node::Union(items.iter().map(|i| ts[*i]).collect()), None)
                    }
                    Spec::Intersection { items } => g.allocate(
                        Node::Intersection(items.iter().map(|i| ts[*i]).collect()),
                        None,
                    ),
                };
                ts.push(id);
            }
            let mut outputs = vec![];
            for s in steps {
                let mut parse_source = |source: Option<String>| -> Result<Option<STerm>, String> {
                    source
                        .map(|s| {
                            parse_expression(&s, "test.ae", &mut fresh).map_err(|e| e.to_string())
                        })
                        .transpose()
                };
                let res = match s {
                    Step::Unify { sub, sup, source } => {
                        let source = parse_source(source)?;
                        let r = g.unify(ts[sub], ts[sup], source, &type_vars, &mut fresh);
                        match r {
                            Ok(v) => {
                                json!({"types":v.iter().map(|t|wire(&g,*t,&labels(&g))).collect::<Vec<_>>()})
                            }
                            Err(e) => err(&g, e, &labels(&g)),
                        }
                    }
                    Step::Bound {
                        var,
                        upper,
                        ty,
                        source,
                    } => {
                        g.add_bound(ts[var], upper, ts[ty], parse_source(source)?)
                            .map_err(|e| format!("{e:?}"))?;
                        json!({"ok":true})
                    }
                    Step::Constrain { var, ty } => {
                        g.constrain_upper(ts[var], ts[ty])
                            .map_err(|e| format!("{e:?}"))?;
                        json!({"ok":true})
                    }
                    Step::Direction { ty } => {
                        let v = g.extract_direction(ts[ty]);
                        json!({"types":v.iter().map(|t|wire(&g,*t,&labels(&g))).collect::<Vec<_>>()})
                    }
                    Step::Substitute {
                        ty,
                        alpha,
                        beta,
                        inst,
                    } => match g.substitute(ts[ty], &alpha, ts[beta], inst, &mut fresh) {
                        Ok(t) => {
                            let r = json!({"type":wire(&g,t,&labels(&g)),"alias":ts.iter().position(|v|*v==t)});
                            ts.push(t);
                            r
                        }
                        Err(e) => err(&g, e, &labels(&g)),
                    },
                    Step::Free { ty, bound } => {
                        let mut ns: Vec<_> = g.free_type_vars(ts[ty], bound).into_iter().collect();
                        ns.sort_by(|a, b| a.pretty().cmp(b.pretty()).then(a.id().cmp(b.id())));
                        json!({"names":ns})
                    }
                    Step::Export { ty } => match g.export_surface(ts[ty]) {
                        Ok(t) => json!({"type":t}),
                        Err(e) => err(&g, e, &labels(&g)),
                    },
                    Step::Apply { head, args } => {
                        let t = g.apply_constructor(
                            ts[head],
                            args.iter().map(|i| ts[*i]).collect(),
                            default_location(),
                        );
                        let out = json!({"type":wire(&g,t,&labels(&g))});
                        ts.push(t);
                        out
                    }
                    Step::Resolve { ty }
                    | Step::Replace { ty }
                    | Step::Collapse { ty }
                    | Step::Remove { ty } => {
                        let r = match s {
                            Step::Resolve { .. } => g.resolve_uvars(ts[ty]),
                            Step::Replace { .. } => g.replace_unification_variables(ts[ty]),
                            Step::Collapse { .. } => g.handle_unification(ts[ty], &mut fresh),
                            _ => g.remove_unions(ts[ty], &mut fresh),
                        };
                        match r {
                            Ok(t) => {
                                let r = json!({"type":wire(&g,t,&labels(&g))});
                                ts.push(t);
                                r
                            }
                            Err(e) => err(&g, e, &labels(&g)),
                        }
                    }
                    Step::Merge { left, right } => {
                        match g.merge_inferred_refinements(ts[left], ts[right], &mut fresh) {
                            Ok(t) => json!({"type":t.map(|t|wire(&g,t,&labels(&g)))}),
                            Err(e) => err(&g, e, &labels(&g)),
                        }
                    }
                    Step::Same { left, right } => {
                        match g.same_inferred_type(ts[left], ts[right], &mut fresh) {
                            Ok(v) => json!({"same":v}),
                            Err(e) => err(&g, e, &labels(&g)),
                        }
                    }
                    Step::BaseSubtype { sub, sup } => {
                        json!({"subtype":g.base_subtype(ts[sub],ts[sup])})
                    }
                    Step::Equal { left, right } => {
                        json!({"equal":g.equal(ts[left],ts[right]),"identity":ts[left]==ts[right]})
                    }
                };
                outputs.push(json!({"result":res,"variables":state(&g,&labels(&g)),"fresh":fresh.count().to_string()}));
            }
            Ok(json!(outputs))
        }
    }
}
