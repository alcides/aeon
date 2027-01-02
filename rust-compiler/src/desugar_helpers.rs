//! Pure surface desugaring helpers: match handlers, definition signatures,
//! inferred unary termination metrics, and the recursive definition spine.
use crate::{
    ast::{DecimalInt, Literal, default_location},
    bindings::{Binder, BinderData, Scope, SharedName},
    multiplicity::Multiplicity,
    name::Name,
    surface_ast::*,
};
use std::collections::{HashMap, HashSet};

pub fn dedupe_type_decls(decls: &[TypeDecl]) -> Vec<TypeDecl> {
    let mut out: Vec<TypeDecl> = vec![];
    let mut position: HashMap<&str, usize> = HashMap::new();
    for td in decls {
        if let Some(i) = position.get(td.name.pretty()) {
            if td.args.len() > out[*i].args.len() {
                out[*i] = td.clone();
            }
        } else {
            position.insert(td.name.pretty(), out.len());
            out.push(td.clone());
        }
    }
    out
}
pub fn determine_main_function(p: &Program, is_main_hole: bool) -> STerm {
    if let Some(d) = p.definitions.iter().find(|d| d.name.pretty() == "main") {
        STerm::app(
            STerm::var(Name::new("main", d.name.id().clone()), default_location()),
            STerm::literal(
                Literal::Int(DecimalInt(1.into())),
                "Int",
                default_location(),
            ),
            default_location(),
        )
    } else if is_main_hole {
        STerm::synthetic(STermNode::SHole {
            name: Name::new("main", 0),
        })
    } else {
        STerm::literal(
            Literal::Int(DecimalInt(1.into())),
            "Int",
            default_location(),
        )
    }
}
fn stype_base_int(mut t: &SType) -> bool {
    while let STypeNode::SRefinedType { ty, .. } = &*t.node {
        t = ty;
    }
    matches!(&*t.node,STypeNode::STypeConstructor{name,..} if name.pretty()=="Int")
}
fn recursive_call(t: &STerm, fname: &Name) -> bool {
    let mut cur = t;
    while let STermNode::SApplication { fun, .. } = &*cur.node {
        cur = fun;
    }
    matches!(*t.node, STermNode::SApplication { .. })
        && matches!(&*cur.node,STermNode::SVar{name} if name==fname)
}
fn contains_recursive_call(t: &STerm, fname: &Name) -> bool {
    if recursive_call(t, fname) {
        return true;
    }
    use STermNode::*;
    let walk = |t: &STerm| contains_recursive_call(t, fname);
    match &*t.node {
        SApplication { fun, arg } => walk(fun) || walk(arg),
        SAbstraction { body, .. } => walk(body),
        SLet {
            var_value, body, ..
        } => var_value.as_ref().is_some_and(walk) || walk(body),
        SRec {
            var_value, body, ..
        } => walk(var_value) || walk(body),
        SIf {
            cond,
            then,
            otherwise,
        } => walk(cond) || walk(then) || walk(otherwise),
        SAnnotation { expr, .. } => walk(expr),
        SMatch {
            scrutinee,
            branches,
        } => walk(scrutinee) || branches.iter().any(|b| walk(&b.body)),
        _ => false,
    }
}
pub fn definition_with_inferred_decreasing(d: &Definition) -> Definition {
    if d.decreasing_by.is_empty()
        && d.args.len() == 1
        && stype_base_int(&d.args[0].1)
        && contains_recursive_call(&d.body, &d.name)
    {
        return Definition {
            decreasing_by: vec![STerm::var(d.args[0].0.clone(), default_location())],
            ..d.clone()
        };
    }
    d.clone()
}
pub fn type_of_definition(d: &Definition) -> SType {
    let mut t = d.ty.clone();
    for (i, (n, a)) in d.args.iter().enumerate().rev() {
        t = SType::new(
            STypeNode::SAbstractionType {
                var_name: n.clone(),
                var_type: a.clone(),
                ty: t,
                multiplicity: d
                    .arg_multiplicities
                    .get(i)
                    .copied()
                    .unwrap_or(Multiplicity::Omega),
                is_instance: d.instance_flags.get(i).copied().unwrap_or(false),
            },
            d.loc.clone(),
        );
    }
    for (name, sort) in d.rforalls.iter().rev() {
        t = SType::new(
            STypeNode::SRefinementPolymorphism {
                name: name.clone(),
                sort: sort.clone(),
                body: t,
            },
            d.loc.clone(),
        );
    }
    for (name, kind) in d.foralls.iter().rev() {
        t = SType::new(
            STypeNode::STypePolymorphism {
                name: name.clone(),
                kind: kind.clone(),
                body: t,
            },
            d.loc.clone(),
        );
    }
    t
}
pub fn convert_definition_to_srec(
    program: STerm,
    d: &Definition,
    companions: TypeBinders,
) -> STerm {
    let d = definition_with_inferred_decreasing(d);
    let mut body = d.body.clone();
    for (n, _) in d.args.iter().rev() {
        body = STerm::new(
            STermNode::SAbstraction {
                var_name: n.clone(),
                body,
            },
            d.loc.clone(),
        );
    }
    for (name, sort) in d.rforalls.iter().rev() {
        body = STerm::new(
            STermNode::SRefinementAbstraction {
                name: name.clone(),
                sort: sort.clone(),
                body,
            },
            d.loc.clone(),
        );
    }
    for (name, kind) in d.foralls.iter().rev() {
        body = STerm::new(
            STermNode::STypeAbstraction {
                name: name.clone(),
                kind: kind.clone(),
                body,
            },
            d.loc.clone(),
        );
    }
    STerm::new(
        STermNode::SRec {
            var_name: d.name.clone(),
            var_type: type_of_definition(&d),
            var_value: body,
            body: program,
            decreasing_by: d.decreasing_by,
            multiplicity: Multiplicity::Omega,
            mutual_group_id: d.mutual_group_id,
            companions,
        },
        d.loc,
    )
}
pub fn update_program_and_context(
    mut program: STerm,
    defs: &[Definition],
    ctx: &mut Scope<SType>,
) -> STerm {
    let mut group_members: HashMap<&BigIntAlias, TypeBinders> = HashMap::new();
    for d in defs {
        if let Some(id) = &d.mutual_group_id {
            group_members
                .entry(&id.0)
                .or_default()
                .push((d.name.clone(), type_of_definition(d)));
        }
    }
    for d in defs.iter().rev() {
        if matches!(&*d.body.node,STermNode::SVar{name} if name.pretty()=="uninterpreted") {
            ctx.edit_entries(|e| {
                e.push(Binder::new(
                    SharedName::new(d.name.clone()),
                    BinderData::Uninterpreted(type_of_definition(d)),
                ))
            });
        } else {
            let companions = d
                .mutual_group_id
                .as_ref()
                .map(|id| {
                    group_members[&id.0]
                        .iter()
                        .filter(|(n, _)| n != &d.name)
                        .cloned()
                        .collect()
                })
                .unwrap_or_default();
            program = convert_definition_to_srec(program, d, companions);
        }
    }
    program
}
type BigIntAlias = num_bigint::BigInt;

pub struct MatchLowering<'a> {
    inductive_decls: &'a [InductiveDecl],
    inductive_info: Vec<(Name, HashSet<String>)>,
    recursors: &'a HashMap<String, Name>,
}
impl<'a> MatchLowering<'a> {
    pub fn new(inductive_decls: &'a [InductiveDecl], recursors: &'a HashMap<String, Name>) -> Self {
        let mut info: Vec<(Name, HashSet<String>)> = Vec::new();
        for d in inductive_decls {
            let constructors = d
                .constructors
                .iter()
                .map(|c| c.name.pretty().to_owned())
                .collect();
            if let Some((_, cons)) = info.iter_mut().find(|(n, _)| n == &d.name) {
                *cons = constructors;
            } else {
                info.push((d.name.clone(), constructors));
            }
        }
        Self {
            inductive_decls,
            inductive_info: info,
            recursors,
        }
    }
    pub fn term(&self, t: &STerm) -> STerm {
        use STermNode::*;
        let node = match &*t.node {
            SMatch {
                scrutinee,
                branches,
            } => {
                let lowered = self.term(scrutinee);
                let chosen = branches
                    .iter()
                    .find_map(|b| b.qualifier.as_ref())
                    .and_then(|q| self.inductive_info.iter().find(|(n, _)| n.pretty() == q))
                    .or_else(|| {
                        self.inductive_info.iter().find(|(_, cs)| {
                            branches.iter().all(|b| cs.contains(b.constructor.pretty()))
                        })
                    });
                let Some((name, _)) = chosen else {
                    // Reference deliberately leaves unmatched branches untouched;
                    // a later checker must reject unresolved matches.
                    return STerm::new(
                        SMatch {
                            scrutinee: lowered,
                            branches: branches.clone(),
                        },
                        t.loc.clone(),
                    );
                };
                let rec = self
                    .recursors
                    .get(name.pretty())
                    .cloned()
                    .unwrap_or_else(|| Name::unresolved(&format!("{}_rec", name.pretty())));
                let mut out = STerm::app(STerm::var(rec, t.loc.clone()), lowered, t.loc.clone());
                for decl in self.inductive_decls.iter().filter(|d| &d.name == name) {
                    for c in &decl.constructors {
                        let branch = branches
                            .iter()
                            .find(|b| b.constructor.pretty() == c.name.pretty());
                        let (body, binders) = if let Some(b) = branch {
                            (
                                b.body.clone(),
                                if b.binders.is_empty() {
                                    c.args.iter().map(|(n, _)| n.clone()).collect()
                                } else {
                                    b.binders.clone()
                                },
                            )
                        } else {
                            (
                                STerm::new(
                                    SHole {
                                        name: Name::unresolved("todo"),
                                    },
                                    t.loc.clone(),
                                ),
                                c.args.iter().map(|(n, _)| n.clone()).collect::<Vec<_>>(),
                            )
                        };
                        let mut body = self.term(&body);
                        for var_name in binders.into_iter().rev() {
                            body = STerm::new(SAbstraction { var_name, body }, t.loc.clone());
                        }
                        out = STerm::app(out, body, t.loc.clone());
                    }
                }
                return out;
            }
            SApplication { fun, arg } => SApplication {
                fun: self.term(fun),
                arg: self.term(arg),
            },
            SAbstraction { var_name, body } => SAbstraction {
                var_name: var_name.clone(),
                body: self.term(body),
            },
            SLet {
                var_name,
                var_value,
                body,
                multiplicity,
            } => SLet {
                var_name: var_name.clone(),
                var_value: var_value.as_ref().map(|v| self.term(v)),
                body: self.term(body),
                multiplicity: *multiplicity,
            },
            SRec {
                var_name,
                var_type,
                var_value,
                body,
                decreasing_by,
                multiplicity,
                mutual_group_id,
                companions,
            } => SRec {
                var_name: var_name.clone(),
                var_type: var_type.clone(),
                var_value: self.term(var_value),
                body: self.term(body),
                decreasing_by: decreasing_by.iter().map(|m| self.term(m)).collect(),
                multiplicity: *multiplicity,
                mutual_group_id: mutual_group_id.clone(),
                companions: companions.clone(),
            },
            SIf {
                cond,
                then,
                otherwise,
            } => SIf {
                cond: self.term(cond),
                then: self.term(then),
                otherwise: self.term(otherwise),
            },
            SAnnotation { expr, ty } => SAnnotation {
                expr: self.term(expr),
                ty: ty.clone(),
            },
            STypeApplication { body, ty } => STypeApplication {
                body: self.term(body),
                ty: ty.clone(),
            },
            STypeAbstraction { name, kind, body } => STypeAbstraction {
                name: name.clone(),
                kind: kind.clone(),
                body: self.term(body),
            },
            SRefinementApplication { body, refinement } => SRefinementApplication {
                body: self.term(body),
                refinement: self.term(refinement),
            },
            SRefinementAbstraction { name, sort, body } => SRefinementAbstraction {
                name: name.clone(),
                sort: sort.clone(),
                body: self.term(body),
            },
            _ => return t.clone(),
        };
        STerm::new(node, t.loc.clone())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        name::FreshCounter,
        surface_bind::{Renamings, bind_expanded_program},
        surface_transform::parse_program,
    };
    #[test]
    fn omitted_match_handler_remains_a_hole() {
        let p = parse_program(
            "inductive T |nil:T |cons(x:Int):T\ndef f(t:T):Int:=match t with |nil=>0;",
            "test.ae",
            &mut FreshCounter::default(),
        )
        .unwrap();
        let rec = HashMap::from([("T".into(), Name::new("M_T_rec", 42))]);
        let out = MatchLowering::new(&p.inductive_decls, &rec).term(&p.definitions[0].body);
        assert!(out.to_string().contains("M_T_rec"));
        assert!(out.to_string().contains("?todo"));
    }
    #[test]
    fn metric_inference_uses_actual_bound_unary_self_call() {
        let mut fresh = FreshCounter::default();
        let p = parse_program(
            "def f(n:Int):Int:=if n=0 then 0 else f (n-1); def g(n:Int):Int:=f n;",
            "test.ae",
            &mut fresh,
        )
        .unwrap();
        let p = bind_expanded_program(&p, &Renamings::default(), &mut fresh).unwrap();
        let d = definition_with_inferred_decreasing(&p.definitions[0]);
        assert_eq!(d.decreasing_by.len(), 1);
        let STermNode::SVar { name } = &*d.decreasing_by[0].node else {
            panic!("parameter metric")
        };
        assert_eq!(name, &d.args[0].0);
        assert!(
            definition_with_inferred_decreasing(&p.definitions[1])
                .decreasing_by
                .is_empty()
        );
    }
}
