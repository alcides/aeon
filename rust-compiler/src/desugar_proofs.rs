//! Source-level reflection markers and tactic-hole lowering. Neither marker
//! expansion nor tactic metadata grants verification or solver trust.
use crate::{
    ast::default_location,
    desugar_helpers::definition_with_inferred_decreasing,
    inductives::ConstructorRegistry,
    name::{FreshCounter, Name},
    surface_ast::*,
    surface_substitute::{SubstitutionError, substitute_term},
};
use std::collections::HashMap;

pub fn is_native_import(d: &Definition) -> bool {
    matches!(&*d.body.node,STermNode::SApplication{fun,..} if matches!(&*fun.node,STermNode::SVar{name} if name.pretty()=="native_import"))
}
fn opaque_body(t: &STerm) -> bool {
    use STermNode::*;
    matches!(&*t.node,SVar{name} if name.pretty()=="uninterpreted")
        || matches!(&*t.node,SApplication{fun,..} if matches!(&*fun.node,SVar{name} if matches!(name.pretty(),"native"|"native_import")))
}
fn expand_marker(t: &STerm, binder: &Name, body: &STerm) -> (STerm, bool) {
    use STermNode::*;
    let loc = t.loc.clone();
    match &*t.node {
        SVar { name } if name.pretty() == "_" => (
            STerm::app(
                STerm::app(
                    STerm::var(Name::new("==", 0), loc.clone()),
                    STerm::var(binder.clone(), loc.clone()),
                    loc.clone(),
                ),
                body.clone(),
                loc,
            ),
            true,
        ),
        SApplication { fun, arg } => {
            let (fun, a) = expand_marker(fun, binder, body);
            let (arg, b) = expand_marker(arg, binder, body);
            (STerm::app(fun, arg, loc), a || b)
        }
        SIf {
            cond,
            then,
            otherwise,
        } => {
            let (cond, a) = expand_marker(cond, binder, body);
            let (then, b) = expand_marker(then, binder, body);
            let (otherwise, c) = expand_marker(otherwise, binder, body);
            (
                STerm::new(
                    SIf {
                        cond,
                        then,
                        otherwise,
                    },
                    loc,
                ),
                a || b || c,
            )
        }
        SAnnotation { expr, ty } => {
            let (expr, a) = expand_marker(expr, binder, body);
            (STerm::annotate(expr, ty.clone(), loc), a)
        }
        _ => (t.clone(), false),
    }
}
fn mentions(t: &STerm, name: &Name) -> bool {
    use STermNode::*;
    let rec = |t: &STerm| mentions(t, name);
    match &*t.node {
        SVar { name: n } => n.pretty() == name.pretty(),
        SApplication { fun, arg } => rec(fun) || rec(arg),
        SAnnotation { expr, .. } => rec(expr),
        SIf {
            cond,
            then,
            otherwise,
        } => rec(cond) || rec(then) || rec(otherwise),
        SLet {
            var_value, body, ..
        } => var_value.as_ref().is_some_and(rec) || rec(body),
        SRec {
            var_value, body, ..
        } => rec(var_value) || rec(body),
        STypeApplication { body, .. }
        | SRefinementApplication { body, .. }
        | SAbstraction { body, .. } => rec(body),
        SMatch {
            scrutinee,
            branches,
        } => rec(scrutinee) || branches.iter().any(|b| rec(&b.body)),
        _ => false,
    }
}
fn unreflectable(t: &STerm, r: &ConstructorRegistry) -> Option<&'static str> {
    use STermNode::*;
    let mut head = t;
    let mut args = vec![];
    loop {
        match &*head.node {
            SApplication { fun, arg } => {
                args.push(arg);
                head = fun;
            }
            STypeApplication { body, .. } | SRefinementApplication { body, .. } => head = body,
            _ => break,
        }
    }
    if let SVar { name } = &*head.node
        && let Some(data) = name.pretty().strip_suffix("_rec")
        && let Some(ctors) = r.constructor_order(data)
    {
        if args.len() != ctors.len() + 1 {
            return Some("partial match");
        }
        args.reverse();
        let mut bad = unreflectable(args[0], r);
        for (c, h) in ctors.iter().zip(&args[1..]) {
            let mut h = *h;
            for _ in r.constructor_fields(c).unwrap_or_default() {
                if let SAbstraction { body, .. } = &*h.node {
                    h = body;
                } else {
                    return Some("match handler");
                }
            }
            bad = bad.or_else(|| unreflectable(h, r));
        }
        return bad;
    }
    let rec = |t: &STerm| unreflectable(t, r);
    match &*t.node {
        SVar { .. } | SLiteral { .. } | SQualifiedVar { .. } | SHole { .. } => None,
        SAnnotation { expr, .. } => rec(expr),
        SApplication { fun, arg } => rec(fun).or_else(|| rec(arg)),
        SIf {
            cond,
            then,
            otherwise,
        } => rec(cond).or_else(|| rec(then)).or_else(|| rec(otherwise)),
        STypeApplication { body, .. } | SRefinementApplication { body, .. } => rec(body),
        SMatch {
            scrutinee,
            branches,
        } => rec(scrutinee).or_else(|| branches.iter().find_map(|b| rec(&b.body))),
        SLet {
            var_value, body, ..
        } => {
            if let Some(v) = var_value {
                rec(v).or_else(|| rec(body))
            } else {
                Some("NoneType")
            }
        }
        SRec { .. } => Some("let"),
        SAbstraction { .. } => Some("lambda"),
        SImplicitRefinementHole { .. } => Some("SImplicitRefinementHole"),
        SInstanceHole { .. } => Some("SInstanceHole"),
        SBy { .. } => Some("SBy"),
        SInduction { .. } => Some("SInduction"),
        SAnonConstructor { .. } => Some("SAnonConstructor"),
        SMethodSelector { .. } => Some("SMethodSelector"),
        STypeAbstraction { .. } => Some("STypeAbstraction"),
        SRefinementAbstraction { .. } => Some("SRefinementAbstraction"),
    }
}
fn needs_equations(t: &STerm) -> bool {
    use STermNode::*;
    match &*t.node {
        SMatch { .. } | SLet { .. } | SAbstraction { .. } => true,
        SAnnotation { expr, .. } => needs_equations(expr),
        SApplication { fun, arg } => needs_equations(fun) || needs_equations(arg),
        SIf {
            cond,
            then,
            otherwise,
        } => needs_equations(cond) || needs_equations(then) || needs_equations(otherwise),
        SRec {
            var_value, body, ..
        } => needs_equations(var_value) || needs_equations(body),
        STypeApplication { body, .. }
        | STypeAbstraction { body, .. }
        | SRefinementAbstraction { body, .. } => needs_equations(body),
        SRefinementApplication { body, refinement } => {
            needs_equations(body) || needs_equations(refinement)
        }
        _ => false,
    }
}
#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize)]
pub enum ProofPrepError {
    TypeError(String),
    ValueError(String),
    AssertionError,
    ExpansionLimit,
}
impl From<SubstitutionError> for ProofPrepError {
    fn from(e: SubstitutionError) -> Self {
        match e {
            SubstitutionError::AssertionError | SubstitutionError::UnresolvedReplacement => {
                Self::AssertionError
            }
            SubstitutionError::ValueError(msg) => Self::ValueError(msg),
        }
    }
}
pub fn reflect_underscore(
    defs: &[Definition],
    r: &ConstructorRegistry,
) -> Result<Vec<Definition>, ProofPrepError> {
    defs.iter().map(|d|{
        let STypeNode::SRefinedType{name,ty,refinement}=&*d.ty.node else{return Ok(d.clone())};
        if d.args.iter().any(|(n,_)|n.pretty()=="_"){return Ok(d.clone());}
        let (mut new_ref,found)=expand_marker(refinement,name,&d.body);
        if !found{return Ok(d.clone());}
        if opaque_body(&d.body){return Err(ProofPrepError::TypeError(format!("Cannot reflect the body of '{}' with `_`: native and uninterpreted functions have no encodable implementation.",d.name.pretty())));}
        let recursive=mentions(&d.body,&d.name);let d=if recursive{
            if d.args.is_empty(){return Err(ProofPrepError::TypeError(format!("Cannot reflect recursive value '{}': recursive reflection requires function arguments and a checked termination metric.",d.name.pretty())));}
            let d=definition_with_inferred_decreasing(d);
            if d.decreasing_by.is_empty(){return Err(ProofPrepError::TypeError(format!("Recursive reflection of '{}' requires a termination metric. Add `decreasing_by [measure]`; Aeon must prove it decreases and stays non-negative.",d.name.pretty())));}
            d
        }else{d.clone()};
        if let Some(bad)=unreflectable(&d.body,r){return Err(ProofPrepError::TypeError(format!("Cannot reflect the body of '{}' with `_`: '{bad}' is not expressible in a refinement predicate.",d.name.pretty())));}
        if recursive||needs_equations(&d.body){let loc=d.body.loc.clone();let call=d.args.iter().fold(STerm::var(d.name.clone(),loc.clone()),|f,(n,_)|STerm::app(f,STerm::var(n.clone(),loc.clone()),loc.clone()));new_ref=expand_marker(refinement,name,&call).0;}
        Ok(Definition{ty:SType::new(STypeNode::SRefinedType{name:name.clone(),ty:ty.clone(),refinement:new_ref},d.ty.loc.clone()),..d})
    }).collect()
}

// A bounded expansion reports failure rather than substituting an incomplete
// predicate or relying on Rust stack overflow for recursive source definitions.
struct PredicateInliner<'a> {
    preds: HashMap<&'a Name, &'a Definition>,
}
impl PredicateInliner<'_> {
    fn term(&self, t: &STerm, depth: usize, fuel: &mut usize) -> Result<STerm, ProofPrepError> {
        if depth > 256 || *fuel == 0 {
            return Err(ProofPrepError::ExpansionLimit);
        }
        *fuel -= 1;
        let mut head = t;
        let mut args = vec![];
        while let STermNode::SApplication { fun, arg } = &*head.node {
            args.push(arg);
            head = fun;
        }
        if let STermNode::SVar { name } = &*head.node
            && let Some(d) = self.preds.get(name)
            && args.len() == d.args.len()
        {
            args.reverse();
            let mut body = d.body.clone();
            for ((p, _), v) in d.args.iter().zip(args) {
                body = substitute_term(&body, &self.term(v, depth + 1, fuel)?, p)?;
            }
            return self.term(&body, depth + 1, fuel);
        }
        if let STermNode::SApplication { fun, arg } = &*t.node {
            return Ok(STerm::app(
                self.term(fun, depth + 1, fuel)?,
                self.term(arg, depth + 1, fuel)?,
                t.loc.clone(),
            ));
        }
        Ok(t.clone())
    }
    fn ty(&self, t: &SType, fuel: &mut usize) -> Result<SType, ProofPrepError> {
        use STypeNode::*;
        Ok(SType::new(
            match &*t.node {
                STypeVar { .. } => return Ok(t.clone()),
                SRefinedType {
                    name,
                    ty,
                    refinement,
                } => SRefinedType {
                    name: name.clone(),
                    ty: self.ty(ty, fuel)?,
                    refinement: self.term(refinement, 0, fuel)?,
                },
                SAbstractionType {
                    var_name,
                    var_type,
                    ty,
                    multiplicity,
                    is_instance,
                } => SAbstractionType {
                    var_name: var_name.clone(),
                    var_type: self.ty(var_type, fuel)?,
                    ty: self.ty(ty, fuel)?,
                    multiplicity: *multiplicity,
                    is_instance: *is_instance,
                },
                STypeConstructor {
                    name,
                    args,
                    refinements,
                } => STypeConstructor {
                    name: name.clone(),
                    args: args
                        .iter()
                        .map(|a| self.ty(a, fuel))
                        .collect::<Result<_, _>>()?,
                    refinements: refinements.clone(),
                },
                STypePolymorphism { name, kind, body } => STypePolymorphism {
                    name: name.clone(),
                    kind: kind.clone(),
                    body: self.ty(body, fuel)?,
                },
                SRefinementPolymorphism { name, sort, body } => SRefinementPolymorphism {
                    name: name.clone(),
                    sort: self.ty(sort, fuel)?,
                    body: self.ty(body, fuel)?,
                },
            },
            t.loc.clone(),
        ))
    }
}
pub fn inline_refinement_library_predicates(
    defs: &[Definition],
) -> Result<Vec<Definition>, ProofPrepError> {
    let i = PredicateInliner {
        preds: defs
            .iter()
            .filter(|d| d.name.pretty().starts_with("Refinement_") && !d.args.is_empty())
            .map(|d| (&d.name, d))
            .collect(),
    };
    defs.iter()
        .map(|d| {
            let mut fuel = 100_000;
            Ok(Definition {
                args: d
                    .args
                    .iter()
                    .map(|(n, t)| Ok((n.clone(), i.ty(t, &mut fuel)?)))
                    .collect::<Result<_, ProofPrepError>>()?,
                ty: i.ty(&d.ty, &mut fuel)?,
                ..d.clone()
            })
        })
        .collect()
}

// Both the key and script are typed. The unique holes are allocated in the
// exact traversal order. Script collection is not execution or a proof.
pub type TacticScripts = Vec<(Name, Vec<String>)>;
pub type TacticMetadata = Vec<(Name, TacticScripts)>;
pub fn lower_by_blocks(
    t: &STerm,
    fresh: &mut FreshCounter,
    scripts: &mut TacticScripts,
) -> Result<STerm, ProofPrepError> {
    use STermNode::*;
    let mut rec = |t: &STerm| lower_by_blocks(t, fresh, scripts);
    let node = match &*t.node {
        SBy { steps } => {
            let h = Name::new(&format!("_by_{}", fresh.fresh()), fresh.fresh());
            scripts.push((h.clone(), steps.clone()));
            SHole { name: h }
        }
        SLiteral { .. }
        | SVar { .. }
        | SHole { .. }
        | SImplicitRefinementHole { .. }
        | SQualifiedVar { .. }
        | SAnonConstructor { .. }
        | SMethodSelector { .. } => return Ok(t.clone()),
        SAnnotation { expr, ty } => SAnnotation {
            expr: rec(expr)?,
            ty: ty.clone(),
        },
        SApplication { fun, arg } => SApplication {
            fun: rec(fun)?,
            arg: rec(arg)?,
        },
        SAbstraction { var_name, body } => SAbstraction {
            var_name: var_name.clone(),
            body: rec(body)?,
        },
        STypeApplication { body, ty } => STypeApplication {
            body: rec(body)?,
            ty: ty.clone(),
        },
        SRefinementApplication { body, refinement } => SRefinementApplication {
            body: rec(body)?,
            refinement: rec(refinement)?,
        },
        STypeAbstraction { name, kind, body } => STypeAbstraction {
            name: name.clone(),
            kind: kind.clone(),
            body: rec(body)?,
        },
        SRefinementAbstraction { name, sort, body } => SRefinementAbstraction {
            name: name.clone(),
            sort: sort.clone(),
            body: rec(body)?,
        },
        SIf {
            cond,
            then,
            otherwise,
        } => SIf {
            cond: rec(cond)?,
            then: rec(then)?,
            otherwise: rec(otherwise)?,
        },
        SMatch {
            scrutinee,
            branches,
        } => SMatch {
            scrutinee: rec(scrutinee)?,
            branches: branches
                .iter()
                .map(|b| {
                    Ok(SMatchBranch {
                        body: rec(&b.body)?,
                        ..b.clone()
                    })
                })
                .collect::<Result<_, ProofPrepError>>()?,
        },
        SLet {
            var_name,
            var_value,
            body,
            multiplicity,
        } => SLet {
            var_name: var_name.clone(),
            var_value: Some(rec(var_value
                .as_ref()
                .ok_or(ProofPrepError::AssertionError)?)?),
            body: rec(body)?,
            multiplicity: *multiplicity,
        },
        SRec {
            var_name,
            var_type,
            var_value,
            body,
            decreasing_by,
            multiplicity,
            ..
        } => SRec {
            var_name: var_name.clone(),
            var_type: var_type.clone(),
            var_value: rec(var_value)?,
            body: rec(body)?,
            decreasing_by: decreasing_by.iter().map(rec).collect::<Result<_, _>>()?,
            multiplicity: *multiplicity,
            mutual_group_id: None,
            companions: vec![],
        },
        _ => return Err(ProofPrepError::AssertionError),
    };
    Ok(STerm::new(node, t.loc.clone()))
}
pub fn lower_by_definitions(
    defs: &[Definition],
    metadata: &mut TacticMetadata,
    fresh: &mut FreshCounter,
) -> Result<Vec<Definition>, ProofPrepError> {
    defs.iter()
        .map(|d| {
            let mut scripts = vec![];
            let body = lower_by_blocks(&d.body, fresh, &mut scripts)?;
            if !scripts.is_empty() {
                if let Some((_, existing)) = metadata.iter_mut().find(|(n, _)| n == &d.name) {
                    // Match source conflict checking, including supplied metadata.
                    let mut merged = existing.clone();
                    for (h, steps) in scripts {
                        if let Some((_, old)) = merged.iter().find(|(n, _)| n == &h) {
                            if old != &steps {
                                return Err(ProofPrepError::ValueError(format!(
                                    "Multiple conflicting `by` scripts for {} hole {h}",
                                    d.name
                                )));
                            }
                        } else {
                            merged.push((h, steps));
                        }
                    }
                    *existing = merged;
                } else {
                    metadata.push((d.name.clone(), scripts));
                }
            }
            Ok(Definition {
                body,
                is_private: false,
                is_theorem: false,
                mutual_group_id: None,
                ..d.clone()
            })
        })
        .collect()
}
pub fn inject_gpu_import(p: &Program) -> Program {
    if !p
        .definitions
        .iter()
        .flat_map(|d| &d.decorators)
        .any(|d| d.name.pretty() == "gpu")
        || p.imports
            .iter()
            .any(|i| i.module_path.split('.').next() == Some("Gpu"))
    {
        return p.clone();
    }
    let mut p = p.clone();
    p.imports.insert(
        0,
        ImportAe {
            module_path: "Gpu".into(),
            selected_names: vec![],
            is_open: true,
            alias: None,
            loc: default_location(),
        },
    );
    p
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::surface_transform::parse_program;
    #[test]
    fn recursive_reflection_retains_application_and_metric_obligation() {
        let mut f = FreshCounter::default();
        let p = parse_program(
            "def f(n:Int):{r:Int | _}:= if n=0 then 0 else f (n-1);",
            "test.ae",
            &mut f,
        )
        .unwrap();
        let d = reflect_underscore(&p.definitions, &ConstructorRegistry::default()).unwrap();
        assert_eq!(d[0].decreasing_by.len(), 1);
        let STypeNode::SRefinedType { refinement, .. } = &*d[0].ty.node else {
            panic!("expected refinement")
        };
        assert!(
            matches!(&*refinement.node,STermNode::SApplication{arg,..} if matches!(&*arg.node,STermNode::SApplication{fun,..} if matches!(&*fun.node,STermNode::SVar{name} if name==&d[0].name)))
        );
    }
    #[test]
    fn recursive_value_and_native_are_not_reflectable() {
        let mut f = FreshCounter::default();
        for source in [
            "def f:{r:Int|_}:=f;",
            "def f(n:Int):{r:Int|_}:=native \"n\";",
        ] {
            let p = parse_program(source, "test.ae", &mut f).unwrap();
            assert!(matches!(
                reflect_underscore(&p.definitions, &ConstructorRegistry::default()),
                Err(ProofPrepError::TypeError(_))
            ));
        }
    }
    #[test]
    fn tactic_holes_are_unique_and_not_proofs() {
        let mut f = FreshCounter::default();
        let by = STerm::synthetic(STermNode::SBy {
            steps: vec!["smt".into()],
        });
        let term = STerm::app(by.clone(), by, default_location());
        let mut scripts = vec![];
        let lowered = lower_by_blocks(&term, &mut f, &mut scripts).unwrap();
        assert_eq!(scripts.len(), 2);
        assert_ne!(scripts[0].0, scripts[1].0);
        assert_eq!(f.count(), &4.into());
        assert!(
            matches!(&*lowered.node,STermNode::SApplication{fun,arg} if matches!(&*fun.node,STermNode::SHole{..})&&matches!(&*arg.node,STermNode::SHole{..}))
        );
    }
    #[test]
    fn recursive_inlining_fails_closed_at_bound() {
        let mut f = FreshCounter::default();
        let p = parse_program(
            "def Refinement_p(x:Int):Bool:=Refinement_p x; def f(x:{v:Int|Refinement_p v}):Int:=x;",
            "test.ae",
            &mut f,
        )
        .unwrap();
        assert_eq!(
            inline_refinement_library_predicates(&p.definitions),
            Err(ProofPrepError::ExpansionLimit)
        );
    }
}
