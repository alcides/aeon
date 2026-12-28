use super::core_typing_probe::{Entry, error, value};
use aeon_compiler::{
    ast::{Liquid, Term, TermNode, Type},
    bindings::{BinderData, Scope},
    core_typing::{self as ct, TypingContext},
    core_value_substitute::{substitution_in_type, substitution_liquid_in_type},
    inductives::ConstructorRegistry,
    location::Location,
    name::{FreshCounter, Name},
    subtyping::{self as sub, Subtyping},
    vcs::{self, Constraint},
};
use serde::Deserialize;
use serde_json::{Value, json};
#[derive(Deserialize)]
pub struct Request {
    #[serde(default)]
    entries: Vec<Entry>,
    #[serde(default)]
    registry: ConstructorRegistry,
    action: Action,
}
#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum Action {
    Inspect {
        vc: Constraint,
    },
    Conjoin {
        a: Constraint,
        b: Constraint,
    },
    Compare {
        a: Constraint,
        b: Constraint,
    },
    EnsureRefined {
        ty: Type,
    },
    AsPredicate {
        ty: Type,
    },
    FirstOrder {
        ty: Type,
    },
    Lower {
        ty: Type,
        keep: bool,
    },
    ConcreteResult {
        ty: Type,
    },
    ReflectionSignature {
        ty: Type,
    },
    SubstituteLiquid {
        ty: Type,
        replacement: Liquid,
        target: Name,
    },
    SubstituteTerm {
        ty: Type,
        replacement: Term,
        target: Name,
    },
    Implication {
        name: Name,
        ty: Type,
        seq: Constraint,
        loc: Option<Location>,
        reflected: Option<(Vec<Name>, Liquid)>,
        keep: bool,
    },
    Sub {
        a: Type,
        b: Type,
        loc: Option<Location>,
        base_only: bool,
    },
}
fn observe(c: Constraint) -> ct::Result<Value> {
    Ok(json!({"vc":c,"alpha":vcs::alpha_key(&c)?,"free":vcs::variables_free_in(&c)}))
}
pub fn run(req: Request) -> Value {
    let ctx = TypingContext::new(req.entries.into_iter().map(Entry::binder).collect());
    let mut fresh = FreshCounter::default();
    let reg = &req.registry;
    let result = match req.action {
        Action::Inspect { vc } => value(observe(vc)),
        Action::Conjoin { a, b } => value(observe(vcs::conjoin(a, b))),
        Action::Compare { a, b } => value(Ok(a.source_eq(&b))),
        Action::EnsureRefined { ty } => value(Ok(sub::ensure_refined(&ty, &mut fresh))),
        Action::AsPredicate { ty } => value(Ok(sub::as_predicate_type(&ty, &mut fresh))),
        Action::FirstOrder { ty } => value(sub::is_first_order_function(&ty)),
        Action::Lower { ty, keep } => value(sub::lower_constraint_type(&ty, keep)),
        Action::ConcreteResult { ty } => value(Ok(sub::has_concrete_base_result(&ty))),
        Action::ReflectionSignature { ty } => value(sub::reflection_signature(&ty)),
        Action::SubstituteLiquid {
            ty,
            replacement,
            target,
        } => value(substitution_liquid_in_type(
            &ty,
            &replacement,
            &target,
            &mut fresh,
        )),
        Action::SubstituteTerm {
            ty,
            replacement,
            target,
        } => value(substitution_in_type(
            &ty,
            &replacement,
            &target,
            &mut fresh,
            reg,
        )),
        Action::Implication {
            name,
            ty,
            seq,
            loc,
            reflected,
            keep,
        } => value(
            sub::implication_constraint(
                name,
                &ty,
                seq,
                loc,
                reflected.as_ref().map(|(p, b)| (p.as_slice(), b)),
                keep,
                reg,
            )
            .and_then(observe),
        ),
        Action::Sub {
            a,
            b,
            loc,
            base_only: true,
        } => {
            let r = Subtyping::new(&mut fresh, reg).base_subtype_constraint(&ctx, &a, &b, loc);
            value(r.and_then(|c| c.map(observe).transpose()))
        }
        Action::Sub {
            a,
            b,
            loc,
            base_only: false,
        } => value(
            Subtyping::new(&mut fresh, reg)
                .sub(&ctx, &a, &b, loc)
                .and_then(observe),
        ),
    };
    json!({"result":result,"fresh":fresh.count().to_string()})
}
/// Independently construct declarations with an erased contract and the
/// reflexive subtype obligations of actual source-lowered declarations. No
/// solver execution or theorem/body checking is implied.
pub fn connected(
    ctx: Scope<Type>,
    term: &Term,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
) -> Value {
    let ctx = TypingContext::from_initialized_scope(ctx);
    let mut records = vec![];
    for e in ctx.scope.entries() {
        let ty = match e.data() {
            BinderData::Variable(t)
            | BinderData::Uninterpreted(t)
            | BinderData::Reflected { ty: t, .. }
            | BinderData::Refinement(t) => t,
            _ => continue,
        };
        let name = e.name().value();
        let res = sub::implication_constraint(
            name.clone(),
            &ty,
            Constraint::truth(false),
            None,
            None,
            false,
            registry,
        )
        .and_then(observe);
        records.push(json!([
            name,
            res.map(|r| json!({"value":r})).unwrap_or_else(error)
        ]));
    }
    let mut ext = None;
    let mut cur = term;
    let mut defs = vec![];
    while let TermNode::Rec {
        var_name,
        var_type,
        body,
        ..
    } = &*cur.node
    {
        let local = ext.as_ref().unwrap_or(&ctx);
        let res = Subtyping::new(fresh, registry)
            .sub(local, var_type, var_type, Some(cur.loc.clone()))
            .and_then(observe);
        defs.push(json!([
            var_name,
            res.map(|r| json!({"value":r})).unwrap_or_else(error)
        ]));
        ext = Some(local.with_var(var_name.clone(), var_type.clone()));
        cur = body;
    }
    json!({"stage":"constraints","declarations":records,"subtypes":defs})
}
