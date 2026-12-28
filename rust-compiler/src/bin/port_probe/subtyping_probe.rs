use super::core_typing_probe::{Entry, error, value};
use aeon_compiler::{
    ast::{Liquid, Predicate, Term, TermNode, Type},
    bindings::{BinderData, Scope},
    branch_evidence as branch,
    core_check::{CheckError, Checker},
    core_reflection as reflection,
    core_typing::{self as ct, TypingContext},
    core_value_substitute::{
        substitution_in_type, substitution_liquid_in_term, substitution_liquid_in_type,
    },
    horn,
    inductives::ConstructorRegistry,
    location::Location,
    name::{FreshCounter, Name},
    refinement_instantiation::{Instantiation, Replacement},
    subtyping::{self as sub, Subtyping},
    termination,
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
    Qualifiers {
        goal: Option<Type>,
        term: Option<Term>,
        max_atoms: Option<isize>,
    },
    EntailmentContext {
        vc: Constraint,
    },
    Reflection {
        name: Name,
        ty: Type,
        term: Term,
        metric: bool,
        context: bool,
    },
    EraseReturn {
        ty: Type,
    },
    NativeValue {
        term: Term,
    },
    ReflectResult {
        name: Name,
        ty: Type,
    },
    ArrayBody {
        name: Name,
        params: Vec<Name>,
        types: Vec<Type>,
        result: Type,
        term: Term,
    },
    Termination {
        term: Term,
        context: bool,
    },
    Lexicographic {
        call: Vec<Liquid>,
        entry: Vec<Liquid>,
    },
    BranchEvidence {
        handler: Term,
        case: Type,
        tyname: String,
        case_name: Name,
        scrut: Name,
    },
    MatchObligation {
        handler: Term,
        safe_case: Type,
        case: Type,
        tyname: String,
        case_name: Name,
        scrut: Name,
    },
    StoredPredicate {
        actual: Type,
        index: usize,
        sort: Type,
    },

    Synth {
        term: Term,
    },
    Check {
        term: Term,
        ty: Type,
    },
    Selfify {
        term: Term,
        ty: Type,
        exact: bool,
        reflection: bool,
    },

    Fresh {
        ty: Type,
    },
    Holes {
        liquid: Liquid,
        contains: bool,
    },
    ConstraintHoles {
        vc: Constraint,
        contains: bool,
    },
    SubstituteEmbedded {
        term: Term,
        replacement: Liquid,
        target: Name,
    },
    Instantiate {
        target: Name,
        replacement: ReplacementWire,
        input: InstantiateInput,
    },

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
#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum ReplacementWire {
    Predicate { predicate: Predicate },
    Lambda { term: Term },
    Horn { sort: Type, name: Name },
}
#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum InstantiateInput {
    Liquid { liquid: Liquid },
    Type { ty: Type },
    Predicate { predicate: Predicate },
}
pub(super) fn check_error(e: CheckError) -> Value {
    if let CheckError::Typing(e) = e {
        return error(e);
    }
    json!({"error":match e{
        CheckError::VariableNotInContext=>"CoreVariableNotInContext",
        CheckError::InvalidApplication=>"CoreInvalidApplicationError",
        CheckError::Wellformedness=>"CoreWellformnessError",
        CheckError::WrongKind=>"CoreWrongKindInTypeApplicationError",
        CheckError::RequiresBareTypes=>"CoreTypeApplicationRequiresBareTypesError",
        CheckError::Subtyping=>"CoreSubtypingError",
        CheckError::UnreachablePattern(_)=>"UnreachablePatternError",
        CheckError::Deferred(_)=>"Deferred",
        CheckError::Typing(_)=>unreachable!(),
    }})
}
fn check_value<T: serde::Serialize>(r: aeon_compiler::core_check::Result<T>) -> Value {
    r.map(|v| json!({"value":v})).unwrap_or_else(check_error)
}
fn observe(c: Constraint) -> ct::Result<Value> {
    Ok(json!({"vc":c,"alpha":vcs::alpha_key(&c)?,"free":vcs::variables_free_in(&c)}))
}
fn qualifier_value(
    ctx: &TypingContext,
    goal: Option<&Type>,
    term: Option<&Term>,
    max_atoms: Option<isize>,
) -> Value {
    match aeon_compiler::qualifiers::extract_qualifier_atoms(ctx, goal, term, max_atoms) {
        Ok(atoms) => {
            let mut wire: Vec<_> = atoms.into_iter().map(|a| json!(a)).collect();
            wire.sort_by_cached_key(|a| a.to_string());
            json!({"value":wire})
        }
        Err(e) => {
            json!({"error":match e {aeon_compiler::qualifiers::QualifierError::Unhashable=>"TypeError",aeon_compiler::qualifiers::QualifierError::Index=>"IndexError",aeon_compiler::qualifiers::QualifierError::ResourceLimit=>"ResourceLimit"}})
        }
    }
}
pub fn run(req: Request) -> Value {
    let ctx = TypingContext::new(req.entries.into_iter().map(Entry::binder).collect());
    let mut fresh = FreshCounter::default();
    let reg = &req.registry;
    let result = match req.action {
        Action::Qualifiers {goal,term,max_atoms} => qualifier_value(&ctx,goal.as_ref(),term.as_ref(),max_atoms),
        Action::EntailmentContext{vc} => value(aeon_compiler::entailment::entailment_context(&ctx, vc, &mut fresh, reg).and_then(observe)),
        Action::Reflection{name,ty,term,metric,context}=>value(reflection::reflected_impl_for(&name,&ty,&term,metric,context.then_some(&ctx),reg)),
        Action::EraseReturn{ty}=>value(reflection::erase_return_refinement(&ty)),
        Action::NativeValue{term}=>value(Ok(reflection::is_trusted_native_value(&term))),
        Action::ReflectResult{name,ty}=>value(Ok(reflection::checking_reflected_result(&name,&ty))),
        Action::ArrayBody{name,params,types,result,term}=>value(reflection::array_logical_body(&name,&params,&types,&result,&term)),
        Action::Termination{term,context}=>check_value(termination::termination_metric_constraints(&term,context.then_some(&ctx),&mut Checker::new(&mut fresh,reg),0).and_then(|c|Ok(observe(c)?))),
        Action::Lexicographic{call,entry}=>check_value(termination::lexicographic_less(&call,&entry)),
        Action::BranchEvidence{handler,case,tyname,case_name,scrut}=>value(branch::match_branch_evidence(&ctx,&handler,&case,branch::MatchTarget{tyname:&tyname,case_name:&case_name,scrut:&scrut},&mut fresh,reg).map(|opt|opt.map(|e|json!({"body":e.body,"body_type":e.body_type,"fields":e.fields,"fact":e.fact})))),
        Action::MatchObligation{handler,safe_case,case,tyname,case_name,scrut}=>value(branch::match_refinement_obligation(&ctx,&handler,&safe_case,&case,branch::MatchTarget{tyname:&tyname,case_name:&case_name,scrut:&scrut},&mut fresh,reg).and_then(observe)),
        Action::StoredPredicate{actual,index,sort}=>value(branch::stored_match_predicate(&actual,index,&sort,&mut fresh,reg)),

        Action::Synth { term } => check_value(
            Checker::new(&mut fresh, reg)
                .synth(&ctx, &term)
                .and_then(|(c, ty)| Ok(json!({"vc":observe(c)?,"type":ty}))),
        ),
        Action::Check { term, ty } => check_value(
            Checker::new(&mut fresh, reg)
                .check(&ctx, &term, &ty)
                .and_then(|c| Ok(observe(c)?)),
        ),
        Action::Selfify {
            term,
            ty,
            exact,
            reflection,
        } => check_value(
            {
                let mut checker=Checker::new(&mut fresh,reg);
                checker.exact_application_identities=exact;
                checker.reflection_call_identities=reflection;
                checker.selfify(&ctx,&term,ty)
            },
        ),

        Action::Fresh { ty } => value(horn::fresh(&ctx, &ty, &mut fresh)),
        Action::Holes { liquid, contains } => {
            if contains {
                value(horn::contains_horn(&liquid))
            } else {
                value(horn::obtain_holes(&liquid))
            }
        }
        Action::ConstraintHoles { vc, contains } => {
            if contains {
                value(horn::contains_horn_constraint(&vc))
            } else {
                value(horn::obtain_holes_constraint(&vc))
            }
        }
        Action::SubstituteEmbedded {
            term,
            replacement,
            target,
        } => value(substitution_liquid_in_term(
            &term,
            &replacement,
            &target,
            &mut fresh,
        )),
        Action::Instantiate {
            target,
            replacement,
            input,
        } => {
            let replacement = match &replacement {
                ReplacementWire::Predicate { predicate } => Replacement::Predicate(predicate),
                ReplacementWire::Lambda { term } => Replacement::Lambda(term),
                ReplacementWire::Horn { sort, name } => Replacement::Horn { sort, name },
            };
            let mut inst = Instantiation {
                target: &target,
                replacement,
                fresh: &mut fresh,
                registry: reg,
            };
            match input {
                InstantiateInput::Liquid { liquid } => value(inst.liquid(&liquid)),
                InstantiateInput::Type { ty } => value(inst.ty(&ty)),
                InstantiateInput::Predicate { predicate } => value(inst.predicate(&predicate)),
            }
        }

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
    let mut fresh_signatures = vec![];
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
        fresh_signatures.push(json!([
            var_name,
            value(horn::fresh(local, var_type, fresh))
        ]));
        ext = Some(local.with_var(var_name.clone(), var_type.clone()));
        cur = body;
    }
    json!({"stage":"constraints","declarations":records,"subtypes":defs,"fresh_signatures":fresh_signatures})
}

/// Check selected nonrecursive fixture bodies against declared signatures
/// in their genuine lowered lexical context. This demonstrates the checker
/// seam, not module verification, recursive trust or solver validity.
pub fn connected_bodies(
    ctx: Scope<Type>,
    term: &Term,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
) -> Value {
    let ctx = TypingContext::from_initialized_scope(ctx);
    let mut ext = None;
    let mut records = vec![];
    let mut current = term;
    while let TermNode::Rec {
        var_name,
        var_type,
        var_value,
        body,
        ..
    } = &*current.node
    {
        let local = ext.as_ref().unwrap_or(&ctx);
        if var_name.pretty().starts_with("port_") {
            let res = check_value(
                Checker::new(fresh, registry)
                    .check(local, var_value, var_type)
                    .and_then(|c| Ok(observe(c)?)),
            );
            records.push(json!([var_name, res]));
        }
        ext = Some(local.with_var(var_name.clone(), var_type.clone()));
        current = body;
    }
    json!({"stage":"body_constraints","records":records})
}

pub fn connected_recursive(
    ctx: Scope<Type>,
    term: &Term,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
) -> Value {
    let ctx = TypingContext::from_initialized_scope(ctx);
    let result = check_value(
        Checker::new(fresh, registry)
            .check(
                &ctx,
                term,
                &Type::new(
                    aeon_compiler::ast::TypeNode::Top,
                    aeon_compiler::ast::default_location(),
                ),
            )
            .and_then(|c| Ok(observe(c)?)),
    );
    json!({"stage":"recursive_constraints","result":result})
}

/// Compare the real source-lowered scope, checker obligations, qualifier
/// extraction and entailment projection. No solver decision is made here.
pub fn connected_entailment(
    ctx: Scope<Type>,
    term: &Term,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
) -> Value {
    use aeon_compiler::ast::{CoreValue, DecimalInt, TypeNode};
    let ctx = TypingContext::from_initialized_scope(ctx);
    let mut ext = None;
    let mut records = vec![];
    let mut current = term;
    while let TermNode::Rec {
        var_name,
        var_type,
        var_value,
        body,
        ..
    } = &*current.node
    {
        let local = ext.as_ref().unwrap_or(&ctx);
        if var_name.pretty().starts_with("port_") {
            let projection = check_value(
                Checker::new(fresh, registry)
                    .check(local, var_value, var_type)
                    .and_then(|c| {
                        Ok(observe(aeon_compiler::entailment::entailment_context(
                            local, c, fresh, registry,
                        )?)?)
                    }),
            );
            let qualifiers = qualifier_value(local, None, None, Some(512));
            let base = var_type.base();
            let mut candidates = vec![];
            if matches!(&*base.node, TypeNode::Constructor{name,..} if name.pretty()=="Array") {
                for items in [
                    vec![],
                    vec![
                        CoreValue::Int(DecimalInt(1.into())),
                        CoreValue::Int(DecimalInt(2.into())),
                    ],
                    vec![CoreValue::Bool(true)],
                ] {
                    let literal = Term::new(
                        TermNode::Literal {
                            literal: CoreValue::Array(items),
                            ty: base.clone(),
                        },
                        var_value.loc.clone(),
                    );
                    let res = check_value(
                        Checker::new(fresh, registry)
                            .check(local, &literal, var_type)
                            .and_then(|c| {
                                Ok(observe(aeon_compiler::entailment::entailment_context(
                                    local, c, fresh, registry,
                                )?)?)
                            }),
                    );
                    candidates.push(res);
                }
            }
            records.push(json!([var_name, projection, qualifiers, candidates]));
        }
        ext = Some(local.with_var(var_name.clone(), var_type.clone()));
        current = body;
    }
    json!({"stage":"entailment_context","records":records})
}
