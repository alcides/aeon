use aeon_compiler::{
    ast::{Liquid, Literal, Type},
    bindings::{Binder, BinderData, SharedName},
    core_typing::{self as ct, TypingContext, TypingError},
    kind::Kind,
    liquid_typing as lt,
    name::{FreshCounter, Name},
    well_formed,
};
use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::HashSet;
#[derive(Deserialize)]
pub(super) struct Entry {
    name: Name,
    data: Data,
}
#[derive(Deserialize)]
#[serde(tag = "category", rename_all = "snake_case")]
enum Data {
    Variable {
        ty: Type,
    },
    Uninterpreted {
        ty: Type,
    },
    Refinement {
        ty: Type,
    },
    Reflected {
        ty: Type,
        params: Vec<Name>,
        body: Liquid,
    },
    TypeVariable {
        kind: Kind,
    },
    Constructor {
        args: Vec<Name>,
        arg_kinds: Vec<Kind>,
        rforalls: Vec<(Name, Type)>,
        #[serde(default)]
        linear: bool,
        #[serde(default)]
        is_typeclass: bool,
    },
}
impl Entry {
    pub(super) fn binder(self) -> Binder<Type> {
        let data = match self.data {
            Data::Variable { ty } => BinderData::Variable(ty),
            Data::Uninterpreted { ty } => BinderData::Uninterpreted(ty),
            Data::Refinement { ty } => BinderData::Refinement(ty),
            Data::Reflected { ty, params, body } => BinderData::Reflected {
                ty,
                params: params.into_iter().map(SharedName::new).collect(),
                body,
            },
            Data::TypeVariable { kind } => BinderData::TypeVariable(kind),
            Data::Constructor {
                args,
                arg_kinds,
                rforalls,
                linear,
                is_typeclass,
            } => BinderData::TypeConstructor {
                args: args.into_iter().map(SharedName::new).collect(),
                arg_kinds,
                rforalls: rforalls
                    .into_iter()
                    .map(|(n, t)| (SharedName::new(n), t))
                    .collect(),
                linear,
                is_typeclass,
            },
        };
        Binder::new(SharedName::new(self.name), data)
    }
}
#[derive(Deserialize)]
pub struct Request {
    #[serde(default)]
    entries: Vec<Entry>,
    action: Action,
}
#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum Action {
    Literal {
        literal: Literal,
    },
    Operator {
        name: Name,
    },
    Substitute {
        ty: Type,
        target: Name,
        replacement: Type,
        instantiate: bool,
    },
    Info {
        name: Name,
    },
    Kind {
        ty: Type,
    },
    Sorts {
        ty: Type,
    },
    Admissible {
        ty: Type,
    },
    Abstraction {
        ty: Type,
    },
    Lower {
        needed: Option<HashSet<Name>>,
        bound: Option<(Name, Type)>,
    },
    Infer {
        predicate: Liquid,
        bound: Option<(Name, Type)>,
    },
    Check {
        predicate: Liquid,
        expected: Type,
    },
    Wf {
        ty: Type,
        expected: Kind,
    },
}
pub(super) fn error(e: TypingError) -> Value {
    json!({"error":match e{
        TypingError::Assertion=>"AssertionError",
        TypingError::Value(_)=>"ValueError",
        TypingError::Liquid(_)=>"LiquidTypeCheckException",
        TypingError::Index=>"IndexError",
        TypingError::UnableToLiquefy=>"Exception",
        TypingError::ResourceLimit=>"ResourceLimit",
    }})
}
pub(super) fn value<T: serde::Serialize>(result: ct::Result<T>) -> Value {
    result.map(|v| json!({"value":v})).unwrap_or_else(error)
}
fn sorted<T: serde::Serialize>(items: impl IntoIterator<Item = T>) -> Vec<Value> {
    let mut items: Vec<_> = items.into_iter().map(|v| json!(v)).collect();
    items.sort_by_key(Value::to_string);
    items
}
fn ctx_wire(ctx: lt::LiquidContext) -> Value {
    json!({"known_types":sorted(ctx.known_types),"variables":sorted(ctx.variables),"functions":sorted(ctx.functions),"implicit_evidence":sorted(ctx.implicit_evidence)})
}
pub fn run(req: Request) -> Value {
    let ctx = TypingContext::new(req.entries.into_iter().map(Entry::binder).collect());
    let mut fresh = FreshCounter::default();
    let result = match req.action {
        Action::Literal { literal } => value(Ok(ct::prim_literal(literal, &mut fresh))),
        Action::Operator { name } => value(ct::prim_op(name, &mut fresh)),
        Action::Substitute {
            ty,
            target,
            replacement,
            instantiate,
        } => value(if instantiate {
            ct::type_variable_instantiation(&ty, &target, &replacement)
        } else {
            ct::type_substitution(&ty, &target, &replacement)
        }),
        Action::Info { name } => value(Ok(
            json!({"lookup":ctx.scope.type_of(&name),"vars":ctx.vars(),"concrete_vars":ctx.concrete_vars(),"typevars":ctx.typevars(),"uninterpreted":ctx.has_uninterpreted_fun(&name),"constructor":ctx.get_type_constructor(&name)}),
        )),
        Action::Kind { ty } => value(ctx.kind_of(&ty)),
        Action::Sorts { ty } => value(ctx.datatype_predicate_sorts(&ty)),
        Action::Admissible { ty } => value(Ok(lt::liquid_admissible(&ty))),
        Action::Abstraction { ty } => value(lt::lower_abstraction_type(&ty)),
        Action::Lower { needed, bound } => value(
            lt::lower_context(&ctx, needed.as_ref(), bound.as_ref().map(|(n, t)| (n, t)))
                .map(ctx_wire),
        ),
        Action::Infer { predicate, bound } => value(lt::typecheck_liquid(
            &ctx,
            &predicate,
            bound.as_ref().map(|(n, t)| (n, t)),
        )),
        Action::Check {
            predicate,
            expected,
        } => value(
            lt::lower_context(&ctx, None, None).and_then(|l| lt::check(&l, &predicate, &expected)),
        ),
        Action::Wf { ty, expected } => {
            value(well_formed::wellformed(&ctx, &ty, &expected, &mut fresh))
        }
    };
    json!({"result":result,"fresh":fresh.count().to_string()})
}
/// Check actual lowered declarations and recursive signatures in lexical
/// scope. This is only wellformedness, not type checking of a body.
pub fn connected(
    ctx: aeon_compiler::bindings::Scope<Type>,
    term: &aeon_compiler::ast::Term,
    fresh: &mut FreshCounter,
) -> Value {
    use aeon_compiler::ast::TermNode;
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
        records.push(json!([
            e.name().value(),
            value(well_formed::wellformed(&ctx, &ty, &Kind::Star, fresh))
        ]));
    }
    let mut ext = None;
    let mut cur = term;
    while let TermNode::Rec {
        var_name,
        var_type,
        body,
        ..
    } = &*cur.node
    {
        let local = ext.as_ref().unwrap_or(&ctx);
        records.push(json!([
            var_name,
            value(well_formed::wellformed(local, var_type, &Kind::Star, fresh))
        ]));
        ext = Some(local.with_var(var_name.clone(), var_type.clone()));
        cur = body;
    }
    json!({"stage":"wellformed","declarations":records})
}
