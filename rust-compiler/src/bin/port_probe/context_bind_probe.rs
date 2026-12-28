use aeon_compiler::{
    bindings::{Binder, BinderData, Scope, SharedName},
    core_bind, core_parser,
    kind::Kind,
    name::{FreshCounter, Name},
    surface_bind, surface_transform,
};
use serde::Deserialize;
use serde_json::{Value, json};

#[derive(Deserialize)]
pub struct Entry {
    category: String,
    name: Name,
    ty: Option<String>,
    kind: Option<Kind>,
    #[serde(default)]
    args: Vec<Name>,
    #[serde(default)]
    rforalls: Vec<(Name, String)>,
    #[serde(default)]
    linear: bool,
    #[serde(default)]
    arg_kinds: Vec<Kind>,
    #[serde(default)]
    is_typeclass: bool,
}
pub(super) fn entries<T>(
    spec: Vec<Entry>,
    mut parse: impl FnMut(&str) -> Result<T, String>,
) -> Result<Vec<Binder<T>>, String> {
    spec.into_iter()
        .map(|e| {
            let data = match e.category.as_str() {
                "variable" => BinderData::Variable(parse(e.ty.as_deref().ok_or("missing type")?)?),
                "uninterpreted" => {
                    BinderData::Uninterpreted(parse(e.ty.as_deref().ok_or("missing type")?)?)
                }
                "refinement" => {
                    BinderData::Refinement(parse(e.ty.as_deref().ok_or("missing type")?)?)
                }
                "type_variable" => BinderData::TypeVariable(e.kind.ok_or("missing kind")?),
                "constructor" => BinderData::TypeConstructor {
                    args: e.args.into_iter().map(SharedName::new).collect(),
                    rforalls: e
                        .rforalls
                        .into_iter()
                        .map(|(n, s)| Ok((SharedName::new(n), parse(&s)?)))
                        .collect::<Result<_, String>>()?,
                    linear: e.linear,
                    arg_kinds: e.arg_kinds,
                    is_typeclass: e.is_typeclass,
                },
                _ => return Err("unknown context binder".into()),
            };
            Ok(Binder::new(SharedName::new(e.name), data))
        })
        .collect()
}
pub(super) fn encode<T: Clone + serde::Serialize>(scope: &Scope<T>) -> Vec<Value> {
    scope.entries().iter().map(|e| {
        let name=e.name().value();
        match e.data() {
            BinderData::Variable(ty)=>json!({"category":"variable","name":name,"ty":ty}),
            BinderData::Uninterpreted(ty)=>json!({"category":"uninterpreted","name":name,"ty":ty}),
            BinderData::Refinement(ty)=>json!({"category":"refinement","name":name,"ty":ty}),
            BinderData::TypeVariable(kind)=>json!({"category":"type_variable","name":name,"kind":kind}),
            BinderData::TypeConstructor{args,rforalls,linear,arg_kinds,is_typeclass}=>json!({
                "category":"constructor","name":name,"args":args.iter().map(SharedName::value).collect::<Vec<_>>(),
                "rforalls":rforalls.iter().map(|(n,t)|(n.value(),t)).collect::<Vec<_>>(),
                "linear":linear,"arg_kinds":arg_kinds,"is_typeclass":is_typeclass}),
            BinderData::Reflected{..}=>unreachable!("binding rejects reflected entries"),
        }
    }).collect()
}
pub fn run(domain: &str, spec: Vec<Entry>, source: &str) -> Result<Value, String> {
    let mut fresh = FreshCounter::default();
    match domain {
        "core" => {
            let mut entries = entries(spec, |s| {
                core_parser::parse_type(s).map_err(|e| format!("{e:?}"))
            })?;
            core_bind::ensure_builtin_entries(&mut entries);
            let term = core_parser::parse_term(source).map_err(|e| format!("{e:?}"))?;
            Ok(
                match core_bind::bind_ids(&Scope::new(entries), &term, &mut fresh) {
                    Ok((ctx, term)) => {
                        json!({"entries":encode(&ctx),"ast":term,"fresh":fresh.count().to_string()})
                    }
                    Err(_) => {
                        json!({"binding_error":"AssertionError","fresh":fresh.count().to_string()})
                    }
                },
            )
        }
        "surface" => {
            let entries = entries(spec, |s| {
                surface_transform::parse_type(s, "test.ae", &mut fresh)
                    .map_err(|e| format!("{e:?}"))
            })?;
            let term = surface_transform::parse_expression(source, "test.ae", &mut fresh)
                .map_err(|e| format!("{e:?}"))?;
            Ok(
                match surface_bind::bind(&Scope::new(entries), &term, &mut fresh) {
                    Ok((ctx, term)) => {
                        json!({"entries":encode(&ctx),"ast":term,"fresh":fresh.count().to_string()})
                    }
                    Err(_) => {
                        json!({"binding_error":"AssertionError","fresh":fresh.count().to_string()})
                    }
                },
            )
        }
        _ => Err("unknown context domain".into()),
    }
}
