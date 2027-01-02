use aeon_compiler::{
    ast::Type,
    bindings::{Binder, BinderData, Scope, SharedName},
    name::Name,
};
use serde::Deserialize;
use serde_json::{Value, json};

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Op {
    Name {
        value: Name,
    },
    Binder {
        name: usize,
        ty: String,
        category: String,
    },
    Root {
        binders: Vec<usize>,
    },
    Extend {
        scope: usize,
        binder: usize,
    },
    ReplaceName {
        binder: usize,
        name: usize,
    },
    Rename {
        name: usize,
        value: Name,
    },
    EditType {
        binder: usize,
        ty: String,
    },
    Insert {
        scope: usize,
        binder: usize,
        index: usize,
    },
    ReplaceEntries {
        scope: usize,
        binders: Vec<usize>,
    },
    Lookup {
        scope: usize,
        name: Name,
    },
    SameName {
        a: usize,
        b: usize,
    },
    SameBinder {
        scope: usize,
        index: usize,
        binder: usize,
    },
}
pub fn run(ops: Vec<Op>) -> Result<Value, String> {
    let mut names: Vec<SharedName> = Vec::new();
    let mut binders: Vec<Binder<Type>> = Vec::new();
    let mut scopes: Vec<Scope<Type>> = Vec::new();
    let mut out = Vec::new();
    // Inputs are checked test-corpus instructions, not a product protocol.
    for op in ops {
        match op {
            Op::Name { value } => names.push(SharedName::new(value)),
            Op::Binder { name, ty, category } => {
                let ty = Type::builtin(&ty);
                let data = match category.as_str() {
                    "variable" => BinderData::Variable(ty),
                    "uninterpreted" => BinderData::Uninterpreted(ty),
                    "refinement" => BinderData::Refinement(ty),
                    _ => return Err("unknown binder category".into()),
                };
                binders.push(Binder::new(names[name].clone(), data));
            }
            Op::Root { binders: ids } => scopes.push(Scope::new(
                ids.iter().map(|&i| binders[i].clone()).collect(),
            )),
            Op::Extend { scope, binder } => {
                scopes.push(scopes[scope].with_binding(binders[binder].clone()))
            }
            Op::ReplaceName { binder, name } => binders[binder].replace_name(names[name].clone()),
            Op::Rename { name, value } => names[name].rename(value),
            Op::EditType { binder, ty } => {
                binders[binder].replace_type(Type::builtin(&ty));
            }
            Op::Insert {
                scope,
                binder,
                index,
            } => {
                scopes[scope].edit_entries(|entries| entries.insert(index, binders[binder].clone()))
            }
            Op::ReplaceEntries {
                scope,
                binders: ids,
            } => scopes[scope].edit_entries(|entries| {
                *entries = ids.iter().map(|&i| binders[i].clone()).collect()
            }),
            Op::Lookup { scope, name } => out.push(json!(scopes[scope].type_of(&name))),
            Op::SameName { a, b } => {
                out.push(json!(binders[a].name().same_identity(&binders[b].name())))
            }
            Op::SameBinder {
                scope,
                index,
                binder,
            } => out.push(json!(
                scopes[scope].entries()[index].same_identity(&binders[binder])
            )),
        }
    }
    Ok(json!(out))
}
