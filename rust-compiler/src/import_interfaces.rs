//! Import-scope construction from supplied module interface metadata. This is
//! not a checked artifact format; only the future verified compilation stage
//! can establish trust in a module.
use crate::{
    ast::Type,
    bindings::{Binder, BinderData, Scope, SharedName},
    lifting::{self, LiftError},
    module_resolution::{dependency_order, file_imports},
    name::Name,
    name_resolution::{QualifiedScope, UnqualifiedScope, add_unqualified},
    surface_ast::*,
};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Debug)]
pub struct ImportedExport {
    pub internal_name: Name,
    pub sugar_type: SType,
}
#[derive(Clone, Debug)]
pub struct ImportInterface {
    pub dependencies: Vec<String>,
    pub type_decls: Vec<TypeDecl>,
    pub inductive_decls: Vec<InductiveDecl>,
    pub class_decls: Vec<ClassDecl>,
    pub instance_decls: Vec<InstanceDecl>,
    pub qualified_scope: QualifiedScope,
    pub exports: Vec<(String, ImportedExport)>,
    pub constructor_to_type: UnqualifiedScope,
    pub uninterpreted: Vec<(Name, Type)>,
}
pub type Interfaces = HashMap<String, ImportInterface>;
#[derive(Clone, Debug)]
pub struct ImportScopes {
    pub type_decls: Vec<TypeDecl>,
    pub inductive_decls: Vec<InductiveDecl>,
    pub qualified: QualifiedScope,
    pub unqualified: UnqualifiedScope,
    pub seen: HashMap<String, QualifiedScope>,
}
pub fn merge_type_decls(existing: &mut Vec<TypeDecl>, new: &[TypeDecl]) {
    let mut names: HashSet<_> = existing
        .iter()
        .map(|t| t.name.pretty().to_owned())
        .collect();
    existing.extend(
        new.iter()
            .filter(|td| names.insert(td.name.pretty().into()))
            .cloned(),
    );
}
fn merge_scope<K: Clone + Eq>(
    out: &mut crate::name_resolution::Scope<K>,
    other: &crate::name_resolution::Scope<K>,
) {
    for (k, v) in other.iter() {
        out.insert(k.clone(), v.clone());
    }
}
fn opened(i: &ImportAe, bare: &str) -> bool {
    i.is_open || i.selected_names.iter().any(|n| n == bare)
}
/// Equivalent to handle_imports_from_units's metadata-only path. Definitions
/// remain in their originating unit; this operation does not splice runtime
/// bodies, does not verify units and does not assign trusted names.
pub fn handle_import_interfaces(
    imports: &[ImportAe],
    type_decls: &[TypeDecl],
    units: &Interfaces,
    mut seen: HashMap<String, QualifiedScope>,
) -> ImportScopes {
    let mut types = type_decls.to_vec();
    let mut inductives = Vec::new();
    let mut qualified = QualifiedScope::default();
    let mut unqualified = UnqualifiedScope::default();
    for imp in imports.iter().rev() {
        if let Some(prior) = seen.get(&imp.module_path) {
            for ((q, bare), n) in prior.iter() {
                qualified.insert((q.clone(), bare.clone()), n.clone());
                if opened(imp, bare) {
                    add_unqualified(&mut unqualified, bare, n.clone());
                }
            }
            continue;
        }
        let Some(unit) = units.get(&imp.module_path) else {
            continue;
        };
        let module = imp
            .alias
            .as_deref()
            .filter(|s| !s.is_empty())
            .unwrap_or(&imp.module_path);
        let mut rec_q = QualifiedScope::default();
        for dep_module in &unit.dependencies {
            if let Some(dep) = units.get(dep_module) {
                inductives.extend(dep.inductive_decls.iter().cloned());
                merge_type_decls(&mut types, &dep.type_decls);
                merge_scope(&mut rec_q, &dep.qualified_scope);
                for (bare, e) in &dep.exports {
                    rec_q.insert((dep_module.clone(), bare.clone()), e.internal_name.clone());
                }
            }
            if let Some(prior) = seen.get(dep_module) {
                merge_scope(&mut rec_q, prior);
            }
        }
        // Every newly visited unit has an empty seen entry in the source;
        // it cannot contribute names through a self-dependency at this point.
        merge_scope(&mut qualified, &rec_q);
        inductives.extend(unit.inductive_decls.iter().cloned());
        merge_type_decls(&mut types, &unit.type_decls);
        let mut exported = QualifiedScope::default();
        for ((qual, bare), n) in unit.qualified_scope.iter() {
            let key = (qual.clone(), bare.clone());
            qualified.insert(key.clone(), n.clone());
            exported.insert(key, n.clone());
            if opened(imp, bare) {
                add_unqualified(&mut unqualified, bare, n.clone());
            } else if imp.selected_names.is_empty() {
                let key = (module.into(), bare.clone());
                qualified.insert(key.clone(), n.clone());
                exported.insert(key, n.clone());
            }
        }
        for (bare, e) in &unit.exports {
            let key = (module.into(), bare.clone());
            qualified.insert(key.clone(), e.internal_name.clone());
            exported.insert(key, e.internal_name.clone());
            if opened(imp, bare) {
                add_unqualified(&mut unqualified, bare, e.internal_name.clone());
            }
        }
        seen.insert(imp.module_path.clone(), exported);
    }
    ImportScopes {
        type_decls: types,
        inductive_decls: inductives,
        qualified,
        unqualified,
        seen,
    }
}
fn graph(units: &Interfaces) -> HashMap<String, Vec<String>> {
    units
        .iter()
        .map(|(n, u)| (n.clone(), u.dependencies.clone()))
        .collect()
}
pub fn collect_interface_typeclasses(
    p: &Program,
    units: &Interfaces,
) -> (Vec<ClassDecl>, Vec<InstanceDecl>) {
    let order = dependency_order(
        file_imports(p).iter().map(|i| i.module_path.as_str()),
        &graph(units),
    );
    let mut classes = vec![];
    let mut instances = vec![];
    for m in order {
        if let Some(u) = units.get(&m) {
            classes.extend(u.class_decls.iter().cloned());
            instances.extend(u.instance_decls.iter().cloned());
        }
    }
    (classes, instances)
}
pub struct ElaborationScope {
    pub entries: Scope<SType>,
    pub constructor_to_type: UnqualifiedScope,
    pub constructor_defs: UnqualifiedScope,
    pub instances: TypeBinders,
}
pub(crate) fn type_binder(td: &TypeDecl) -> Binder<SType> {
    Binder::new(
        SharedName::new(td.name.clone()),
        BinderData::TypeConstructor {
            args: td.args.iter().cloned().map(SharedName::new).collect(),
            rforalls: td
                .rforalls
                .iter()
                .map(|(n, s)| (SharedName::new(n.clone()), s.clone()))
                .collect(),
            linear: td.linear,
            arg_kinds: td.arg_kinds.clone(),
            is_typeclass: td.is_typeclass,
        },
    )
}
/// Copy the entry structure, share existing binder handles and append imported
/// declarations in dependency-first order. Convert logical signatures from
/// core to surface without adding a trust decision.
pub fn extend_elaboration_context(
    ctx: &ElaborationScope,
    imports: &[ImportAe],
    units: &Interfaces,
) -> Result<ElaborationScope, LiftError> {
    let mut entries = ctx.entries.entries();
    let mut constructor_to_type = ctx.constructor_to_type.clone();
    let constructor_defs = ctx.constructor_defs.clone();
    let mut seen_names = HashSet::new();
    let order = dependency_order(
        imports.iter().map(|i| i.module_path.as_str()),
        &graph(units),
    );
    for name in order {
        let Some(u) = units.get(&name) else {
            continue;
        };
        let mut seen_types: HashSet<_> = entries
            .iter()
            .filter(|e| matches!(e.data(), BinderData::TypeConstructor { .. }))
            .map(|e| e.name().value().pretty().to_owned())
            .collect();
        for td in &u.type_decls {
            if seen_types.insert(td.name.pretty().into()) {
                entries.push(type_binder(td));
            }
        }
        for d in &u.inductive_decls {
            if seen_types.insert(d.name.pretty().into()) {
                entries.push(type_binder(&TypeDecl {
                    name: d.name.clone(),
                    args: d.args.clone(),
                    rforalls: d.rforalls.clone(),
                    loc: d.loc.clone(),
                    linear: false,
                    arg_kinds: d.arg_kinds.clone(),
                    is_typeclass: d.is_typeclass,
                }));
            }
            for cons in &d.constructors {
                constructor_to_type.insert(cons.name.pretty().into(), d.name.clone());
            }
        }
        merge_scope(&mut constructor_to_type, &u.constructor_to_type);
        for (_, e) in &u.exports {
            if seen_names.insert(e.internal_name.clone()) {
                entries.push(Binder::new(
                    SharedName::new(e.internal_name.clone()),
                    BinderData::Variable(e.sugar_type.clone()),
                ));
            }
        }
        for (n, t) in &u.uninterpreted {
            if seen_names.insert(n.clone()) {
                entries.push(Binder::new(
                    SharedName::new(n.clone()),
                    BinderData::Uninterpreted(lifting::lift_type(t)?),
                ));
            }
        }
    }
    Ok(ElaborationScope {
        entries: Scope::new(entries),
        constructor_to_type,
        constructor_defs,
        instances: ctx.instances.clone(),
    })
}
