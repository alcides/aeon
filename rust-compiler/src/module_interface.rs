//! The native compilation-unit interface is derived from actual bound source
//! and core spines. It is not a declaration-only substitute for checking.
use crate::{
    ast::{Term, TermNode, Type},
    bindings::BinderData,
    core_typing::TypingContext,
    desugar_helpers::type_of_definition,
    lifting::{LiftError, lift_type},
    name::Name,
    name_resolution::{QualifiedScope, UnqualifiedScope, bare_name, is_native_import},
    surface_ast::{Definition, InductiveDecl, STerm, STermNode, SType},
};
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ModuleExport {
    pub bare_name: String,
    pub internal_name: Name,
    pub sugar_type: SType,
    pub core_type: Type,
}
pub type Exports = Vec<(String, ModuleExport)>;
pub type SugarTypes = HashMap<String, SType>;
pub fn export_prefix(module: &str) -> String {
    module.replace('.', "_")
}
pub fn sugar_types_from_spine(term: &STerm) -> SugarTypes {
    let mut types = HashMap::new();
    let mut t = term;
    while let STermNode::SRec {
        var_name,
        var_type,
        body,
        ..
    } = &*t.node
    {
        types.insert(var_name.pretty().to_owned(), var_type.clone());
        t = body;
    }
    types
}
pub fn set_export(exports: &mut Exports, bare: String, export: ModuleExport) {
    if let Some((_, entry)) = exports.iter_mut().find(|(n, _)| n == &bare) {
        *entry = export;
    } else {
        exports.push((bare, export));
    }
}
pub fn find_export<'a>(exports: &'a Exports, bare: &str) -> Option<&'a ModuleExport> {
    exports.iter().find(|(n, _)| n == bare).map(|(_, e)| e)
}
pub fn exports_from_spine(
    core: &Term,
    definitions: &[Definition],
    prefix: Option<&str>,
    sugar: &SugarTypes,
) -> Result<Exports, LiftError> {
    let mut types = HashMap::new();
    let mut names = vec![];
    let mut t = core;
    while let TermNode::Rec {
        var_name,
        var_type,
        body,
        ..
    } = &*t.node
    {
        types.insert(var_name.pretty(), var_type);
        names.push(var_name);
        t = body;
    }
    let mut internal_defs = HashMap::new();
    for d in definitions {
        let text = d.name.pretty();
        let internal = prefix.map_or_else(
            || text.into(),
            |p| {
                if text.starts_with(&format!("{p}_")) {
                    text.into()
                } else {
                    format!("{p}_{}", bare_name(p, text))
                }
            },
        );
        internal_defs.insert(internal, d);
    }
    let mut exports = vec![];
    for internal in names {
        let d = internal_defs.get(internal.pretty());
        let bare = if d.is_some_and(|d| is_native_import(d)) {
            internal.pretty()
        } else {
            prefix.map_or(internal.pretty(), |p| bare_name(p, internal.pretty()))
        };
        let core_type = (*types[internal.pretty()]).clone();
        let sugar_type = if let Some(ty) = sugar.get(internal.pretty()) {
            ty.clone()
        } else if let Some(d) = d {
            type_of_definition(d)
        } else {
            lift_type(&core_type)?
        };
        set_export(
            &mut exports,
            bare.into(),
            ModuleExport {
                bare_name: bare.into(),
                internal_name: internal.clone(),
                sugar_type,
                core_type,
            },
        );
    }
    Ok(exports)
}
/// Add source-level member aliases only when the exact original generated
/// internal binder exists. Retain the canonical datatype-qualified export.
pub fn add_inductive_member_aliases(exports: &mut Exports, decls: &[InductiveDecl], prefix: &str) {
    let original = exports.clone();
    for decl in decls {
        for member in decl.constructors.iter().chain(&decl.measures) {
            let text = member.name.pretty();
            let internal = format!("{prefix}_{}_{text}", decl.name.pretty());
            let Some((_, member)) = original
                .iter()
                .find(|(_, e)| e.internal_name.pretty() == internal)
            else {
                continue;
            };
            if find_export(exports, text).is_some_and(|e| e.internal_name != member.internal_name) {
                continue;
            }
            let mut alias = member.clone();
            alias.bare_name = text.into();
            set_export(exports, text.into(), alias);
        }
    }
}
pub fn filter_exports(
    exports: &mut Exports,
    definitions: &[Definition],
    prefix: &str,
    explicit: &[String],
) {
    let private: HashSet<_> = definitions
        .iter()
        .filter(|d| d.is_private)
        .map(|d| bare_name(prefix, d.name.pretty()))
        .collect();
    exports.retain(|(n, _)| {
        !private.contains(n.as_str()) && (explicit.is_empty() || explicit.contains(n))
    });
}
/// Called *after* source export filtering: source exports uninterpreted
/// signatures (including projections) separately from Rec aliases.
pub fn export_uninterpreted(
    exports: &mut Exports,
    ctx: &TypingContext,
    prefix: Option<&str>,
) -> Result<(), LiftError> {
    for b in ctx.scope.entries() {
        let BinderData::Uninterpreted(core_type) = b.data() else {
            continue;
        };
        let internal = b.name().value();
        let bare = prefix
            .map_or(internal.pretty(), |p| bare_name(p, internal.pretty()))
            .to_owned();
        let sugar_type = lift_type(&core_type)?;
        set_export(
            exports,
            bare.clone(),
            ModuleExport {
                bare_name: bare,
                internal_name: internal,
                sugar_type,
                core_type,
            },
        );
    }
    Ok(())
}
pub fn qualified_scope(exports: &Exports, module: &str) -> QualifiedScope {
    let mut result = QualifiedScope::default();
    for (bare, e) in exports {
        result.insert((module.into(), bare.clone()), e.internal_name.clone());
    }
    result
}
pub fn module_constructor_defs(
    decls: &[InductiveDecl],
    defs: &UnqualifiedScope,
    prefix: Option<&str>,
) -> UnqualifiedScope {
    let Some(prefix) = prefix else {
        return defs.clone();
    };
    let mut result = UnqualifiedScope::default();
    for d in decls {
        for c in &d.constructors {
            let bare = c.name.pretty();
            for candidate in [
                format!("{prefix}_{}_{bare}", d.name.pretty()),
                format!("{}_{bare}", d.name.pretty()),
            ] {
                if let Some((_, n)) = defs.iter().find(|(_, n)| n.pretty() == candidate) {
                    result.insert(bare.into(), n.clone());
                    break;
                }
            }
        }
    }
    result
}
