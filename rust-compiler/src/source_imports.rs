//! Source inlining for main-program desugaring. This mirrors source import
//! ordering, lexical module prefixing, visible exports and reexports.
//! Expanded definitions are not checked or evaluated in this phase.
use crate::{
    inductives::{self, ConstructorRegistry, InductiveError},
    module_resolution::{ResolveError, SourceSession},
    name::{FreshCounter, Name},
    name_resolution::{self as names, QualifiedScope, ResolutionError, Resolver, UnqualifiedScope},
    surface_ast::*,
};
use std::collections::{HashMap, HashSet};

#[derive(Debug)]
pub enum InlineError {
    Resolve(ResolveError),
    Inductive(InductiveError),
    Resolution(ResolutionError),
}
impl From<ResolveError> for InlineError {
    fn from(e: ResolveError) -> Self {
        Self::Resolve(e)
    }
}
impl From<InductiveError> for InlineError {
    fn from(e: InductiveError) -> Self {
        Self::Inductive(e)
    }
}
impl From<ResolutionError> for InlineError {
    fn from(e: ResolutionError) -> Self {
        Self::Resolution(e)
    }
}

#[derive(Clone, Debug)]
pub struct InlinedImports {
    pub definitions: Vec<Definition>,
    pub type_decls: Vec<TypeDecl>,
    pub inductive_decls: Vec<InductiveDecl>,
    pub qualified: QualifiedScope,
    pub unqualified: UnqualifiedScope,
}
pub type SeenModules = HashMap<String, QualifiedScope>;
fn merge<K: Clone + Eq>(scope: &mut names::Scope<K>, other: &names::Scope<K>) {
    for (k, v) in other.iter() {
        scope.insert(k.clone(), v.clone());
    }
}
fn opened(imp: &ImportAe, bare: &str) -> bool {
    imp.is_open || imp.selected_names.iter().any(|n| n == bare)
}
pub fn handle_imports(
    imports: &[ImportAe],
    definitions: &[Definition],
    type_decls: &[TypeDecl],
    session: &mut SourceSession,
    registry: &mut ConstructorRegistry,
    fresh: &mut FreshCounter,
    seen: &mut SeenModules,
) -> Result<InlinedImports, InlineError> {
    let mut qualified = QualifiedScope::default();
    let mut unqualified = UnqualifiedScope::default();
    let mut imported_inductives = Vec::new();
    let mut imported_definitions = Vec::new();
    let mut types = type_decls.to_vec();
    for imp in imports.iter().rev() {
        if let Some(prior) = seen.get(&imp.module_path) {
            for ((q, bare), internal) in prior.iter() {
                qualified.insert((q.clone(), bare.clone()), internal.clone());
                if opened(imp, bare) {
                    names::add_unqualified(&mut unqualified, bare, internal.clone());
                }
            }
            continue;
        }
        seen.insert(imp.module_path.clone(), QualifiedScope::default());
        let source = session.resolve_import(imp, fresh)?;
        let p = inductives::infer_inductive_rforall_decls(&source)?;
        let local_inductives = p.inductive_decls.clone();
        imported_inductives.extend(local_inductives.iter().cloned());
        let mut aliases = HashMap::new();
        for decl in &p.inductive_decls {
            for member in decl.constructors.iter().chain(&decl.measures) {
                aliases.insert(
                    format!("{}_{}", decl.name.pretty(), member.name.pretty()),
                    member.name.pretty().to_owned(),
                );
            }
        }
        let p = inductives::expand_inductive_decls(&p, registry, fresh)?;
        let inherited = if p.imports.is_empty() {
            InlinedImports {
                definitions: vec![],
                type_decls: vec![],
                inductive_decls: vec![],
                qualified: QualifiedScope::default(),
                unqualified: UnqualifiedScope::default(),
            }
        } else {
            handle_imports(&p.imports, &[], &[], session, registry, fresh, seen)?
        };
        merge(&mut qualified, &inherited.qualified);
        merge(&mut unqualified, &inherited.unqualified);
        imported_inductives.extend(inherited.inductive_decls);
        let module = imp
            .alias
            .as_deref()
            .filter(|s| !s.is_empty())
            .unwrap_or(&imp.module_path);
        let public: HashSet<_> = p
            .definitions
            .iter()
            .filter_map(|d| {
                let raw = names::bare_name(module, d.name.pretty());
                let bare = aliases.get(raw).map(String::as_str).unwrap_or(raw);
                (!d.is_private
                    && (p.export_names.is_empty() || p.export_names.iter().any(|n| n == bare)))
                .then(|| bare.to_owned())
            })
            .collect();
        let mut local_qualified = inherited.qualified.clone();
        let mut local_unqualified = inherited.unqualified;
        for d in &p.definitions {
            if names::is_native_import(d) {
                continue;
            }
            let raw = names::bare_name(module, d.name.pretty());
            let bare = aliases.get(raw).map(String::as_str).unwrap_or(raw);
            let internal = Name::new(&format!("{module}_{raw}"), d.name.id().clone());
            local_qualified.insert((module.into(), bare.into()), internal.clone());
            local_unqualified.insert(bare.into(), internal);
        }
        let resolver = Resolver {
            qualified: &local_qualified,
            unqualified: &local_unqualified,
            constructors: None,
        };
        let mut prefixed = Vec::new();
        for d in &p.definitions {
            let raw = names::bare_name(module, d.name.pretty());
            let bare = aliases.get(raw).map(String::as_str).unwrap_or(raw);
            if names::is_native_import(d) {
                prefixed.push(d.clone());
                continue;
            }
            let internal = Name::new(&format!("{module}_{raw}"), d.name.id().clone());
            let mut resolved = resolver.definition(d)?;
            resolved.name = internal.clone();
            resolved.is_theorem = false;
            prefixed.push(resolved);
            if public.contains(bare) {
                let key = (module.into(), bare.into());
                qualified.insert(key.clone(), internal.clone());
                seen.get_mut(&imp.module_path)
                    .expect("module was registered")
                    .insert(key, internal.clone());
                if opened(imp, bare) {
                    names::add_unqualified(&mut unqualified, bare, internal);
                }
            }
        }
        names::refresh_inductive_constructor_scopes(
            &local_inductives,
            &prefixed,
            module,
            &mut qualified,
            &mut UnqualifiedScope::default(),
        );
        for (export_module, members) in &p.reexports {
            for member in members {
                let Some(internal) = inherited
                    .qualified
                    .get(&(export_module.clone(), member.clone()))
                else {
                    continue;
                };
                let key = (module.into(), member.clone());
                qualified.insert(key.clone(), internal.clone());
                seen.get_mut(&imp.module_path)
                    .expect("module was registered")
                    .insert(key, internal.clone());
                if opened(imp, member) {
                    names::add_unqualified(&mut unqualified, member, internal.clone());
                }
            }
        }
        imported_definitions.extend(inherited.definitions);
        imported_definitions.extend(prefixed);
        types = inherited
            .type_decls
            .into_iter()
            .chain(p.type_decls)
            .chain(types)
            .collect();
    }
    imported_definitions.extend(definitions.iter().cloned());
    Ok(InlinedImports {
        definitions: imported_definitions,
        type_decls: types,
        inductive_decls: imported_inductives,
        qualified,
        unqualified,
    })
}
