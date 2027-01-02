use aeon_compiler::{
    bindings::Scope,
    core_parser,
    desugar::DependencyInterfaces,
    import_interfaces::{self as i, ElaborationScope, ImportInterface, ImportedExport},
    name::{FreshCounter, Name},
    name_resolution::{QualifiedScope, UnqualifiedScope},
    surface_transform::{parse_program, parse_type},
};
use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::{BTreeMap, HashMap};
#[derive(Deserialize)]
pub struct UnitSpec {
    name: String,
    source: String,
    dependencies: Vec<String>,
    exports: Vec<(String, Name, String)>,
    qualified: Vec<((String, String), Name)>,
    constructor_to_type: Vec<(String, Name)>,
    uninterpreted: Vec<(Name, String)>,
}
#[derive(Deserialize)]
pub struct Request {
    source: String,
    units: Vec<UnitSpec>,
    context: Vec<super::context_bind_probe::Entry>,
    constructor_to_type: Vec<(String, Name)>,
    constructor_defs: Vec<(String, Name)>,
    instances: Vec<(Name, String)>,
}
pub(super) fn load_units(
    specs: Vec<UnitSpec>,
    fresh: &mut FreshCounter,
) -> Result<DependencyInterfaces, String> {
    let mut units = DependencyInterfaces::default();
    for spec in specs {
        let file = format!("{}.ae", spec.name);
        let p = parse_program(&spec.source, &file, fresh).map_err(|e| e.to_string())?;
        let exports = spec
            .exports
            .into_iter()
            .map(|(bare, n, s)| {
                Ok((
                    bare,
                    ImportedExport {
                        internal_name: n,
                        sugar_type: parse_type(&s, &file, fresh).map_err(|e| e.to_string())?,
                    },
                ))
            })
            .collect::<Result<_, String>>()?;
        let uninterpreted = spec
            .uninterpreted
            .into_iter()
            .map(|(n, s)| Ok((n, core_parser::parse_type(&s).map_err(|e| e.to_string())?)))
            .collect::<Result<_, String>>()?;
        units.insert(
            spec.name,
            ImportInterface {
                dependencies: spec.dependencies,
                type_decls: p.type_decls,
                inductive_decls: p.inductive_decls,
                class_decls: p.class_decls,
                instance_decls: p.instance_decls,
                qualified_scope: QualifiedScope::from_entries(spec.qualified),
                exports,
                constructor_to_type: UnqualifiedScope::from_entries(spec.constructor_to_type),
                uninterpreted,
            },
        );
    }
    Ok(units)
}
pub fn run(req: Request) -> Result<Value, String> {
    let mut fresh = FreshCounter::default();
    let deps = load_units(req.units, &mut fresh)?;
    let units = deps.as_map();
    let p = parse_program(&req.source, "Main.ae", &mut fresh).map_err(|e| e.to_string())?;
    let entries = super::context_bind_probe::entries(req.context, |s| {
        parse_type(s, "Main.ae", &mut fresh).map_err(|e| e.to_string())
    })?;
    let instances = req
        .instances
        .into_iter()
        .map(|(n, s)| {
            Ok((
                n,
                parse_type(&s, "Main.ae", &mut fresh).map_err(|e| e.to_string())?,
            ))
        })
        .collect::<Result<_, String>>()?;
    let ctx = ElaborationScope {
        entries: Scope::new(entries),
        constructor_to_type: UnqualifiedScope::from_entries(req.constructor_to_type),
        constructor_defs: UnqualifiedScope::from_entries(req.constructor_defs),
        instances,
    };
    let scopes = i::handle_import_interfaces(&p.imports, &p.type_decls, units, HashMap::new());
    let (classes, instances) = i::collect_interface_typeclasses(&p, units);
    let ctx = match i::extend_elaboration_context(&ctx, &p.imports, units) {
        Ok(c) => {
            json!({"entries":super::context_bind_probe::encode(&c.entries),"constructor_to_type":c.constructor_to_type,"constructor_defs":c.constructor_defs,"instances":c.instances})
        }
        Err(e) => json!({"error":e}),
    };
    let seen: BTreeMap<_, _> = scopes.seen.into_iter().collect();
    Ok(
        json!({"definitions":p.definitions,"type_decls":scopes.type_decls,"inductives":scopes.inductive_decls,"qualified":scopes.qualified,"unqualified":scopes.unqualified,
              "classes":classes,"instances":instances,"seen":seen,"context":ctx,"fresh":fresh.count().to_string()}),
    )
}
