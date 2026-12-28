//! Native sort and exact-data-constructor registry, local to one Z3 context.
//! An exact datatype carrier differs from an opaque carrier even when their
//! printed names coincide during recursive construction.
use crate::{
    ast::{Type, TypeNode, default_location},
    inductives::ConstructorRegistry,
    name::Name,
    smt_prepare::mangle_sort_name,
    vcs::python_is_upper,
};
use std::{
    collections::{HashMap, HashSet},
    rc::Rc,
};
use z3::{
    DatatypeAccessor, DatatypeBuilder, DatatypeSort, RecFuncDecl, Sort, Symbol,
    ast::{Ast, Bool, Dynamic, Int},
};

type Result<T> = std::result::Result<T, String>;
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub(crate) enum Carrier {
    Int,
    Real,
    Bool,
    String,
    Unit,
    Array(Box<Carrier>),
    SetInt,
    Opaque(String),
    Datatype(String),
}
fn unrefine(mut t: &Type) -> &Type {
    while let TypeNode::Refined { base, .. } = &*t.node {
        t = base;
    }
    t
}
fn named(n: Name) -> Type {
    Type::new(
        TypeNode::Constructor {
            name: n,
            args: vec![],
            refinements: vec![],
        },
        default_location(),
    )
}
pub(crate) fn strip_id(s: &str) -> &str {
    s.trim_end_matches(|c| "⁰¹²³⁴⁵⁶⁷⁸⁹".contains(c))
}
pub(crate) fn logical_name(s: &str) -> &str {
    strip_id(
        strip_id(s)
            .split_once("__spec__")
            .map_or(strip_id(s), |(a, _)| a),
    )
}
fn valid_symbol(s: &str) -> Result<()> {
    if s.contains('\0') || s.is_empty() {
        Err("invalid SMT sort/constructor symbol".into())
    } else {
        Ok(())
    }
}
fn inductive_key(head: &str, args: &[Type]) -> String {
    let mut parts = vec![head.to_owned()];
    for arg in args {
        let t = unrefine(arg);
        parts.push(match &*t.node {
            TypeNode::Constructor { name, args, .. }
                if args.is_empty()
                    && matches!(
                        name.pretty(),
                        "Int" | "Bool" | "Float" | "String" | "Unit" | "Top"
                    ) =>
            {
                name.pretty().into()
            }
            _ => mangle_sort_name(t),
        });
    }
    parts.join("_")
}
pub(crate) struct DatatypeInfo {
    pub key: String,
    pub order: Vec<String>,
    pub domains: Vec<Vec<Carrier>>,
    pub dt: DatatypeSort,
    pub measures: HashMap<String, RecFuncDecl>,
}
pub(crate) struct SortTable<'a> {
    registry: &'a ConstructorRegistry,
    unit: Sort,
    opaque: HashMap<String, Sort>,
    datatypes: HashMap<String, Rc<DatatypeInfo>>,
    order: Vec<String>,
    building: HashSet<String>,
    remaining: usize,
}
impl<'a> SortTable<'a> {
    pub fn new(registry: &'a ConstructorRegistry, unit: Sort) -> Self {
        Self {
            registry,
            unit,
            opaque: HashMap::new(),
            datatypes: HashMap::new(),
            order: vec![],
            building: HashSet::new(),
            remaining: 100_000,
        }
    }
    pub fn sort(&self, c: &Carrier) -> Result<Sort> {
        Ok(match c {
            Carrier::Int => Sort::int(),
            Carrier::Real => Sort::real(),
            Carrier::Bool => Sort::bool(),
            Carrier::String => Sort::string(),
            Carrier::Unit => self.unit.clone(),
            Carrier::Array(e) => Sort::seq(&self.sort(e)?),
            Carrier::SetInt => Sort::set(&Sort::int()),
            Carrier::Opaque(k) => self.opaque.get(k).ok_or("unknown opaque sort")?.clone(),
            Carrier::Datatype(k) => self
                .datatypes
                .get(k)
                .ok_or("unknown datatype sort")?
                .dt
                .sort
                .clone(),
        })
    }
    fn opaque(&mut self, key: String) -> Result<Carrier> {
        valid_symbol(&key)?;
        self.opaque
            .entry(key.clone())
            .or_insert_with(|| Sort::uninterpreted(Symbol::String(key.clone())));
        Ok(Carrier::Opaque(key))
    }
    pub fn carrier(&mut self, t: &Type, depth: usize) -> Result<Carrier> {
        if depth > 128 || self.remaining == 0 {
            return Err("carrier construction resource limit".into());
        }
        self.remaining -= 1;
        match &*t.node {
            TypeNode::Top => Ok(Carrier::Int),
            TypeNode::Refined { base, .. } => self.carrier(base, depth + 1),
            TypeNode::Constructor { name, args, .. } => match name.pretty() {
                "Top" | "Int" => Ok(Carrier::Int),
                "Bool" => Ok(Carrier::Bool),
                "Float" => Ok(Carrier::Real),
                "Unit" => Ok(Carrier::Unit),
                "String" => Ok(Carrier::String),
                "Array" if args.len() == 1 => {
                    let element = crate::subtyping::lower_constraint_type(&args[0], false)
                        .map_err(|e| format!("{e:?}"))?;
                    Ok(Carrier::Array(Box::new(self.carrier(&element, depth + 1)?)))
                }
                "Set" if args.is_empty() => Ok(Carrier::SetInt),
                "Set" => match &*unrefine(&args[0]).node {
                    TypeNode::Constructor { name, args, .. }
                        if args.is_empty() && name.pretty() == "Int" =>
                    {
                        Ok(Carrier::SetInt)
                    }
                    TypeNode::Constructor { name, args, .. }
                        if args.is_empty() && name.pretty() == "Bool" =>
                    {
                        // Frozen Python get_sort classifies Bool as concrete but
                        // constructs SetSort(IntSort()) for both Bool and Int.
                        Ok(Carrier::SetInt)
                    }
                    _ => Err("abstract set macro expansion not yet ported".into()),
                },
                _ => {
                    let sname = if args.is_empty() {
                        name.to_string()
                    } else {
                        mangle_sort_name(t)
                    };
                    if !sname.chars().next().is_some_and(python_is_upper) {
                        return Ok(Carrier::Int);
                    }
                    let np = self.registry.type_param_count(name.pretty());
                    let open = args
                        .iter()
                        .any(|a| matches!(*unrefine(a).node, TypeNode::Var { .. }));
                    if self.registry.constructor_order(name.pretty()).is_some()
                        && !open
                        && (np == 0 || np == args.len())
                    {
                        let key = inductive_key(name.pretty(), args);
                        if self.datatypes.contains_key(&key) {
                            return Ok(Carrier::Datatype(key));
                        }
                        if !self.building.contains(&key) {
                            self.building.insert(key.clone());
                            let r = self.build(&key, name.pretty(), args, depth + 1);
                            self.building.remove(&key);
                            r?;
                            return Ok(Carrier::Datatype(key));
                        }
                    }
                    // Source recursion through a different nominal field
                    // while a sort builder is open uses an opaque forward carrier.
                    self.opaque(sname)
                }
            },
            _ => Err(format!("unsupported carrier {t}")),
        }
    }
    pub fn variable_carrier(&mut self, t: &Type) -> Result<Carrier> {
        if matches!(*unrefine(t).node, TypeNode::Var { .. }) {
            Ok(Carrier::Int)
        } else {
            self.carrier(t, 0)
        }
    }
    pub fn signature(&mut self, mut t: &Type) -> Result<(Vec<Carrier>, Carrier)> {
        let mut bound = HashSet::new();
        let mut domain = vec![];
        while let TypeNode::Polymorphism { name, body, .. } = &*t.node {
            bound.insert(name.clone());
            t = body;
        }
        while let TypeNode::Abstraction {
            var_type, result, ..
        } = &*t.node
        {
            let arg = match &*unrefine(var_type).node {
                TypeNode::Top => Carrier::Unit,
                TypeNode::Var { name } if bound.contains(name) => Carrier::Int,
                TypeNode::Var { name } => self.carrier(&named(name.clone()), 0)?,
                _ => self.carrier(var_type, 0)?,
            };
            domain.push(arg);
            t = result;
            if domain.len() > 512 {
                return Err("function arity limit".into());
            }
        }
        let result = match &*unrefine(t).node {
            TypeNode::Top => Carrier::Unit,
            TypeNode::Var { name } => self.carrier(&named(name.clone()), 0)?,
            _ => self.carrier(t, 0)?,
        };
        Ok((domain, result))
    }
    fn build(&mut self, key: &str, head: &str, args: &[Type], depth: usize) -> Result<()> {
        if depth > 128 || self.datatypes.len() > 4096 {
            return Err("datatype construction resource limit".into());
        }
        valid_symbol(key)?;
        let order = self
            .registry
            .constructor_order(head)
            .ok_or("missing constructor registry")?
            .to_vec();
        if order.is_empty() || order.len() > 4096 {
            return Err("empty or over-budget datatype constructors".into());
        }
        let mut builder = DatatypeBuilder::new(key);
        let mut domains = vec![];
        let mut recur = vec![];
        let prefix = format!("{head}_");
        let mut short_names = HashSet::new();
        for ctor in &order {
            let short = ctor.strip_prefix(&prefix).unwrap_or(ctor);
            valid_symbol(short)?;
            if !short_names.insert(short.to_owned()) {
                return Err("duplicate datatype constructor".into());
            }
            let skeleton = self
                .registry
                .constructor_fields(ctor)
                .unwrap_or_default()
                .to_vec();
            if skeleton.len() > 4096 {
                return Err("datatype field limit".into());
            }
            let mut field_names = vec![];
            let mut fields = vec![];
            let mut domain = vec![];
            let mut recursive = vec![];
            for (i, s) in skeleton.iter().enumerate() {
                field_names.push(format!("{short}_{i}"));
                if s == head {
                    domain.push(Carrier::Datatype(key.into()));
                    fields.push(DatatypeAccessor::datatype(key));
                    recursive.push(i);
                } else {
                    let c = if let Some(idx) = s.strip_prefix('#') {
                        let idx = idx
                            .parse::<usize>()
                            .map_err(|_| "invalid datatype field skeleton")?;
                        self.carrier(
                            unrefine(args.get(idx).ok_or("datatype field index out of range")?),
                            depth + 1,
                        )?
                    } else {
                        self.carrier(&Type::builtin(s), depth + 1)?
                    };
                    fields.push(DatatypeAccessor::sort(self.sort(&c)?));
                    domain.push(c);
                }
            }
            builder = builder.variant(
                short,
                field_names.iter().map(String::as_str).zip(fields).collect(),
            );
            domains.push(domain);
            recur.push(recursive);
        }
        let dt = builder
            .finish()
            .map_err(|e| format!("invalid datatype {key}: {e}"))?;
        let mut measures = HashMap::new();
        if recur.iter().any(|r| !r.is_empty()) {
            for (i, measure) in self.registry.structural_measures(head).iter().enumerate() {
                valid_symbol(measure)?;
                if !self.registry.measures(head).contains(measure) {
                    return Err("structural measure lacks declaration".into());
                }
                let mname = format!("{key}__{measure}__native_{i}");
                let rec = RecFuncDecl::new(mname.as_str(), &[&dt.sort], &Sort::int());
                let x = Dynamic::new_const(format!("{mname}_x"), &dt.sort);
                let mut body = Int::from_i64(0);
                for (j, variant) in dt.variants.iter().enumerate().rev() {
                    let mut size = Int::from_i64(i64::from(!domains[j].is_empty()));
                    for k in &recur[j] {
                        let field = variant.accessors[*k].apply(&[&x]);
                        let value = rec
                            .apply(&[&field])
                            .as_int()
                            .ok_or("recursive measure result not Int")?;
                        size = Int::add(&[&size, &value]);
                    }
                    let selected = variant
                        .tester
                        .apply(&[&x])
                        .as_bool()
                        .ok_or("datatype recognizer not Bool")?;
                    body = selected.ite(&size, &body);
                }
                rec.add_def(&[&x], &body)
                    .map_err(|e| format!("recursive measure definition: {e}"))?;
                measures.insert(measure.clone(), rec);
            }
        }
        let info = Rc::new(DatatypeInfo {
            key: key.into(),
            order,
            domains,
            dt,
            measures,
        });
        self.datatypes.insert(key.into(), info);
        self.order.push(key.into());
        Ok(())
    }
    pub fn datatype(&self, c: &Carrier) -> Option<Rc<DatatypeInfo>> {
        let Carrier::Datatype(k) = c else { return None };
        self.datatypes.get(k).cloned()
    }
    pub fn ctor_at(&self, name: &str, c: &Carrier) -> Option<(Rc<DatatypeInfo>, usize)> {
        let info = self.datatype(c)?;
        let id = info.order.iter().position(|x| x == logical_name(name))?;
        Some((info, id))
    }
    pub fn constructor(&self, name: &str) -> Option<(Rc<DatatypeInfo>, usize)> {
        let logical = logical_name(name);
        let mut first = None;
        for key in &self.order {
            let info = &self.datatypes[key];
            if let Some(i) = info.order.iter().position(|x| x == logical) {
                let candidate = (info.clone(), i);
                if key.ends_with("_Int") || key == "Int" {
                    return Some(candidate);
                }
                if first.is_none() {
                    first = Some(candidate);
                }
            }
        }
        first
    }
    pub fn is_structural_measure(&self, name: &str) -> bool {
        let n = logical_name(name);
        self.datatypes
            .values()
            .any(|dt| dt.measures.contains_key(n))
    }
    pub fn distinct(&self, values: &[(Carrier, Dynamic)]) -> Result<Bool> {
        if values.len() < 2 {
            return Ok(Bool::from_bool(true));
        }
        if !values.iter().all(|(c, _)| c == &values[0].0) {
            return Err("constructor distinctness sort mismatch".into());
        }
        let refs = values.iter().map(|(_, a)| a).collect::<Vec<_>>();
        Ok(Dynamic::distinct(&refs))
    }
}
