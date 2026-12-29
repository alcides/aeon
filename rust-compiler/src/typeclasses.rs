//! Compilation-local typeclass metadata, dictionary generation and overlap checks.
use crate::{
    ast::{Literal, default_location},
    kind::Kind,
    location::Location,
    multiplicity::Multiplicity,
    name::{FreshCounter, Name},
    surface_analysis::get_type_vars,
    surface_ast::*,
};
use std::collections::{BTreeMap, HashMap, HashSet};

#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct ClassInfo {
    pub parameters: KindBinders,
    pub supers: TypeBinders,
}
#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct InstanceInfo {
    pub dict_name: Name,
    pub foralls: Vec<Name>,
    pub num_constraints: usize,
    pub type_args: Vec<SType>,
    pub constraints: Vec<SType>,
}
#[derive(Clone, Debug, Default, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct Registry {
    pub classes: BTreeMap<String, ClassInfo>,
    pub instances: BTreeMap<String, Vec<InstanceInfo>>,
}
#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize)]
pub struct TypeClassError {
    pub message: String,
    pub loc: Location,
}
impl TypeClassError {
    fn new(message: impl Into<String>, loc: Option<&Location>) -> Self {
        Self {
            message: message.into(),
            loc: loc.cloned().unwrap_or_else(|| Location::Synthesized {
                reason: "typeclass".into(),
            }),
        }
    }
}
type Result<T> = std::result::Result<T, TypeClassError>;

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum Shape {
    Variable(u8, Name),
    Type(String, Vec<Shape>),
    Rigid(String),
}
fn shape(t: &SType, vars: &HashSet<Name>, scope: u8) -> Shape {
    use STypeNode::*;
    let head = |n: &Name| {
        if vars.contains(n) {
            Shape::Variable(scope, n.clone())
        } else {
            Shape::Type(n.pretty().into(), vec![])
        }
    };
    match &*t.node {
        SRefinedType { ty, .. } => shape(ty, vars, scope),
        STypeVar { name } => head(name),
        STypeConstructor { name, args, .. } => args.iter().fold(head(name), |acc, arg| {
            Shape::Type("apply".into(), vec![acc, shape(arg, vars, scope)])
        }),
        SAbstractionType { var_type, ty, .. } => Shape::Type(
            "->".into(),
            vec![shape(var_type, vars, scope), shape(ty, vars, scope)],
        ),
        _ => Shape::Rigid(t.to_string()),
    }
}
fn resolve<'a>(mut t: &'a Shape, subst: &'a HashMap<Shape, Shape>) -> &'a Shape {
    while let Some(v) = subst.get(t) {
        t = v;
    }
    t
}
fn occurs(v: &Shape, t: &Shape, subst: &HashMap<Shape, Shape>) -> bool {
    let t = resolve(t, subst);
    v == t || matches!(t,Shape::Type(_,children) if children.iter().any(|t|occurs(v,t,subst)))
}
fn unify(a: &Shape, b: &Shape, subst: &mut HashMap<Shape, Shape>) -> bool {
    let a = resolve(a, subst).clone();
    let b = resolve(b, subst).clone();
    if a == b {
        return true;
    }
    match (&a, &b) {
        (Shape::Variable(..), _) => {
            if occurs(&a, &b, subst) {
                false
            } else {
                subst.insert(a, b);
                true
            }
        }
        (_, Shape::Variable(..)) => unify(&b, &a, subst),
        (Shape::Type(a, aa), Shape::Type(b, bb)) if a == b && aa.len() == bb.len() => {
            aa.iter().zip(bb).all(|(a, b)| unify(a, b, subst))
        }
        _ => false,
    }
}
pub fn overlap(left: &InstanceInfo, right: &InstanceInfo) -> bool {
    let lvars = left.foralls.iter().cloned().collect();
    let rvars = right.foralls.iter().cloned().collect();
    let mut subst = HashMap::new();
    left.type_args.len() == right.type_args.len()
        && left
            .type_args
            .iter()
            .zip(&right.type_args)
            .all(|(a, b)| unify(&shape(a, &lvars, 0), &shape(b, &rvars, 1), &mut subst))
}
impl Registry {
    pub fn clear(&mut self) {
        self.classes.clear();
        self.instances.clear();
    }
    pub fn register_class(&mut self, name: &str, info: ClassInfo) -> Result<()> {
        if self.classes.contains_key(name) {
            return Err(TypeClassError::new(
                format!("Duplicate class '{name}'"),
                None,
            ));
        }
        self.classes.insert(name.into(), info);
        Ok(())
    }
    pub fn register_instance(&mut self, name: &str, info: InstanceInfo) -> Result<()> {
        let instances = self.instances.entry(name.into()).or_default();
        for other in instances.iter() {
            if overlap(other, &info) {
                return Err(TypeClassError::new(
                    format!(
                        "Overlapping instances for '{name}': '{}' and '{}'",
                        other.dict_name.pretty(),
                        info.dict_name.pretty()
                    ),
                    None,
                ));
            }
        }
        instances.push(info);
        Ok(())
    }
    pub fn qualify_providers(&mut self, names: &HashMap<String, Name>) {
        for info in self.instances.values_mut().flatten() {
            if let Some(n) = names.get(info.dict_name.pretty()) {
                info.dict_name = n.clone();
            }
        }
        for info in self.classes.values_mut() {
            for (n, _) in &mut info.supers {
                if let Some(alias) = names.get(n.pretty()) {
                    *n = alias.clone();
                }
            }
        }
    }
    pub fn infer_type_variable_kinds<'a>(
        &self,
        types: impl IntoIterator<Item = &'a SType>,
    ) -> HashMap<Name, Kind> {
        fn visit(reg: &Registry, ty: &SType, inferred: &mut HashMap<Name, Kind>) {
            use STypeNode::*;
            match &*ty.node {
                STypeConstructor { name, args, .. } => {
                    if let Some(cls) = reg.classes.get(name.pretty()) {
                        for ((_, k), a) in cls.parameters.iter().zip(args) {
                            if let STypeVar { name } = &*a.node {
                                inferred.insert(name.clone(), k.clone());
                            }
                        }
                    } else if name.pretty().chars().next().is_some_and(char::is_lowercase) {
                        inferred.entry(name.clone()).or_insert_with(|| {
                            Kind::constructor_kind((0..args.len()).map(|_| Kind::Base))
                        });
                    }
                    for a in args {
                        visit(reg, a, inferred);
                    }
                }
                SAbstractionType { var_type, ty, .. } => {
                    visit(reg, var_type, inferred);
                    visit(reg, ty, inferred);
                }
                SRefinedType { ty, .. } | STypePolymorphism { body: ty, .. } => {
                    visit(reg, ty, inferred)
                }
                _ => (),
            }
        }
        let mut inferred = HashMap::new();
        for t in types {
            visit(self, t, &mut inferred);
        }
        inferred
    }
}
fn mangle(t: &SType) -> String {
    match &*t.node {
        STypeNode::STypeVar { name } => name.pretty().into(),
        STypeNode::STypeConstructor { name, args, .. } if args.is_empty() => name.pretty().into(),
        STypeNode::STypeConstructor { name, args, .. } => format!(
            "{}_{}",
            name.pretty(),
            args.iter().map(mangle).collect::<Vec<_>>().join("_")
        ),
        _ => "t".into(),
    }
}
fn concretize_head(t: &SType, bound: &HashSet<String>) -> SType {
    use STypeNode::*;
    match &*t.node {
        STypeVar { name }
            if !bound.contains(name.pretty())
                && name.pretty().chars().next().is_some_and(char::is_uppercase) =>
        {
            SType::constructor(name.clone(), vec![])
        }
        STypeConstructor {
            name,
            args,
            refinements,
        } => SType::new(
            STypeConstructor {
                name: name.clone(),
                args: args.iter().map(|a| concretize_head(a, bound)).collect(),
                refinements: refinements.clone(),
            },
            t.loc.clone(),
        ),
        _ => t.clone(),
    }
}
fn order_classes(program: &Program) -> Result<Vec<&ClassDecl>> {
    fn visit<'a>(
        cls: &'a ClassDecl,
        classes: &HashMap<&str, &'a ClassDecl>,
        visiting: &mut HashSet<String>,
        visited: &mut HashSet<String>,
        ordered: &mut Vec<&'a ClassDecl>,
    ) -> Result<()> {
        let n = cls.name.pretty();
        if visiting.contains(n) {
            return Err(TypeClassError::new(
                format!("Superclass cycle involving '{n}'"),
                Some(&cls.loc),
            ));
        }
        if visited.contains(n) {
            return Ok(());
        }
        visiting.insert(n.into());
        for parent in &cls.supers {
            let STypeNode::STypeConstructor { name, args, .. } = &*parent.node else {
                return Err(TypeClassError::new(
                    format!("Unknown superclass '{parent}'"),
                    Some(&cls.loc),
                ));
            };
            let Some(target) = classes.get(name.pretty()) else {
                return Err(TypeClassError::new(
                    format!("Unknown superclass '{parent}'"),
                    Some(&cls.loc),
                ));
            };
            if args.len() != target.type_params.len() {
                return Err(TypeClassError::new(
                    format!(
                        "Wrong number of arguments for superclass '{}'",
                        target.name.pretty()
                    ),
                    Some(&cls.loc),
                ));
            }
            visit(target, classes, visiting, visited, ordered)?;
        }
        visiting.remove(n);
        visited.insert(n.into());
        ordered.push(cls);
        Ok(())
    }
    let classes: HashMap<_, _> = program
        .class_decls
        .iter()
        .map(|c| (c.name.pretty(), c))
        .collect();
    if classes.len() != program.class_decls.len() {
        return Err(TypeClassError::new("Duplicate class declaration", None));
    }
    let mut visiting = HashSet::new();
    let mut visited = HashSet::new();
    let mut ordered = Vec::new();
    for cls in &program.class_decls {
        visit(cls, &classes, &mut visiting, &mut visited, &mut ordered)?;
    }
    Ok(ordered)
}
fn curry(binders: impl DoubleEndedIterator<Item = Name>, body: STerm) -> STerm {
    binders.rev().fold(body, |body, var_name| {
        STerm::synthetic(STermNode::SAbstraction { var_name, body })
    })
}
fn native_projection(dict: &Name, id: i32, index: usize, params: &[(Name, SType)]) -> STerm {
    let call = format!(
        "{}[{}]{}",
        dict.pretty(),
        index + 1,
        params
            .iter()
            .map(|(n, _)| format!("({})", n.pretty()))
            .collect::<String>()
    );
    STerm::app(
        STerm::var(Name::new("native", id), default_location()),
        STerm::literal(Literal::String(call), "String", default_location()),
        default_location(),
    )
}
/// Equivalent to source expand_typeclasses. Registry is explicit and cleared
/// for every expansion, including a program containing no classes. The
/// declarations themselves remain in the returned program (as in Python).
pub fn expand_typeclasses(
    p: &Program,
    registry: &mut Registry,
    fresh: &mut FreshCounter,
) -> Result<Program> {
    registry.clear();
    if p.class_decls.is_empty() && p.instance_decls.is_empty() {
        return Ok(p.clone());
    }
    let ordered = order_classes(p)?;
    let classes: HashMap<_, _> = ordered.iter().map(|c| (c.name.pretty(), *c)).collect();
    let mut inductives = p.inductive_decls.clone();
    let mut defs = Vec::new();
    for cls in &ordered {
        let cname = &cls.name;
        if cls
            .methods
            .iter()
            .map(|m| m.name.pretty())
            .collect::<HashSet<_>>()
            .len()
            != cls.methods.len()
        {
            return Err(TypeClassError::new(
                format!("Duplicate method in class '{}'", cname.pretty()),
                Some(&cls.loc),
            ));
        }
        let super_fields: TypeBinders = cls
            .supers
            .iter()
            .enumerate()
            .map(|(i, t)| {
                (
                    Name::unresolved(&format!("__super_{}_{i}", cname.pretty())),
                    t.clone(),
                )
            })
            .collect();
        registry.register_class(
            cname.pretty(),
            ClassInfo {
                parameters: cls.type_params.clone(),
                supers: super_fields.clone(),
            },
        )?;
        let type_names: Vec<_> = cls.type_params.iter().map(|(n, _)| n.clone()).collect();
        let ret_type = SType::constructor(
            cname.clone(),
            type_names.iter().cloned().map(SType::var).collect(),
        );
        let mut cons = Definition::new(
            Name::unresolved("mk"),
            ret_type.clone(),
            STerm::literal(Literal::Unit, "Unit", default_location()),
            cls.loc.clone(),
        );
        cons.foralls = cls.type_params.clone();
        cons.args = super_fields
            .iter()
            .cloned()
            .chain(cls.methods.iter().map(|m| (m.name.clone(), m.ty.clone())))
            .collect();
        cons.instance_flags = (0..super_fields.len())
            .map(|_| true)
            .chain((0..cls.methods.len()).map(|_| false))
            .collect();
        inductives.push(InductiveDecl {
            name: cname.clone(),
            args: type_names,
            rforalls: vec![],
            constructors: vec![cons],
            measures: vec![],
            loc: cls.loc.clone(),
            arg_kinds: cls.type_params.iter().map(|(_, k)| k.clone()).collect(),
            is_typeclass: true,
        });
        for (i, (projection, ty)) in super_fields.iter().enumerate() {
            let dictionary = Name::unresolved(&format!("_super_dict{}", fresh.fresh()));
            let mut def = Definition::new(
                projection.clone(),
                ty.clone(),
                native_projection(&dictionary, -1, i, &[]),
                cls.loc.clone(),
            );
            def.foralls = cls.type_params.clone();
            def.args = vec![(dictionary, ret_type.clone())];
            defs.push(def);
        }
        for (i, m) in cls.methods.iter().enumerate() {
            let dict_name = Name::unresolved(&format!("_d{}", fresh.fresh()));
            let mut foralls = cls.type_params.clone();
            let mut ret = &m.ty;
            while let STypeNode::STypePolymorphism { name, kind, body } = &*ret.node {
                foralls.push((name.clone(), kind.clone()));
                ret = body;
            }
            let mut peeled = vec![];
            let mut quantities = vec![Multiplicity::Omega];
            while let STypeNode::SAbstractionType {
                var_name,
                var_type,
                ty,
                multiplicity,
                ..
            } = &*ret.node
            {
                peeled.push((var_name.clone(), var_type.clone()));
                quantities.push(*multiplicity);
                ret = ty;
            }
            let body = native_projection(&dict_name, 0, i + super_fields.len(), &peeled);
            let mut def = Definition::new(m.name.clone(), ret.clone(), body, m.loc.clone());
            def.foralls = foralls;
            def.instance_flags = std::iter::once(true)
                .chain(peeled.iter().map(|_| false))
                .collect();
            def.args = std::iter::once((dict_name, ret_type.clone()))
                .chain(peeled)
                .collect();
            def.arg_multiplicities = quantities;
            defs.push(def);
        }
    }
    let class_order: HashMap<_, _> = ordered
        .iter()
        .enumerate()
        .map(|(i, c)| (c.name.pretty(), i + 1))
        .collect();
    let mut instances: Vec<_> = p.instance_decls.iter().collect();
    instances.sort_by_key(|i| class_order.get(i.class_name.pretty()).copied().unwrap_or(0));
    let mut instance_names = HashSet::new();
    for (index, inst) in instances.into_iter().enumerate() {
        let name = inst.class_name.pretty();
        let Some(cls) = classes.get(name) else {
            return Err(TypeClassError::new(
                format!("Instance for unknown class '{name}'"),
                None,
            ));
        };
        let constraint_vars: HashSet<_> = inst
            .constraints
            .iter()
            .flat_map(get_type_vars)
            .filter_map(|v| match &*v.node {
                STypeNode::STypeVar { name } => Some(name.pretty().to_owned()),
                _ => None,
            })
            .collect();
        let args: Vec<_> = inst
            .type_args
            .iter()
            .map(|a| concretize_head(a, &constraint_vars))
            .collect();
        if args.len() != cls.type_params.len() {
            return Err(TypeClassError::new(
                format!("Wrong number of arguments for instance '{name}'"),
                Some(&inst.loc),
            ));
        }
        let provided: HashMap<_, _> = inst.methods.iter().map(|m| (m.name.pretty(), m)).collect();
        if provided.len() != inst.methods.len() {
            return Err(TypeClassError::new(
                format!("Duplicate instance method in '{name}'"),
                Some(&inst.loc),
            ));
        }
        let mut extra: Vec<_> = provided
            .keys()
            .filter(|n| !cls.methods.iter().any(|m| m.name.pretty() == **n))
            .copied()
            .collect();
        extra.sort_unstable();
        if !extra.is_empty() {
            return Err(TypeClassError::new(
                format!("Unknown methods in '{name}': {}", extra.join(", ")),
                Some(&inst.loc),
            ));
        }
        let mut impls = Vec::new();
        for m in &cls.methods {
            let implementation = if let Some(im) = provided.get(m.name.pretty()) {
                curry(im.args.iter().map(|(n, _)| n.clone()), im.body.clone())
            } else if let Some(body) = &m.default {
                body.clone()
            } else {
                return Err(TypeClassError::new(
                    format!(
                        "Instance of '{name}' is missing method '{}'",
                        m.name.pretty()
                    ),
                    None,
                ));
            };
            let mut params = vec![];
            let mut ty = &m.ty;
            while let STypeNode::STypePolymorphism { name, kind, body } = &*ty.node {
                params.push((name.clone(), kind.clone()));
                ty = body;
            }
            impls.push(
                params
                    .into_iter()
                    .rev()
                    .fold(implementation, |body, (name, kind)| {
                        STerm::synthetic(STermNode::STypeAbstraction { name, kind, body })
                    }),
            );
        }
        let mut body = STerm::qualified(name, "mk", default_location());
        for ta in &args {
            body = STerm::synthetic(STermNode::STypeApplication {
                body,
                ty: ta.clone(),
            });
        }
        for imp in impls {
            body = STerm::app(body, imp, default_location());
        }
        let dict_type = SType::constructor(inst.class_name.clone(), args.clone());
        let mut tyvars: Vec<SType> = vec![];
        for v in args.iter().chain(&inst.constraints).flat_map(get_type_vars) {
            if !tyvars.iter().any(|old| old.source_eq(&v)) {
                tyvars.push(v);
            }
        }
        let inferred = registry
            .infer_type_variable_kinds(std::iter::once(&dict_type).chain(&inst.constraints));
        let mut vars: Vec<_> = tyvars
            .iter()
            .filter_map(|v| match &*v.node {
                STypeNode::STypeVar { name } => Some(name.clone()),
                _ => None,
            })
            .collect();
        vars.sort_by(|a, b| a.pretty().cmp(b.pretty()));
        let foralls = vars
            .iter()
            .map(|n| (n.clone(), inferred.get(n).cloned().unwrap_or(Kind::Base)))
            .collect();
        let constraints: TypeBinders = inst
            .constraints
            .iter()
            .map(|c| (Name::unresolved(&format!("_c{}", fresh.fresh())), c.clone()))
            .collect();
        let dict_name = inst.name.clone().unwrap_or_else(|| {
            Name::unresolved(&format!(
                "__inst_{name}_{}_{index}",
                args.iter().map(mangle).collect::<Vec<_>>().join("_")
            ))
        });
        if !instance_names.insert(dict_name.pretty().to_owned()) {
            return Err(TypeClassError::new(
                format!("Duplicate instance name '{}'", dict_name.pretty()),
                Some(&inst.loc),
            ));
        }
        let mut def = Definition::new(dict_name.clone(), dict_type, body, inst.loc.clone());
        def.foralls = foralls;
        def.instance_flags = vec![true; constraints.len()];
        def.args = constraints;
        defs.push(def);
        registry.register_instance(
            name,
            InstanceInfo {
                dict_name,
                foralls: vars,
                num_constraints: inst.constraints.len(),
                type_args: args,
                constraints: inst.constraints.clone(),
            },
        )?;
    }
    defs.extend(p.definitions.iter().cloned());
    Ok(Program {
        inductive_decls: inductives,
        definitions: defs,
        ..p.clone()
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::surface_transform::parse_program;

    fn info(dict: &str, vars: Vec<Name>, args: Vec<SType>) -> InstanceInfo {
        InstanceInfo {
            dict_name: Name::unresolved(dict),
            foralls: vars,
            num_constraints: 0,
            type_args: args,
            constraints: vec![],
        }
    }

    #[test]
    fn overlap_uses_all_arguments_and_repeated_variables() {
        let a = Name::unresolved("a");
        let u = SType::var(a.clone());
        let left = info("generic", vec![a], vec![u.clone(), u]);
        let int = SType::builtin("Int");
        let boolean = SType::builtin("Bool");
        assert!(overlap(
            &left,
            &info("same", vec![], vec![int.clone(), int.clone()])
        ));
        assert!(!overlap(
            &left,
            &info("different", vec![], vec![int, boolean])
        ));
    }
    #[test]
    fn overlap_has_occurs_check_and_distinct_variable_scopes() {
        let a = Name::unresolved("a");
        let v = SType::var(a.clone());
        let list = SType::constructor(Name::unresolved("List"), vec![v.clone()]);
        assert!(!overlap(
            &info("left", vec![a.clone()], vec![v.clone(), list.clone()]),
            &info("right", vec![a.clone()], vec![list, v.clone()])
        ));
        assert!(overlap(
            &info("left", vec![a.clone()], vec![v.clone()]),
            &info(
                "right",
                vec![a],
                vec![SType::constructor(Name::unresolved("List"), vec![v])]
            )
        ));
    }
    #[test]
    fn superclass_order_projection_quantities_and_registry_reset() {
        let mut fresh = FreshCounter::default();
        let p=parse_program("class Ord (a:B) extends Eq a where lt:(borrow x:a)->(1 y:a)->Bool; class Eq (a:B) where eq:(x:a)->(y:a)->Bool; instance : Eq Int where eq x y := true; instance : Ord Int where lt x y := false;","test.ae",&mut fresh).unwrap();
        let mut registry = Registry::default();
        let out = expand_typeclasses(&p, &mut registry, &mut fresh).unwrap();
        assert_eq!(
            out.inductive_decls
                .iter()
                .map(|d| d.name.pretty())
                .collect::<Vec<_>>(),
            ["Eq", "Ord"]
        );
        let lt = out
            .definitions
            .iter()
            .find(|d| d.name.pretty() == "lt")
            .unwrap();
        assert_eq!(
            lt.arg_multiplicities,
            [Multiplicity::Omega, Multiplicity::Borrow, Multiplicity::One]
        );
        assert_eq!(lt.instance_flags, [true, false, false]);
        assert_eq!(registry.instances["Eq"].len(), 1);
        let old = registry.instances["Eq"][0].dict_name.clone();
        let alias = Name::new("QualifiedEq", 99);
        registry.qualify_providers(&HashMap::from([(old.pretty().into(), alias.clone())]));
        assert_eq!(registry.instances["Eq"][0].dict_name, alias);
        let empty = Program::default();
        assert_eq!(
            expand_typeclasses(&empty, &mut registry, &mut fresh).unwrap(),
            empty
        );
        assert!(registry.classes.is_empty() && registry.instances.is_empty());
    }
}
