//! Native inductive declaration expansion and refinement-parameter inference.
//! The registry here is metadata, not an SMT proof or an executable native
//! constructor. Structural cardinality is recorded only for source-matching
//! constructor equations, never guessed from a measure's spelling.
use crate::{
    ast::{Literal, default_location},
    kind::Kind,
    multiplicity::Multiplicity,
    name::{FreshCounter, Name},
    surface_ast::*,
    surface_equality::{self, Renaming},
    surface_substitute::{self, SubstitutionError},
};
use num_bigint::BigInt;
use std::collections::{BTreeMap, HashMap, HashSet};

#[derive(Clone, Debug, Default, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct ConstructorRegistry {
    pub groups: BTreeMap<String, Vec<String>>,
    pub parameter_counts: BTreeMap<String, usize>,
    pub fields: BTreeMap<String, Vec<String>>,
    pub measures: BTreeMap<String, Vec<String>>,
    pub structural_measures: BTreeMap<String, Vec<String>>,
}
impl ConstructorRegistry {
    pub fn register_constructors(
        &mut self,
        name: &str,
        constructors: Vec<String>,
        count: usize,
        fields: BTreeMap<String, Vec<String>>,
    ) {
        self.groups.insert(name.into(), constructors);
        self.parameter_counts.insert(name.into(), count);
        self.fields.extend(fields);
    }
    pub fn register_measures(
        &mut self,
        name: &str,
        measures: Vec<String>,
        structural: Vec<String>,
    ) {
        self.measures.insert(name.into(), measures);
        self.structural_measures.insert(name.into(), structural);
    }
    pub fn clear(&mut self) {
        *self = Self::default();
    }
    pub fn constructor_order(&self, name: &str) -> Option<&[String]> {
        self.groups.get(name).map(Vec::as_slice)
    }
    pub fn type_param_count(&self, name: &str) -> usize {
        self.parameter_counts.get(name).copied().unwrap_or(0)
    }
    pub fn constructor_fields(&self, name: &str) -> Option<&[String]> {
        self.fields.get(name).map(Vec::as_slice)
    }
    pub fn measures(&self, name: &str) -> &[String] {
        self.measures
            .get(name)
            .map(Vec::as_slice)
            .unwrap_or_default()
    }
    pub fn structural_measures(&self, name: &str) -> &[String] {
        self.structural_measures
            .get(name)
            .map(Vec::as_slice)
            .unwrap_or_default()
    }
    pub fn is_registered_measure(&self, name: &str) -> bool {
        self.measures.values().flatten().any(|n| n == name)
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum InductiveError {
    TypeError(String),
    ValueError(String),
    KeyError(String),
    AssertionError,
}
impl From<SubstitutionError> for InductiveError {
    fn from(e: SubstitutionError) -> Self {
        match e {
            SubstitutionError::AssertionError | SubstitutionError::UnresolvedReplacement => {
                Self::AssertionError
            }
            SubstitutionError::ValueError(msg) => Self::ValueError(msg),
        }
    }
}
type Result<T> = std::result::Result<T, InductiveError>;
fn var(name: Name) -> STerm {
    STerm::var(name, default_location())
}
fn canonical_key(ty: &Name, ctor: &Name) -> String {
    format!("{}_{}", ty.pretty(), ctor.pretty())
}
pub fn canonical_measure_name(ind: &Name, m: &Name) -> Name {
    Name::new(&canonical_key(ind, m), m.id().clone())
}
fn merge_rforalls(dtype: &TypeBinders, local: &TypeBinders) -> TypeBinders {
    let seen: HashSet<_> = dtype.iter().map(|(n, _)| n).collect();
    dtype
        .iter()
        .cloned()
        .chain(local.iter().filter(|(n, _)| !seen.contains(n)).cloned())
        .collect()
}
fn binary<'a>(term: &'a STerm, op: &str) -> Option<(&'a STerm, &'a STerm)> {
    if let STermNode::SApplication { fun, arg: right } = &*term.node
        && let STermNode::SApplication { fun, arg: left } = &*fun.node
        && matches!(&*fun.node,STermNode::SVar{name} if name.pretty()==op)
    {
        Some((left, right))
    } else {
        None
    }
}
fn unary_var<'a>(term: &'a STerm, fn_name: &str) -> Option<&'a Name> {
    if let STermNode::SApplication { fun, arg } = &*term.node
        && matches!(&*fun.node,STermNode::SVar{name} if name.pretty()==fn_name)
        && let STermNode::SVar { name } = &*arg.node
    {
        Some(name)
    } else {
        None
    }
}
type Summands = (BigInt, BTreeMap<String, usize>);
fn summands(term: &STerm, measure: &Name) -> Option<Summands> {
    if let STermNode::SLiteral {
        value: Literal::Int(n),
        ..
    } = &*term.node
    {
        return Some((n.0.clone(), BTreeMap::new()));
    }
    if let Some((l, r)) = binary(term, "+") {
        let (a, mut ac) = summands(l, measure)?;
        let (b, bc) = summands(r, measure)?;
        for (k, v) in bc {
            *ac.entry(k).or_default() += v;
        }
        return Some((a + b, ac));
    }
    let arg = unary_var(term, measure.pretty())?;
    Some((0.into(), BTreeMap::from([(arg.pretty().into(), 1)])))
}
fn has_equation(term: &STerm, binder: &Name, measure: &Name, expected: &Summands) -> bool {
    if let Some((l, r)) = binary(term, "&&") {
        return has_equation(l, binder, measure, expected)
            || has_equation(r, binder, measure, expected);
    }
    if let Some((l, r)) = binary(term, "==") {
        return [(l, r), (r, l)].into_iter().any(|(lhs, rhs)| {
            unary_var(lhs, measure.pretty()) == Some(binder)
                && summands(rhs, measure).as_ref() == Some(expected)
        });
    }
    false
}
pub fn declares_structural_measure(
    measure: &Name,
    constructors: &[Definition],
    fields: &BTreeMap<String, Vec<String>>,
    name: &Name,
) -> Result<bool> {
    for c in constructors {
        let STypeNode::SRefinedType {
            name: binder,
            refinement,
            ..
        } = &*c.ty.node
        else {
            return Ok(false);
        };
        let key = canonical_key(name, &c.name);
        let skeletons = fields
            .get(&key)
            .ok_or_else(|| InductiveError::KeyError(key.clone()))?;
        let mut recursive = BTreeMap::new();
        for ((n, _), skeleton) in c.args.iter().zip(skeletons) {
            if skeleton == name.pretty() {
                *recursive.entry(n.pretty().into()).or_default() += 1;
            }
        }
        let expected = (BigInt::from(u8::from(!c.args.is_empty())), recursive);
        if !has_equation(refinement, binder, measure, &expected) {
            return Ok(false);
        }
    }
    Ok(true)
}
fn canonicalize_measures(t: &SType, ind: &InductiveDecl) -> Result<SType> {
    let mut result = t.clone();
    for m in &ind.measures {
        let canonical = var(canonical_measure_name(&ind.name, &m.name));
        result = surface_substitute::substitute_value_in_type(&result, &canonical, &m.name)?;
    }
    Ok(result)
}
fn eligible(ind: &InductiveDecl, base: &SType) -> bool {
    match &*base.node {
        STypeNode::STypeConstructor { name, .. } => name.pretty() == ind.name.pretty(),
        STypeNode::STypeVar { name } => {
            name.pretty() == ind.name.pretty()
                || ind.args.iter().any(|a| a.pretty() == name.pretty())
        }
        STypeNode::SRefinedType { ty, .. } => eligible(ind, ty),
        _ => false,
    }
}
fn collect(
    ind: &InductiveDecl,
    t: &SType,
    bound: &HashSet<Name>,
    acc: &mut HashMap<Name, SType>,
) -> Result<()> {
    use STypeNode::*;
    match &*t.node {
        SRefinementPolymorphism { name, sort, body } => {
            collect(ind, sort, bound, acc)?;
            let mut inner = bound.clone();
            inner.insert(name.clone());
            collect(ind, body, &inner, acc)?;
        }
        STypePolymorphism { body, .. } => collect(ind, body, bound, acc)?,
        SAbstractionType { var_type, ty, .. } => {
            collect(ind, var_type, bound, acc)?;
            collect(ind, ty, bound, acc)?;
        }
        SRefinedType {
            name: binder,
            ty: base,
            refinement,
        } => {
            collect(ind, base, bound, acc)?;
            if let STermNode::SApplication { fun, arg } = &*refinement.node
                && let STermNode::SVar { name: p } = &*fun.node
                && matches!(&*arg.node,STermNode::SVar{name:b} if b==binder)
                && *p.id() == (-1).into()
                && !bound.contains(p)
                && eligible(ind, base)
            {
                let pred_ty = SType::abstraction(
                    Name::unresolved("_"),
                    base.clone(),
                    SType::builtin("Bool"),
                    Multiplicity::Omega,
                );
                if let Some(old) = acc.get(p) {
                    if !surface_equality::type_equality(old, &pred_ty, &Renaming::new()) {
                        return Err(InductiveError::TypeError(format!(
                            "Inconsistent sorts for inferred datatype refinement {} on {}: {old} vs {pred_ty}",
                            p.pretty(),
                            ind.name.pretty()
                        )));
                    }
                } else {
                    acc.insert(p.clone(), pred_ty);
                }
            }
        }
        STypeConstructor { args, .. } => {
            for a in args {
                collect(ind, a, bound, acc)?;
            }
        }
        STypeVar { .. } => (),
    }
    Ok(())
}
pub fn infer_inductive_rforall_decls(p: &Program) -> Result<Program> {
    let mut inferred = Vec::new();
    for ind in &p.inductive_decls {
        if !ind.rforalls.is_empty() {
            inferred.push(ind.clone());
            continue;
        }
        let mut acc = HashMap::new();
        for d in ind
            .constructors
            .iter()
            .chain(&ind.measures)
            .chain(&p.definitions)
        {
            for (_, t) in &d.args {
                collect(ind, t, &HashSet::new(), &mut acc)?;
            }
            collect(ind, &d.ty, &HashSet::new(), &mut acc)?;
        }
        let mut rforalls: TypeBinders = acc.into_iter().collect();
        rforalls.sort_by(|(a, _), (b, _)| a.pretty().cmp(b.pretty()).then(a.id().cmp(b.id())));
        inferred.push(InductiveDecl {
            rforalls,
            ..ind.clone()
        });
    }
    Ok(Program {
        inductive_decls: inferred,
        ..p.clone()
    })
}
fn field_skeleton(t: &SType, parameters: &[Name], self_name: &str) -> String {
    match &*t.node {
        STypeNode::SRefinedType { ty, .. } => field_skeleton(ty, parameters, self_name),
        STypeNode::STypeVar { name } => {
            if name.pretty() == self_name {
                return self_name.into();
            }
            if let Some(i) = parameters.iter().position(|n| n.pretty() == name.pretty()) {
                format!("#{i}")
            } else {
                name.pretty().into()
            }
        }
        STypeNode::STypeConstructor { name, .. } => name.pretty().into(),
        _ => "Int".into(),
    }
}
fn native_expr(body: String) -> STerm {
    STerm::app(
        var(Name::new("native", 0)),
        STerm::literal(Literal::String(body), "String", default_location()),
        default_location(),
    )
}
fn curry(args: &TypeBinders, mut ret: SType, mults: &[Multiplicity]) -> SType {
    for (i, (n, t)) in args.iter().enumerate().rev() {
        ret = SType::abstraction(
            n.clone(),
            t.clone(),
            ret,
            mults.get(i).copied().unwrap_or(Multiplicity::Omega),
        );
    }
    ret
}
fn outer_result(t: &SType) -> &SType {
    if let STypeNode::SRefinedType { ty, .. } = &*t.node {
        ty
    } else {
        t
    }
}
pub fn expand_inductive_decls(
    p: &Program,
    registry: &mut ConstructorRegistry,
    fresh: &mut FreshCounter,
) -> Result<Program> {
    let mut types = p.type_decls.clone();
    let mut defs = Vec::new();
    let uninterpreted = var(Name::new("uninterpreted", 0));
    for ind in &p.inductive_decls {
        let name = &ind.name;
        types.push(TypeDecl {
            name: name.clone(),
            args: ind.args.clone(),
            rforalls: ind.rforalls.clone(),
            loc: default_location(),
            linear: false,
            arg_kinds: ind.arg_kinds.clone(),
            is_typeclass: ind.is_typeclass,
        });
        let kinds: HashMap<_, _> = ind
            .args
            .iter()
            .cloned()
            .zip(if ind.arg_kinds.is_empty() {
                vec![Kind::Base; ind.args.len()]
            } else {
                ind.arg_kinds.clone()
            })
            .collect();
        let kind_for = |a: &Name| {
            kinds
                .get(a)
                .cloned()
                .ok_or_else(|| InductiveError::KeyError(a.to_string()))
        };
        let parameters = || {
            ind.args
                .iter()
                .map(|a| Ok((a.clone(), kind_for(a)?)))
                .collect::<Result<KindBinders>>()
        };
        let canonical_args = |args: &TypeBinders| {
            args.iter()
                .map(|(n, t)| Ok((n.clone(), canonicalize_measures(t, ind)?)))
                .collect::<Result<TypeBinders>>()
        };
        for m in &ind.measures {
            let args = canonical_args(&m.args)?;
            let ty = canonicalize_measures(&m.ty, ind)?;
            let mut d = Definition::new(
                canonical_measure_name(name, &m.name),
                ty,
                uninterpreted.clone(),
                m.loc.clone(),
            );
            d.foralls = m.foralls.clone();
            d.args = args;
            d.decorators = m.decorators.clone();
            d.rforalls = merge_rforalls(&ind.rforalls, &m.rforalls);
            d.decreasing_by = m.decreasing_by.clone();
            defs.push(d);
        }
        let fields: BTreeMap<_, _> = ind
            .constructors
            .iter()
            .map(|c| {
                (
                    canonical_key(name, &c.name),
                    c.args
                        .iter()
                        .map(|(_, t)| field_skeleton(t, &ind.args, name.pretty()))
                        .collect(),
                )
            })
            .collect();
        registry.register_constructors(
            name.pretty(),
            ind.constructors
                .iter()
                .map(|c| canonical_key(name, &c.name))
                .collect(),
            ind.args.len(),
            fields.clone(),
        );
        if !ind.measures.is_empty() {
            let mut structural = Vec::new();
            for m in &ind.measures {
                if declares_structural_measure(&m.name, &ind.constructors, &fields, name)? {
                    structural.push(canonical_key(name, &m.name));
                }
            }
            registry.register_measures(
                name.pretty(),
                ind.measures
                    .iter()
                    .map(|m| canonical_key(name, &m.name))
                    .collect(),
                structural,
            );
        }
        for c in &ind.constructors {
            let tuple = native_expr(format!(
                "('{}', {})",
                canonical_key(name, &c.name),
                c.args
                    .iter()
                    .map(|(n, _)| n.pretty())
                    .collect::<Vec<_>>()
                    .join(", ")
            ));
            let args = canonical_args(&c.args)?;
            let ty = canonicalize_measures(&c.ty, ind)?;
            let mut d = Definition::new(
                Name::new(&canonical_key(name, &c.name), c.name.id().clone()),
                ty,
                tuple,
                c.loc.clone(),
            );
            d.foralls = ind
                .args
                .iter()
                .filter(|a| !c.foralls.iter().any(|(n, _)| n == *a))
                .map(|a| Ok((a.clone(), kind_for(a)?)))
                .collect::<Result<_>>()?;
            d.foralls.extend(c.foralls.iter().cloned());
            d.args = args;
            d.decorators = c.decorators.clone();
            d.rforalls = merge_rforalls(&ind.rforalls, &c.rforalls);
            d.decreasing_by = c.decreasing_by.clone();
            d.instance_flags = c.instance_flags.clone();
            defs.push(d);
            let this_type = SType::constructor(
                name.clone(),
                ind.args.iter().cloned().map(SType::var).collect(),
            );
            let foralls = parameters()?;
            for (field, ty) in &c.args {
                let projection = Name::new(
                    &format!("{}_{}_{}", name.pretty(), c.name.pretty(), field.pretty()),
                    fresh.fresh(),
                );
                let this = Name::new("this", fresh.fresh());
                let mut d =
                    Definition::new(projection, ty.clone(), uninterpreted.clone(), c.loc.clone());
                d.foralls = foralls.clone();
                d.args = vec![(this, this_type.clone())];
                defs.push(d);
            }
        }
        let mut rec_expr = "(_ for _ in ()).throw(Exception('Invalid constructor'))".to_owned();
        for c in ind.constructors.iter().rev() {
            let body = format!(
                "case_{}{}",
                c.name.pretty(),
                (1..=c.args.len())
                    .map(|i| format!("(this[{i}])"))
                    .collect::<String>()
            );
            rec_expr = format!(
                "({body} if this[0] == '{}' else {rec_expr})",
                canonical_key(name, &c.name)
            );
        }
        let return_name = Name::unresolved("ret");
        let return_type = SType::var(return_name.clone());
        let mut foralls = parameters()?;
        foralls.push((return_name, Kind::Base));
        let indexed=ind.constructors.iter().any(|c|matches!(&*outer_result(&c.ty).node,STypeNode::STypeConstructor{refinements,..} if !refinements.is_empty()));
        let expected: Vec<_> = if indexed {
            ind.rforalls.iter().map(|(n, _)| var(n.clone())).collect()
        } else {
            vec![]
        };
        if indexed {
            for c in &ind.constructors {
                if !matches!(&*outer_result(&c.ty).node,STypeNode::STypeConstructor{refinements,..} if refinements.len()==expected.len() && refinements.iter().zip(&expected).all(|(p,q)|surface_equality::term_equality(p,q,&Renaming::new())))
                {
                    return Err(InductiveError::ValueError("Constructor results must retain the datatype's declared predicate parameters in order".into()));
                }
            }
        }
        let target = SType::synthetic(STypeNode::STypeConstructor {
            name: name.clone(),
            args: ind.args.iter().cloned().map(SType::var).collect(),
            refinements: expected,
        });
        let mut rec = Definition::new(
            Name::unresolved(&format!("{}_rec", name.pretty())),
            return_type.clone(),
            native_expr(rec_expr),
            ind.loc.clone(),
        );
        rec.foralls = foralls;
        rec.args = std::iter::once((Name::unresolved("this"), target))
            .chain(ind.constructors.iter().map(|c| {
                (
                    Name::unresolved(&format!("case_{}", c.name.pretty())),
                    curry(&c.args, return_type.clone(), &c.arg_multiplicities),
                )
            }))
            .collect();
        rec.rforalls = ind.rforalls.clone();
        defs.push(rec);
    }
    defs.extend(p.definitions.iter().cloned());
    Ok(Program {
        type_decls: types,
        inductive_decls: vec![],
        definitions: defs,
        ..p.clone()
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        surface_bind::{Renamings, bind_expanded_program},
        surface_transform::parse_program,
    };
    #[test]
    fn only_actual_constructor_equations_certify_structural_size_metadata() {
        let mut fresh = FreshCounter::default();
        let p=parse_program("inductive Nat |zero:{x:Nat|size x = 0} |succ(n:Nat):{x:Nat|size x = size n + 1} + size(n:Nat):Int\ninductive Tree |leaf:{x:Tree|size x=1} |node(l:Tree)(r:Tree):{x:Tree|size x = size l + size r + 1} + size(t:Tree):Int","test.ae",&mut fresh).unwrap();
        let p = bind_expanded_program(&p, &Renamings::default(), &mut fresh).unwrap();
        let mut registry = ConstructorRegistry::default();
        let expanded = expand_inductive_decls(&p, &mut registry, &mut fresh).unwrap();
        assert_eq!(registry.structural_measures("Nat"), ["Nat_size"]);
        assert!(registry.structural_measures("Tree").is_empty());
        assert_eq!(registry.measures("Tree"), ["Tree_size"]);
        assert_eq!(
            registry.constructor_fields("Tree_node"),
            Some(["Tree".to_owned(), "Tree".to_owned()].as_slice())
        );
        let body = expanded
            .definitions
            .iter()
            .find(|d| d.name.pretty() == "Nat_succ")
            .unwrap();
        assert!(body.ty.to_string().contains("Nat_size"));
        assert!(!body.ty.to_string().contains("Tree_size"));
    }
    #[test]
    fn real_bound_predicates_never_become_abstract_parameters() {
        let mut fresh = FreshCounter::default();
        let src = "inductive Box | mk:Box\ndef p(x:Box):Bool:=true; def use(x:{v:Box|p v}):Int:=0;";
        let p = parse_program(src, "test.ae", &mut fresh).unwrap();
        let p = bind_expanded_program(&p, &Renamings::default(), &mut fresh).unwrap();
        assert!(
            infer_inductive_rforall_decls(&p).unwrap().inductive_decls[0]
                .rforalls
                .is_empty()
        );
    }
    #[test]
    fn indexed_constructor_rejects_replaced_predicate() {
        let mut fresh = FreshCounter::default();
        let p = parse_program(
            "inductive Box forall <p:Int -> Bool> | mk(x:Int):Box{|q|}",
            "test.ae",
            &mut fresh,
        )
        .unwrap();
        assert!(matches!(
            expand_inductive_decls(&p, &mut ConstructorRegistry::default(), &mut fresh),
            Err(InductiveError::ValueError(_))
        ));
    }
}
