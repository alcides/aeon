//! Typed semantic surface AST. Unlike the core AST, refinements remain
//! ordinary surface terms, and method/typeclass/induction syntax is retained
//! for elaboration. Structural native identity includes all metadata;
//! source_eq implements the Python dataclass comparison where observable.
use crate::{
    ast::{DecimalInt, Literal, default_location},
    kind::Kind,
    location::Location,
    multiplicity::Multiplicity,
    name::Name,
};
use serde::{Deserialize, Serialize};
use std::sync::Arc;
pub type TypeBinders = Vec<(Name, SType)>;
pub type KindBinders = Vec<(Name, Kind)>;

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SType {
    #[serde(flatten)]
    pub node: Arc<STypeNode>,
    pub loc: Location,
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "tag")]
pub enum STypeNode {
    STypeVar {
        name: Name,
    },
    SRefinedType {
        name: Name,
        #[serde(rename = "type")]
        ty: SType,
        refinement: STerm,
    },
    SAbstractionType {
        var_name: Name,
        var_type: SType,
        #[serde(rename = "type")]
        ty: SType,
        multiplicity: Multiplicity,
        is_instance: bool,
    },
    STypePolymorphism {
        name: Name,
        kind: Kind,
        body: SType,
    },
    SRefinementPolymorphism {
        name: Name,
        sort: SType,
        body: SType,
    },
    STypeConstructor {
        name: Name,
        args: Vec<SType>,
        refinements: Vec<STerm>,
    },
}
impl SType {
    pub fn new(node: STypeNode, loc: Location) -> Self {
        Self {
            node: Arc::new(node),
            loc,
        }
    }
    pub fn synthetic(node: STypeNode) -> Self {
        Self::new(node, default_location())
    }
    pub fn var(name: Name) -> Self {
        Self::synthetic(STypeNode::STypeVar { name })
    }
    pub fn constructor(name: Name, args: Vec<Self>) -> Self {
        Self::synthetic(STypeNode::STypeConstructor {
            name,
            args,
            refinements: vec![],
        })
    }
    pub fn builtin(name: &str) -> Self {
        Self::constructor(Name::new(name, 0), vec![])
    }
    /// Literal ASTs share the source's global primitive type objects until
    /// binding creates a new type node. Explicit parsed annotations do not.
    pub fn literal_builtin(name: &str) -> Self {
        static TYPES: std::sync::OnceLock<std::collections::HashMap<&'static str, SType>> =
            std::sync::OnceLock::new();
        TYPES
            .get_or_init(|| {
                ["Int", "Bool", "Float", "String", "Unit"]
                    .into_iter()
                    .map(|n| (n, Self::builtin(n)))
                    .collect()
            })
            .get(name)
            .cloned()
            .unwrap_or_else(|| Self::builtin(name))
    }
    pub fn refined(name: Name, ty: Self, refinement: STerm) -> Self {
        Self::synthetic(STypeNode::SRefinedType {
            name,
            ty,
            refinement,
        })
    }
    pub fn abstraction(
        var_name: Name,
        var_type: Self,
        ty: Self,
        multiplicity: Multiplicity,
    ) -> Self {
        Self::synthetic(STypeNode::SAbstractionType {
            var_name,
            var_type,
            ty,
            multiplicity,
            is_instance: false,
        })
    }
    pub fn source_eq(&self, other: &Self) -> bool {
        use STypeNode::*;
        if self.loc != other.loc {
            return false;
        }
        match (&*self.node, &*other.node) {
            (STypeVar { name: a }, STypeVar { name: b }) => a == b,
            (
                SRefinedType {
                    name: a,
                    ty: t,
                    refinement: p,
                },
                SRefinedType {
                    name: b,
                    ty: u,
                    refinement: q,
                },
            ) => a == b && t.source_eq(u) && p.source_eq(q),
            (
                SAbstractionType {
                    var_name: a,
                    var_type: t,
                    ty: r,
                    multiplicity: m,
                    is_instance: i,
                },
                SAbstractionType {
                    var_name: b,
                    var_type: u,
                    ty: s,
                    multiplicity: n,
                    is_instance: j,
                },
            ) => a == b && m == n && i == j && t.source_eq(u) && r.source_eq(s),
            (
                STypePolymorphism {
                    name: a,
                    kind: k,
                    body: t,
                },
                STypePolymorphism {
                    name: b,
                    kind: l,
                    body: u,
                },
            ) => a == b && k == l && t.source_eq(u),
            (
                SRefinementPolymorphism {
                    name: a,
                    sort: t,
                    body: r,
                },
                SRefinementPolymorphism {
                    name: b,
                    sort: u,
                    body: s,
                },
            ) => a == b && t.source_eq(u) && r.source_eq(s),
            (
                STypeConstructor {
                    name: a,
                    args: t,
                    refinements: p,
                },
                STypeConstructor {
                    name: b,
                    args: u,
                    refinements: q,
                },
            ) => a == b && same(t, u, Self::source_eq) && same(p, q, STerm::source_eq),
            _ => false,
        }
    }
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct STerm {
    #[serde(flatten)]
    pub node: Arc<STermNode>,
    pub loc: Location,
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "tag")]
pub enum STermNode {
    SLiteral {
        value: Literal,
        #[serde(rename = "type")]
        ty: SType,
    },
    SVar {
        name: Name,
    },
    SQualifiedVar {
        qualifier: String,
        name: Name,
    },
    SAnnotation {
        expr: STerm,
        #[serde(rename = "type")]
        ty: SType,
    },
    SHole {
        name: Name,
    },
    SImplicitRefinementHole {
        name: Name,
    },
    SInstanceHole {
        class_type: SType,
    },
    SBy {
        steps: Vec<String>,
    },
    SInduction {
        scrutinee: Name,
        branches: Vec<SMatchBranch>,
    },
    SApplication {
        fun: STerm,
        arg: STerm,
    },
    SAbstraction {
        var_name: Name,
        body: STerm,
    },
    // The source grammar can produce None for an explicitly empty proof fact
    // list; preserve that invalid value, never convert it into a proof.
    SLet {
        var_name: Name,
        var_value: Option<STerm>,
        body: STerm,
        multiplicity: Multiplicity,
    },
    SRec {
        var_name: Name,
        var_type: SType,
        var_value: STerm,
        body: STerm,
        decreasing_by: Vec<STerm>,
        multiplicity: Multiplicity,
        mutual_group_id: Option<DecimalInt>,
        companions: TypeBinders,
    },
    SIf {
        cond: STerm,
        then: STerm,
        otherwise: STerm,
    },
    SAnonConstructor {
        name: String,
    },
    SMethodSelector {
        method: Name,
    },
    SMatch {
        scrutinee: STerm,
        branches: Vec<SMatchBranch>,
    },
    STypeAbstraction {
        name: Name,
        kind: Kind,
        body: STerm,
    },
    SRefinementAbstraction {
        name: Name,
        sort: SType,
        body: STerm,
    },
    STypeApplication {
        body: STerm,
        #[serde(rename = "type")]
        ty: SType,
    },
    SRefinementApplication {
        body: STerm,
        refinement: STerm,
    },
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SMatchBranch {
    pub constructor: Name,
    pub binders: Vec<Name>,
    pub body: STerm,
    pub qualifier: Option<String>,
    pub loc: Location,
}
impl SMatchBranch {
    fn source_eq(&self, other: &Self) -> bool {
        self.constructor == other.constructor
            && self.binders == other.binders
            && self.qualifier == other.qualifier
            && self.loc == other.loc
            && self.body.source_eq(&other.body)
    }
}
fn same<T>(a: &[T], b: &[T], f: impl Fn(&T, &T) -> bool) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(a, b)| f(a, b))
}
impl STerm {
    pub fn new(node: STermNode, loc: Location) -> Self {
        Self {
            node: Arc::new(node),
            loc,
        }
    }
    pub fn synthetic(node: STermNode) -> Self {
        Self::new(node, default_location())
    }
    pub fn var(name: Name, loc: Location) -> Self {
        Self::new(STermNode::SVar { name }, loc)
    }
    pub fn qualified(qualifier: &str, name: &str, loc: Location) -> Self {
        Self::new(
            STermNode::SQualifiedVar {
                qualifier: qualifier.into(),
                name: Name::unresolved(name),
            },
            loc,
        )
    }
    pub fn literal(value: Literal, kind: &str, loc: Location) -> Self {
        Self::new(
            STermNode::SLiteral {
                value,
                ty: SType::literal_builtin(kind),
            },
            loc,
        )
    }
    pub fn app(fun: Self, arg: Self, loc: Location) -> Self {
        Self::new(STermNode::SApplication { fun, arg }, loc)
    }
    pub fn annotate(expr: Self, ty: SType, loc: Location) -> Self {
        Self::new(STermNode::SAnnotation { expr, ty }, loc)
    }
    pub fn let_(
        var_name: Name,
        var_value: Option<Self>,
        body: Self,
        multiplicity: Multiplicity,
        loc: Location,
    ) -> Self {
        Self::new(
            STermNode::SLet {
                var_name,
                var_value,
                body,
                multiplicity,
            },
            loc,
        )
    }
    pub fn source_eq(&self, other: &Self) -> bool {
        use STermNode::*;
        if Arc::ptr_eq(&self.node, &other.node) && self.loc == other.loc {
            return true;
        }
        let eq = Self::source_eq;
        match (&*self.node, &*other.node) {
            (SLiteral { value: a, ty: t }, SLiteral { value: b, ty: u }) => {
                t.source_eq(u) && crate::surface_equality::literal_equal(a, b)
            }
            (SVar { name: a }, SVar { name: b })
            | (SHole { name: a }, SHole { name: b })
            | (SImplicitRefinementHole { name: a }, SImplicitRefinementHole { name: b }) => a == b,
            (
                SQualifiedVar {
                    qualifier: a,
                    name: x,
                },
                SQualifiedVar {
                    qualifier: b,
                    name: y,
                },
            ) => a == b && x == y && self.loc == other.loc,
            (SAnnotation { expr: a, .. }, SAnnotation { expr: b, .. }) => eq(a, b),
            (SInstanceHole { class_type: a }, SInstanceHole { class_type: b }) => a.source_eq(b),
            (SBy { steps: a }, SBy { steps: b }) => a == b,
            (
                SInduction {
                    scrutinee: a,
                    branches: x,
                },
                SInduction {
                    scrutinee: b,
                    branches: y,
                },
            ) => a == b && same(x, y, SMatchBranch::source_eq),
            (SApplication { fun: a, arg: x }, SApplication { fun: b, arg: y }) => {
                eq(a, b) && eq(x, y)
            }
            (
                SAbstraction {
                    var_name: a,
                    body: x,
                },
                SAbstraction {
                    var_name: b,
                    body: y,
                },
            ) => a == b && eq(x, y),
            (
                SLet {
                    var_name: a,
                    var_value: x,
                    body: p,
                    multiplicity: m,
                },
                SLet {
                    var_name: b,
                    var_value: y,
                    body: q,
                    multiplicity: n,
                },
            ) => {
                a == b
                    && m == n
                    && eq(p, q)
                    && match (x, y) {
                        (None, None) => true,
                        (Some(x), Some(y)) => eq(x, y),
                        _ => false,
                    }
            }
            (
                SRec {
                    var_name: a,
                    var_type: t,
                    var_value: x,
                    body: p,
                    decreasing_by: d,
                    multiplicity: m,
                    mutual_group_id: g,
                    ..
                },
                SRec {
                    var_name: b,
                    var_type: u,
                    var_value: y,
                    body: q,
                    decreasing_by: e,
                    multiplicity: n,
                    mutual_group_id: h,
                    ..
                },
            ) => {
                a == b
                    && m == n
                    && g == h
                    && t.source_eq(u)
                    && eq(x, y)
                    && eq(p, q)
                    && same(d, e, eq)
            }
            (
                SIf {
                    cond: a,
                    then: x,
                    otherwise: p,
                },
                SIf {
                    cond: b,
                    then: y,
                    otherwise: q,
                },
            ) => eq(a, b) && eq(x, y) && eq(p, q),
            (SAnonConstructor { name: a }, SAnonConstructor { name: b }) => a == b,
            (SMethodSelector { method: a }, SMethodSelector { method: b }) => a == b,
            (
                SMatch {
                    scrutinee: a,
                    branches: x,
                },
                SMatch {
                    scrutinee: b,
                    branches: y,
                },
            ) => self.loc == other.loc && eq(a, b) && same(x, y, SMatchBranch::source_eq),
            (
                STypeAbstraction {
                    name: a,
                    kind: k,
                    body: x,
                },
                STypeAbstraction {
                    name: b,
                    kind: l,
                    body: y,
                },
            ) => self.loc == other.loc && a == b && k == l && eq(x, y),
            (
                SRefinementAbstraction {
                    name: a,
                    sort: t,
                    body: x,
                },
                SRefinementAbstraction {
                    name: b,
                    sort: u,
                    body: y,
                },
            ) => self.loc == other.loc && a == b && t.source_eq(u) && eq(x, y),
            (STypeApplication { body: a, ty: t }, STypeApplication { body: b, ty: u }) => {
                self.loc == other.loc && eq(a, b) && t.source_eq(u)
            }
            (
                SRefinementApplication {
                    body: a,
                    refinement: x,
                },
                SRefinementApplication {
                    body: b,
                    refinement: y,
                },
            ) => self.loc == other.loc && eq(a, b) && eq(x, y),
            _ => false,
        }
    }
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ImportAe {
    pub module_path: String,
    pub selected_names: Vec<String>,
    pub is_open: bool,
    pub alias: Option<String>,
    pub loc: Location,
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct TypeDecl {
    pub name: Name,
    pub args: Vec<Name>,
    pub rforalls: TypeBinders,
    pub loc: Location,
    pub linear: bool,
    pub arg_kinds: Vec<Kind>,
    pub is_typeclass: bool,
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct InductiveDecl {
    pub name: Name,
    pub args: Vec<Name>,
    pub rforalls: TypeBinders,
    pub constructors: Vec<Definition>,
    pub measures: Vec<Definition>,
    pub loc: Location,
    pub arg_kinds: Vec<Kind>,
    pub is_typeclass: bool,
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Decorator {
    pub name: Name,
    pub macro_args: Vec<STerm>,
    pub named_args: Vec<(Name, STerm)>,
    pub loc: Location,
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Definition {
    pub name: Name,
    pub foralls: KindBinders,
    pub args: TypeBinders,
    #[serde(rename = "type")]
    pub ty: SType,
    pub body: STerm,
    pub decorators: Vec<Decorator>,
    pub rforalls: TypeBinders,
    pub decreasing_by: Vec<STerm>,
    pub loc: Location,
    pub mutual_group_id: Option<DecimalInt>,
    pub arg_multiplicities: Vec<Multiplicity>,
    pub instance_flags: Vec<bool>,
    pub is_private: bool,
    pub is_theorem: bool,
}
impl Definition {
    pub fn new(name: Name, ty: SType, body: STerm, loc: Location) -> Self {
        Self {
            name,
            foralls: vec![],
            args: vec![],
            ty,
            body,
            decorators: vec![],
            rforalls: vec![],
            decreasing_by: vec![],
            loc,
            mutual_group_id: None,
            arg_multiplicities: vec![],
            instance_flags: vec![],
            is_private: false,
            is_theorem: false,
        }
    }
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ClassMethod {
    pub name: Name,
    pub args: TypeBinders,
    #[serde(rename = "type")]
    pub ty: SType,
    pub default: Option<STerm>,
    pub arg_multiplicities: Vec<Multiplicity>,
    pub loc: Location,
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ClassDecl {
    pub name: Name,
    pub type_params: KindBinders,
    pub supers: Vec<SType>,
    pub methods: Vec<ClassMethod>,
    pub loc: Location,
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct InstanceMethod {
    pub name: Name,
    pub args: Vec<(Name, Option<SType>)>,
    pub body: STerm,
    pub arg_multiplicities: Vec<Multiplicity>,
    pub loc: Location,
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct InstanceDecl {
    pub class_name: Name,
    pub type_args: Vec<SType>,
    pub constraints: Vec<SType>,
    pub methods: Vec<InstanceMethod>,
    pub name: Option<Name>,
    pub loc: Location,
}
#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
pub struct Program {
    pub imports: Vec<ImportAe>,
    pub type_decls: Vec<TypeDecl>,
    pub inductive_decls: Vec<InductiveDecl>,
    pub definitions: Vec<Definition>,
    pub class_decls: Vec<ClassDecl>,
    pub instance_decls: Vec<InstanceDecl>,
    pub export_names: Vec<String>,
    pub reexports: Vec<(String, Vec<String>)>,
}
