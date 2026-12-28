//! Native, immutable core syntax. Structural identity includes all fields,
//! including locations and literal bits. `source_eq` is the distinct legacy
//! Python comparison: it is not an equivalence relation for all liquid terms.
//! In particular, do not use it as an Eq/Hash implementation or proof cache key.
use crate::{
    kind::Kind,
    location::Location,
    multiplicity::Multiplicity,
    name::{FreshCounter, Name},
};
use num_bigint::BigInt;
use serde::{Deserialize, Serialize};
use std::{
    collections::{HashMap, HashSet},
    fmt,
    sync::Arc,
};

pub fn default_location() -> Location {
    Location::Synthesized {
        reason: "default".into(),
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
#[serde(tag = "tag", content = "value", rename_all = "snake_case")]
pub enum Literal {
    Unit,
    Bool(bool),
    Int(DecimalInt),
    Float(u64), // exact IEEE 754 bits, including signed zero and NaN payload
    String(String),
}
impl Literal {
    pub fn from_float(value: f64) -> Self {
        Self::Float(value.to_bits())
    }
    pub fn python_text(&self) -> String {
        match self {
            Self::Unit => "none".into(),
            Self::Bool(b) => b.to_string(),
            Self::Int(n) => n.0.to_string(),
            Self::Float(bits) => python_float(f64::from_bits(*bits)),
            Self::String(s) => s.to_lowercase(),
        }
    }
    fn term_source_eq(&self, rhs: &Self) -> bool {
        // Python bool is an int subclass. Floating literals instead use exact
        // bit identity in core terms (even when one operand is an integer).
        match (self, rhs) {
            (Self::Bool(a), Self::Int(b)) | (Self::Int(b), Self::Bool(a)) => {
                BigInt::from(u8::from(*a)) == b.0
            }
            _ => self == rhs,
        }
    }
    fn liquid_source_eq(&self, rhs: &Self) -> bool {
        match (self, rhs) {
            (Self::Float(a), Self::Float(b)) => f64::from_bits(*a) == f64::from_bits(*b),
            _ => self == rhs,
        }
    }
}
/// Runtime values in core terms. Unlike logical scalars, arrays can hold
/// nested native values, including malformed elements rejected by checking.
/// Structural identity retains every value and bit; source list equality
/// is intentionally not used for Rust Eq/Hash.
#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
#[serde(tag = "tag", content = "value", rename_all = "snake_case")]
pub enum CoreValue {
    Unit,
    Bool(bool),
    Int(DecimalInt),
    Float(u64),
    String(String),
    Array(Vec<CoreValue>),
}
impl From<Literal> for CoreValue {
    fn from(value: Literal) -> Self {
        match value {
            Literal::Unit => Self::Unit,
            Literal::Bool(v) => Self::Bool(v),
            Literal::Int(v) => Self::Int(v),
            Literal::Float(v) => Self::Float(v),
            Literal::String(v) => Self::String(v),
        }
    }
}
impl CoreValue {
    pub fn from_float(value: f64) -> Self {
        Self::Float(value.to_bits())
    }
    pub fn scalar(&self) -> Option<Literal> {
        Some(match self {
            Self::Unit => Literal::Unit,
            Self::Bool(v) => Literal::Bool(*v),
            Self::Int(v) => Literal::Int(v.clone()),
            Self::Float(v) => Literal::Float(*v),
            Self::String(v) => Literal::String(v.clone()),
            Self::Array(_) => return None,
        })
    }
    fn repr(&self) -> String {
        match self {
            Self::Unit => "None".into(),
            Self::Bool(true) => "True".into(),
            Self::Bool(false) => "False".into(),
            Self::String(s) => crate::vcs::python_string_repr(s),
            Self::Array(items) => format!(
                "[{}]",
                items.iter().map(Self::repr).collect::<Vec<_>>().join(", ")
            ),
            _ => self.scalar().expect("scalar").python_text(),
        }
    }
    fn python_text(&self) -> String {
        if let Some(l) = self.scalar() {
            l.python_text()
        } else {
            self.repr().to_lowercase()
        }
    }
    fn term_source_eq(&self, rhs: &Self) -> bool {
        match (self, rhs) {
            (Self::Array(a), Self::Array(b)) => {
                a.len() == b.len() && a.iter().zip(b).all(|(a, b)| a.list_source_eq(b))
            }
            _ => self
                .scalar()
                .zip(rhs.scalar())
                .is_some_and(|(a, b)| a.term_source_eq(&b)),
        }
    }
    fn list_source_eq(&self, rhs: &Self) -> bool {
        // Python lists compare element numbers numerically, not using the
        // top-level Literal bit comparison. Independently decoded NaN
        // elements are unequal (Python object-identity shortcut is not
        // representable in a value-only wire).
        match (self, rhs) {
            (Self::Float(a), Self::Float(b)) => f64::from_bits(*a) == f64::from_bits(*b),
            (Self::Float(a), Self::Int(b)) | (Self::Int(b), Self::Float(a)) => {
                let v = f64::from_bits(*a);
                v.is_finite()
                    && v.fract() == 0.0
                    && format!("{v:.0}")
                        .parse::<BigInt>()
                        .ok()
                        .is_some_and(|n| n == b.0)
            }
            (Self::Float(a), Self::Bool(b)) | (Self::Bool(b), Self::Float(a)) => {
                f64::from_bits(*a) == f64::from(u8::from(*b))
            }
            _ => self.term_source_eq(rhs),
        }
    }
}

pub(crate) fn python_float(v: f64) -> String {
    if v.is_nan() {
        return "nan".into();
    }
    let s = format!("{v:?}");
    if let Some((mantissa, exp)) = s.split_once('e')
        && let Ok(exp) = exp.parse::<i32>()
    {
        return format!("{mantissa}e{exp:+03}");
    }
    s
}

#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub struct Liquid {
    pub node: Arc<LiquidNode>,
    /// A Python LiquidHole has no default `loc`; other nodes have one.
    pub loc: Option<Location>,
}
#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
#[serde(tag = "tag", rename_all = "snake_case")]
pub enum LiquidNode {
    Hole,
    /// A source refinement parsed but not convertible to first-order liquid syntax.
    /// This is deliberately invalid for checking, representing Python None.
    Unliquefiable,
    Literal {
        literal: Literal,
    },
    Var {
        name: Name,
    },
    App {
        fun: Name,
        args: Vec<Liquid>,
    },
    Horn {
        name: Name,
        argtypes: Vec<(Liquid, Type)>,
    },
}
#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub struct Predicate {
    pub parameters: Vec<Name>,
    pub body: Liquid,
    pub implicit: bool,
}
impl Liquid {
    pub fn new(node: LiquidNode, loc: Option<Location>) -> Self {
        Self {
            node: Arc::new(node),
            loc,
        }
    }
    pub fn variable(name: Name) -> Self {
        Self::new(LiquidNode::Var { name }, Some(default_location()))
    }
    pub fn literal(literal: Literal) -> Self {
        Self::new(LiquidNode::Literal { literal }, Some(default_location()))
    }
    pub fn source_eq(&self, other: &Self) -> bool {
        use LiquidNode::*;
        match (&*self.node, &*other.node) {
            (Hole, Hole) | (Unliquefiable, Unliquefiable) => true,
            (Literal { literal: a }, Literal { literal: b }) => a.liquid_source_eq(b),
            (Var { name: a }, Var { name: b }) | (Horn { name: a, .. }, Horn { name: b, .. }) => {
                a == b
            }
            // Deliberately retain source prefix comparator (no arity check).
            (App { fun: a, args: xs }, App { fun: b, args: ys }) => {
                a == b && xs.iter().zip(ys).all(|(x, y)| x.source_eq(y))
            }
            _ => false,
        }
    }
    pub fn free_vars(&self) -> Vec<Name> {
        match &*self.node {
            LiquidNode::Var { name } => vec![name.clone()],
            LiquidNode::App { fun, args } => std::iter::once(fun.clone())
                .chain(args.iter().flat_map(Self::free_vars))
                .collect(),
            // Source deliberately does not walk Horn args here.
            _ => Vec::new(),
        }
    }
    pub fn safe_for_application(&self) -> bool {
        matches!(
            *self.node,
            LiquidNode::Var { .. } | LiquidNode::Literal { .. }
        )
    }
    /// One memo per substitution, preserving shared subtrees and the source
    /// behavior when the substitution target is a function or Horn name.
    pub fn substitute(&self, replacement: &Self, target: &Name) -> Result<Self, AstError> {
        self.substitute_memo(replacement, target, &mut HashMap::new())
    }
    fn substitute_memo(
        &self,
        replacement: &Self,
        target: &Name,
        memo: &mut HashMap<(usize, Option<Location>), Self>,
    ) -> Result<Self, AstError> {
        let key = (Arc::as_ptr(&self.node) as usize, self.loc.clone());
        if let Some(value) = memo.get(&key) {
            return Ok(value.clone());
        }
        let replace_fun = |name: &Name| -> Result<Name, AstError> {
            if name != target {
                return Ok(name.clone());
            }
            if let LiquidNode::Var { name } = &*replacement.node {
                Ok(name.clone())
            } else {
                Err(AstError::AssertionError)
            }
        };
        let result = match &*self.node {
            LiquidNode::Hole | LiquidNode::Unliquefiable => return Err(AstError::AssertionError),
            LiquidNode::Literal { .. } => self.clone(),
            LiquidNode::Var { name } => {
                if name == target {
                    replacement.clone()
                } else {
                    self.clone()
                }
            }
            LiquidNode::App { fun, args } => Self::new(
                LiquidNode::App {
                    fun: replace_fun(fun)?,
                    args: args
                        .iter()
                        .map(|a| a.substitute_memo(replacement, target, memo))
                        .collect::<Result<_, _>>()?,
                },
                self.loc.clone(),
            ),
            LiquidNode::Horn { name, argtypes } => {
                // The Python constructor validates a replacement target as a
                // variable but intentionally returns the original Horn name.
                replace_fun(name)?;
                let argtypes = argtypes
                    .iter()
                    .map(|(a, t)| Ok((a.substitute_memo(replacement, target, memo)?, t.clone())))
                    .collect::<Result<_, AstError>>()?;
                let value = Self::new(
                    LiquidNode::Horn {
                        name: name.clone(),
                        argtypes,
                    },
                    self.loc.clone(),
                );
                if !value.valid() {
                    return Err(AstError::AssertionError);
                }
                value
            }
        };
        memo.insert(key, result.clone());
        Ok(result)
    }
    pub fn valid(&self) -> bool {
        if matches!(*self.node, LiquidNode::Unliquefiable)
            || (self.loc.is_none() && !matches!(*self.node, LiquidNode::Hole))
        {
            return false;
        }
        match &*self.node {
            LiquidNode::App { args, .. } => args.iter().all(Self::valid),
            LiquidNode::Horn { argtypes, .. } => argtypes.iter().all(|(arg, ty)| {
                arg.valid()
                    && ty.valid()
                    && ty.is_base()
                    && match &*arg.node {
                        LiquidNode::Literal { literal } => {
                            ty.source_eq(&Type::builtin(match literal {
                                Literal::Unit => "Unit",
                                Literal::Bool(_) => "Bool",
                                Literal::Int(_) => "Int",
                                Literal::Float(_) => "Float",
                                Literal::String(_) => "String",
                            }))
                        }
                        _ => true,
                    }
            }),
            _ => true,
        }
    }
}
impl Predicate {
    pub fn apply(
        &self,
        arguments: &[Liquid],
        fresh: &mut FreshCounter,
    ) -> Result<Liquid, AstError> {
        if self.parameters.is_empty()
            && let LiquidNode::Var { name } = &*self.body.node
        {
            return Ok(Liquid::new(
                LiquidNode::App {
                    fun: name.clone(),
                    args: arguments.to_vec(),
                },
                Some(default_location()),
            ));
        }
        if arguments.len() != self.parameters.len() {
            return Err(AstError::ValueError);
        }
        let witnesses: Vec<_> = arguments
            .iter()
            .map(|_| Name::new("predicate_arg", fresh.fresh()))
            .collect();
        let mut body = self.body.clone();
        for (parameter, witness) in self.parameters.iter().zip(&witnesses) {
            body = body.substitute(&Liquid::variable(witness.clone()), parameter)?;
        }
        for (witness, argument) in witnesses.iter().zip(arguments) {
            body = body.substitute(argument, witness)?;
        }
        Ok(body)
    }
    pub fn substitute(
        &self,
        replacement: &Liquid,
        target: &Name,
        fresh: &mut FreshCounter,
    ) -> Result<Self, AstError> {
        if self.parameters.contains(target) {
            return Ok(self.clone());
        }
        let free = replacement.free_vars();
        let mut result = self.clone();
        for parameter in &mut result.parameters {
            if free.contains(parameter) {
                let witness = Name::new(parameter.pretty(), fresh.fresh());
                result.body = result
                    .body
                    .substitute(&Liquid::variable(witness.clone()), parameter)?;
                *parameter = witness;
            }
        }
        result.body = result.body.substitute(replacement, target)?;
        Ok(result)
    }
    pub fn source_eq(&self, rhs: &Self) -> bool {
        self.parameters == rhs.parameters
            && self.implicit == rhs.implicit
            && self.body.source_eq(&rhs.body)
    }
}
impl fmt::Display for Predicate {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for p in &self.parameters {
            write!(f, "fun {p} => ")?;
        }
        write!(f, "{}", self.body)
    }
}
impl fmt::Display for Liquid {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &*self.node {
            LiquidNode::Unliquefiable => f.write_str("None"),
            LiquidNode::Hole => f.write_str("<liquid hole>"), // source default repr has object address, not semantic text
            LiquidNode::Literal {
                literal: Literal::Unit,
            } => f.write_str("()"),
            LiquidNode::Literal { literal } => f.write_str(&literal.python_text()),
            LiquidNode::Var { name } => write!(f, "{name}"),
            LiquidNode::App { fun, args }
                if args.len() == 2
                    && fun
                        .pretty()
                        .chars()
                        .all(|c| !crate::vcs::python_is_alnum(c)) =>
            {
                write!(f, "({} {fun} {})", args[0], args[1])
            }
            LiquidNode::App { fun, args } => write!(f, "{fun}({})", join(args, ",")),
            LiquidNode::Horn { name, argtypes } => write!(
                f,
                "?{name}({})",
                argtypes
                    .iter()
                    .map(|(a, t)| format!("{a}:{t}"))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        }
    }
}
fn join<T: fmt::Display>(items: &[T], separator: &str) -> String {
    items
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(separator)
}

#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub struct Type {
    pub node: Arc<TypeNode>,
    pub loc: Location,
}
#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
#[serde(tag = "tag", rename_all = "snake_case")]
pub enum TypeNode {
    Var {
        name: Name,
    },
    Top,
    Abstraction {
        var_name: Name,
        var_type: Type,
        result: Type,
        multiplicity: Multiplicity,
    },
    Refined {
        name: Name,
        base: Type,
        refinement: Liquid,
    },
    Polymorphism {
        name: Name,
        kind: Kind,
        body: Type,
    },
    RefinementPolymorphism {
        name: Name,
        sort: Type,
        body: Type,
    },
    Constructor {
        name: Name,
        args: Vec<Type>,
        refinements: Vec<Predicate>,
    },
    Existential {
        binders: Vec<(Name, Type)>,
        body: Type,
    },
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AstError {
    AssertionError,
    ValueError,
}
impl Type {
    pub fn new(node: TypeNode, loc: Location) -> Self {
        Self {
            node: Arc::new(node),
            loc,
        }
    }
    pub fn builtin(name: &str) -> Self {
        Self::new(
            TypeNode::Constructor {
                name: Name::new(name, 0),
                args: vec![],
                refinements: vec![],
            },
            default_location(),
        )
    }
    pub fn is_base(&self) -> bool {
        matches!(
            *self.node,
            TypeNode::Var { .. } | TypeNode::Constructor { .. }
        )
    }
    pub fn valid(&self) -> bool {
        use TypeNode::*;
        match &*self.node {
            Var { name } => !matches!(name.pretty(), "Int" | "Bool"),
            Top => true,
            Abstraction {
                var_type, result, ..
            } => var_type.valid() && result.valid(),
            Refined {
                base, refinement, ..
            } => base.is_base() && base.valid() && refinement.valid(),
            Polymorphism { body, .. } => body.valid(),
            RefinementPolymorphism { sort, body, .. } => sort.valid() && body.valid(),
            Constructor {
                args, refinements, ..
            } => args.iter().all(Self::valid) && refinements.iter().all(|p| p.body.valid()),
            Existential { binders, body } => {
                !matches!(*body.node, Existential { .. })
                    && body.valid()
                    && binders.iter().all(|(_, t)| t.valid())
            }
        }
    }
    pub fn source_eq(&self, rhs: &Self) -> bool {
        use TypeNode::*;
        match (&*self.node, &*rhs.node) {
            (Var { name: a }, Var { name: b }) => a == b,
            (Top, Top) => true,
            (
                Abstraction {
                    var_name: a,
                    var_type: x,
                    result: r,
                    multiplicity: m,
                },
                Abstraction {
                    var_name: b,
                    var_type: y,
                    result: s,
                    multiplicity: n,
                },
            ) => a == b && x.source_eq(y) && r.source_eq(s) && m == n,
            (
                Refined {
                    name: a,
                    base: x,
                    refinement: r,
                },
                Refined {
                    name: b,
                    base: y,
                    refinement: s,
                },
            ) => a == b && x.source_eq(y) && r.source_eq(s),
            (
                Polymorphism {
                    name: a,
                    kind: k,
                    body: x,
                },
                Polymorphism {
                    name: b,
                    kind: l,
                    body: y,
                },
            ) => a == b && k == l && x.source_eq(y) && self.loc == rhs.loc,
            (
                RefinementPolymorphism {
                    name: a,
                    sort: k,
                    body: x,
                },
                RefinementPolymorphism {
                    name: b,
                    sort: l,
                    body: y,
                },
            ) => a == b && k.source_eq(l) && x.source_eq(y) && self.loc == rhs.loc,
            (
                Constructor {
                    name: a,
                    args: xs,
                    refinements: ps,
                },
                Constructor {
                    name: b,
                    args: ys,
                    refinements: qs,
                },
            ) => {
                a == b
                    && same_types(xs, ys)
                    && ps.len() == qs.len()
                    && ps.iter().zip(qs).all(|(p, q)| p.source_eq(q))
            }
            (
                Existential {
                    binders: xs,
                    body: x,
                },
                Existential {
                    binders: ys,
                    body: y,
                },
            ) => {
                xs.len() == ys.len()
                    && xs
                        .iter()
                        .zip(ys)
                        .all(|((a, t), (b, u))| a == b && t.source_eq(u))
                    && x.source_eq(y)
            }
            _ => false,
        }
    }
    pub fn base(&self) -> Self {
        if let TypeNode::Refined { base, .. } = &*self.node {
            base.clone()
        } else {
            self.clone()
        }
    }
    pub fn with_binders(self, mut extra: Vec<(Name, Type)>) -> Self {
        if extra.is_empty() {
            return self;
        }
        let loc = self.loc.clone();
        let body = if let TypeNode::Existential { binders, body } = &*self.node {
            extra.extend(binders.iter().cloned());
            body.clone()
        } else {
            self
        };
        Self::new(
            TypeNode::Existential {
                binders: extra,
                body,
            },
            loc,
        )
    }
    pub fn as_predicate_type(&self, fresh: &mut FreshCounter) -> Self {
        if matches!(*self.node, TypeNode::Abstraction { .. }) {
            return self.clone();
        }
        Self::new(
            TypeNode::Abstraction {
                var_name: Name::new("_", fresh.fresh()),
                var_type: self.clone(),
                result: Self::builtin("Bool"),
                multiplicity: Multiplicity::Omega,
            },
            default_location(),
        )
    }
    pub fn extract_parts(
        &self,
        fresh: &mut FreshCounter,
    ) -> Result<(Name, Type, Liquid), AstError> {
        match &*self.node {
            TypeNode::Refined {
                name,
                base,
                refinement,
            } => Ok((name.clone(), base.clone(), refinement.clone())),
            TypeNode::Var { .. } | TypeNode::Constructor { .. } => Ok((
                Name::new("_", fresh.fresh()),
                self.clone(),
                Liquid::literal(Literal::Bool(true)),
            )),
            _ => Err(AstError::AssertionError),
        }
    }
    pub fn is_bare(&self) -> Result<bool, AstError> {
        use TypeNode::*;
        match &*self.node {
            Var { .. } | Top => Ok(true),
            Refined { refinement, .. } => Ok(matches!(
                *refinement.node,
                LiquidNode::Hole | LiquidNode::Horn { .. }
            )),
            Constructor {
                args, refinements, ..
            } => {
                if !refinements.iter().all(|p| p.implicit) {
                    return Ok(false);
                }
                for a in args {
                    if !a.is_bare()? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Abstraction {
                var_type, result, ..
            } => Ok(var_type.is_bare()? && result.is_bare()?),
            Polymorphism { body, .. } => body.is_bare(),
            _ => Err(AstError::AssertionError),
        }
    }
    pub fn free_term_vars(&self) -> Vec<Name> {
        use TypeNode::*;
        // ALL_OPS in the reference is a list of strings; Name.__eq__ only
        // accepts Name. The legacy `v not in ALL_OPS` has no filtering effect.
        match &*self.node {
            Constructor {
                args, refinements, ..
            } => args
                .iter()
                .flat_map(Self::free_term_vars)
                .chain(refinements.iter().filter(|p| !p.implicit).flat_map(|p| {
                    p.body
                        .free_vars()
                        .into_iter()
                        .filter(|v| !p.parameters.contains(v))
                }))
                .collect(),
            Abstraction {
                var_name,
                var_type,
                result,
                ..
            } => var_type
                .free_term_vars()
                .into_iter()
                .chain(result.free_term_vars())
                .filter(|v| v != var_name)
                .collect(),
            Refined {
                name,
                base,
                refinement,
            } => base
                .free_term_vars()
                .into_iter()
                .chain(refinement.free_vars())
                .filter(|v| v != name)
                .collect(),
            Polymorphism { body, .. } => body.free_term_vars(),
            RefinementPolymorphism { name, sort, body } => sort
                .free_term_vars()
                .into_iter()
                .chain(body.free_term_vars())
                .filter(|v| v != name)
                .collect(),
            Existential { binders, body } => {
                let mut seen = HashSet::new();
                let mut out = Vec::new();
                for (n, t) in binders {
                    out.extend(t.free_term_vars().into_iter().filter(|v| !seen.contains(v)));
                    seen.insert(n.clone());
                }
                out.extend(body.free_term_vars());
                out.retain(|v| !seen.contains(v));
                out
            }
            _ => vec![],
        }
    }
    pub fn type_vars(&self) -> Result<HashSet<Name>, AstError> {
        use TypeNode::*;
        match &*self.node {
            Constructor { .. } => Ok(HashSet::new()), // source ignores constructor arguments
            Var { name } => Ok(HashSet::from([name.clone()])),
            Abstraction {
                var_type, result, ..
            } => {
                let mut set = var_type.type_vars()?;
                set.extend(result.type_vars()?);
                Ok(set)
            }
            Refined { base, .. } => base.type_vars(),
            Polymorphism { name, body, .. } => {
                let mut set = body.type_vars()?;
                set.remove(name);
                Ok(set)
            }
            _ => Err(AstError::AssertionError),
        }
    }
    pub fn refined_to_unrefined(&self) -> Self {
        match &*self.node {
            TypeNode::Refined { base, .. } => base.clone(),
            TypeNode::Abstraction {
                var_name,
                var_type,
                result,
                ..
            } => Self::new(
                TypeNode::Abstraction {
                    var_name: var_name.clone(),
                    var_type: var_type.refined_to_unrefined(),
                    result: result.refined_to_unrefined(),
                    multiplicity: Multiplicity::Omega,
                },
                default_location(),
            ),
            _ => self.clone(),
        }
    }
}
fn same_types(xs: &[Type], ys: &[Type]) -> bool {
    xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| x.source_eq(y))
}
fn mult_prefix(m: Multiplicity) -> String {
    if m == Multiplicity::Omega {
        String::new()
    } else {
        format!("{m} ")
    }
}
impl fmt::Display for Type {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use TypeNode::*;
        match &*self.node {
            Var { name } => write!(f, "{name}"),
            Top => f.write_str("⊤"),
            Abstraction {
                var_name,
                var_type,
                result,
                multiplicity,
            } => write!(
                f,
                "({}{var_name}:{var_type}) -> {result}",
                mult_prefix(*multiplicity)
            ),
            Refined {
                name,
                base,
                refinement,
            } => write!(f, "{{ {name}:{base} | {refinement} }}"),
            Polymorphism { name, kind, body } => write!(f, "forall {name}:{kind}, {body}"),
            RefinementPolymorphism { name, sort, body } => {
                write!(f, "forall <{name}:{sort}>, {body}")
            }
            Constructor {
                name,
                args,
                refinements,
            } => {
                write!(f, "{name} {}", join(args, ", "))?;
                for p in refinements {
                    write!(f, "{{|{p}|}}")?;
                }
                Ok(())
            }
            Existential { binders, body } => write!(
                f,
                "[{}] {body}",
                binders
                    .iter()
                    .map(|(n, t)| format!("{n}:{t}"))
                    .collect::<Vec<_>>()
                    .join("; ")
            ),
        }
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub struct Term {
    pub node: Arc<TermNode>,
    pub loc: Location,
}
#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub struct MutualCompanion {
    pub name: Name,
    pub ty: Type,
    pub decreasing_by: Vec<Term>,
    pub formals: Vec<Name>,
    pub value: Option<Term>,
}
#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
#[serde(tag = "tag", rename_all = "snake_case")]
pub enum TermNode {
    Literal {
        literal: CoreValue,
        ty: Type,
    },
    Var {
        name: Name,
    },
    Annotation {
        expr: Term,
        ty: Type,
    },
    Hole {
        name: Name,
    },
    ImplicitRefinementHole {
        name: Name,
    },
    Application {
        fun: Term,
        arg: Term,
    },
    Abstraction {
        var_name: Name,
        body: Term,
    },
    Let {
        var_name: Name,
        var_value: Term,
        body: Term,
        multiplicity: Multiplicity,
    },
    Rec {
        var_name: Name,
        var_type: Type,
        var_value: Term,
        body: Term,
        decreasing_by: Vec<Term>,
        multiplicity: Multiplicity,
        mutual_group_id: Option<DecimalInt>,
        companions: Vec<MutualCompanion>,
    },
    If {
        cond: Term,
        then: Term,
        otherwise: Term,
    },
    TypeAbstraction {
        name: Name,
        kind: Kind,
        body: Term,
    },
    RefinementAbstraction {
        name: Name,
        sort: Type,
        body: Term,
    },
    TypeApplication {
        body: Term,
        ty: Type,
    },
    RefinementApplication {
        body: Term,
        refinement: Term,
    },
}
#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
#[serde(transparent)]
pub struct DecimalInt(#[serde(with = "crate::decimal")] pub BigInt);
impl Term {
    pub fn new(node: TermNode, loc: Location) -> Self {
        Self {
            node: Arc::new(node),
            loc,
        }
    }
    pub fn valid(&self) -> bool {
        use TermNode::*;
        match &*self.node {
            Literal { ty, .. } => ty.valid(),
            Var { .. } | Hole { .. } | ImplicitRefinementHole { .. } => true,
            Annotation { expr, ty } => expr.valid() && ty.valid(),
            Application { fun, arg } => fun.valid() && arg.valid(),
            Abstraction { body, .. } | TypeAbstraction { body, .. } => body.valid(),
            Let {
                var_value, body, ..
            } => var_value.valid() && body.valid(),
            Rec {
                var_type,
                var_value,
                body,
                decreasing_by,
                companions,
                ..
            } => {
                var_type.valid()
                    && var_value.valid()
                    && body.valid()
                    && decreasing_by.iter().all(Self::valid)
                    && companions.iter().all(|c| {
                        c.ty.valid()
                            && c.decreasing_by.iter().all(Self::valid)
                            && c.value.as_ref().is_none_or(Self::valid)
                    })
            }
            If {
                cond,
                then,
                otherwise,
            } => cond.valid() && then.valid() && otherwise.valid(),
            RefinementAbstraction { sort, body, .. } => sort.valid() && body.valid(),
            TypeApplication { body, ty } => body.valid() && ty.valid(),
            RefinementApplication { body, refinement } => body.valid() && refinement.valid(),
        }
    }
    pub fn source_eq(&self, rhs: &Self) -> bool {
        use TermNode::*;
        match (&*self.node, &*rhs.node) {
            (Literal { literal: a, ty: t }, Literal { literal: b, ty: u }) => {
                t.source_eq(u) && a.term_source_eq(b)
            }
            (Var { name: a }, Var { name: b })
            | (Hole { name: a }, Hole { name: b })
            | (ImplicitRefinementHole { name: a }, ImplicitRefinementHole { name: b }) => a == b,
            (Annotation { expr: a, .. }, Annotation { expr: b, .. }) => a.source_eq(b),
            (Application { fun: a, arg: x }, Application { fun: b, arg: y }) => {
                a.source_eq(b) && x.source_eq(y)
            }
            (
                Abstraction {
                    var_name: a,
                    body: x,
                },
                Abstraction {
                    var_name: b,
                    body: y,
                },
            ) => a == b && x.source_eq(y),
            (
                Let {
                    var_name: a,
                    var_value: x,
                    body: r,
                    multiplicity: m,
                },
                Let {
                    var_name: b,
                    var_value: y,
                    body: s,
                    multiplicity: n,
                },
            ) => a == b && x.source_eq(y) && r.source_eq(s) && m == n,
            (
                Rec {
                    var_name: a,
                    var_type: t,
                    var_value: x,
                    body: r,
                    decreasing_by: ds,
                    multiplicity: m,
                    mutual_group_id: i,
                    ..
                },
                Rec {
                    var_name: b,
                    var_type: u,
                    var_value: y,
                    body: s,
                    decreasing_by: es,
                    multiplicity: n,
                    mutual_group_id: j,
                    ..
                },
            ) => {
                a == b
                    && t.source_eq(u)
                    && x.source_eq(y)
                    && r.source_eq(s)
                    && ds.len() == es.len()
                    && ds.iter().zip(es).all(|(d, e)| d.source_eq(e))
                    && m == n
                    && i == j
            }
            (
                If {
                    cond: a,
                    then: x,
                    otherwise: r,
                },
                If {
                    cond: b,
                    then: y,
                    otherwise: s,
                },
            ) => a.source_eq(b) && x.source_eq(y) && r.source_eq(s),
            (
                TypeAbstraction {
                    name: a,
                    kind: k,
                    body: x,
                },
                TypeAbstraction {
                    name: b,
                    kind: l,
                    body: y,
                },
            ) => a == b && k == l && x.source_eq(y),
            (
                RefinementAbstraction {
                    name: a,
                    sort: t,
                    body: x,
                },
                RefinementAbstraction {
                    name: b,
                    sort: u,
                    body: y,
                },
            ) => a == b && t.source_eq(u) && x.source_eq(y),
            (TypeApplication { body: x, ty: t }, TypeApplication { body: y, ty: u }) => {
                x.source_eq(y) && t.source_eq(u)
            }
            (
                RefinementApplication {
                    body: x,
                    refinement: r,
                },
                RefinementApplication {
                    body: y,
                    refinement: s,
                },
            ) => x.source_eq(y) && r.source_eq(s),
            _ => false,
        }
    }
}
impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use TermNode::*;
        match &*self.node {
            Literal { literal, ty } => {
                if ty.source_eq(&Type::builtin("String")) {
                    let raw = match literal {
                        CoreValue::String(s) => s.clone(),
                        CoreValue::Bool(true) => "True".into(),
                        CoreValue::Bool(false) => "False".into(),
                        CoreValue::Unit => "None".into(),
                        CoreValue::Array(_) => literal.repr(),
                        _ => literal.python_text(),
                    };
                    return write!(f, "\"{raw}\"");
                }
                f.write_str(&literal.python_text())
            }
            Var { name } => write!(f, "{name}"),
            Hole { name } => write!(f, "?{name}"),
            ImplicitRefinementHole { name } => write!(f, "?ρ{name}"),
            Annotation { expr, ty } => write!(f, "({expr} : {ty})"),
            Application { fun, arg } => write!(f, "({fun} {arg})"),
            Abstraction { var_name, body } => write!(f, "(fun {var_name} => {body})"),
            Let {
                var_name,
                var_value,
                body,
                multiplicity,
            } => write!(
                f,
                "(let {}{var_name} = {var_value} in\n\t{body})",
                mult_prefix(*multiplicity)
            ),
            Rec {
                var_name,
                var_type,
                var_value,
                body,
                multiplicity,
                ..
            } => write!(
                f,
                "(let {}{var_name} : {var_type} = {var_value} in\n\t{body})",
                mult_prefix(*multiplicity)
            ),
            If {
                cond,
                then,
                otherwise,
            } => write!(f, "(if {cond} then {then} else {otherwise})"),
            TypeAbstraction { name, kind, body } => write!(f, "ƛ{name}:{kind}.({body})"),
            RefinementAbstraction { name, sort, body } => write!(f, "Λρ{name}:({sort}).({body})"),
            TypeApplication { body, ty } => write!(f, "({body})[{ty}]"),
            RefinementApplication { body, refinement } => write!(f, "({body})[{refinement}]"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn v(text: &str, id: i32) -> Liquid {
        Liquid::variable(Name::new(text, id))
    }
    fn app(fun: &str, args: Vec<Liquid>) -> Liquid {
        Liquid::new(
            LiquidNode::App {
                fun: Name::new(fun, 0),
                args,
            },
            Some(default_location()),
        )
    }
    #[test]
    fn legacy_liquid_prefix_comparison_is_not_structural_identity() {
        let short = app("f", vec![v("x", 1)]);
        let long_a = app("f", vec![v("x", 1), v("y", 2)]);
        let long_b = app("f", vec![v("x", 1), v("z", 3)]);
        assert!(short.source_eq(&long_a));
        assert!(short.source_eq(&long_b));
        assert!(!long_a.source_eq(&long_b));
        assert_ne!(short, long_a);
    }
    #[test]
    fn core_and_liquid_have_different_float_comparisons() {
        let plus = Literal::from_float(0.0);
        let minus = Literal::from_float(-0.0);
        assert!(!plus.term_source_eq(&minus));
        assert!(plus.liquid_source_eq(&minus));
        let payload = Literal::Float(0x7ff8_0000_0000_0001);
        assert!(payload.term_source_eq(&payload));
        assert!(!payload.liquid_source_eq(&payload));
    }
    #[test]
    fn source_annotation_equality_does_not_drop_type_from_identity() {
        let expr = Term::new(
            TermNode::Var {
                name: Name::new("x", 1),
            },
            default_location(),
        );
        let a = Term::new(
            TermNode::Annotation {
                expr: expr.clone(),
                ty: Type::builtin("Int"),
            },
            default_location(),
        );
        let b = Term::new(
            TermNode::Annotation {
                expr,
                ty: Type::builtin("Bool"),
            },
            default_location(),
        );
        assert!(a.source_eq(&b));
        assert_ne!(a, b);
    }
    #[test]
    fn substitution_preserves_dag_sharing() {
        let target = Name::new("x", 1);
        let mut tree = v("x", 1);
        for _ in 0..30 {
            tree = app("f", vec![tree.clone(), tree]);
        }
        let result = tree.substitute(&v("y", 2), &target).unwrap();
        let mut cursor = &result;
        for _ in 0..30 {
            let LiquidNode::App { args, .. } = &*cursor.node else {
                panic!("expected application")
            };
            assert!(Arc::ptr_eq(&args[0].node, &args[1].node));
            cursor = &args[0];
        }
        assert_eq!(*cursor, v("y", 2));
    }
    #[test]
    fn simultaneous_predicate_substitution_does_not_capture() {
        let x = Name::new("x", 1);
        let y = Name::new("y", 2);
        let p = Predicate {
            parameters: vec![x.clone(), y.clone()],
            body: app(
                "+",
                vec![Liquid::variable(x.clone()), Liquid::variable(y.clone())],
            ),
            implicit: false,
        };
        let swapped = p
            .apply(
                &[Liquid::variable(y.clone()), Liquid::variable(x.clone())],
                &mut FreshCounter::default(),
            )
            .unwrap();
        assert_eq!(
            swapped,
            app("+", vec![Liquid::variable(y), Liquid::variable(x)])
        );
        assert_eq!(
            p.apply(&[], &mut FreshCounter::default()),
            Err(AstError::ValueError)
        );
    }
    #[test]
    fn existential_binders_are_flat_and_ordered() {
        let a = (Name::new("a", 1), Type::builtin("Int"));
        let b = (Name::new("b", 2), Type::builtin("Bool"));
        let body = Type::builtin("Int");
        let nested = body
            .clone()
            .with_binders(vec![b.clone()])
            .with_binders(vec![a.clone()]);
        let flat = body.with_binders(vec![a, b]);
        assert_eq!(nested, flat);
        assert!(nested.valid());
    }
}
