//! Core typing contexts, primitive signatures, and type instantiation.
//! These are typing inputs, never a proof or a trusted compiled artifact.
use crate::{
    ast::{AstError, Liquid, LiquidNode, Literal, Predicate, Type, TypeNode, default_location},
    bindings::{Binder, BinderData, Scope, SharedName},
    core_bind::ensure_builtin_entries,
    kind::Kind,
    multiplicity::Multiplicity,
    name::{FreshCounter, Name},
};
use std::{collections::HashSet, rc::Rc};

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TypingError {
    Assertion,
    Value(String),
    Liquid(String),
    Index,
    UnableToLiquefy,
    ResourceLimit,
}
impl From<AstError> for TypingError {
    fn from(e: AstError) -> Self {
        match e {
            AstError::AssertionError => Self::Assertion,
            AstError::ValueError => Self::Value("invalid AST".into()),
        }
    }
}
pub type Result<T> = std::result::Result<T, TypingError>;
pub struct TypingContext {
    pub scope: Scope<Type>,
    trusted_names: Rc<HashSet<Name>>,
    identity: Rc<()>,
}
impl TypingContext {
    pub fn new(mut entries: Vec<Binder<Type>>) -> Self {
        ensure_builtin_entries(&mut entries);
        Self {
            scope: Scope::new(entries),
            trusted_names: Rc::default(),
            identity: Rc::new(()),
        }
    }
    /// A context already initialized with its builtin constructor entries.
    pub fn from_initialized_scope(scope: Scope<Type>) -> Self {
        Self {
            scope,
            trusted_names: Rc::default(),
            identity: Rc::new(()),
        }
    }
    pub fn snapshot(&self) -> Self {
        Self {
            scope: self.scope.snapshot(),
            trusted_names: self.trusted_names.clone(),
            identity: self.identity.clone(),
        }
    }
    /// Identity of the source lexical context; snapshots are aliases, a
    /// new binding is a distinct context. Used only for grammar component
    /// reuse, never as a proof or trust key.
    pub(crate) fn identity(&self) -> std::rc::Weak<()> {
        Rc::downgrade(&self.identity)
    }
    pub fn is_trusted(&self, name: &Name) -> bool {
        self.trusted_names.contains(name)
    }
    pub fn with_binding(&self, name: Name, data: BinderData<Type>) -> Self {
        Self {
            scope: self
                .scope
                .with_binding(Binder::new(SharedName::new(name), data)),
            trusted_names: self.trusted_names.clone(),
            identity: Rc::new(()),
        }
    }
    pub fn with_var(&self, name: Name, ty: Type) -> Self {
        self.with_binding(name, BinderData::Variable(ty))
    }
    /// Rebuild a derived lexical scope without changing the verifier's
    /// trusted-name set. With unchanged entries callers use snapshot instead.
    pub(crate) fn with_scope_entries(&self, entries: Vec<Binder<Type>>) -> Self {
        Self {
            scope: Scope::new(entries),
            trusted_names: self.trusted_names.clone(),
            identity: Rc::new(()),
        }
    }

    /// Keep the exact trusted signature set while deriving a new source
    /// PBT generation/validation context. Only unavailable executable
    /// declarations are removed; logical declarations remain visible.
    pub(crate) fn property_context(
        &self,
        unavailable: &HashSet<Name>,
        values: &[(Name, Type)],
    ) -> Self {
        let mut entries = self
            .scope
            .entries()
            .into_iter()
            .filter(|b| {
                !matches!(b.data(), BinderData::Variable(_))
                    || !unavailable.contains(&b.name().value())
            })
            .collect::<Vec<_>>();
        let mut known = entries
            .iter()
            .filter(|b| matches!(b.data(), BinderData::Variable(_)))
            .map(|b| b.name().value())
            .collect::<HashSet<_>>();
        for (name, ty) in values {
            if !unavailable.contains(name) && known.insert(name.clone()) {
                entries.push(Binder::new(
                    SharedName::new(name.clone()),
                    BinderData::Variable(ty.clone()),
                ));
            }
        }
        Self {
            scope: Scope::new(entries),
            trusted_names: self.trusted_names.clone(),
            identity: Rc::new(()),
        }
    }

    /// Source synthesis replaces the exact recursive declaration in its
    /// existing lexical position, retaining every other binder and the
    /// context's established trusted names. This is a new grammar scope.
    pub(crate) fn replace_recursive_binding(&self, target: &Name, hypothesis: &Type) -> Self {
        Self {
            scope: Scope::new(
                self.scope
                    .entries()
                    .into_iter()
                    .map(|b| {
                        if b.name().value() == *target {
                            Binder::new(
                                SharedName::new(target.clone()),
                                BinderData::Variable(hypothesis.clone()),
                            )
                        } else {
                            b
                        }
                    })
                    .collect(),
            ),
            trusted_names: self.trusted_names.clone(),
            identity: Rc::new(()),
        }
    }

    /// Predicate arguments are erased; logical parameters may be used there,
    /// not in executable terms.
    pub fn predicate_context(&self) -> Self {
        Self {
            scope: Scope::new(
                self.scope
                    .entries()
                    .into_iter()
                    .map(|b| match b.data() {
                        BinderData::Refinement(t) => Binder::new(b.name(), BinderData::Variable(t)),
                        _ => b,
                    })
                    .collect(),
            ),
            trusted_names: self.trusted_names.clone(),
            identity: Rc::new(()),
        }
    }
    pub fn typevars(&self) -> Vec<(Name, Kind)> {
        self.scope
            .entries()
            .iter()
            .filter_map(|b| match b.data() {
                BinderData::TypeVariable(k) => Some((b.name().value(), k)),
                _ => None,
            })
            .collect()
    }
    pub fn vars(&self) -> Vec<(Name, Type)> {
        self.scope
            .entries()
            .iter()
            .filter_map(|b| match b.data() {
                BinderData::Variable(t)
                | BinderData::Uninterpreted(t)
                | BinderData::Reflected { ty: t, .. } => Some((b.name().value(), t)),
                _ => None,
            })
            .collect()
    }
    pub fn concrete_vars(&self) -> Vec<(Name, Type)> {
        let mut latest: Vec<(Name, Type)> = vec![];
        for b in self.scope.entries() {
            let name = b.name().value();
            let index = latest.iter().position(|(n, _)| n.pretty() == name.pretty());
            match b.data() {
                BinderData::Refinement(_) => {
                    if let Some(i) = index {
                        latest.remove(i);
                    }
                }
                BinderData::Variable(t) | BinderData::Reflected { ty: t, .. } => {
                    if let Some(i) = index {
                        latest[i] = (name, t);
                    } else {
                        latest.push((name, t));
                    }
                }
                _ => {}
            }
        }
        latest
    }
    pub fn has_uninterpreted_fun(&self, name: &Name) -> bool {
        self.scope
            .entries()
            .iter()
            .any(|b| b.name().value() == *name && matches!(b.data(), BinderData::Uninterpreted(_)))
    }
    fn constructor(&self, name: &Name) -> Option<BinderData<Type>> {
        self.scope.entries().iter().rev().find_map(|b| {
            let data = b.data();
            (b.name().value() == *name && matches!(data, BinderData::TypeConstructor { .. }))
                .then_some(data)
        })
    }
    pub fn get_type_constructor(&self, name: &Name) -> Option<Vec<Name>> {
        match self.constructor(name)? {
            BinderData::TypeConstructor { args, .. } => {
                Some(args.iter().map(SharedName::value).collect())
            }
            _ => None,
        }
    }
    pub fn datatype_predicate_sorts(&self, ty: &Type) -> Result<Vec<Type>> {
        let TypeNode::Constructor { name, args, .. } = &*ty.node else {
            return Err(TypingError::Assertion);
        };
        let Some(BinderData::TypeConstructor {
            args: formals,
            rforalls,
            ..
        }) = self.constructor(name)
        else {
            return Ok(vec![]);
        };
        rforalls
            .into_iter()
            .map(|(_, mut sort)| {
                for (formal, actual) in formals.iter().zip(args) {
                    sort = type_substitution(&sort, &formal.value(), actual)?;
                }
                Ok(sort)
            })
            .collect()
    }
    pub fn kind_of(&self, ty: &Type) -> Result<Kind> {
        self.kind_of_inner(ty, 0)
    }
    fn kind_of_inner(&self, ty: &Type, depth: usize) -> Result<Kind> {
        if depth > 512 {
            return Err(TypingError::ResourceLimit);
        }
        match &*ty.node {
            TypeNode::Top => Ok(Kind::Base),
            TypeNode::Refined { base, .. } => match &*base.node {
                TypeNode::Constructor { .. } => {
                    if matches!(self.kind_of_inner(base, depth + 1)?, Kind::Arrow(..)) {
                        Err(TypingError::Value(
                            "A type constructor cannot carry a value refinement".into(),
                        ))
                    } else {
                        Ok(Kind::Base)
                    }
                }
                TypeNode::Var { name } => {
                    if self.typevars().contains(&(name.clone(), Kind::Base)) {
                        Ok(Kind::Base)
                    } else {
                        Err(TypingError::Assertion)
                    }
                }
                _ => Err(TypingError::Assertion),
            },
            TypeNode::Var { name } => self
                .typevars()
                .into_iter()
                .find(|(n, _)| n == name)
                .map(|(_, k)| k)
                .ok_or_else(|| TypingError::Value(format!("Type variable {name} is not in scope"))),
            TypeNode::Abstraction { .. } | TypeNode::Polymorphism { .. } => Ok(Kind::Star),
            TypeNode::Constructor { name, args, .. } => {
                let mut k =
                    if let Some((_, k)) = self.typevars().into_iter().find(|(n, _)| n == name) {
                        k
                    } else if let Some(BinderData::TypeConstructor {
                        args, arg_kinds, ..
                    }) = self.constructor(name)
                    {
                        Kind::constructor_kind(
                            if arg_kinds.is_empty() {
                                vec![Kind::Base; args.len()]
                            } else {
                                arg_kinds
                            }
                            .into_iter(),
                        )
                    } else {
                        return Err(TypingError::Value(format!(
                            "Unknown type constructor '{name}'"
                        )));
                    };
                for arg in args {
                    let Kind::Arrow(domain, codomain) = k else {
                        return Err(TypingError::Value(format!(
                            "Ill-kinded type application '{ty}'"
                        )));
                    };
                    if !self.kind_of_inner(arg, depth + 1)?.compatible_with(&domain) {
                        return Err(TypingError::Value(format!(
                            "Ill-kinded type application '{ty}'"
                        )));
                    }
                    k = *codomain;
                }
                Ok(k)
            }
            _ => Err(TypingError::Assertion),
        }
    }
}

pub fn var(name: Name) -> Type {
    Type::new(TypeNode::Var { name }, default_location())
}
pub fn app(fun: Name, args: Vec<Liquid>) -> Liquid {
    Liquid::new(LiquidNode::App { fun, args }, Some(default_location()))
}
pub fn abstraction(name: Name, domain: Type, result: Type) -> Type {
    Type::new(
        TypeNode::Abstraction {
            var_name: name,
            var_type: domain,
            result,
            multiplicity: Multiplicity::Omega,
        },
        default_location(),
    )
}
fn refined(name: Name, base: Type, refinement: Liquid) -> Type {
    Type::new(
        TypeNode::Refined {
            name,
            base,
            refinement,
        },
        default_location(),
    )
}
fn poly(name: Name, body: Type) -> Type {
    Type::new(
        TypeNode::Polymorphism {
            name,
            kind: Kind::Base,
            body,
        },
        default_location(),
    )
}
pub fn prim_literal(literal: Literal, fresh: &mut FreshCounter) -> Type {
    let v = Name::new("v", fresh.fresh());
    let base = Type::builtin(match &literal {
        Literal::Unit => "Unit",
        Literal::Bool(_) => "Bool",
        Literal::Int(_) => "Int",
        Literal::Float(_) => "Float",
        Literal::String(_) => "String",
    });
    let x = Liquid::variable(v.clone());
    let pred = match literal {
        Literal::Bool(true) => x,
        Literal::Bool(false) => app(Name::new("!", 0), vec![x]),
        l => app(Name::new("==", 0), vec![x, Liquid::literal(l)]),
    };
    refined(v, base, pred)
}
pub fn nonzero_refined(ty: Type, fresh: &mut FreshCounter) -> Type {
    let v = Name::new("v", fresh.fresh());
    let pred = app(
        Name::new("!=", 0),
        vec![
            Liquid::variable(v.clone()),
            Liquid::literal(Literal::Int(crate::ast::DecimalInt(0.into()))),
        ],
    );
    refined(v, ty, pred)
}
pub fn binary_type(
    op: Name,
    input: Type,
    output: Type,
    nonzero: bool,
    fresh: &mut FreshCounter,
) -> Type {
    let x = Name::new("x", fresh.fresh());
    let y = Name::new("y", fresh.fresh());
    let z = Name::new("z", fresh.fresh());
    let yty = if nonzero {
        nonzero_refined(input.clone(), fresh)
    } else {
        input.clone()
    };
    let pred = app(
        Name::new("==", 0),
        vec![
            Liquid::variable(z.clone()),
            app(
                op,
                vec![Liquid::variable(x.clone()), Liquid::variable(y.clone())],
            ),
        ],
    );
    abstraction(x, input, abstraction(y, yty, refined(z, output, pred)))
}
pub fn prim_op(op: Name, fresh: &mut FreshCounter) -> Result<Type> {
    let b = Type::builtin("Bool");
    let i = Type::builtin("Int");
    Ok(match op.pretty() {
        "%" => binary_type(op, i.clone(), i, true, fresh),
        "+" | "-" | "*" | "/" | "==" | "!=" | ">" | ">=" | "<" | "<=" => {
            let name = Name::new("a", fresh.fresh());
            let a = var(name.clone());
            let o = if matches!(op.pretty(), "+" | "-" | "*" | "/") {
                a.clone()
            } else {
                b
            };
            let nz = op.pretty() == "/";
            poly(name, binary_type(op, a, o, nz, fresh))
        }
        "&&" | "||" | "-->" => binary_type(op, b.clone(), b, false, fresh),
        "!" => abstraction(Name::new("fresh", fresh.fresh()), b.clone(), b),
        "Set_sng" | "Set_cup" | "Set_cap" | "Set_dif" | "Set_mem" | "Set_sub" => {
            let name = Name::new("_set_a", fresh.fresh());
            let a = var(name.clone());
            let set = Type::new(
                TypeNode::Constructor {
                    name: Name::new("Set", 0),
                    args: vec![a.clone()],
                    refinements: vec![],
                },
                default_location(),
            );
            let body = match op.pretty() {
                "Set_sng" => abstraction(Name::new("x", fresh.fresh()), a, set),
                "Set_mem" => abstraction(
                    Name::new("x", fresh.fresh()),
                    a,
                    abstraction(Name::new("s", fresh.fresh()), set, b),
                ),
                "Set_sub" => binary_type(op, set, b, false, fresh),
                _ => binary_type(op, set.clone(), set, false, fresh),
            };
            poly(name, body)
        }
        _ => return Err(TypingError::Assertion),
    })
}
pub fn liquid_and(a: Liquid, b: Liquid) -> Liquid {
    let yes = Liquid::literal(Literal::Bool(true));
    let no = Liquid::literal(Literal::Bool(false));
    if a.source_eq(&yes) {
        b
    } else if b.source_eq(&yes) || a.source_eq(&no) {
        a
    } else if b.source_eq(&no) {
        b
    } else {
        app(Name::new("&&", 0), vec![a, b])
    }
}
/// The source has two distinct instantiation operations. Ordinary substitution
/// stops at the matching forall and combines any nested refinements; instantiation
/// traverses forall and only combines refinements on the directly replaced variable.
pub fn type_substitution(t: &Type, alpha: &Name, beta: &Type) -> Result<Type> {
    substitute(t, alpha, beta, false, 0)
}
pub fn type_variable_instantiation(t: &Type, alpha: &Name, beta: &Type) -> Result<Type> {
    substitute(t, alpha, beta, true, 0)
}
fn substitute(
    t: &Type,
    alpha: &Name,
    beta: &Type,
    instantiate: bool,
    depth: usize,
) -> Result<Type> {
    if depth > 512 {
        return Err(TypingError::ResourceLimit);
    }
    let rec = |t: &Type| substitute(t, alpha, beta, instantiate, depth + 1);
    let node = match &*t.node {
        TypeNode::Var { name } => {
            return Ok(if name == alpha {
                beta.clone()
            } else {
                t.clone()
            });
        }
        TypeNode::Refined {
            name,
            base,
            refinement,
        } => {
            let city = rec(base)?;
            match &*city.node {
                TypeNode::Refined {
                    name: inner,
                    base,
                    refinement: r,
                } if !instantiate
                    || matches!(&*t.node,TypeNode::Refined{base,..} if matches!(&*base.node, TypeNode::Var{name} if name==alpha)) =>
                {
                    TypeNode::Refined {
                        name: name.clone(),
                        base: base.clone(),
                        refinement: liquid_and(
                            refinement.clone(),
                            r.substitute(&Liquid::variable(name.clone()), inner)?,
                        ),
                    }
                }
                // Instantiation retains malformed refined abstractions from the
                // source; ordinary substitution explicitly rejects them.
                // Neither is a well-formed type or evidence.
                _ if instantiate || !matches!(*city.node, TypeNode::Abstraction { .. }) => {
                    TypeNode::Refined {
                        name: name.clone(),
                        base: city,
                        refinement: refinement.clone(),
                    }
                }
                _ => return Err(TypingError::Assertion),
            }
        }
        TypeNode::Abstraction {
            var_name,
            var_type,
            result,
            multiplicity,
        } => TypeNode::Abstraction {
            var_name: var_name.clone(),
            var_type: rec(var_type)?,
            result: rec(result)?,
            multiplicity: *multiplicity,
        },
        TypeNode::Polymorphism { name, kind, body } => {
            if !instantiate && name == alpha {
                return Ok(t.clone());
            }
            TypeNode::Polymorphism {
                name: name.clone(),
                kind: kind.clone(),
                body: rec(body)?,
            }
        }
        TypeNode::RefinementPolymorphism { name, sort, body } => TypeNode::RefinementPolymorphism {
            name: name.clone(),
            sort: rec(sort)?,
            body: rec(body)?,
        },
        TypeNode::Constructor {
            name,
            args,
            refinements,
        } => {
            let mut args = args.iter().map(rec).collect::<Result<Vec<_>>>()?;
            if name == alpha {
                let actual = if let TypeNode::Refined { base, .. } = &*beta.node {
                    base
                } else {
                    beta
                };
                let name = match &*actual.node {
                    TypeNode::Constructor {
                        name, args: prefix, ..
                    } => {
                        let mut all = prefix.clone();
                        all.append(&mut args);
                        args = all;
                        name.clone()
                    }
                    TypeNode::Var { name } => name.clone(),
                    _ => {
                        return Err(TypingError::Value(format!(
                            "Cannot apply type arguments to {actual}"
                        )));
                    }
                };
                TypeNode::Constructor {
                    name,
                    args,
                    refinements: refinements.clone(),
                }
            } else {
                let refinements = refinements
                    .iter()
                    .map(|p| {
                        Ok(Predicate {
                            parameters: p.parameters.clone(),
                            body: map_sorts(&p.body, &rec, depth + 1)?,
                            implicit: p.implicit,
                        })
                    })
                    .collect::<Result<Vec<_>>>()?;
                TypeNode::Constructor {
                    name: name.clone(),
                    args,
                    refinements,
                }
            }
        }
        _ => return Err(TypingError::Assertion),
    };
    Ok(Type::new(node, t.loc.clone()))
}
fn map_sorts(
    l: &Liquid,
    transform: &impl Fn(&Type) -> Result<Type>,
    depth: usize,
) -> Result<Liquid> {
    if depth > 512 {
        return Err(TypingError::ResourceLimit);
    }
    let node = match &*l.node {
        LiquidNode::App { fun, args } => LiquidNode::App {
            fun: fun.clone(),
            args: args
                .iter()
                .map(|a| map_sorts(a, transform, depth + 1))
                .collect::<Result<_>>()?,
        },
        LiquidNode::Horn { name, argtypes } => LiquidNode::Horn {
            name: name.clone(),
            argtypes: argtypes
                .iter()
                .map(|(a, t)| {
                    let t = transform(t)?;
                    let t = if let TypeNode::Refined { base, .. } = &*t.node {
                        base.clone()
                    } else {
                        t
                    };
                    Ok((map_sorts(a, transform, depth + 1)?, t))
                })
                .collect::<Result<_>>()?,
        },
        _ => return Ok(l.clone()),
    };
    // Source Horn construction constrains literal slots only. Variable
    // slots can retain an out-of-kind sort during raw instantiation; it is
    // not trusted by the verifier. Do not equate this with AST validity.
    if let LiquidNode::Horn { argtypes, .. } = &node {
        for (arg, sort) in argtypes {
            if let LiquidNode::Literal { literal } = &*arg.node {
                let name = match literal {
                    Literal::Bool(_) => "Bool",
                    Literal::Int(_) => "Int",
                    Literal::Float(_) => "Float",
                    Literal::String(_) => "String",
                    Literal::Unit => "Unit",
                };
                if !sort.source_eq(&Type::builtin(name)) {
                    return Err(TypingError::Assertion);
                }
            }
        }
    }
    Ok(Liquid::new(node, l.loc.clone()))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn divisor_is_refined_and_primitive_freshness_is_exact() {
        let mut f = FreshCounter::default();
        let ty = prim_op(Name::new("/", 0), &mut f).unwrap();
        assert_eq!(f.count().to_string(), "5");
        let TypeNode::Polymorphism { body, .. } = &*ty.node else {
            panic!("numeric forall")
        };
        let TypeNode::Abstraction { result, .. } = &*body.node else {
            panic!("first arg")
        };
        let TypeNode::Abstraction { var_type, .. } = &*result.node else {
            panic!("divisor")
        };
        let TypeNode::Refined { refinement, .. } = &*var_type.node else {
            panic!("missing nonzero precondition")
        };
        let LiquidNode::App { fun, args } = &*refinement.node else {
            panic!("nonzero")
        };
        assert_eq!(fun, &Name::new("!=", 0));
        assert!(
            args[1].source_eq(&Liquid::literal(Literal::Int(crate::ast::DecimalInt(
                0.into()
            ))))
        );
    }
    #[test]
    fn substitution_and_instantiation_differ_at_matching_forall() {
        let a = Name::new("a", 10);
        let t = poly(a.clone(), var(a.clone()));
        let b = Type::builtin("Int");
        assert_eq!(type_substitution(&t, &a, &b).unwrap(), t);
        assert_eq!(type_variable_instantiation(&t, &a, &b).unwrap(), poly(a, b));
    }
    #[test]
    fn lexical_context_and_constructor_kind_lookups_are_distinct() {
        let ctx = TypingContext::new(vec![]);
        let x = Name::new("x", 1);
        let ctx = ctx.with_var(x.clone(), Type::builtin("Int"));
        let ctx = ctx.with_var(x.clone(), Type::builtin("Bool"));
        assert_eq!(ctx.scope.type_of(&x), Some(Type::builtin("Int")));
        assert_eq!(
            ctx.concrete_vars(),
            vec![(x.clone(), Type::builtin("Bool"))]
        );
        let ctx = ctx.with_binding(
            x.clone(),
            BinderData::Refinement(abstraction(
                x.clone(),
                Type::builtin("Int"),
                Type::builtin("Bool"),
            )),
        );
        assert!(ctx.concrete_vars().is_empty());
        assert!(!ctx.is_trusted(&x));
        assert_eq!(
            ctx.kind_of(&Type::builtin("Set")).unwrap(),
            Kind::arrow(Kind::Base, Kind::Base)
        );
    }
}
