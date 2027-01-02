//! Native transformation of Lark-equivalent program syntax into semantic
//! surface terms, types and declarations. The reference counter is explicitly
//! threaded through the parse; no implicit Python runtime state.
use crate::{
    ast::{DecimalInt, Literal, default_location},
    core_parser::{ParseError, decode_string},
    kind::Kind,
    location::{Location, Position},
    multiplicity::Multiplicity,
    name::{FreshCounter, Name},
    surface_ast::*,
    surface_parser::{ProgramSyntax, SourcePoint, Span, SurfaceStart, SyntaxKind, parse_syntax},
};
use serde::Serialize;

#[derive(Debug, Serialize)]
pub struct SemanticError {
    pub category: &'static str,
    pub cause: Option<&'static str>,
    pub message: Option<String>,
    pub loc: Option<Location>,
}
impl SemanticError {
    fn invalid(msg: impl Into<String>) -> Self {
        Self {
            category: "NativeTransformError",
            cause: None,
            message: Some(msg.into()),
            loc: None,
        }
    }
    fn resource() -> Box<SemanticError> {
        Box::new(SemanticError {
            category: "ResourceLimit",
            cause: None,
            message: None,
            loc: None,
        })
    }
    fn visit(cause: &'static str) -> Self {
        Self {
            category: "VisitError",
            cause: Some(cause),
            message: None,
            loc: None,
        }
    }
    fn aeon(category: &'static str, msg: &str, loc: Location) -> Self {
        Self {
            category,
            cause: None,
            message: Some(msg.into()),
            loc: Some(loc),
        }
    }
}
impl std::fmt::Display for SemanticError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "{}: {}",
            self.category,
            self.message.as_deref().unwrap_or(self.cause.unwrap_or(""))
        )
    }
}
impl std::error::Error for SemanticError {}
#[derive(Debug)]
pub enum SurfaceError {
    Syntax(Box<ParseError>),
    Semantic(Box<SemanticError>),
}
impl std::fmt::Display for SurfaceError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Syntax(e) => e.fmt(f),
            Self::Semantic(e) => e.fmt(f),
        }
    }
}
impl std::error::Error for SurfaceError {}
type R<T> = Result<T, Box<SemanticError>>;
fn invalid(msg: impl Into<String>) -> Box<SemanticError> {
    Box::new(SemanticError::invalid(msg))
}
fn visit(cause: &'static str) -> Box<SemanticError> {
    Box::new(SemanticError::visit(cause))
}
fn at(span: Option<Span>, file: &str) -> Location {
    match span {
        Some(Span(SourcePoint(l, c, _), SourcePoint(el, ec, _))) => Location::File {
            file: file.into(),
            start: Position { line: l, column: c },
            end: Position {
                line: el,
                column: ec,
            },
        },
        None => default_location(),
    }
}
#[derive(Debug)]
struct Arg {
    name: Name,
    ty: SType,
    mult: Multiplicity,
    instance: bool,
}
#[derive(Debug)]
enum Decl {
    Def(Box<Definition>),
    Type(Box<TypeDecl>),
    Inductive(Box<InductiveDecl>),
    Class(Box<ClassDecl>),
    Instance(Box<InstanceDecl>),
    Namespace(String, Vec<Decl>),
    Export(Option<String>, Vec<String>),
    Group(Vec<Decl>),
}
#[derive(Debug)]
enum V {
    Missing,
    Text(String),
    Name(Name),
    Bool(bool),
    Type(SType),
    Term(STerm),
    Kind(Kind),
    List(Vec<V>),
    Arg(Arg),
    TypeBinder(Name, SType),
    KindBinder(Name, Kind),
    Branch(SMatchBranch),
    Decl(Decl),
    Import(ImportAe),
    Decorator(Decorator),
    NamedArg(Name, STerm),
    ClassMethod(ClassMethod),
    InstanceMethod(InstanceMethod),
    Calc(Option<STerm>, STerm, STerm),
    Program(Box<Program>),
}
macro_rules! accessor {
    ($fn:ident,$variant:ident,$t:ty) => {
        fn $fn(self) -> R<$t> {
            if let Self::$variant(v) = self {
                Ok(v)
            } else {
                Err(invalid(concat!("expected ", stringify!($variant))))
            }
        }
    };
}
impl V {
    accessor!(text, Text, String);
    accessor!(ty, Type, SType);
    accessor!(term, Term, STerm);
    accessor!(kind, Kind, Kind);
    accessor!(list, List, Vec<V>);
    accessor!(branch, Branch, SMatchBranch);
    accessor!(arg, Arg, Arg);
    accessor!(decl, Decl, Decl);
    accessor!(import, Import, ImportAe);
    accessor!(decorator, Decorator, Decorator);
    accessor!(class_method, ClassMethod, ClassMethod);
    accessor!(instance_method, InstanceMethod, InstanceMethod);
    fn name(self) -> R<Name> {
        match self {
            Self::Name(n) => Ok(n),
            Self::Text(t) => Ok(Name::unresolved(&t)),
            _ => Err(invalid("expected identifier")),
        }
    }
    fn optional_term(self) -> R<Option<STerm>> {
        if matches!(self, Self::Missing) {
            Ok(None)
        } else {
            self.term().map(Some)
        }
    }
    fn type_binder(self) -> R<(Name, SType)> {
        if let Self::TypeBinder(n, t) = self {
            Ok((n, t))
        } else {
            Err(invalid("expected type binder"))
        }
    }
    fn kind_binder(self) -> R<(Name, Kind)> {
        if let Self::KindBinder(n, k) = self {
            Ok((n, k))
        } else {
            Err(invalid("expected kind binder"))
        }
    }
    fn calc(self) -> R<(Option<STerm>, STerm, STerm)> {
        if let Self::Calc(l, r, p) = self {
            Ok((l, r, p))
        } else {
            Err(invalid("expected calc step"))
        }
    }
    fn def(self) -> R<Definition> {
        if let Self::Decl(Decl::Def(d)) = self {
            Ok(*d)
        } else {
            Err(invalid("expected definition"))
        }
    }
}
struct Args(std::vec::IntoIter<V>);
impl Args {
    fn next(&mut self) -> R<V> {
        self.0
            .next()
            .ok_or_else(|| invalid("missing syntax argument"))
    }
    fn rest(self) -> Vec<V> {
        self.0.collect()
    }
    fn len(&self) -> usize {
        self.0.len()
    }
    fn name(&mut self) -> R<Name> {
        self.next()?.name()
    }
    fn text(&mut self) -> R<String> {
        self.next()?.text()
    }
    fn term(&mut self) -> R<STerm> {
        self.next()?.term()
    }
    fn ty(&mut self) -> R<SType> {
        self.next()?.ty()
    }
    fn list<T>(&mut self, f: impl FnMut(V) -> R<T>) -> R<Vec<T>> {
        self.next()?.list()?.into_iter().map(f).collect()
    }
    fn mult(&mut self) -> R<Multiplicity> {
        self.text()?.parse().map_err(|_| visit("ValueError"))
    }
}
fn binop(op: &str, a: STerm, b: STerm, loc: &Location) -> STerm {
    STerm::app(
        STerm::app(STerm::var(Name::new(op, 0), loc.clone()), a, loc.clone()),
        b,
        loc.clone(),
    )
}
fn unit(loc: Location) -> STerm {
    STerm::literal(Literal::Unit, "Unit", loc)
}
fn proposition(goal: STerm, loc: Location, fresh: &mut FreshCounter) -> SType {
    SType::new(
        STypeNode::SRefinedType {
            name: Name::new("_proof", fresh.fresh()),
            ty: SType::literal_builtin("Unit"),
            refinement: goal,
        },
        loc,
    )
}
fn sequence(bindings: Vec<(Name, Option<STerm>)>, value: STerm, loc: &Location) -> R<STerm> {
    // Surface proof blocks can expand a shallow syntax list into a long
    // recursive let chain. Keep resource rejection distinct from proof failure.
    if bindings.len() > 512 {
        return Err(SemanticError::resource());
    }
    Ok(bindings.into_iter().rev().fold(value, |body, (name, v)| {
        STerm::let_(name, v, body, Multiplicity::Omega, loc.clone())
    }))
}
fn calc(
    steps: Vec<(Option<STerm>, STerm, STerm)>,
    loc: &Location,
    fresh: &mut FreshCounter,
) -> R<STerm> {
    let mut previous: Option<STerm> = None;
    let mut first: Option<STerm> = None;
    let mut bindings = vec![];
    for (left, right, proof) in steps {
        let left = left.or_else(|| previous.clone()).ok_or_else(|| {
            Box::new(SemanticError::aeon(
                "ProofElaborationError",
                "The first calc step must specify its left-hand side.",
                loc.clone(),
            ))
        })?;
        if first.is_none() {
            first = Some(left.clone());
        } else if let Some(prev) = previous.as_ref()
            && !left.source_eq(prev)
        {
            let name = Name::new("_calc_join", fresh.fresh());
            let p = proposition(
                binop("==", prev.clone(), left.clone(), loc),
                loc.clone(),
                fresh,
            );
            bindings.push((
                name,
                Some(STerm::annotate(unit(loc.clone()), p, loc.clone())),
            ));
        }
        bindings.push((Name::new("_calc_left", fresh.fresh()), Some(left.clone())));
        bindings.push((Name::new("_calc_right", fresh.fresh()), Some(right.clone())));
        let name = Name::new("_calc_step", fresh.fresh());
        let p = proposition(binop("==", left, right.clone(), loc), loc.clone(), fresh);
        bindings.push((name, Some(STerm::annotate(proof, p, loc.clone()))));
        previous = Some(right);
    }
    let final_goal = binop(
        "==",
        first.ok_or_else(|| invalid("empty calc"))?,
        previous.ok_or_else(|| invalid("empty calc"))?,
        loc,
    );
    Ok(STerm::annotate(
        sequence(bindings, unit(loc.clone()), loc)?,
        proposition(final_goal, loc.clone(), fresh),
        loc.clone(),
    ))
}
fn call(
    qualifier: &str,
    name: &str,
    values: impl IntoIterator<Item = STerm>,
    loc: &Location,
) -> STerm {
    values
        .into_iter()
        .fold(STerm::qualified(qualifier, name, loc.clone()), |f, a| {
            STerm::app(f, a, loc.clone())
        })
}
fn array_literal(items: Vec<STerm>, loc: &Location) -> STerm {
    if items.is_empty() {
        return call("Array", "mk_empty", [unit(loc.clone())], loc);
    }
    let mut chunks = vec![];
    let mut iter = items.into_iter();
    while iter.len() > 0 {
        let arity = (1usize << (usize::BITS - iter.len().leading_zeros() - 1)).min(32);
        chunks.push(call(
            "Array",
            &format!("mk_{arity}"),
            iter.by_ref().take(arity),
            loc,
        ));
    }
    while chunks.len() > 1 {
        let mut iter = chunks.into_iter();
        chunks = vec![];
        while let Some(left) = iter.next() {
            chunks.push(if let Some(right) = iter.next() {
                call("Array", "mk_concat", [left, right], loc)
            } else {
                left
            });
        }
    }
    chunks.pop().expect("nonempty array literal")
}
fn ctor_parts(text: String, qualified: bool, anonymous: bool) -> R<(Name, Option<String>)> {
    if qualified {
        let (q, n) = text
            .split_once('.')
            .ok_or_else(|| invalid("qualified pattern"))?;
        Ok((Name::unresolved(n), Some(q.into())))
    } else if anonymous {
        Ok((
            Name::unresolved(
                text.strip_prefix('.')
                    .ok_or_else(|| invalid("anonymous pattern"))?,
            ),
            None,
        ))
    } else {
        Ok((Name::unresolved(&text), None))
    }
}
fn args_into(def: &mut Definition, args: Vec<Arg>) {
    for a in args {
        def.args.push((a.name, a.ty));
        def.arg_multiplicities.push(a.mult);
        def.instance_flags.push(a.instance);
    }
}
fn prefix_name(n: &mut Name, prefix: &str) {
    if !prefix.is_empty() {
        *n = Name::new(&format!("{prefix}.{}", n.pretty()), n.id().clone())
    }
}
fn flatten(p: &mut Program, decl: Decl, prefix: &str) {
    match decl {
        Decl::Def(mut d) => {
            prefix_name(&mut d.name, prefix);
            p.definitions.push(*d);
        }
        Decl::Type(mut d) => {
            prefix_name(&mut d.name, prefix);
            p.type_decls.push(*d);
        }
        Decl::Inductive(mut d) => {
            prefix_name(&mut d.name, prefix);
            p.inductive_decls.push(*d);
        }
        Decl::Class(mut d) => {
            prefix_name(&mut d.name, prefix);
            p.class_decls.push(*d);
        }
        Decl::Instance(d) => p.instance_decls.push(*d),
        Decl::Namespace(path, decls) => {
            let nested = if prefix.is_empty() {
                path
            } else {
                format!("{prefix}.{path}")
            };
            for d in decls {
                flatten(p, d, &nested)
            }
        }
        Decl::Group(decls) => {
            for d in decls {
                flatten(p, d, prefix)
            }
        }
        Decl::Export(None, names) => p.export_names.extend(names),
        Decl::Export(Some(m), names) => p.reexports.push((m, names)),
    }
}
/// Parse a genuine program string; syntax and semantic failures remain distinct.
pub fn parse_program(
    source: &str,
    filename: &str,
    fresh: &mut FreshCounter,
) -> Result<Program, SurfaceError> {
    match parse_value(source, filename, fresh, SurfaceStart::Program)? {
        V::Program(p) => Ok(*p),
        _ => Err(SurfaceError::Semantic(invalid("expected program root"))),
    }
}
pub fn parse_expression(
    source: &str,
    filename: &str,
    fresh: &mut FreshCounter,
) -> Result<STerm, SurfaceError> {
    parse_value(source, filename, fresh, SurfaceStart::Expression)?
        .term()
        .map_err(SurfaceError::Semantic)
}
pub fn parse_type(
    source: &str,
    filename: &str,
    fresh: &mut FreshCounter,
) -> Result<SType, SurfaceError> {
    parse_value(source, filename, fresh, SurfaceStart::Type)?
        .ty()
        .map_err(SurfaceError::Semantic)
}
fn parse_value(
    source: &str,
    filename: &str,
    fresh: &mut FreshCounter,
    start: SurfaceStart,
) -> Result<V, SurfaceError> {
    let tree = parse_syntax(source, start).map_err(|e| SurfaceError::Syntax(Box::new(e)))?;
    transform(&tree, filename, fresh).map_err(SurfaceError::Semantic)
}
fn transform(tree: &ProgramSyntax, filename: &str, fresh: &mut FreshCounter) -> R<V> {
    // Visit only visible syntax-tree children in reference left-to-right
    // postorder. The arena also includes discarded punctuation and inlined
    // nodes; executing their actions would allocate fresh names twice.
    let mut stack = vec![(tree.root, false, 0usize)];
    let mut values: Vec<Option<V>> = (0..tree.nodes.len()).map(|_| None).collect();
    while let Some((id, visited, depth)) = stack.pop() {
        if depth > 512 {
            return Err(SemanticError::resource());
        }
        let n = &tree.nodes[id];
        if !visited {
            stack.push((id, true, depth));
            stack.extend(n.children.iter().rev().map(|&c| (c, false, depth + 1)));
            continue;
        }
        let v = match &n.kind {
            SyntaxKind::Missing => V::Missing,
            SyntaxKind::Token { name, text } => {
                if name == "ESCAPED_STRING" {
                    V::Text(decode_string(text).map_err(|e| {
                        if e.category == "UnsupportedScalar" {
                            Box::new(SemanticError {
                                category: "UnsupportedScalar",
                                cause: None,
                                message: None,
                                loc: None,
                            })
                        } else {
                            visit("SyntaxError")
                        }
                    })?)
                } else {
                    V::Text(text.clone())
                }
            }
            SyntaxKind::Rule { name } => {
                let children = n
                    .children
                    .iter()
                    .map(|&i| {
                        values[i]
                            .take()
                            .ok_or_else(|| invalid("missing transformed child"))
                    })
                    .collect::<R<Vec<_>>>()?;
                reduce(name, children, at(n.span, filename), fresh)?
            }
        };
        values[id] = Some(v);
    }
    values[tree.root]
        .take()
        .ok_or_else(|| invalid("missing syntax root"))
}
fn reduce(rule: &str, children: Vec<V>, loc: Location, fresh: &mut FreshCounter) -> R<V> {
    use STermNode::*;
    use STypeNode::*;
    let mut a = Args(children.into_iter());
    let omega = Multiplicity::Omega;
    let v = match rule {
        "same"
        | "type_name"
        | "inst_constraint"
        | "decreasing_by_list"
        | "positional_macro_arg"
        | "proof_exact"
        | "proof_block"
        | "by_body_paren" => a.next()?,
        "list" | "empty_list" | "args" | "macros" | "macro_args" | "class_supers"
        | "decreasing_exprs" | "decreasing_by_none" => V::List(a.rest()),
        "module_path" => V::Text(
            a.rest()
                .into_iter()
                .map(V::text)
                .collect::<R<Vec<_>>>()?
                .join("."),
        ),
        "public_visibility" => V::Bool(false),
        "private_visibility" => V::Bool(true),
        "inst_name_none" => V::Missing,
        "inst_name_given" => V::Name(a.name()?),
        "base_kind" => V::Kind(Kind::Base),
        "star_kind" => V::Kind(Kind::Star),
        "arrow_kind" => V::Kind(Kind::arrow(a.next()?.kind()?, a.next()?.kind()?)),
        "simple_t" => {
            let n = a.text()?;
            V::Type(
                if [
                    "Top", "Bool", "Int", "Float", "String", "Unit", "Set", "Tensor",
                ]
                .contains(&n.as_str())
                {
                    if n == "Set" {
                        SType::constructor(Name::new(&n, 0), vec![SType::builtin("Int")])
                    } else {
                        SType::builtin(&n)
                    }
                } else {
                    SType::var(Name::unresolved(&n))
                },
            )
        }
        "constructor_t" => {
            let n = a.name()?;
            V::Type(SType::constructor(
                n,
                a.rest().into_iter().map(V::ty).collect::<R<_>>()?,
            ))
        }
        "constraint_type" => V::Type(SType::constructor(a.name()?, a.list(V::ty)?)),
        "refined_t" => V::Type(SType::refined(a.name()?, a.ty()?, a.term()?)),
        "abstraction_t"
        | "mult_abstraction_t"
        | "abstraction_refined_t"
        | "mult_abstraction_refined_t" => {
            let m = if rule.starts_with("mult_") {
                a.mult()?
            } else {
                omega
            };
            let n = a.name()?;
            let mut t = a.ty()?;
            if rule.contains("_refined") {
                t = SType::refined(n.clone(), t, a.term()?);
            }
            V::Type(SType::abstraction(n, t, a.ty()?, m))
        }
        "polymorphism_t" => V::Type(SType::synthetic(STypePolymorphism {
            name: a.name()?,
            kind: a.next()?.kind()?,
            body: a.ty()?,
        })),
        "refinement_polymorphism_t" => V::Type(SType::synthetic(SRefinementPolymorphism {
            name: a.name()?,
            sort: a.ty()?,
            body: a.ty()?,
        })),
        "pred_sort" => {
            let mut types = a.rest().into_iter().map(V::ty).collect::<R<Vec<_>>>()?;
            let result = types.pop().ok_or_else(|| invalid("predicate sort"))?;
            V::Type(types.into_iter().rev().fold(result, |result, d| {
                SType::abstraction(Name::unresolved("_"), d, result, omega)
            }))
        }
        "base_angle_refined_t" => {
            let base = a.text()?;
            let pred = a.name()?;
            let base = if [
                "Top", "Bool", "Int", "Float", "String", "Unit", "Set", "Tensor",
            ]
            .contains(&base.as_str())
            {
                SType::builtin(&base)
            } else {
                SType::var(Name::unresolved(&base))
            };
            let name = Name::unresolved(&format!("_r{}", fresh.fresh()));
            let p = STerm::app(
                STerm::var(pred, default_location()),
                STerm::var(name.clone(), default_location()),
                default_location(),
            );
            V::Type(SType::refined(name, base, p))
        }
        "apply_type_left" | "apply_type_right" => {
            let (constructor, arguments) = if rule == "apply_type_right" {
                let arg = a.ty()?;
                (a.ty()?, vec![arg])
            } else {
                (a.ty()?, a.rest().into_iter().map(V::ty).collect::<R<_>>()?)
            };
            let node = match &*constructor.node {
                STypeVar { name } => STypeConstructor {
                    name: name.clone(),
                    args: arguments,
                    refinements: vec![],
                },
                STypeConstructor {
                    name,
                    args,
                    refinements,
                } => {
                    let mut all = args.clone();
                    all.extend(arguments);
                    STypeConstructor {
                        name: name.clone(),
                        args: all,
                        refinements: refinements.clone(),
                    }
                }
                _ => {
                    return Err(Box::new(SemanticError::aeon(
                        "TypeApplicationSyntaxError",
                        "Type application requires a named type constructor.",
                        loc,
                    )));
                }
            };
            V::Type(SType::new(node, loc))
        }
        "datatype_refinement_t" => {
            let t = a.ty()?;
            let p = a.term()?;
            let node = match &*t.node {
                STypeVar { name } => STypeConstructor {
                    name: name.clone(),
                    args: vec![],
                    refinements: vec![p],
                },
                STypeConstructor {
                    name,
                    args,
                    refinements,
                } => {
                    let mut ps = refinements.clone();
                    ps.push(p);
                    STypeConstructor {
                        name: name.clone(),
                        args: args.clone(),
                        refinements: ps,
                    }
                }
                _ => return Err(visit("ValueError")),
            };
            V::Type(SType::new(node, t.loc))
        }
        "int_lit" => {
            let txt = a.text()?;
            if txt.len() > 4300 {
                return Err(visit("ValueError"));
            }
            V::Term(STerm::literal(
                Literal::Int(DecimalInt(txt.parse().map_err(|_| visit("ValueError"))?)),
                "Int",
                loc,
            ))
        }
        "float_lit" => V::Term(STerm::literal(
            Literal::from_float(a.text()?.parse().map_err(|_| visit("ValueError"))?),
            "Float",
            loc,
        )),
        "bool_lit" => V::Term(STerm::literal(
            Literal::Bool(a.text()? == "true"),
            "Bool",
            loc,
        )),
        "string_lit" => V::Term(STerm::literal(Literal::String(a.text()?), "String", loc)),
        "var" => V::Term(STerm::var(a.name()?, loc)),
        "var_op" => {
            let s = a.text()?;
            let op = &s[1..s.len() - 1];
            let op = match op {
                "=" => "==",
                "≠" => "!=",
                "≤" => "<=",
                ">=" | "≥" => ">=",
                x => x,
            };
            V::Term(STerm::var(Name::unresolved(op), loc))
        }
        "qualified_var" => {
            let s = a.text()?;
            let (q, n) = s
                .rsplit_once('.')
                .ok_or_else(|| invalid("qualified variable"))?;
            V::Term(STerm::qualified(q, n, loc))
        }
        "hole" => V::Term(STerm::new(
            SHole {
                name: Name::unresolved(&a.text()?[1..]),
            },
            loc,
        )),
        "anon_constructor" => V::Term(STerm::new(
            SAnonConstructor {
                name: a.text()?[1..].into(),
            },
            loc,
        )),
        "method_access" => {
            let r = a.term()?;
            let method = Name::unresolved(&a.text()?[1..]);
            V::Term(STerm::app(
                STerm::new(SMethodSelector { method }, loc.clone()),
                r,
                loc,
            ))
        }
        "annotation" => V::Term(STerm::annotate(a.term()?, a.ty()?, loc)),
        "minus" => {
            let t = a.term()?;
            V::Term(
                if let SLiteral {
                    value: Literal::Int(n),
                    ty,
                } = &*t.node
                {
                    STerm::new(
                        SLiteral {
                            value: Literal::Int(DecimalInt(-n.0.clone())),
                            ty: ty.clone(),
                        },
                        loc,
                    )
                } else {
                    binop(
                        "-",
                        STerm::literal(
                            Literal::Int(DecimalInt(0.into())),
                            "Int",
                            default_location(),
                        ),
                        t,
                        &loc,
                    )
                },
            )
        }
        "nnot" => V::Term(STerm::app(
            STerm::var(Name::new("!", 0), loc.clone()),
            a.term()?,
            loc,
        )),
        "binop_eq" | "binop_neq" | "binop_and" | "binop_or" | "binop_lt" | "binop_le"
        | "binop_gt" | "binop_ge" | "binop_imp" | "binop_plus" | "binop_minus" | "binop_mult"
        | "binop_div" | "binop_mod" => {
            let op = match rule {
                "binop_eq" => "==",
                "binop_neq" => "!=",
                "binop_and" => "&&",
                "binop_or" => "||",
                "binop_lt" => "<",
                "binop_le" => "<=",
                "binop_gt" => ">",
                "binop_ge" => ">=",
                "binop_imp" => "-->",
                "binop_plus" => "+",
                "binop_minus" => "-",
                "binop_mult" => "*",
                "binop_div" => "/",
                _ => "%",
            };
            V::Term(binop(op, a.term()?, a.term()?, &loc))
        }
        "application_e" | "binop_dollar" => V::Term(STerm::app(a.term()?, a.term()?, loc)),
        "reverse_application_e" => {
            let x = a.term()?;
            V::Term(STerm::app(a.term()?, x, loc))
        }
        "abstraction_e" => V::Term(STerm::new(
            SAbstraction {
                var_name: a.name()?,
                body: a.term()?,
            },
            loc,
        )),
        "abstraction_et" => {
            let n = a.name()?;
            let ty = a.ty()?;
            let body = a.term()?;
            let tt = SType::abstraction(
                n.clone(),
                ty,
                SType::var(Name::new("?t", fresh.fresh())),
                omega,
            );
            V::Term(STerm::annotate(
                STerm::synthetic(SAbstraction { var_name: n, body }),
                tt,
                default_location(),
            ))
        }
        "tabstraction_e" => V::Term(STerm::new(
            STypeAbstraction {
                name: a.name()?,
                kind: a.next()?.kind()?,
                body: a.term()?,
            },
            loc,
        )),
        "rabstraction_e" => V::Term(STerm::new(
            SRefinementAbstraction {
                name: a.name()?,
                sort: a.ty()?,
                body: a.term()?,
            },
            loc,
        )),
        "type_application_e" => V::Term(STerm::new(
            STypeApplication {
                body: a.term()?,
                ty: a.ty()?,
            },
            loc,
        )),
        "refinement_application_e" => V::Term(STerm::new(
            SRefinementApplication {
                body: a.term()?,
                refinement: a.term()?,
            },
            loc,
        )),
        "let_e" | "mult_let_e" => {
            let m = if rule.starts_with("mult_") {
                a.mult()?
            } else {
                omega
            };
            V::Term(STerm::let_(a.name()?, Some(a.term()?), a.term()?, m, loc))
        }
        "rec_e" | "mult_rec_e" | "rec_refined_e" | "mult_rec_refined_e" => {
            let m = if rule.starts_with("mult_") {
                a.mult()?
            } else {
                omega
            };
            let n = a.name()?;
            let mut ty = a.ty()?;
            if rule.contains("_refined") {
                ty = SType::refined(n.clone(), ty, a.term()?);
            }
            V::Term(STerm::new(
                SRec {
                    var_name: n,
                    var_type: ty,
                    var_value: a.term()?,
                    body: a.term()?,
                    decreasing_by: vec![],
                    multiplicity: m,
                    mutual_group_id: None,
                    companions: vec![],
                },
                loc,
            ))
        }
        "if_e" => V::Term(STerm::new(
            SIf {
                cond: a.term()?,
                then: a.term()?,
                otherwise: a.term()?,
            },
            loc,
        )),
        "let_pat_e"
        | "let_pat_qualified_e"
        | "let_pat_anon_e"
        | "match_branch"
        | "match_branch_qualified"
        | "match_branch_anon" => {
            let (constructor, qualifier) =
                ctor_parts(a.text()?, rule.contains("qualified"), rule.contains("anon"))?;
            let binders = a.list(V::name)?;
            if rule.starts_with("let_") {
                let scrutinee = a.term()?;
                let branch = SMatchBranch {
                    constructor,
                    binders,
                    body: a.term()?,
                    qualifier,
                    loc: loc.clone(),
                };
                V::Term(STerm::new(
                    SMatch {
                        scrutinee,
                        branches: vec![branch],
                    },
                    loc,
                ))
            } else {
                V::Branch(SMatchBranch {
                    constructor,
                    binders,
                    body: a.term()?,
                    qualifier,
                    loc,
                })
            }
        }
        "match_e" | "proof_cases" => V::Term(STerm::new(
            SMatch {
                scrutinee: a.term()?,
                branches: a.list(V::branch)?,
            },
            loc,
        )),
        "proof_induction" => V::Term(STerm::new(
            SInduction {
                scrutinee: a.name()?,
                branches: a.list(V::branch)?,
            },
            loc,
        )),
        "list_literal" => {
            let items = a.list(V::term)?;
            if items.len() > 256 {
                return Err(SemanticError::resource());
            }
            V::Term(
                items
                    .into_iter()
                    .rev()
                    .fold(STerm::qualified("List", "nil", loc.clone()), |r, e| {
                        call("List", "cons", [e, r], &loc)
                    }),
            )
        }
        "array_literal" => V::Term(array_literal(a.list(V::term)?, &loc)),
        "tactic_steps" | "by_body_atomic" => V::List(a.rest()),
        "by_e" | "proof_legacy" => V::Term(STerm::new(
            SBy {
                steps: a.list(V::text)?,
            },
            loc,
        )),
        "proof_eq" | "proof_because" | "proof_qed" => V::Term(call(
            "ProofCombinators",
            match rule {
                "proof_eq" => "eq",
                "proof_because" => "because",
                _ => "qed",
            },
            a.rest().into_iter().map(V::term).collect::<R<Vec<_>>>()?,
            &loc,
        )),
        "proof_smt" => V::Term(unit(loc)),
        "proof_have" => {
            let n = a.name()?;
            let goal = a.term()?;
            let proof = a.term()?;
            let rest = a.term()?;
            V::Term(STerm::let_(
                n,
                Some(STerm::annotate(
                    proof,
                    proposition(goal, loc.clone(), fresh),
                    loc.clone(),
                )),
                rest,
                omega,
                loc,
            ))
        }
        "proof_simp" | "proof_rewrite" => {
            let facts = a.list(V::optional_term)?;
            let label = if rule == "proof_simp" {
                "_fact"
            } else {
                "_rewrite"
            };
            let bindings = facts
                .into_iter()
                .map(|fact| (Name::new(label, fresh.fresh()), fact))
                .collect();
            let rest = if rule == "proof_simp" {
                unit(loc.clone())
            } else {
                a.term()?
            };
            V::Term(sequence(bindings, rest, &loc)?)
        }
        "calc_step" => V::Calc(Some(a.term()?), a.term()?, a.term()?),
        "calc_next" => V::Calc(None, a.term()?, a.term()?),
        "proof_calc" => V::Term(calc(a.list(V::calc)?, &loc, fresh)?),
        "arg" | "mult_arg" | "refined_arg" | "mult_refined_arg" => {
            let mult = if rule.starts_with("mult_") {
                a.mult()?
            } else {
                omega
            };
            let name = a.name()?;
            let mut ty = a.ty()?;
            if rule.contains("refined") {
                ty = SType::refined(name.clone(), ty, a.term()?);
            }
            V::Arg(Arg {
                name,
                ty,
                mult,
                instance: false,
            })
        }
        "instance_arg" => {
            let ty = a.ty()?;
            V::Arg(Arg {
                name: Name::unresolved(&format!("_inst{}", fresh.fresh())),
                ty,
                mult: omega,
                instance: true,
            })
        }
        "inductive_rforall_binding" => V::TypeBinder(a.name()?, a.ty()?),
        "class_param" => V::KindBinder(a.name()?, a.next()?.kind()?),
        "named_macro_arg" => V::NamedArg(a.name()?, a.term()?),
        "macro" => {
            let name = a.name()?;
            let raw = a.next()?.list()?;
            let mut positional = vec![];
            let mut named: Vec<(Name, STerm)> = vec![];
            for v in raw {
                match v {
                    V::NamedArg(n, t) => {
                        if let Some((_, prev)) = named.iter_mut().find(|(k, _)| *k == n) {
                            *prev = t
                        } else {
                            named.push((n, t))
                        }
                    }
                    v => positional.push(v.term()?),
                }
            }
            V::Decorator(Decorator {
                name,
                macro_args: positional,
                named_args: named,
                loc,
            })
        }
        "module_imp" | "module_selective_imp" | "open_imp" => {
            let module_path = a.text()?;
            let alias = if (rule == "module_imp" && a.len() == 1)
                || (rule == "module_selective_imp" && a.len() == 2)
            {
                Some(a.text()?)
            } else {
                None
            };
            let selected_names = if rule == "module_selective_imp" {
                a.list(V::text)?
            } else {
                vec![]
            };
            V::Import(ImportAe {
                module_path,
                selected_names,
                is_open: rule == "open_imp",
                alias,
                loc,
            })
        }
        "export_list" => V::Decl(Decl::Export(None, a.list(V::text)?)),
        "reexport_list" => V::Decl(Decl::Export(Some(a.text()?), a.list(V::text)?)),
        "namespace_block" => {
            let path = a.text()?;
            V::Decl(Decl::Namespace(
                path,
                a.rest().into_iter().map(V::decl).collect::<R<_>>()?,
            ))
        }
        "type_decl"
        | "type_constructor_decl"
        | "linear_type_decl"
        | "linear_type_constructor_decl" => {
            let name = a.name()?;
            let mut args = vec![];
            while a.len() > 1 {
                args.push(a.name()?);
            }
            let rforalls = if a.len() == 1 {
                a.list(V::type_binder)?
            } else {
                vec![]
            };
            V::Decl(Decl::Type(Box::new(TypeDecl {
                name,
                args,
                rforalls,
                loc,
                linear: rule.starts_with("linear"),
                arg_kinds: vec![],
                is_typeclass: false,
            })))
        }
        "def_ind_cons" => {
            let name = a.name()?;
            let args = a.list(V::arg)?;
            let ty = a.ty()?;
            let mut d = Definition::new(name, ty, unit(default_location()), loc);
            args_into(&mut d, args);
            V::Decl(Decl::Def(Box::new(d)))
        }
        "inductive" => V::Decl(Decl::Inductive(Box::new(InductiveDecl {
            name: a.name()?,
            args: a.list(V::name)?,
            rforalls: a.list(V::type_binder)?,
            constructors: a.list(V::def)?,
            measures: a.list(V::def)?,
            loc,
            arg_kinds: vec![],
            is_typeclass: false,
        }))),
        "class_method" | "class_method_default" => {
            let name = a.name()?;
            let ty = a.ty()?;
            let default = if rule.ends_with("default") {
                Some(a.term()?)
            } else {
                None
            };
            V::ClassMethod(ClassMethod {
                name,
                args: vec![],
                ty,
                default,
                arg_multiplicities: vec![],
                loc,
            })
        }
        "class_decl" => V::Decl(Decl::Class(Box::new(ClassDecl {
            name: a.name()?,
            type_params: a.list(V::kind_binder)?,
            supers: a.list(V::ty)?,
            methods: a.list(V::class_method)?,
            loc,
        }))),
        "instance_method" => V::InstanceMethod(InstanceMethod {
            name: a.name()?,
            args: a.list(|v| Ok((v.name()?, None)))?,
            body: a.term()?,
            arg_multiplicities: vec![],
            loc,
        }),
        "instance_decl" => {
            let x = a.next()?;
            let name = if matches!(x, V::Missing) {
                None
            } else {
                Some(x.name()?)
            };
            V::Decl(Decl::Instance(Box::new(InstanceDecl {
                name,
                constraints: a.list(V::ty)?,
                class_name: a.name()?,
                type_args: a.list(V::ty)?,
                methods: a.list(V::instance_method)?,
                loc,
            })))
        }
        "def_cons" | "def_fun_eq" => {
            let private = if matches!(a.0.as_slice().first(), Some(V::Bool(_))) {
                matches!(a.next()?, V::Bool(true))
            } else {
                false
            };
            let decorators = if a.len() == if rule == "def_cons" { 5 } else { 6 } {
                a.list(V::decorator)?
            } else {
                vec![]
            };
            let name = a.name()?;
            let args = if rule == "def_fun_eq" {
                a.list(V::arg)?
            } else {
                vec![]
            };
            let ty = a.ty()?;
            let decr = a.list(V::term)?;
            let body = a.term()?;
            let mut d = Definition::new(name, ty, body, loc);
            d.is_private = private;
            d.decorators = decorators;
            d.decreasing_by = decr;
            args_into(&mut d, args);
            V::Decl(Decl::Def(Box::new(d)))
        }
        "theorem_decl" => {
            let private = matches!(a.next()?, V::Bool(true));
            let name = a.name()?;
            let args = a.list(V::arg)?;
            let goal = a.term()?;
            let decreasing_by = a.list(V::term)?;
            let body = a.term()?;
            let mut d = Definition::new(name, proposition(goal, loc.clone(), fresh), body, loc);
            d.is_private = private;
            d.is_theorem = true;
            d.decreasing_by = decreasing_by;
            args_into(&mut d, args);
            V::Decl(Decl::Def(Box::new(d)))
        }
        "axiom_decl" => {
            let private = matches!(a.next()?, V::Bool(true));
            let name = a.name()?;
            let mut ty = a.ty()?;
            let mut foralls = vec![];
            let mut rforalls = vec![];
            let mut args = vec![];
            while let STypePolymorphism { name, kind, body } = &*ty.node {
                foralls.push((name.clone(), kind.clone()));
                ty = body.clone();
            }
            while let SRefinementPolymorphism { name, sort, body } = &*ty.node {
                rforalls.push((name.clone(), sort.clone()));
                ty = body.clone();
            }
            while let SAbstractionType {
                var_name,
                var_type,
                ty: body,
                multiplicity,
                is_instance,
            } = &*ty.node
            {
                args.push(Arg {
                    name: var_name.clone(),
                    ty: var_type.clone(),
                    mult: *multiplicity,
                    instance: *is_instance,
                });
                ty = body.clone();
            }
            let body = STerm::app(
                STerm::var(Name::unresolved("native"), loc.clone()),
                STerm::literal(Literal::String("()".into()), "String", loc.clone()),
                loc.clone(),
            );
            let mut d = Definition::new(name, ty, body, loc);
            d.is_private = private;
            d.foralls = foralls;
            d.rforalls = rforalls;
            args_into(&mut d, args);
            V::Decl(Decl::Def(Box::new(d)))
        }
        "mutual_block" => {
            let gid = DecimalInt(fresh.fresh());
            let defs = a
                .rest()
                .into_iter()
                .map(|v| {
                    let mut d = v.def()?;
                    d.mutual_group_id = Some(gid.clone());
                    d.is_private = false;
                    d.is_theorem = false;
                    Ok(Decl::Def(Box::new(d)))
                })
                .collect::<R<_>>()?;
            V::Decl(Decl::Group(defs))
        }
        "program" => {
            let imports = a.list(V::import)?;
            let mut p = Program {
                imports,
                ..Program::default()
            };
            for d in a.rest() {
                flatten(&mut p, d.decl()?, "");
            }
            V::Program(Box::new(p))
        }
        _ => return Err(invalid(format!("unported surface action {rule}"))),
    };
    Ok(v)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exact_locations_and_separate_starts() {
        let mut fresh = FreshCounter::default();
        let term = parse_expression("(1 + 2) *\n  3", "origin.ae", &mut fresh).unwrap();
        assert_eq!(
            term.loc,
            Location::File {
                file: "origin.ae".into(),
                start: Position { line: 1, column: 1 },
                end: Position { line: 2, column: 4 }
            }
        );
        let ty = parse_type("Bool |> Set", "origin.ae", &mut fresh).unwrap();
        assert!(
            matches!(&*ty.node,STypeNode::STypeConstructor{name,args,..} if name.pretty()=="Set"&&args.len()==1)
        );
        assert!(matches!(
            parse_type("1", "origin.ae", &mut fresh),
            Err(SurfaceError::Syntax(_))
        ));
        assert!(matches!(
            parse_program("1", "origin.ae", &mut fresh),
            Err(SurfaceError::Syntax(_))
        ));
    }
    #[test]
    fn actual_binders_and_decl_metadata() {
        let mut fresh = FreshCounter::default();
        let p=parse_program("import A.B as C (g); namespace N type T a; private def f [Eq Int] (borrow x:Int): Int := x; end mutual def g:Int:=1; def h:Int:=2; end","test.ae",&mut fresh).unwrap();
        assert_eq!(p.imports[0].alias.as_deref(), Some("C"));
        assert_eq!(p.imports[0].selected_names, ["g"]);
        assert_eq!(p.type_decls[0].name.pretty(), "N.T");
        let f = &p.definitions[0];
        assert_eq!(f.name.pretty(), "N.f");
        assert!(f.is_private);
        assert_eq!(f.args[0].0.pretty(), "_inst1");
        assert_eq!(
            f.arg_multiplicities,
            [Multiplicity::Omega, Multiplicity::Borrow]
        );
        assert_eq!(f.instance_flags, [true, false]);
        assert_eq!(p.definitions[1].mutual_group_id, Some(DecimalInt(2.into())));
        assert_eq!(
            p.definitions[2].mutual_group_id,
            p.definitions[1].mutual_group_id
        );
        let ty = parse_type("Int<p>", "second.ae", &mut fresh).unwrap();
        assert!(matches!(&*ty.node,STypeNode::SRefinedType{name,..} if name.pretty()=="_r3"));
        assert_eq!(fresh.count(), &3.into());
    }
    #[test]
    fn syntax_is_not_semantic_success() {
        let mut fresh = FreshCounter::default();
        let e = parse_type("((x:Int)->Int) <| Bool", "test.ae", &mut fresh).unwrap_err();
        assert!(matches!(e,SurfaceError::Semantic(e) if e.category=="TypeApplicationSyntaxError"));
        let e = parse_expression("calc (_ = x := by smt)", "test.ae", &mut fresh).unwrap_err();
        assert!(matches!(e,SurfaceError::Semantic(e) if e.category=="ProofElaborationError"));
        let term = parse_expression("by simp []", "test.ae", &mut fresh).unwrap();
        assert!(matches!(
            &*term.node,
            STermNode::SLet {
                var_value: None,
                ..
            }
        ));
    }
    #[test]
    fn source_comparator_retains_python_location_and_annotation_rules() {
        let mut fresh = FreshCounter::default();
        let a = parse_expression("(1 : Int)", "a.ae", &mut fresh).unwrap();
        let b = parse_expression("(1 : Bool)", "b.ae", &mut fresh).unwrap();
        assert!(a.source_eq(&b));
        assert_ne!(a, b);
        let a = parse_expression("A.x", "a.ae", &mut fresh).unwrap();
        let b = parse_expression("A.x", "b.ae", &mut fresh).unwrap();
        assert!(!a.source_eq(&b));
        let a = parse_expression("-0.0", "a.ae", &mut fresh).unwrap();
        let b = parse_expression("0.0", "a.ae", &mut fresh).unwrap();
        assert!(a.source_eq(&b));
        assert_ne!(a, b);
    }
}

#[cfg(test)]
mod resource_tests {
    use super::*;
    #[test]
    fn shallow_large_list_does_not_create_unbounded_left_spine() {
        let src = format!("[{}]", vec!["1"; 300].join(","));
        let mut fresh = FreshCounter::default();
        assert!(
            matches!(parse_expression(&src,"test.ae",&mut fresh), Err(SurfaceError::Semantic(e)) if e.category=="ResourceLimit")
        );
    }
}
