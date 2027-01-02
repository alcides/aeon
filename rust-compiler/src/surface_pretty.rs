//! Surface expression/type rendering using the source printer's precedence and
//! width-sensitive document algebra. Display-only normalization must never be
//! used as compiler optimization or proof evidence.
use crate::{
    ast::{Literal, default_location},
    multiplicity::Multiplicity,
    name::Name,
    surface_ast::*,
    surface_substitute::align_refined_binder,
};
use std::{
    cell::{OnceCell, RefCell},
    collections::{HashMap, HashSet},
    rc::Rc,
};
const WIDTH: usize = 120;
const TAB: usize = 4;
#[derive(Clone)]
struct Doc(Rc<DocData>);
struct DocData {
    node: Node,
    flattened: OnceCell<Doc>,
    layouts: RefCell<HashMap<usize, String>>,
    fits: RefCell<HashMap<usize, bool>>,
    choices: RefCell<HashMap<usize, Doc>>,
}
#[derive(Clone)]
enum Node {
    Nil,
    Text(String),
    Break(Break),
    Cat(Doc, Doc),
    Nest(usize, Doc),
    Group(Doc, Doc),
}
#[derive(Clone, Copy)]
enum Break {
    Line,
    Soft,
    Hard,
}
impl Doc {
    fn new(n: Node) -> Self {
        Self(Rc::new(DocData {
            node: n,
            flattened: OnceCell::new(),
            layouts: RefCell::new(HashMap::new()),
            fits: RefCell::new(HashMap::new()),
            choices: RefCell::new(HashMap::new()),
        }))
    }
    fn flat(&self) -> Self {
        // Leaves are returned directly so no cache points at itself.
        if matches!(
            self.0.node,
            Node::Nil | Node::Text(_) | Node::Break(Break::Hard)
        ) {
            return self.clone();
        }
        self.0
            .flattened
            .get_or_init(|| match &self.0.node {
                Node::Break(Break::Line) => text(" "),
                Node::Break(Break::Soft) => nil(),
                Node::Cat(a, b) => cat([a.flat(), b.flat()]),
                Node::Nest(n, d) => nest(*n, d.flat()),
                Node::Group(a, _) => a.clone(),
                _ => unreachable!("leaves handled"),
            })
            .clone()
    }
    fn layout(&self, indent: usize) -> String {
        if let Some(s) = self.0.layouts.borrow().get(&indent) {
            return s.clone();
        }
        let s = match &self.0.node {
            Node::Nil => String::new(),
            Node::Text(s) => s.clone(),
            Node::Break(_) => format!("\n{}", " ".repeat(indent)),
            Node::Cat(a, b) => a.layout(indent) + &b.layout(indent),
            Node::Nest(n, d) => d.layout(indent + n),
            Node::Group(_, _) => self.best(0).layout(indent),
        };
        self.0.layouts.borrow_mut().insert(indent, s.clone());
        s
    }
    fn next_len(&self, c: usize) -> usize {
        match &self.0.node {
            Node::Break(_) => 0,
            Node::Text(s) => c + s.chars().count(),
            _ => {
                let s = self.layout(0);
                if let Some((_, last)) = s.rsplit_once('\n') {
                    last.chars().count()
                } else {
                    c + s.chars().count()
                }
            }
        }
    }
    fn fits(&self, c: usize) -> bool {
        if let Some(v) = self.0.fits.borrow().get(&c) {
            return *v;
        }
        let v = match &self.0.node {
            Node::Nil => true,
            Node::Text(s) => c.saturating_add(s.chars().count()) <= WIDTH,
            Node::Break(Break::Line) => c < WIDTH,
            Node::Break(Break::Soft) => c <= WIDTH,
            Node::Break(Break::Hard) => false,
            Node::Cat(a, b) => a.fits(c) && b.fits(a.next_len(c)),
            Node::Nest(_, d) => d.fits(c),
            Node::Group(a, b) => a.fits(c) || b.fits(c),
        };
        self.0.fits.borrow_mut().insert(c, v);
        v
    }
    fn best(&self, c: usize) -> Self {
        if matches!(self.0.node, Node::Nil | Node::Text(_) | Node::Break(_)) {
            return self.clone();
        }
        if let Some(d) = self.0.choices.borrow().get(&c) {
            return d.clone();
        }
        let d = match &self.0.node {
            Node::Cat(a, b) => {
                let a = a.best(c);
                let b = b.best(a.next_len(c));
                cat([a, b])
            }
            Node::Nest(n, d) => nest(*n, d.best(c + n)),
            Node::Group(a, b) => {
                if a.fits(c) {
                    a.best(c)
                } else {
                    b.best(c)
                }
            }
            _ => unreachable!("leaves handled"),
        };
        self.0.choices.borrow_mut().insert(c, d.clone());
        d
    }
    fn render(&self) -> String {
        self.best(0).layout(0)
    }
}
fn nil() -> Doc {
    Doc::new(Node::Nil)
}
fn text(s: impl Into<String>) -> Doc {
    let s = s.into();
    if s.is_empty() {
        nil()
    } else {
        Doc::new(Node::Text(s))
    }
}
fn line() -> Doc {
    Doc::new(Node::Break(Break::Line))
}
fn soft() -> Doc {
    Doc::new(Node::Break(Break::Soft))
}
fn hard() -> Doc {
    Doc::new(Node::Break(Break::Hard))
}
fn cat(d: impl IntoIterator<Item = Doc>) -> Doc {
    d.into_iter()
        .filter(|d| !matches!(d.0.node, Node::Nil))
        .reduce(|a, b| Doc::new(Node::Cat(a, b)))
        .unwrap_or_else(nil)
}
fn nest(n: usize, d: Doc) -> Doc {
    Doc::new(Node::Nest(n, d))
}
fn group(d: Doc) -> Doc {
    Doc::new(Node::Group(d.flat(), d))
}
fn parens(d: Doc) -> Doc {
    group(cat([
        text("("),
        nest(TAB, cat([soft(), d])),
        soft(),
        text(")"),
    ]))
}
fn join(d: impl IntoIterator<Item = Doc>, sep: Doc) -> Doc {
    d.into_iter()
        .reduce(|a, b| cat([a, sep.clone(), b]))
        .unwrap_or_else(nil)
}
#[derive(Clone, Copy, PartialEq)]
enum Side {
    Left,
    Right,
    None,
}
#[derive(Clone, Copy)]
enum Assoc {
    Left,
    Right,
    None,
}
#[derive(Clone, Copy)]
struct Op(usize, Assoc);
const LIT: Op = Op(16, Assoc::None);
const LET: Op = Op(2, Assoc::None);
const ANN: Op = Op(3, Assoc::None);
const ARROW: Op = Op(4, Assoc::Right);
const POLY: Op = Op(1, Assoc::None);
const LAMBDA: Op = Op(5, Assoc::Right);
const REFINED: Op = Op(6, Assoc::None);
const CTOR: Op = Op(7, Assoc::None);
const APP: Op = Op(14, Assoc::Left);
const TAPP: Op = Op(15, Assoc::Left);
fn infix(n: &str) -> Option<Op> {
    Some(match n {
        "*" | "/" | "%" | "*." | "/." | "%." => Op(13, Assoc::Left),
        "+" | "-" | "+." | "-." => Op(12, Assoc::Left),
        "<" | "<=" | ">" | ">=" => Op(11, Assoc::None),
        "==" | "!=" => Op(10, Assoc::None),
        "&&" => Op(9, Assoc::Right),
        "||" => Op(8, Assoc::Right),
        _ => return None,
    })
}
fn display(n: &str) -> &str {
    match n {
        "==" => "=",
        "!=" => "≠",
        "<=" => "≤",
        ">=" => "≥",
        _ => n,
    }
}
fn binop(t: &STerm, typed: bool) -> Option<(&str, &STerm, &STerm)> {
    if let STermNode::SApplication { fun, arg: r } = &*t.node
        && let STermNode::SApplication { fun, arg: l } = &*fun.node
    {
        let head = if typed {
            if let STermNode::STypeApplication { body, .. } = &*fun.node {
                body
            } else {
                fun
            }
        } else {
            fun
        };
        if let STermNode::SVar { name } = &*head.node
            && infix(name.pretty()).is_some()
        {
            return Some((name.pretty(), l, r));
        }
    }
    None
}
fn op(t: &STerm) -> Op {
    use STermNode::*;
    match &*t.node {
        SLet { .. } | SRec { .. } | SIf { .. } | SBy { .. } => LET,
        SAbstraction { .. } => LAMBDA,
        SApplication { .. } => binop(t, false)
            .and_then(|(n, _, _)| infix(n))
            .unwrap_or(APP),
        STypeAbstraction { .. } | SRefinementAbstraction { .. } => POLY,
        STypeApplication { .. } => TAPP,
        SLiteral { value, .. }
            if matches!(value,Literal::Int(n) if n.0.sign()==num_bigint::Sign::Minus)
                || matches!(value,Literal::Float(b) if f64::from_bits(*b).is_sign_negative()) =>
        {
            LET
        }
        _ => LIT,
    }
}
fn tyop(t: &SType) -> Op {
    match &*t.node {
        STypeNode::SRefinedType { .. } => REFINED,
        STypeNode::SAbstractionType { .. } => ARROW,
        STypeNode::STypePolymorphism { .. } => POLY,
        _ => LIT,
    }
}
fn wrap(d: Doc, child: Op, parent: Op, side: Side) -> Doc {
    if child.0 < parent.0
        || (child.0 == parent.0
            && match child.1 {
                Assoc::None => side != Side::None,
                Assoc::Left => side == Side::Right,
                Assoc::Right => side == Side::Left,
            })
    {
        parens(d)
    } else {
        d
    }
}
fn with_term(t: &STerm, parent: Op, side: Side, depth: usize) -> Doc {
    wrap(term_doc(t, depth), op(t), parent, side)
}
fn with_ty(t: &SType, parent: Op, side: Side) -> Doc {
    wrap(ty_doc(t), tyop(t), parent, side)
}
fn qty(m: Multiplicity) -> Doc {
    if m == Multiplicity::Omega {
        nil()
    } else {
        text(format!("{} ", m.symbol()))
    }
}
fn binder(n: &Name, t: &SType, m: Multiplicity) -> Doc {
    let aligned = align_refined_binder(t, n).unwrap_or_else(|_| t.clone());
    match &*aligned.node {
        STypeNode::SRefinedType { ty, refinement, .. } => {
            let p = with_term(refinement, REFINED, Side::Right, 1);
            cat([
                qty(m),
                text(n.pretty()),
                text(" : "),
                ty_doc(ty),
                text(" | "),
                if matches!(*refinement.node, STermNode::SVar { .. }) {
                    parens(p)
                } else {
                    p
                },
            ])
        }
        _ => cat([qty(m), text(n.pretty()), text(" : "), ty_doc(t)]),
    }
}
fn ty_doc(t: &SType) -> Doc {
    use STypeNode::*;
    match &*t.node {
        STypeVar { name } => text(name.pretty()),
        SRefinedType {
            name,
            ty,
            refinement,
        } => group(cat([
            text("{"),
            nest(
                WIDTH,
                cat([
                    soft(),
                    text(name.pretty()),
                    text(" : "),
                    with_ty(ty, REFINED, Side::Right),
                    text(" | "),
                    with_term(refinement, REFINED, Side::Right, 1),
                ]),
            ),
            soft(),
            text("}"),
        ])),
        SAbstractionType {
            var_name,
            var_type,
            ty,
            multiplicity,
            ..
        } => group(cat([
            parens(binder(var_name, var_type, *multiplicity)),
            text(" →"),
            line(),
            with_ty(ty, ARROW, Side::Right),
        ])),
        STypePolymorphism { name, kind, body } => group(cat([
            text(format!("forall {} : {},", name.pretty(), kind.to_source())),
            nest(TAB, cat([line(), with_ty(body, POLY, Side::Right)])),
        ])),
        STypeConstructor {
            name,
            args,
            refinements,
        } => {
            let base = if args.is_empty() {
                text(name.pretty())
            } else {
                parens(group(cat([
                    text(name.pretty()),
                    text(" "),
                    join(
                        args.iter().map(|t| with_ty(t, CTOR, Side::Right)),
                        text(" "),
                    ),
                ])))
            };
            cat(std::iter::once(base).chain(
                refinements
                    .iter()
                    .map(|p| cat([text("{|"), term_doc(p, 0), text("|}")])),
            ))
        }
        _ => text(t.to_string()),
    }
}
fn term_doc(t: &STerm, d: usize) -> Doc {
    use STermNode::*;
    match &*t.node {
        SLiteral { value, .. } => text(match value {
            Literal::String(s) => serde_json::to_string(s).unwrap_or_default(),
            Literal::Unit => "None".into(),
            _ => value.python_text(),
        }),
        SVar { name } => text(if infix(name.pretty()).is_some() {
            format!("({})", display(name.pretty()))
        } else {
            name.pretty().into()
        }),
        SQualifiedVar { qualifier, name } => text(format!("{qualifier}.{}", name.pretty())),
        SHole { name } => text(format!("?{}", name.pretty())),
        SImplicitRefinementHole { name } => text(format!("?ρ{}", name.pretty())),
        SBy { steps } => group(cat([
            text("by "),
            if steps.len() > 1 {
                parens(text(steps.join("; ")))
            } else {
                text(steps.join("; "))
            },
        ])),
        SAnnotation { expr, ty } => {
            let mut p = with_term(expr, ANN, Side::Left, d + 1);
            if matches!(*expr.node, SVar { .. } | SAbstraction { .. }) {
                p = parens(p);
            }
            parens(group(cat([
                p,
                text(" :"),
                nest(TAB, cat([line(), ty_doc(ty)])),
            ])))
        }
        SIf {
            cond,
            then,
            otherwise,
        } => group(cat([
            text("if "),
            with_term(cond, LET, Side::None, d + 1),
            line(),
            text("then "),
            nest(TAB, with_term(then, LET, Side::None, d + 1)),
            line(),
            text("else "),
            nest(TAB, with_term(otherwise, LET, Side::None, d + 1)),
        ])),
        SMatch {
            scrutinee,
            branches,
        } => parens(cat([
            text("match "),
            term_doc(scrutinee, d + 1),
            text(" with"),
            nest(
                TAB,
                cat([
                    hard(),
                    join(
                        branches.iter().map(|b| {
                            let pattern = std::iter::once(format!(
                                "{}{}",
                                b.qualifier
                                    .as_ref()
                                    .map(|s| format!("{s}."))
                                    .unwrap_or_default(),
                                b.constructor.pretty()
                            ))
                            .chain(b.binders.iter().map(|n| n.pretty().to_owned()))
                            .collect::<Vec<_>>()
                            .join(" ");
                            group(cat([
                                text(format!("| {pattern} => ")),
                                nest(TAB, term_doc(&b.body, d + 1)),
                            ]))
                        }),
                        hard(),
                    ),
                ]),
            ),
        ])),
        SRefinementApplication { body, refinement } => cat([
            with_term(body, TAPP, Side::Left, d + 1),
            text("{|"),
            term_doc(refinement, d + 1),
            text("|}"),
        ]),
        SApplication { fun, arg } => {
            if let Some((n, l, r)) = binop(t, true) {
                let p = infix(n).expect("infix checked");
                group(cat([
                    with_term(l, p, Side::Left, d + 1),
                    line(),
                    text(display(n)),
                    line(),
                    with_term(r, p, Side::Right, d + 1),
                ]))
            } else if d == 0 && matches!(&*fun.node,SVar{name} if name.pretty()=="main") {
                nil()
            } else {
                group(cat([
                    with_term(fun, APP, Side::Left, d + 1),
                    line(),
                    with_term(arg, APP, Side::Right, d + 1),
                ]))
            }
        }
        SAbstraction { var_name, body } => group(cat([
            text(format!("fun {} ↦", var_name.pretty())),
            nest(
                TAB,
                cat([line(), with_term(body, ARROW, Side::Right, d + 1)]),
            ),
        ])),
        SLet {
            var_name,
            var_value,
            body,
            multiplicity,
        } => {
            let value = var_value
                .as_ref()
                .map(|v| with_term(v, LET, Side::None, d + 1))
                .unwrap_or_else(|| text("None"));
            let body = with_term(body, LET, Side::None, d);
            if d == 0 {
                group(cat([
                    text(format!("def {} :=", var_name.pretty())),
                    nest(TAB, cat([line(), value])),
                    hard(),
                    hard(),
                    body,
                ]))
            } else {
                group(cat([
                    text("let "),
                    qty(*multiplicity),
                    text(format!("{} := ", var_name.pretty())),
                    value,
                    text(" in"),
                    line(),
                    body,
                ]))
            }
        }
        SRec {
            var_name,
            var_type,
            var_value,
            body,
            multiplicity,
            ..
        } => {
            let value = with_term(var_value, LET, Side::None, d + 1);
            let body = with_term(body, LET, Side::None, d);
            if d != 0 {
                group(cat([
                    text("let "),
                    binder(var_name, var_type, *multiplicity),
                    text(" := "),
                    value,
                    text(" in"),
                    line(),
                    body,
                ]))
            } else {
                let mut ty = var_type;
                let mut params = vec![];
                while let STypeNode::SAbstractionType {
                    var_name,
                    var_type,
                    ty: res,
                    multiplicity,
                    ..
                } = &*ty.node
                {
                    params.push((var_name, var_type, *multiplicity));
                    ty = res;
                }
                let header = if let Some((n, t, m)) = params.first() {
                    let mut v = var_value;
                    for (n, ..) in &params {
                        if let SAbstraction { var_name, body } = &*v.node
                            && var_name.pretty() == n.pretty()
                        {
                            v = body;
                        } else {
                            break;
                        }
                    }
                    let h = cat([
                        text(format!("def {} ", var_name.pretty())),
                        parens(binder(n, t, *m)),
                        nest(
                            5 + var_name.pretty().chars().count(),
                            cat(params
                                .iter()
                                .skip(1)
                                .flat_map(|(n, t, m)| [line(), parens(binder(n, t, *m))])
                                .chain([line(), text(": "), ty_doc(ty)])),
                        ),
                    ]);
                    group(cat([
                        h,
                        text(" :="),
                        nest(TAB, cat([line(), with_term(v, LET, Side::None, d + 1)])),
                    ]))
                } else {
                    group(cat([
                        text("def "),
                        binder(var_name, var_type, Multiplicity::Omega),
                        line(),
                        text(":= "),
                        nest(TAB, value),
                    ]))
                };
                group(cat([header, hard(), hard(), body]))
            }
        }
        STypeAbstraction { name, kind, body } => group(cat([
            text(format!("Λ{} : {} ↦ ", name.pretty(), kind.to_source())),
            with_term(body, APP, Side::Right, d + 1),
        ])),
        SRefinementAbstraction { name, sort, body } => group(cat([
            text(format!("Λ<{} : ", name.pretty())),
            ty_doc(sort),
            text(" → Bool>↦ "),
            with_term(body, APP, Side::Right, d + 1),
        ])),
        STypeApplication { body, .. } => group(term_doc(body, d + 1)),
        _ => text(t.to_string()),
    }
}

// The source normalizer beta-reduces solely for display, keeping ordinary let
// bindings and source-dependent annotation semantics. It is not evaluation.
fn normalize(
    t: &STerm,
    ctx: &HashMap<Name, STerm>,
    seen: &HashSet<Name>,
    fuel: &mut usize,
) -> STerm {
    if *fuel == 0 {
        return t.clone();
    }
    *fuel -= 1;
    use STermNode::*;
    let mut rec = |t: &STerm| normalize(t, ctx, seen, fuel);
    let node = match &*t.node {
        SVar { name } => {
            if !seen.contains(name)
                && let Some(v) = ctx.get(name)
            {
                let mut s = seen.clone();
                s.insert(name.clone());
                return normalize(v, ctx, &s, fuel);
            }
            return STerm::var(name.clone(), default_location());
        }
        SLiteral { .. } | SHole { .. } | SImplicitRefinementHole { .. } => {
            return STerm::synthetic((*t.node).clone());
        }
        SAnnotation { expr, ty } => SAnnotation {
            expr: rec(expr),
            ty: ty.clone(),
        },
        SApplication { fun, arg } => {
            let fun = rec(fun);
            let arg = rec(arg);
            if let SAbstraction { var_name, body } = &*fun.node {
                let mut c = ctx.clone();
                c.insert(var_name.clone(), arg);
                return normalize(body, &c, seen, fuel);
            }
            SApplication { fun, arg }
        }
        SIf {
            cond,
            then,
            otherwise,
        } => {
            let cond = rec(cond);
            if cond.source_eq(&STerm::literal(
                Literal::Bool(true),
                "Bool",
                default_location(),
            )) {
                return rec(then);
            }
            if cond.source_eq(&STerm::literal(
                Literal::Bool(false),
                "Bool",
                default_location(),
            )) {
                return rec(otherwise);
            }
            SIf {
                cond,
                then: rec(then),
                otherwise: rec(otherwise),
            }
        }
        SAbstraction { var_name, body } => SAbstraction {
            var_name: var_name.clone(),
            body: rec(body),
        },
        STypeAbstraction { name, kind, body } => STypeAbstraction {
            name: name.clone(),
            kind: kind.clone(),
            body: rec(body),
        },
        SRefinementAbstraction { name, sort, body } => SRefinementAbstraction {
            name: name.clone(),
            sort: sort.clone(),
            body: rec(body),
        },
        SLet {
            var_name,
            var_value,
            body,
            multiplicity,
        } => {
            let value = var_value.as_ref().map(&mut rec);
            if let SHole { name } = &*body.node
                && name.pretty() == "main"
            {
                return STerm::let_(
                    name.clone(),
                    value,
                    STerm::var(name.clone(), default_location()),
                    Multiplicity::Omega,
                    default_location(),
                );
            }
            return STerm::new(
                SLet {
                    var_name: var_name.clone(),
                    var_value: value,
                    body: rec(body),
                    multiplicity: *multiplicity,
                },
                t.loc.clone(),
            );
        }
        SRec {
            var_name,
            var_type,
            var_value,
            body,
            decreasing_by,
            multiplicity,
            mutual_group_id,
            companions,
        } => {
            let value = rec(var_value);
            if let SHole { name } = &*body.node
                && name.pretty() == "main"
            {
                return STerm::synthetic(SRec {
                    var_name: name.clone(),
                    var_type: var_type.clone(),
                    var_value: value,
                    body: STerm::var(name.clone(), default_location()),
                    decreasing_by: decreasing_by.iter().map(rec).collect(),
                    multiplicity: Multiplicity::Omega,
                    mutual_group_id: None,
                    companions: vec![],
                });
            }
            return STerm::new(
                SRec {
                    var_name: var_name.clone(),
                    var_type: var_type.clone(),
                    var_value: value,
                    body: rec(body),
                    decreasing_by: decreasing_by.iter().map(rec).collect(),
                    multiplicity: *multiplicity,
                    mutual_group_id: mutual_group_id.clone(),
                    companions: companions.clone(),
                },
                t.loc.clone(),
            );
        }
        SMatch {
            scrutinee,
            branches,
        } => {
            let scrutinee = rec(scrutinee);
            let branches = branches
                .iter()
                .map(|b| {
                    let c = ctx
                        .iter()
                        .filter(|(k, _)| !b.binders.contains(k))
                        .map(|(k, v)| (k.clone(), v.clone()))
                        .collect();
                    SMatchBranch {
                        body: normalize(&b.body, &c, seen, fuel),
                        ..b.clone()
                    }
                })
                .collect();
            return STerm::new(
                SMatch {
                    scrutinee,
                    branches,
                },
                t.loc.clone(),
            );
        }
        SRefinementApplication { body, refinement } => {
            return STerm::new(
                SRefinementApplication {
                    body: rec(body),
                    refinement: rec(refinement),
                },
                t.loc.clone(),
            );
        }
        _ => return t.clone(),
    };
    STerm::synthetic(node)
}
fn type_vars(ty: &SType) -> HashSet<Name> {
    use STypeNode::*;
    match &*ty.node {
        SRefinedType {
            name,
            ty,
            refinement,
        } => {
            let mut v = free_vars(refinement);
            v.remove(name);
            v.extend(type_vars(ty));
            v
        }
        SAbstractionType {
            var_name,
            var_type,
            ty,
            ..
        } => {
            let mut v = type_vars(ty);
            v.remove(var_name);
            v.extend(type_vars(var_type));
            v
        }
        STypeConstructor {
            args, refinements, ..
        } => args
            .iter()
            .flat_map(type_vars)
            .chain(refinements.iter().flat_map(free_vars))
            .collect(),
        STypePolymorphism { body, .. } => type_vars(body),
        SRefinementPolymorphism { name, sort, body } => {
            let mut v = type_vars(body);
            v.remove(name);
            v.extend(type_vars(sort));
            v
        }
        _ => HashSet::new(),
    }
}
fn free_vars(t: &STerm) -> HashSet<Name> {
    use STermNode::*;
    match &*t.node {
        SVar { name } => HashSet::from([name.clone()]),
        SAbstraction { var_name, body } => {
            let mut v = free_vars(body);
            v.remove(var_name);
            v
        }
        SLet {
            var_name,
            var_value,
            body,
            ..
        } => {
            let mut v = free_vars(body);
            v.remove(var_name);
            v.extend(var_value.iter().flat_map(free_vars));
            v
        }
        SRec {
            var_name,
            var_type,
            var_value,
            body,
            decreasing_by,
            ..
        } => {
            let mut v = free_vars(var_value);
            v.extend(free_vars(body));
            v.extend(type_vars(var_type));
            v.extend(decreasing_by.iter().flat_map(free_vars));
            v.remove(var_name);
            v
        }
        SApplication { fun, arg }
        | SRefinementApplication {
            body: fun,
            refinement: arg,
        } => free_vars(fun).into_iter().chain(free_vars(arg)).collect(),
        SMatch {
            scrutinee,
            branches,
        } => {
            let mut v = free_vars(scrutinee);
            for b in branches {
                let mut vs = free_vars(&b.body);
                for n in &b.binders {
                    vs.remove(n);
                }
                v.extend(vs);
            }
            v
        }
        SIf {
            cond,
            then,
            otherwise,
        } => free_vars(cond)
            .into_iter()
            .chain(free_vars(then))
            .chain(free_vars(otherwise))
            .collect(),
        SAnnotation { expr, ty } => free_vars(expr).into_iter().chain(type_vars(ty)).collect(),
        STypeAbstraction { body, .. }
        | SRefinementAbstraction { body, .. }
        | STypeApplication { body, .. } => free_vars(body),
        _ => HashSet::new(),
    }
}
fn has_hole(t: &STerm) -> bool {
    use STermNode::*;
    match &*t.node {
        SHole { .. } => true,
        SAbstraction { body, .. }
        | STypeAbstraction { body, .. }
        | SRefinementAbstraction { body, .. }
        | STypeApplication { body, .. } => has_hole(body),
        SLet {
            var_value, body, ..
        } => var_value.as_ref().is_some_and(has_hole) || has_hole(body),
        SRec {
            var_value, body, ..
        } => has_hole(var_value) || has_hole(body),
        SApplication { fun, arg }
        | SRefinementApplication {
            body: fun,
            refinement: arg,
        } => has_hole(fun) || has_hole(arg),
        SMatch {
            scrutinee,
            branches,
        } => has_hole(scrutinee) || branches.iter().any(|b| has_hole(&b.body)),
        SIf {
            cond,
            then,
            otherwise,
        } => has_hole(cond) || has_hole(then) || has_hole(otherwise),
        SAnnotation { expr, .. } => has_hole(expr),
        _ => false,
    }
}
fn unused(n: &Name, body: &STerm) -> Name {
    if !free_vars(body).contains(n) && !has_hole(body) {
        Name::new("_", 0)
    } else {
        n.clone()
    }
}
fn rename(t: &STerm) -> STerm {
    use STermNode::*;
    let node = match &*t.node {
        SAbstraction { var_name, body } => SAbstraction {
            var_name: unused(var_name, body),
            body: rename(body),
        },
        SLet {
            var_name,
            var_value,
            body,
            multiplicity,
        } => SLet {
            var_name: unused(var_name, body),
            var_value: var_value.as_ref().map(rename),
            body: rename(body),
            multiplicity: *multiplicity,
        },
        SRec {
            var_name,
            var_type,
            var_value,
            body,
            decreasing_by,
            multiplicity,
            ..
        } => {
            let used = free_vars(var_value)
                .into_iter()
                .chain(free_vars(body))
                .chain(decreasing_by.iter().flat_map(free_vars))
                .collect::<HashSet<_>>();
            SRec {
                var_name: if !used.contains(var_name) && !has_hole(body) {
                    Name::new("_", 0)
                } else {
                    var_name.clone()
                },
                var_type: var_type.clone(),
                var_value: rename(var_value),
                body: rename(body),
                decreasing_by: decreasing_by.iter().map(rename).collect(),
                multiplicity: *multiplicity,
                mutual_group_id: None,
                companions: vec![],
            }
        }
        SApplication { fun, arg } => SApplication {
            fun: rename(fun),
            arg: rename(arg),
        },
        SMatch {
            scrutinee,
            branches,
        } => SMatch {
            scrutinee: rename(scrutinee),
            branches: branches
                .iter()
                .map(|b| SMatchBranch {
                    binders: b.binders.iter().map(|n| unused(n, &b.body)).collect(),
                    body: rename(&b.body),
                    ..b.clone()
                })
                .collect(),
        },
        SRefinementApplication { body, refinement } => SRefinementApplication {
            body: rename(body),
            refinement: rename(refinement),
        },
        SIf {
            cond,
            then,
            otherwise,
        } => SIf {
            cond: rename(cond),
            then: rename(then),
            otherwise: rename(otherwise),
        },
        SAnnotation { expr, ty } => SAnnotation {
            expr: rename(expr),
            ty: ty.clone(),
        },
        STypeAbstraction { name, kind, body } => STypeAbstraction {
            name: name.clone(),
            kind: kind.clone(),
            body: rename(body),
        },
        SRefinementAbstraction { name, sort, body } => SRefinementAbstraction {
            name: name.clone(),
            sort: sort.clone(),
            body: rename(body),
        },
        STypeApplication { body, ty } => STypeApplication {
            body: rename(body),
            ty: ty.clone(),
        },
        _ => return t.clone(),
    };
    STerm::new(node, t.loc.clone())
}
pub fn pretty_term(term: &STerm, top_level: bool) -> String {
    let t = normalize(term, &HashMap::new(), &HashSet::new(), &mut 100_000);
    term_doc(&rename(&t), usize::from(!top_level)).render()
}
pub fn pretty_type(ty: &SType) -> String {
    ty_doc(ty).render()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        name::FreshCounter,
        surface_transform::{parse_expression, parse_type},
    };
    #[test]
    fn display_precedence_and_beta_normalization() {
        let mut f = FreshCounter::default();
        let p = |s: &str, f: &mut FreshCounter| parse_expression(s, "test.ae", f).unwrap();
        assert_eq!(pretty_term(&p("(fun x => x+1) 3", &mut f), false), "3 + 1");
        assert_eq!(pretty_term(&p("f (1+2)", &mut f), false), "f (1 + 2)");
        assert_eq!(pretty_term(&p("fun x => 1", &mut f), false), "fun _ ↦ 1");
        assert_eq!(pretty_term(&p("f (-1)", &mut f), false), "f (-1)");
    }
    #[test]
    fn printer_preserves_user_surface_quantities() {
        let ty = parse_type(
            "(borrow x:Int)->{v:Int | v>x}",
            "test.ae",
            &mut FreshCounter::default(),
        )
        .unwrap();
        assert_eq!(pretty_type(&ty), "(borrow x : Int) → {v : Int | v > x}");
    }
}
