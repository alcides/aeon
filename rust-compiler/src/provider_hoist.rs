//! Order dictionary providers and their explicit dependencies before consumers.
//! Native expression strings are parsed as syntax only; this never imports a
//! module or evaluates Python. Lexical analysis follows the reference's
//! symtable global-name projection, including Python 3.12 inlined comprehensions.
use crate::{ast::Literal, desugar_proofs::is_native_import, name::Name, surface_ast::*};
use rustpython_parser::{Parse, ast as py};
use std::collections::{HashMap, HashSet};
use unicode_normalization::UnicodeNormalization;
fn identifier(n: &str) -> String {
    n.nfkc().collect()
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ScopeKind {
    Module,
    Lambda,
    InlineComp,
    Generator,
}
struct LexicalScope {
    parent: Option<usize>,
    kind: ScopeKind,
    locals: HashSet<String>,
    refs: HashSet<String>,
}
struct Lexical {
    scopes: Vec<LexicalScope>,
    invalid: bool,
    iter_depth: usize,
}
impl Lexical {
    fn new() -> Self {
        Self {
            scopes: vec![LexicalScope {
                parent: None,
                kind: ScopeKind::Module,
                locals: HashSet::new(),
                refs: HashSet::new(),
            }],
            invalid: false,
            iter_depth: 0,
        }
    }
    fn scope(&mut self, parent: usize, kind: ScopeKind) -> usize {
        let i = self.scopes.len();
        self.scopes.push(LexicalScope {
            parent: Some(parent),
            kind,
            locals: HashSet::new(),
            refs: HashSet::new(),
        });
        i
    }
    fn bind(&mut self, s: usize, n: &str) {
        self.scopes[s].locals.insert(identifier(n));
    }
    fn reference(&mut self, s: usize, n: &str) {
        self.scopes[s].refs.insert(identifier(n));
    }
    fn nearest_regular(&self, mut s: usize) -> usize {
        while matches!(
            self.scopes[s].kind,
            ScopeKind::InlineComp | ScopeKind::Generator
        ) {
            s = self.scopes[s].parent.expect("comprehension parent")
        }
        s
    }
    fn inlined_at_module(&self, mut s: usize) -> bool {
        while self.scopes[s].kind == ScopeKind::InlineComp {
            s = self.scopes[s].parent.expect("comprehension parent")
        }
        self.scopes[s].kind == ScopeKind::Module
    }
    fn target(&mut self, s: usize, e: &py::Expr) {
        use py::Expr::*;
        match e {
            Name(n) => {
                self.bind(s, n.id.as_str());
                if self.inlined_at_module(s) {
                    self.reference(0, n.id.as_str());
                }
            }
            Tuple(t) => {
                for e in &t.elts {
                    self.target(s, e);
                }
            }
            List(t) => {
                for e in &t.elts {
                    self.target(s, e);
                }
            }
            Starred(t) => self.target(s, &t.value),
            Attribute(e) => self.visit(s, &e.value),
            Subscript(e) => {
                self.visit(s, &e.value);
                self.visit(s, &e.slice);
            }
            _ => self.invalid = true,
        }
    }
    fn iteration_names(e: &py::Expr, out: &mut HashSet<String>) {
        use py::Expr::*;
        match e {
            Name(n) => {
                out.insert(identifier(n.id.as_str()));
            }
            Tuple(t) => {
                for e in &t.elts {
                    Self::iteration_names(e, out)
                }
            }
            List(t) => {
                for e in &t.elts {
                    Self::iteration_names(e, out)
                }
            }
            Starred(t) => Self::iteration_names(&t.value, out),
            _ => (),
        }
    }
    fn comprehension(
        &mut self,
        s: usize,
        gs: &[py::Comprehension],
        elts: &[&py::Expr],
        kind: ScopeKind,
    ) {
        if gs.is_empty() {
            self.invalid = true;
            return;
        }
        self.iter_depth += 1;
        self.visit(s, &gs[0].iter);
        self.iter_depth -= 1;
        let child = self.scope(s, kind);
        let mut names = HashSet::new();
        for g in gs {
            Self::iteration_names(&g.target, &mut names);
        }
        self.scopes[child].locals.extend(names.clone());
        if self.inlined_at_module(child) {
            self.scopes[0].refs.extend(names);
        }
        for (i, g) in gs.iter().enumerate() {
            if i > 0 {
                self.iter_depth += 1;
                self.visit(child, &g.iter);
                self.iter_depth -= 1;
            }
            self.target(child, &g.target);
            for test in &g.ifs {
                self.visit(child, test);
            }
        }
        for e in elts {
            self.visit(child, e);
        }
    }
    fn lambda(&mut self, s: usize, l: &py::ExprLambda) {
        let child = self.scope(s, ScopeKind::Lambda);
        let args = &l.args;
        let mut params = HashSet::new();
        for a in args
            .posonlyargs
            .iter()
            .chain(&args.args)
            .chain(&args.kwonlyargs)
        {
            if !params.insert(identifier(a.def.arg.as_str())) {
                self.invalid = true;
            }
            if let Some(d) = &a.default {
                self.visit(s, d);
            }
        }
        for a in args.vararg.iter().chain(&args.kwarg) {
            if !params.insert(identifier(a.arg.as_str())) {
                self.invalid = true;
            }
        }
        self.scopes[child].locals.extend(params);
        self.visit(child, &l.body);
    }
    fn visit(&mut self, s: usize, e: &py::Expr) {
        use py::Expr::*;
        match e {
            Name(n) => self.reference(s, n.id.as_str()),
            Constant(_) => (),
            BoolOp(e) => {
                for a in &e.values {
                    self.visit(s, a);
                }
            }
            NamedExpr(e) => {
                self.visit(s, &e.value);
                if self.iter_depth > 0 {
                    self.invalid = true;
                }
                if let Name(n) = &*e.target {
                    let name = n.id.as_str();
                    let regular = self.nearest_regular(s);
                    let mut p = s;
                    while p != regular {
                        if self.scopes[p].locals.contains(&identifier(name)) {
                            self.invalid = true;
                        }
                        p = self.scopes[p].parent.expect("comprehension parent");
                    }
                    self.bind(regular, name);
                    self.reference(s, name);
                } else {
                    self.invalid = true;
                }
            }
            BinOp(e) => {
                self.visit(s, &e.left);
                self.visit(s, &e.right);
            }
            UnaryOp(e) => self.visit(s, &e.operand),
            Lambda(l) => self.lambda(s, l),
            IfExp(e) => {
                self.visit(s, &e.test);
                self.visit(s, &e.body);
                self.visit(s, &e.orelse);
            }
            Dict(e) => {
                for k in e.keys.iter().flatten() {
                    self.visit(s, k);
                }
                for v in &e.values {
                    self.visit(s, v);
                }
            }
            Set(e) => {
                for elt in &e.elts {
                    self.visit(s, elt);
                }
            }
            List(e) => {
                for elt in &e.elts {
                    self.visit(s, elt);
                }
            }
            Tuple(e) => {
                for elt in &e.elts {
                    self.visit(s, elt);
                }
            }
            ListComp(e) => self.comprehension(s, &e.generators, &[&e.elt], ScopeKind::InlineComp),
            SetComp(e) => self.comprehension(s, &e.generators, &[&e.elt], ScopeKind::InlineComp),
            DictComp(e) => {
                self.comprehension(s, &e.generators, &[&e.key, &e.value], ScopeKind::InlineComp)
            }
            GeneratorExp(e) => {
                self.comprehension(s, &e.generators, &[&e.elt], ScopeKind::Generator)
            }
            Await(e) => self.visit(s, &e.value),
            Yield(e) => {
                if let Some(v) = &e.value {
                    self.visit(s, v);
                }
            }
            YieldFrom(e) => self.visit(s, &e.value),
            Compare(e) => {
                self.visit(s, &e.left);
                for a in &e.comparators {
                    self.visit(s, a);
                }
            }
            Call(e) => {
                self.visit(s, &e.func);
                for a in &e.args {
                    self.visit(s, a);
                }
                for k in &e.keywords {
                    self.visit(s, &k.value);
                }
            }
            FormattedValue(e) => {
                self.visit(s, &e.value);
                if let Some(spec) = &e.format_spec {
                    self.visit(s, spec);
                }
            }
            JoinedStr(e) => {
                for v in &e.values {
                    self.visit(s, v);
                }
            }
            Attribute(e) => self.visit(s, &e.value),
            Subscript(e) => {
                self.visit(s, &e.value);
                self.visit(s, &e.slice);
            }
            Starred(e) => self.visit(s, &e.value),
            Slice(e) => {
                for x in [&e.lower, &e.upper, &e.step].into_iter().flatten() {
                    self.visit(s, x);
                }
            }
        }
    }
    fn globals(self) -> Option<HashSet<String>> {
        if self.invalid {
            return None;
        }
        let mut out = self.scopes[0].refs.clone();
        out.extend(self.scopes[0].locals.iter().cloned());
        for (i, s) in self.scopes.iter().enumerate().skip(1) {
            for n in &s.refs {
                let mut p = i;
                loop {
                    let scope = &self.scopes[p];
                    if scope.kind == ScopeKind::Module {
                        out.insert(n.clone());
                        break;
                    }
                    if scope.locals.contains(n) {
                        break;
                    }
                    p = scope.parent.expect("nested scope parent");
                }
            }
        }
        Some(out)
    }
}
/// `None` represents syntax/scope analysis failure. The source hoister leaves
/// malformed native expressions for downstream native diagnostics. Native
/// execution and complete Python 3.12 syntax compatibility are not claimed.
pub fn native_global_names(source: &str) -> Option<HashSet<String>> {
    let ast = py::Expr::parse(source, "<native>").ok()?;
    let mut scope = Lexical::new();
    scope.visit(0, &ast);
    scope.globals()
}

struct Dependencies<'a> {
    names: HashSet<Name>,
    runtime: &'a HashMap<String, Name>,
}
impl Dependencies<'_> {
    fn name(&mut self, n: &Name) {
        self.names.insert(n.clone());
    }
    fn ty(&mut self, t: &SType) {
        use STypeNode::*;
        match &*t.node {
            STypeVar { name } => self.name(name),
            SRefinedType {
                name,
                ty,
                refinement,
            } => {
                self.name(name);
                self.ty(ty);
                self.term(refinement);
            }
            SAbstractionType {
                var_name,
                var_type,
                ty,
                ..
            } => {
                self.name(var_name);
                self.ty(var_type);
                self.ty(ty);
            }
            STypePolymorphism { name, body, .. } => {
                self.name(name);
                self.ty(body);
            }
            SRefinementPolymorphism { name, sort, body } => {
                self.name(name);
                self.ty(sort);
                self.ty(body);
            }
            STypeConstructor {
                name,
                args,
                refinements,
            } => {
                self.name(name);
                for a in args {
                    self.ty(a);
                }
                for r in refinements {
                    self.term(r);
                }
            }
        }
    }
    fn branches(&mut self, branches: &[SMatchBranch]) {
        for b in branches {
            self.name(&b.constructor);
            for n in &b.binders {
                self.name(n);
            }
            self.term(&b.body);
        }
    }
    fn term(&mut self, t: &STerm) {
        use STermNode::*;
        match &*t.node {
            SLiteral { ty, .. } => self.ty(ty),
            SVar { name }
            | SQualifiedVar { name, .. }
            | SHole { name }
            | SImplicitRefinementHole { name } => self.name(name),
            SAnnotation { expr, ty } => {
                self.term(expr);
                self.ty(ty);
            }
            SInstanceHole { class_type } => self.ty(class_type),
            SBy { .. } | SAnonConstructor { .. } => (),
            SMethodSelector { method } => self.name(method),
            SInduction {
                scrutinee,
                branches,
            } => {
                self.name(scrutinee);
                self.branches(branches);
            }
            SApplication { fun, arg } => {
                if let SLiteral {
                    value: Literal::String(s),
                    ..
                } = &*arg.node
                {
                    let mut head = fun;
                    while let STypeApplication { body, .. } | SRefinementApplication { body, .. } =
                        &*head.node
                    {
                        head = body;
                    }
                    if matches!(&*head.node,SVar{name} if name.pretty()=="native")
                        && let Some(globals) = native_global_names(s)
                    {
                        self.names
                            .extend(globals.iter().filter_map(|s| self.runtime.get(s)).cloned());
                    }
                }
                self.term(fun);
                self.term(arg);
            }
            SAbstraction { var_name, body } => {
                self.name(var_name);
                self.term(body);
            }
            SLet {
                var_name,
                var_value,
                body,
                ..
            } => {
                self.name(var_name);
                if let Some(v) = var_value {
                    self.term(v);
                }
                self.term(body);
            }
            SRec {
                var_name,
                var_type,
                var_value,
                body,
                decreasing_by,
                companions,
                ..
            } => {
                self.name(var_name);
                self.ty(var_type);
                self.term(var_value);
                self.term(body);
                for m in decreasing_by {
                    self.term(m);
                }
                for (n, t) in companions {
                    self.name(n);
                    self.ty(t);
                }
            }
            SIf {
                cond,
                then,
                otherwise,
            } => {
                self.term(cond);
                self.term(then);
                self.term(otherwise);
            }
            SMatch {
                scrutinee,
                branches,
            } => {
                self.term(scrutinee);
                self.branches(branches);
            }
            STypeAbstraction { name, body, .. } => {
                self.name(name);
                self.term(body);
            }
            SRefinementAbstraction { name, sort, body } => {
                self.name(name);
                self.ty(sort);
                self.term(body);
            }
            STypeApplication { body, ty } => {
                self.term(body);
                self.ty(ty);
            }
            SRefinementApplication { body, refinement } => {
                self.term(body);
                self.term(refinement);
            }
        }
    }
    fn definition(mut self, d: &Definition) -> HashSet<Name> {
        self.term(&d.body);
        self.ty(&d.ty);
        for (n, t) in &d.args {
            self.name(n);
            self.ty(t);
        }
        self.names
    }
}
pub fn hoist_native_imports(defs: &[Definition]) -> Vec<Definition> {
    defs.iter()
        .filter(|d| is_native_import(d))
        .chain(defs.iter().filter(|d| !is_native_import(d)))
        .cloned()
        .collect()
}
pub fn hoist_typeclass_providers(
    defs: &[Definition],
    providers: &HashSet<Name>,
) -> Vec<Definition> {
    let by_name: HashMap<_, _> = defs.iter().map(|d| (&d.name, d)).collect();
    let mut unique = HashSet::new();
    let runtime: HashMap<_, _> = defs
        .iter()
        .filter(|d| unique.insert(&d.name))
        .map(|d| (d.name.pretty().to_owned(), d.name.clone()))
        .collect();
    struct State<'a> {
        defs: &'a [Definition],
        by_name: HashMap<&'a Name, &'a Definition>,
        runtime: HashMap<String, Name>,
        emitted: HashSet<Name>,
        ordered: Vec<Definition>,
    }
    impl State<'_> {
        fn emit(&mut self, n: &Name) {
            let Some(d) = self.by_name.get(n).copied() else {
                return;
            };
            if !self.emitted.insert(n.clone()) {
                return;
            }
            let deps = Dependencies {
                names: HashSet::new(),
                runtime: &self.runtime,
            }
            .definition(d);
            for d in self.defs {
                if deps.contains(&d.name) {
                    self.emit(&d.name);
                }
            }
            self.ordered.push(d.clone());
        }
    }
    let mut s = State {
        defs,
        by_name,
        runtime,
        emitted: HashSet::new(),
        ordered: vec![],
    };
    for d in defs {
        if is_native_import(d) || providers.contains(&d.name) {
            s.emit(&d.name);
        }
    }
    s.ordered.extend(
        defs.iter()
            .filter(|d| !s.emitted.contains(&d.name))
            .cloned(),
    );
    s.ordered
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{name::FreshCounter, surface_transform::parse_program};
    fn globals(s: &str) -> HashSet<String> {
        native_global_names(s).unwrap()
    }
    fn set(names: &[&str]) -> HashSet<String> {
        names.iter().map(|x| x.to_string()).collect()
    }
    #[test]
    fn lexical_shadowing_and_parent_defaults() {
        assert_eq!(
            globals("lambda x=foo: (lambda: x + bar)"),
            set(&["foo", "bar"])
        );
        assert_eq!(globals("lambda: ((x:=y), (lambda: x))"), set(&["y"]));
        assert_eq!(globals("𝒙 + K"), set(&["x", "K"]));
    }
    #[test]
    fn python_312_comprehension_global_projection() {
        assert_eq!(globals("[f(x) for x in xs]"), set(&["f", "x", "xs"]));
        assert_eq!(globals("(f(x) for x in xs)"), set(&["f", "xs"]));
        assert_eq!(
            globals("lambda a: [(y:=f(x)) for x in a if y]"),
            set(&["f"])
        );
        assert!(native_global_names("[x for x in xs if (x:=1)]").is_none());
        assert!(native_global_names(" x").is_none());
    }
    #[test]
    fn provider_order_uses_native_globals_and_preserves_other_order() {
        let mut f = FreshCounter::default();
        let p=parse_program("def consumer:Int:=provider; def provider:Int:=native \"(lambda local: local + g)(x)\"; def g:Int:=1; def local:Int:=2; def x:Int:=4;","test.ae",&mut f).unwrap();
        let names = HashSet::from([p.definitions[1].name.clone()]);
        let out = hoist_typeclass_providers(&p.definitions, &names);
        assert_eq!(
            out.iter().map(|d| d.name.pretty()).collect::<Vec<_>>(),
            ["g", "x", "provider", "consumer", "local"]
        );
    }
}
