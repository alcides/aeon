//! Surface decorator expansion and typed metadata. Core hooks publish metadata
//! after checking; no runtime fitness, property, LLVM/GPU codegen or proof check is executed here.
use crate::{
    ast::{DecimalInt, Literal, default_location},
    desugar_proofs::{self, ProofPrepError, TacticScripts},
    inductives::ConstructorRegistry,
    location::Location,
    multiplicity::Multiplicity,
    name::{FreshCounter, Name},
    surface_ast::*,
    surface_equality::literal_equal,
    surface_pretty::pretty_term,
    surface_transform::{SurfaceError, parse_type},
};
use num_bigint::Sign;
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum GoalKind {
    Expression,
    Cputime,
    Energy,
    Property,
    Size,
    Example,
    Csv,
    Constraint,
    Require,
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum GoalLength {
    Integer(DecimalInt),
    Boolean(bool),
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Goal {
    pub minimize: bool,
    pub length: GoalLength,
    pub function: Name,
    pub kind: GoalKind,
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Example {
    pub function: Name,
    pub text: String,
}
#[derive(Clone, Debug, Eq, PartialEq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", content = "value", rename_all = "snake_case")]
pub enum GroundValue {
    Scalar(Literal),
    List(Vec<Literal>),
    // Legacy flattened List values can themselves contain constructor or
    // list values. Existing scalar-list wire format remains unchanged.
    NestedList(Vec<GroundValue>),
    Constructor {
        tag: String,
        arguments: Vec<GroundValue>,
    },
}
pub type IoExample = (Vec<GroundValue>, GroundValue);
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Property {
    pub samples: Option<Literal>,
}
#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
pub struct FunctionMetadata {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub doc: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub bounded_cnf: Option<DecimalInt>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub recursion: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error_fitness: Option<STerm>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub property: Option<Property>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cluster: Option<Name>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub goals: Option<Vec<Goal>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub examples: Option<Vec<Example>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub training_data: Option<Vec<Vec<Literal>>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub io_examples: Option<Vec<IoExample>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub constructor_io_examples: Option<Vec<IoExample>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub csv_examples: Option<Vec<(Vec<Literal>, Literal)>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub io_params: Option<Vec<Name>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub example_io_miss: Option<Vec<String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub tactic_scripts: Option<TacticScripts>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub ran_after_typecheck: Option<bool>,
    // Source backend options are raw SLiteral values, not normalized
    // booleans/integers: even unusual literal types are preserved here.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub llvm: Option<Literal>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub llvm_debug: Option<Literal>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub llvm_cache: Option<Literal>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub gpu: Option<Literal>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub gpu_device: Option<Literal>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub gpu_debug: Option<Literal>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub gpu_cache: Option<Literal>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub gpu_block_size: Option<Literal>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub gpu_thread_count: Option<Literal>,
}
#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
pub struct Metadata {
    pub functions: Vec<(Name, FunctionMetadata)>,
    pub core_queue: Option<Vec<(Name, Decorator)>>,
}
impl Metadata {
    pub fn get(&self, n: &Name) -> Option<&FunctionMetadata> {
        self.functions.iter().find(|(k, _)| k == n).map(|(_, m)| m)
    }
    pub fn entry(&mut self, n: &Name) -> &mut FunctionMetadata {
        let i = self
            .functions
            .iter()
            .position(|(k, _)| k == n)
            .unwrap_or_else(|| {
                self.functions
                    .push((n.clone(), FunctionMetadata::default()));
                self.functions.len() - 1
            });
        &mut self.functions[i].1
    }
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct DecoratorError {
    // Earlier leaf probe compares the historical category/message boundary.
    // Keep the generated input and raw parser error for full-phase diagnostics.
    #[serde(skip)]
    pub generated_type_error: Option<Box<(String, crate::core_parser::ParseError)>>,
    pub category: String,
    pub message: String,
    pub loc: Option<Location>,
}
impl DecoratorError {
    pub fn new(category: &str, message: impl Into<String>) -> Self {
        Self {
            generated_type_error: None,
            category: category.into(),
            message: message.into(),
            loc: None,
        }
    }
    fn invalid(d: &Decorator, reason: &str) -> Self {
        Self {
            generated_type_error: None,
            category: "InvalidDecoratorArgumentError".into(),
            message: format!("@{}: {reason}", d.name.pretty()),
            loc: Some(d.loc.clone()),
        }
    }
    fn value(msg: impl Into<String>) -> Self {
        Self::new("ValueError", msg)
    }
}
impl From<ProofPrepError> for DecoratorError {
    fn from(e: ProofPrepError) -> Self {
        match e {
            ProofPrepError::AssertionError => Self::new("AssertionError", ""),
            ProofPrepError::ValueError(msg) => Self::value(msg),
            ProofPrepError::TypeError(msg) => Self::new("TypeError", msg),
            ProofPrepError::ExpansionLimit => Self::new("ExpansionLimit", ""),
        }
    }
}
type Result<T> = std::result::Result<T, DecoratorError>;
const SUGAR: &[&str] = &[
    "bounded_cnf",
    "minimize_int",
    "maximize_int",
    "minimize_float",
    "maximize_float",
    "multi_minimize_float",
    "multi_minimize_int",
    "allow_recursion",
    "error_fitness",
    "doc",
    "property",
    "example",
    "csv_data",
    "csv_file",
    "minimize",
    "maximize",
    "minimize_cputime",
    "minimize_energy",
    "minimize_size",
    "cluster",
    "require",
];
const CORE: &[&str] = &["after_typecheck", "llvm", "gpu"];
fn ready(dec: &Decorator) -> bool {
    let len = dec.macro_args.len();
    match dec.name.pretty() {
        "bounded_cnf" | "doc" | "minimize_size" => true,
        "allow_recursion" => len == 0,
        "property" => len <= 1,
        "multi_minimize_float" | "multi_minimize_int" => len == 2,
        _ => len == 1,
    }
}
fn prefix(n: &str) -> bool {
    SUGAR
        .iter()
        .chain(CORE)
        .any(|s| s.starts_with(n) && s.len() > n.len())
}
fn v(n: Name) -> STerm {
    STerm::var(n, default_location())
}
fn app(a: STerm, b: STerm) -> STerm {
    STerm::app(a, b, default_location())
}
fn lit(value: Literal, ty: &str) -> STerm {
    STerm::literal(value, ty, default_location())
}
fn int(n: i64) -> STerm {
    lit(Literal::Int(DecimalInt(n.into())), "Int")
}
fn bin(op: &str, a: STerm, b: STerm) -> STerm {
    app(app(v(Name::new(op, 0)), a), b)
}
fn violation(t: STerm) -> STerm {
    STerm::synthetic(STermNode::SIf {
        cond: t,
        then: int(0),
        otherwise: int(1),
    })
}
fn helper(name: Name, ty: SType, body: STerm) -> Definition {
    Definition::new(name, ty, body, default_location())
}
fn literal(t: &STerm) -> Option<&Literal> {
    match &*t.node {
        STermNode::SLiteral { value, .. } => Some(value),
        _ => None,
    }
}
fn numeric(t: &STerm) -> Result<Option<Literal>> {
    Ok(match literal(t) {
        Some(Literal::Float(b)) => Some(Literal::Float(*b)),
        Some(Literal::Int(n)) => {
            let f = n.0.to_string().parse::<f64>().map_err(|_| {
                DecoratorError::new("OverflowError", "int too large to convert to float")
            })?;
            if !f.is_finite() {
                return Err(DecoratorError::new(
                    "OverflowError",
                    "int too large to convert to float",
                ));
            }
            Some(Literal::from_float(f))
        }
        _ => None,
    })
}
fn unary_head(t: &STerm) -> (&STerm, Vec<&STerm>) {
    let mut t = t;
    let mut args = vec![];
    while let STermNode::SApplication { fun, arg } = &*t.node {
        args.push(arg);
        t = fun;
    }
    args.reverse();
    (t, args)
}
fn binary<'a>(t: &'a STerm, op: &str) -> Option<(&'a STerm, &'a STerm)> {
    if let STermNode::SApplication { fun, arg: r } = &*t.node
        && let STermNode::SApplication { fun, arg: l } = &*fun.node
        && matches!(&*fun.node,STermNode::SVar{name} if name.pretty()==op)
    {
        Some((l, r))
    } else {
        None
    }
}
fn numeric_call(t: &STerm, n: &Name) -> Result<Option<Vec<Literal>>> {
    let (head, args) = unary_head(t);
    let mut out = vec![]; // Source converts args before testing the target.
    for a in args.into_iter().rev() {
        let Some(v) = numeric(a)? else {
            return Ok(None);
        };
        out.push(v);
    }
    if matches!(&*head.node,STermNode::SVar{name} if name.pretty()==n.pretty()) {
        out.reverse();
        Ok(Some(out))
    } else {
        Ok(None)
    }
}
fn training_point(t: &STerm, n: &Name, op: &str, both: bool) -> Result<Option<Vec<Literal>>> {
    let Some((l, r)) = binary(t, op) else {
        return Ok(None);
    };
    for (call, expected) in std::iter::once((l, r)).chain(both.then_some((r, l))) {
        let Some(value) = numeric(expected)? else {
            continue;
        };
        if let Some(mut vals) = numeric_call(call, n)? {
            vals.push(value);
            return Ok(Some(vals));
        }
    }
    Ok(None)
}
fn store_training(t: &STerm, n: &Name, md: &mut Metadata, maximize: bool) -> Result<()> {
    let t = if maximize {
        let Some((zero, r)) = binary(t, "-") else {
            return Ok(());
        };
        if !literal(zero).is_some_and(|v| literal_equal(v, &Literal::Int(DecimalInt(0.into())))) {
            return Ok(());
        }
        r
    } else {
        t
    };
    if let Some((l, r)) = binary(t, "*")
        && l.source_eq(r)
        && let Some(vals) = training_point(r, n, "-", false)?
    {
        md.entry(n).training_data.get_or_insert_default().push(vals);
    }
    Ok(())
}
fn scalar(t: &STerm) -> Option<Literal> {
    literal(t).filter(|v| !matches!(v, Literal::Unit)).cloned()
}
fn named_list(t: &STerm, suffix: &str) -> bool {
    match &*t.node {
        STermNode::SQualifiedVar { name, .. } => name.pretty() == suffix,
        STermNode::SVar { name } => {
            name.pretty() == suffix || name.pretty().ends_with(&format!("_{suffix}"))
        }
        _ => false,
    }
}
fn list_value(t: &STerm) -> Option<Vec<Literal>> {
    let mut t = t;
    let mut out = vec![];
    loop {
        if named_list(t, "nil") {
            return Some(out);
        }
        if let STermNode::SApplication { fun, arg: tail } = &*t.node
            && let STermNode::SApplication { fun, arg: head } = &*fun.node
            && named_list(fun, "cons")
        {
            out.push(scalar(head)?);
            t = tail;
        } else {
            return None;
        }
    }
}
fn legacy_value(t: &STerm) -> Option<GroundValue> {
    scalar(t)
        .map(GroundValue::Scalar)
        .or_else(|| list_value(t).map(GroundValue::List))
}
fn constructor_value(t: &STerm, r: &ConstructorRegistry, level: usize) -> Option<GroundValue> {
    if level > 16 {
        return None;
    }
    let mut t = t;
    if let STermNode::SAnnotation { expr, .. } = &*t.node {
        return constructor_value(expr, r, level);
    }
    if let Some(v) = scalar(t) {
        return Some(GroundValue::Scalar(v));
    }
    let mut args = vec![];
    loop {
        match &*t.node {
            STermNode::SApplication { fun, arg } => {
                args.push(constructor_value(arg, r, level + 1)?);
                t = fun
            }
            STermNode::STypeApplication { body, .. } => t = body,
            _ => break,
        }
    }
    if let STermNode::SVar { name } = &*t.node
        && r.constructor_fields(name.pretty())
            .is_some_and(|f| f.len() == args.len())
    {
        args.reverse();
        Some(GroundValue::Constructor {
            tag: name.pretty().into(),
            arguments: args,
        })
    } else {
        None
    }
}
fn io_example(
    t: &STerm,
    n: &Name,
    decode: impl Fn(&STerm) -> Option<GroundValue>,
) -> Option<IoExample> {
    let (l, r) = binary(t, "==")?;
    for (call, out) in [(l, r), (r, l)] {
        let Some(out) = decode(out) else { continue };
        let (head, args) = unary_head(call);
        let Some(vals) = args.into_iter().map(&decode).collect::<Option<Vec<_>>>() else {
            continue;
        };
        if matches!(&*head.node,STermNode::SVar{name} if name.pretty()==n.pretty()||name.pretty().ends_with(&format!("_{}",n.pretty())))
        {
            return Some((vals, out));
        }
    }
    None
}
struct Objective {
    minimize: bool,
    length: GoalLength,
    kind: GoalKind,
}
impl Objective {
    fn new(minimize: bool, length: GoalLength, kind: GoalKind) -> Self {
        Self {
            minimize,
            length,
            kind,
        }
    }
}
fn optimizer(
    fun: &Definition,
    md: &mut Metadata,
    fresh: &mut FreshCounter,
    expr: STerm,
    ty: SType,
    objective: Objective,
) -> Definition {
    let Objective {
        minimize,
        length,
        kind,
    } = objective;
    let count = md
        .get(&fun.name)
        .and_then(|m| m.goals.as_ref())
        .map_or(0, Vec::len);
    let name = Name::new(
        &format!(
            "_fitness_{}_{}_{count}",
            if minimize { "minimize" } else { "maximize" },
            fun.name
        ),
        fresh.fresh(),
    );
    let base = if let STypeNode::SRefinedType { ty, .. } = &*ty.node {
        ty
    } else {
        &ty
    };
    let (ty, body) = if matches!(&*base.node,STypeNode::STypeConstructor{name,..} if name.pretty()=="Array")
    {
        let arr = Name::new("arr", fresh.fresh());
        (
            SType::builtin("Float"),
            STerm::let_(
                arr,
                Some(STerm::annotate(expr, ty, default_location())),
                app(
                    v(Name::new("native", 0)),
                    lit(Literal::String("arr".into()), "String"),
                ),
                Multiplicity::One,
                default_location(),
            ),
        )
    } else {
        (ty, expr)
    };
    md.entry(&fun.name)
        .goals
        .get_or_insert_default()
        .push(Goal {
            minimize,
            length,
            function: name.clone(),
            kind,
        });
    helper(name, ty, body)
}
fn one() -> GoalLength {
    GoalLength::Integer(DecimalInt(1.into()))
}

/// The caller controls file resolution/access; inline CSV never opens files.
/// A source-backed compiler may provide a cwd-relative reader, matching Python.
pub struct Expander<'a, F> {
    pub fresh: &'a mut FreshCounter,
    pub constructors: &'a ConstructorRegistry,
    pub read_csv: F,
}
impl<F: FnMut(&str) -> Result<String>> Expander<'_, F> {
    fn expand_one(
        &mut self,
        dec: &Decorator,
        fun: &Definition,
        md: &mut Metadata,
    ) -> Result<Option<Vec<Definition>>> {
        let n = &fun.name;
        let args = &dec.macro_args;
        let arg = args.first();
        let name = dec.name.pretty();
        let mut extras = vec![];
        match name {
            "doc" => {
                let [a] = args.as_slice() else {
                    return Err(DecoratorError::invalid(
                        dec,
                        "expected exactly one string literal",
                    ));
                };
                let Some(Literal::String(s)) = literal(a) else {
                    return Err(DecoratorError::invalid(
                        dec,
                        "expected exactly one string literal",
                    ));
                };
                md.entry(n).doc = Some(s.clone());
            }
            "bounded_cnf" => {
                let [a] = args.as_slice() else {
                    return Err(DecoratorError::invalid(
                        dec,
                        "expected one nonnegative integer literal clause bound",
                    ));
                };
                let Some(Literal::Int(i)) = literal(a) else {
                    return Err(DecoratorError::invalid(
                        dec,
                        "expected one nonnegative integer literal clause bound",
                    ));
                };
                if i.0.sign() == Sign::Minus {
                    return Err(DecoratorError::invalid(
                        dec,
                        "expected one nonnegative integer literal clause bound",
                    ));
                }
                if md.get(n).is_some_and(|m| m.bounded_cnf.is_some()) {
                    return Err(DecoratorError::invalid(dec, "duplicate clause bound"));
                }
                md.entry(n).bounded_cnf = Some(i.clone());
            }
            "allow_recursion" => md.entry(n).recursion = Some(true),
            "error_fitness" => md.entry(n).error_fitness = arg.cloned(),
            "minimize_size" => {
                if !args.is_empty() {
                    return Err(DecoratorError::invalid(
                        dec,
                        "expected no arguments; use @minimize_size",
                    ));
                }
                md.entry(n).goals.get_or_insert_default().push(Goal {
                    minimize: true,
                    length: one(),
                    function: n.clone(),
                    kind: GoalKind::Size,
                });
            }
            "property" => {
                let samples = if let Some(a) = arg {
                    match literal(a) {
                        Some(v @ (Literal::Int(_) | Literal::Bool(_))) => Some(v.clone()),
                        _ => return Ok(None),
                    }
                } else {
                    None
                };
                md.entry(n).property = Some(Property { samples });
            }
            "cluster" => {
                let name = Name::new(&format!("_cluster_{n}"), self.fresh.fresh());
                extras.push(helper(name.clone(), SType::builtin("Top"), args[0].clone()));
                md.entry(n).cluster = Some(name);
            }
            "require" => extras.push(optimizer(
                fun,
                md,
                self.fresh,
                violation(args[0].clone()),
                SType::builtin("Int"),
                Objective::new(
                    true,
                    GoalLength::Integer(DecimalInt(0.into())),
                    GoalKind::Require,
                ),
            )),
            "minimize_cputime" | "minimize_energy" => extras.push(optimizer(
                fun,
                md,
                self.fresh,
                args[0].clone(),
                SType::builtin("Top"),
                Objective::new(
                    true,
                    one(),
                    if name == "minimize_cputime" {
                        GoalKind::Cputime
                    } else {
                        GoalKind::Energy
                    },
                ),
            )),
            "minimize" | "maximize" | "minimize_int" | "minimize_float" | "maximize_int"
            | "maximize_float" => {
                let maximize = name.starts_with("maximize");
                store_training(&args[0], n, md, maximize)?;
                let ty = SType::builtin(if name.ends_with("_int") {
                    "Int"
                } else {
                    "Float"
                });
                let (expr, minimize) = if name == "maximize" {
                    (
                        bin("-", lit(Literal::from_float(0.0), "Float"), args[0].clone()),
                        true,
                    )
                } else {
                    (args[0].clone(), !maximize)
                };
                extras.push(optimizer(
                    fun,
                    md,
                    self.fresh,
                    expr,
                    ty,
                    Objective::new(minimize, one(), GoalKind::Expression),
                ));
            }
            "multi_minimize_float" | "multi_minimize_int" => {
                let (number, text) = match literal(&args[1]) {
                    Some(Literal::Int(i)) => (GoalLength::Integer(i.clone()), i.0.to_string()),
                    Some(Literal::Bool(b)) => (
                        GoalLength::Boolean(*b),
                        if *b { "True" } else { "False" }.into(),
                    ),
                    _ => return Ok(None),
                };
                let element = if name.ends_with("_int") {
                    "Int"
                } else {
                    "Float"
                };
                let generated = format!("{{v:(Array {element}) | Array_size v = {text}}}");
                let ty = parse_type(&generated, "<prelude>", self.fresh).map_err(|e| match e {
                    SurfaceError::Syntax(error) => {
                        let mut result = DecoratorError::new(error.category, "");
                        result.generated_type_error = Some(Box::new((generated, *error)));
                        result
                    }
                    _ => DecoratorError::new("ParseError", e.to_string()),
                })?;
                extras.push(optimizer(
                    fun,
                    md,
                    self.fresh,
                    args[0].clone(),
                    ty,
                    Objective::new(true, number, GoalKind::Expression),
                ));
            }
            "example" => {
                let assertion = &args[0];
                let count = md
                    .get(n)
                    .and_then(|m| m.examples.as_ref())
                    .map_or(0, Vec::len);
                let test_name = Name::new(&format!("_example_{n}_{count}"), self.fresh.fresh());
                let text = pretty_term(assertion, true);
                extras.push(helper(
                    test_name.clone(),
                    SType::builtin("Bool"),
                    assertion.clone(),
                ));
                md.entry(n).examples.get_or_insert_default().push(Example {
                    function: test_name,
                    text: text.clone(),
                });
                if let Some(vals) = training_point(assertion, n, "==", true)? {
                    md.entry(n).training_data.get_or_insert_default().push(vals);
                }
                let params = || fun.args.iter().map(|(n, _)| n.clone()).collect();
                if let Some(io) =
                    io_example(assertion, n, |t| constructor_value(t, self.constructors, 0))
                {
                    let m = md.entry(n);
                    m.constructor_io_examples.get_or_insert_default().push(io);
                    m.io_params = Some(params());
                }
                if let Some(io) = io_example(assertion, n, legacy_value) {
                    let m = md.entry(n);
                    m.io_examples.get_or_insert_default().push(io);
                    m.io_params.get_or_insert_with(params);
                } else {
                    md.entry(n)
                        .example_io_miss
                        .get_or_insert_default()
                        .push(text);
                }
                extras.push(optimizer(
                    fun,
                    md,
                    self.fresh,
                    violation(assertion.clone()),
                    SType::builtin("Int"),
                    Objective::new(true, one(), GoalKind::Example),
                ));
            }
            "csv_data" | "csv_file" => {
                let Some(Literal::String(s)) = arg.and_then(literal) else {
                    return Ok(None);
                };
                let content = if name == "csv_file" {
                    (self.read_csv)(s)?
                } else {
                    s.clone()
                };
                extras.push(csv_specification(&content, fun, md, self.fresh)?);
            }
            _ => return Err(DecoratorError::new("UnknownDecoratorError", name)),
        }
        Ok(Some(extras))
    }
    pub fn apply(
        &mut self,
        fun: &Definition,
        md: &mut Metadata,
    ) -> Result<(Definition, Vec<Definition>)> {
        let mut sugar = vec![];
        let mut core = vec![];
        let mut deferred = vec![];
        for d in &fun.decorators {
            let n = d.name.pretty();
            if SUGAR.contains(&n) {
                if ready(d) {
                    sugar.push(d)
                } else {
                    deferred.push(d.clone())
                }
            } else if CORE.contains(&n) {
                core.push(d.clone())
            } else if prefix(n) {
                deferred.push(d.clone())
            } else {
                return Err(DecoratorError {
                    generated_type_error: None,
                    category: "UnknownDecoratorError".into(),
                    message: format!(
                        "Unknown decorator named {n}, in function {}.",
                        fun.name.pretty()
                    ),
                    loc: Some(d.loc.clone()),
                });
            }
        }
        let mut partial = Definition {
            decorators: core.into_iter().chain(deferred).collect(),
            ..fun.clone()
        };
        let mut extras = vec![];
        for d in sugar {
            if let Some(more) = self.expand_one(d, &partial, md)? {
                extras.extend(more)
            } else {
                partial.decorators.push(d.clone())
            }
        }
        Ok((partial, extras))
    }
    pub fn apply_definitions(
        &mut self,
        defs: &[Definition],
        md: &mut Metadata,
    ) -> Result<Vec<Definition>> {
        let mut primary = vec![];
        let mut helpers = vec![];
        for d in defs {
            let (d, extra) = self.apply(d, md)?;
            primary.push(d);
            helpers.extend(extra);
        }
        primary.extend(helpers);
        Ok(primary)
    }
}
/// Move only registered core decorators into the queue. Unexpanded prefixes
/// or incomplete macros are dropped exactly at this source boundary.
pub fn collect_core_queue(defs: &[Definition], md: &mut Metadata) -> Vec<Definition> {
    let q = md.core_queue.get_or_insert_default();
    defs.iter()
        .map(|d| {
            q.extend(
                d.decorators
                    .iter()
                    .filter(|d| CORE.contains(&d.name.pretty()))
                    .map(|dec| (d.name.clone(), dec.clone())),
            );
            Definition {
                decorators: vec![],
                is_private: false,
                is_theorem: false,
                mutual_group_id: None,
                ..d.clone()
            }
        })
        .collect()
}
/// The registered source core hooks are metadata actions only. The caller
/// is responsible for running this phase at the appropriate typechecking
/// seam; an LLVM/GPU option here is not an executed backend or proof.
pub fn apply_core_decorators(md: &mut Metadata) -> Result<()> {
    for (name, dec) in md.core_queue.take().unwrap_or_default() {
        match dec.name.pretty() {
            "after_typecheck" => {
                if !dec.macro_args.is_empty() {
                    return Err(DecoratorError::new(
                        "AssertionError",
                        "after_typecheck expects no arguments",
                    ));
                }
                md.entry(&name).ran_after_typecheck = Some(true);
            }
            "llvm" => {
                let mut options = [
                    ("llvm", Literal::Bool(true)),
                    ("llvm_debug", Literal::Bool(false)),
                    ("llvm_cache", Literal::Bool(false)),
                ];
                backend_options(
                    &mut options,
                    &dec,
                    &[("debug", "llvm_debug"), ("cache", "llvm_cache")],
                );
                let [(_, enabled), (_, debug), (_, cache)] = options;
                let entry = md.entry(&name);
                entry.llvm = Some(enabled);
                entry.llvm_debug = Some(debug);
                entry.llvm_cache = Some(cache);
            }
            "gpu" => {
                let mut options = [
                    ("gpu", Literal::Bool(true)),
                    ("gpu_device", Literal::String("cuda".into())),
                    ("gpu_debug", Literal::Bool(false)),
                    ("gpu_cache", Literal::Bool(false)),
                    ("gpu_block_size", Literal::Int(DecimalInt(1.into()))),
                    ("gpu_thread_count", Literal::Int(DecimalInt(1.into()))),
                ];
                backend_options(
                    &mut options,
                    &dec,
                    &[
                        ("target", "gpu_device"),
                        ("device", "gpu_device"),
                        ("debug", "gpu_debug"),
                        ("cache", "gpu_cache"),
                        ("block_size", "gpu_block_size"),
                        ("thread_count", "gpu_thread_count"),
                    ],
                );
                let [
                    (_, enabled),
                    (_, device),
                    (_, debug),
                    (_, cache),
                    (_, block),
                    (_, threads),
                ] = options;
                let entry = md.entry(&name);
                entry.gpu = Some(enabled);
                entry.gpu_device = Some(device);
                entry.gpu_debug = Some(debug);
                entry.gpu_cache = Some(cache);
                entry.gpu_block_size = Some(block);
                entry.gpu_thread_count = Some(threads);
            }
            other => return Err(DecoratorError::new("KeyError", format!("{other:?}"))),
        }
    }
    Ok(())
}
fn backend_options(options: &mut [(&str, Literal)], dec: &Decorator, aliases: &[(&str, &str)]) {
    // The enabled field has a default but no positional slot; named
    // arguments may override it by its full source key.
    for ((_, value), arg) in options.iter_mut().skip(1).zip(&dec.macro_args) {
        if let Some(v) = literal(arg) {
            *value = v.clone();
        }
    }
    for (name, arg) in &dec.named_args {
        let key = aliases
            .iter()
            .find(|(alias, _)| *alias == name.pretty())
            .map_or(name.pretty(), |(_, key)| *key);
        if let Some((_, value)) = options.iter_mut().find(|(k, _)| *k == key)
            && let Some(v) = literal(arg)
        {
            *value = v.clone();
        }
    }
}

/// Source compilation makes a shallow dict copy before applying its core
/// phase. Values for pre-existing function keys are shared dictionaries:
/// their core fields become visible in source_metadata too, but fresh
/// core-only entries and removal of the queue affect only final metadata.
pub fn complete_core_metadata(source: &mut Metadata) -> Result<Metadata> {
    let mut applied = source.clone();
    apply_core_decorators(&mut applied)?;
    for (name, record) in &mut source.functions {
        if let Some(final_record) = applied.get(name) {
            *record = final_record.clone();
        }
    }
    Ok(applied)
}

pub fn lower_by_with_metadata(
    defs: &[Definition],
    md: &mut Metadata,
    fresh: &mut FreshCounter,
) -> Result<Vec<Definition>> {
    let mut scripts: desugar_proofs::TacticMetadata = md
        .functions
        .iter()
        .filter_map(|(n, m)| m.tactic_scripts.as_ref().map(|s| (n.clone(), s.clone())))
        .collect();
    let result = desugar_proofs::lower_by_definitions(defs, &mut scripts, fresh);
    for (n, s) in scripts {
        md.entry(&n).tactic_scripts = Some(s);
    }
    Ok(result?)
}

// Unicode 15.0 decimal zero codepoints from Python 3.12.
const DECIMAL_ZERO: &[u32] = &[
    0x30, 0x660, 0x6f0, 0x7c0, 0x966, 0x9e6, 0xa66, 0xae6, 0xb66, 0xbe6, 0xc66, 0xce6, 0xd66,
    0xde6, 0xe50, 0xed0, 0xf20, 0x1040, 0x1090, 0x17e0, 0x1810, 0x1946, 0x19d0, 0x1a80, 0x1a90,
    0x1b50, 0x1bb0, 0x1c40, 0x1c50, 0xa620, 0xa8d0, 0xa900, 0xa9d0, 0xa9f0, 0xaa50, 0xabf0, 0xff10,
    0x104a0, 0x10d30, 0x11066, 0x110f0, 0x11136, 0x111d0, 0x112f0, 0x11450, 0x114d0, 0x11650,
    0x116c0, 0x11730, 0x118e0, 0x11950, 0x11c50, 0x11d50, 0x11da0, 0x11f50, 0x16a60, 0x16ac0,
    0x16b50, 0x1d7ce, 0x1d7d8, 0x1d7e2, 0x1d7ec, 0x1d7f6, 0x1e140, 0x1e2f0, 0x1e4f0, 0x1e950,
    0x1fbf0,
];

#[derive(Clone, Copy, Eq, PartialEq)]
enum Column {
    Int,
    Float,
    Bool,
    String,
}
impl Column {
    fn name(self) -> &'static str {
        match self {
            Self::Int => "Int",
            Self::Float => "Float",
            Self::Bool => "Bool",
            Self::String => "String",
        }
    }
}
fn column(ty: &SType) -> Result<Column> {
    let mut ty = ty;
    while let STypeNode::SRefinedType { ty: t, .. } = &*ty.node {
        ty = t;
    }
    if let STypeNode::STypeConstructor { name, args, .. } = &*ty.node
        && args.is_empty()
    {
        match name.pretty() {
            "Int" => return Ok(Column::Int),
            "Float" => return Ok(Column::Float),
            "Bool" => return Ok(Column::Bool),
            "String" => return Ok(Column::String),
            _ => (),
        }
    }
    Err(DecoratorError::value(format!(
        "CSV specifications require scalar Int/Float/Bool/String columns, got {ty}"
    )))
}
fn strip(s: &str) -> &str {
    s.trim_matches(|c: char| c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&c))
}
fn normalized_number(s: &str) -> Option<String> {
    let s = strip(s);
    let mut chars = String::new();
    for c in s.chars() {
        if c.is_ascii() {
            chars.push(c)
        } else {
            let code = c as u32;
            let z = DECIMAL_ZERO.iter().find(|&&z| code >= z && code - z < 10)?;
            chars.push(char::from(b'0' + (code - z) as u8));
        }
    }
    let bytes = chars.as_bytes();
    if bytes.iter().enumerate().any(|(i, b)| {
        *b == b'_'
            && (i == 0
                || i + 1 == bytes.len()
                || !bytes[i - 1].is_ascii_digit()
                || !bytes[i + 1].is_ascii_digit())
    }) {
        return None;
    }
    Some(chars.replace('_', ""))
}
fn parse_cell(cell: &str, ty: Column) -> Option<Literal> {
    match ty {
        Column::String => Some(Literal::String(cell.to_owned())),
        Column::Bool => match strip(cell).to_lowercase().as_str() {
            "true" => Some(Literal::Bool(true)),
            "false" => Some(Literal::Bool(false)),
            _ => None,
        },
        Column::Int => {
            let n = normalized_number(cell)?;
            let digits = n.trim_start_matches(['+', '-']);
            if digits.is_empty()
                || digits.len() > 4300
                || !digits.bytes().all(|b| b.is_ascii_digit())
            {
                return None;
            }
            Some(Literal::Int(DecimalInt(n.parse().ok()?)))
        }
        Column::Float => {
            let n = normalized_number(cell)?;
            let f = n.parse::<f64>().ok()?;
            f.is_finite().then(|| Literal::from_float(f))
        }
    }
}
fn python_repr(s: &str) -> String {
    let quote = if s.contains('\'') && !s.contains('"') {
        '"'
    } else {
        '\''
    };
    let mut out = String::from(quote);
    for c in s.chars() {
        if c == quote || c == '\\' {
            out.push('\\');
            out.push(c)
        } else {
            match c {
                '\n' => out.push_str("\\n"),
                '\r' => out.push_str("\\r"),
                '\t' => out.push_str("\\t"),
                c if c.is_control() || (c.is_whitespace() && c != ' ') => {
                    let v = c as u32;
                    if v <= 255 {
                        out.push_str(&format!("\\x{v:02x}"))
                    } else if v <= 65535 {
                        out.push_str(&format!("\\u{v:04x}"))
                    } else {
                        out.push_str(&format!("\\U{v:08x}"))
                    }
                }
                _ => out.push(c),
            }
        }
    }
    out.push(quote);
    out
}
#[derive(Clone, Copy, PartialEq, Eq)]
enum CsvState {
    Start,
    Unquoted,
    Quoted,
    AfterQuote,
    EndRow,
}
// Equivalent non-strict comma/quote dialect and StringIO newline semantics.
// This consumes text, not Python code, and preserves embedded quoted newlines.
fn csv_rows(s: &str) -> Result<Vec<Vec<String>>> {
    let s = s.replace("\\n", "\n");
    let mut rows = vec![];
    let mut row = vec![];
    let mut field = String::new();
    let mut state = CsvState::Start;
    let mut length = 0usize;
    let push = |row: &mut Vec<String>, field: &mut String, length: &mut usize| {
        row.push(std::mem::take(field));
        *length = 0
    };
    for line in s.split_inclusive('\n') {
        for c in line.chars() {
            let mut append = false;
            match state {
                CsvState::Start => match c {
                    '"' => state = CsvState::Quoted,
                    ',' => push(&mut row, &mut field, &mut length),
                    '\r' | '\n' => {
                        if !row.is_empty() {
                            push(&mut row, &mut field, &mut length)
                        }
                        state = CsvState::EndRow
                    }
                    _ => {
                        append = true;
                        state = CsvState::Unquoted
                    }
                },
                CsvState::Unquoted => match c {
                    ',' => {
                        push(&mut row, &mut field, &mut length);
                        state = CsvState::Start
                    }
                    '\r' | '\n' => {
                        push(&mut row, &mut field, &mut length);
                        state = CsvState::EndRow
                    }
                    _ => append = true,
                },
                CsvState::Quoted => {
                    if c == '"' {
                        state = CsvState::AfterQuote
                    } else {
                        append = true
                    }
                }
                CsvState::AfterQuote => match c {
                    '"' => {
                        append = true;
                        state = CsvState::Quoted
                    }
                    ',' => {
                        push(&mut row, &mut field, &mut length);
                        state = CsvState::Start
                    }
                    '\r' | '\n' => {
                        push(&mut row, &mut field, &mut length);
                        state = CsvState::EndRow
                    }
                    _ => {
                        append = true;
                        state = CsvState::Unquoted
                    }
                },
                CsvState::EndRow => {
                    if c != '\r' && c != '\n' {
                        return Err(DecoratorError::new(
                            "Error",
                            "new-line character seen in unquoted field - do you need to open the file with newline=''?",
                        ));
                    }
                }
            }
            if append {
                length += 1;
                if length > 131072 {
                    return Err(DecoratorError::new(
                        "Error",
                        "field larger than field limit (131072)",
                    ));
                }
                field.push(c)
            }
        }
        if state == CsvState::EndRow {
            rows.push(std::mem::take(&mut row));
            state = CsvState::Start;
        } else if state != CsvState::Quoted {
            if state != CsvState::Start || !row.is_empty() {
                push(&mut row, &mut field, &mut length);
                rows.push(std::mem::take(&mut row));
            }
            state = CsvState::Start;
        }
    }
    if state == CsvState::Quoted {
        push(&mut row, &mut field, &mut length);
        rows.push(row)
    }
    Ok(rows)
}
fn parse_rows(content: &str, columns: &[Column]) -> Result<Vec<Vec<Literal>>> {
    let mut out = vec![];
    for (i, row) in csv_rows(content)?.into_iter().enumerate() {
        if row.is_empty()
            || (!columns.contains(&Column::String) && row.iter().all(|s| strip(s).is_empty()))
        {
            continue;
        }
        if row.len() != columns.len() {
            return Err(DecoratorError::value(format!(
                "CSV row {} has {} columns, expected {}",
                i + 1,
                row.len(),
                columns.len()
            )));
        }
        let values = row
            .iter()
            .zip(columns)
            .enumerate()
            .map(|(j, (cell, ty))| {
                parse_cell(cell, *ty).ok_or_else(|| {
                    DecoratorError::value(format!(
                        "CSV row {}, column {}: invalid {} : {}",
                        i + 1,
                        j + 1,
                        ty.name(),
                        python_repr(cell)
                    ))
                })
            })
            .collect::<Result<Vec<_>>>()?;
        out.push(values)
    }
    if out.is_empty() {
        return Err(DecoratorError::value(
            "CSV data must contain at least one row",
        ));
    }
    Ok(out)
}
fn csv_specification(
    content: &str,
    fun: &Definition,
    md: &mut Metadata,
    fresh: &mut FreshCounter,
) -> Result<Definition> {
    let columns = fun
        .args
        .iter()
        .map(|(_, t)| column(t))
        .chain(std::iter::once(column(&fun.ty)))
        .collect::<Result<Vec<_>>>()?;
    let rows = parse_rows(content, &columns)?;
    let out_ty = *columns.last().expect("return column");
    let numeric = matches!(out_ty, Column::Int | Column::Float);
    let errors = rows.iter().map(|row| {
        let call = row[..row.len() - 1]
            .iter()
            .zip(&columns)
            .fold(v(fun.name.clone()), |f, (value, ty)| {
                app(f, lit(value.clone(), ty.name()))
            });
        let expected = lit(row.last().expect("return value").clone(), out_ty.name());
        if numeric {
            let error = bin("-", call, expected);
            bin("*", error.clone(), error)
        } else {
            violation(bin("==", call, expected))
        }
    });
    let total = errors.reduce(|a, b| bin("+", a, b)).expect("nonempty rows");
    let m = md.entry(&fun.name);
    m.csv_examples.get_or_insert_default().extend(
        rows.iter()
            .map(|r| (r[..r.len() - 1].to_vec(), r.last().expect("row").clone())),
    );
    m.io_params = Some(fun.args.iter().map(|(n, _)| n.clone()).collect());
    if columns
        .iter()
        .all(|t| matches!(t, Column::Int | Column::Float))
    {
        m.training_data.get_or_insert_default().extend(rows)
    }
    Ok(optimizer(
        fun,
        md,
        fresh,
        total,
        SType::builtin(if numeric { out_ty.name() } else { "Int" }),
        Objective::new(true, one(), GoalKind::Csv),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::surface_transform::parse_program;
    fn expand(source: &str, md: &mut Metadata) -> Result<Vec<Definition>> {
        let mut fresh = FreshCounter::default();
        let p = parse_program(source, "test.ae", &mut fresh).unwrap();
        Expander {
            fresh: &mut fresh,
            constructors: &ConstructorRegistry::default(),
            read_csv: |_: &str| Err(DecoratorError::new("FileNotFoundError", "fixture")),
        }
        .apply_definitions(&p.definitions, md)
    }
    #[test]
    fn core_actions_are_queued_not_executed() {
        let mut m = Metadata::default();
        let defs = expand(
            "@after_typecheck\n@exa\n@doc(\"hi\")\n@llvm\ndef f:Int:=0;",
            &mut m,
        )
        .unwrap();
        assert_eq!(
            defs[0]
                .decorators
                .iter()
                .map(|d| d.name.pretty())
                .collect::<Vec<_>>(),
            ["after_typecheck", "llvm", "exa"]
        );
        assert_eq!(m.get(&defs[0].name).unwrap().doc.as_deref(), Some("hi"));
        assert!(m.core_queue.is_none());
        let defs = collect_core_queue(&defs, &mut m);
        assert!(defs[0].decorators.is_empty());
        assert_eq!(
            m.core_queue
                .as_ref()
                .unwrap()
                .iter()
                .map(|(_, d)| d.name.pretty())
                .collect::<Vec<_>>(),
            ["after_typecheck", "llvm"]
        );
    }
    #[test]
    fn core_actions_preserve_raw_literals_order_and_source_record_aliases() {
        let mut m = Metadata::default();
        let defs = expand(
            "@doc(\"existing\")\n@llvm(true,false)\n@llvm(llvm:=false,cache:=2.5)\n@gpu(target:=\"metal\",device:=\"cuda\",block_size:=128)\n@after_typecheck\ndef f:Int:=0; @llvm\ndef g:Int:=1;",
            &mut m,
        ).unwrap();
        let defs = collect_core_queue(&defs, &mut m);
        assert!(m.get(&defs[0].name).unwrap().llvm.is_none());
        let final_md = complete_core_metadata(&mut m).unwrap();
        let f = final_md.get(&defs[0].name).unwrap();
        assert_eq!(f.doc.as_deref(), Some("existing"));
        assert_eq!(f.llvm, Some(Literal::Bool(false)));
        assert_eq!(f.llvm_debug, Some(Literal::Bool(false)));
        assert_eq!(f.llvm_cache, Some(Literal::from_float(2.5)));
        assert_eq!(f.gpu_device, Some(Literal::String("cuda".into())));
        assert_eq!(f.gpu_block_size, Some(Literal::Int(DecimalInt(128.into()))));
        assert_eq!(f.ran_after_typecheck, Some(true));
        assert!(final_md.core_queue.is_none());
        assert_eq!(m.get(&defs[0].name), Some(f)); // source's shared old dictionary
        assert!(m.get(&defs[1].name).is_none()); // newly added key not in source snapshot
        assert!(m.core_queue.as_ref().is_some_and(|q| q.len() == 5));
        let mut repeated = final_md.clone();
        apply_core_decorators(&mut repeated).unwrap();
        assert_eq!(repeated, final_md);
    }
    #[test]
    fn require_records_zero_dimension_and_not_a_proof() {
        let mut m = Metadata::default();
        let defs = expand("@require(f 1 > 0)\ndef f(x:Int):Int:=?h;", &mut m).unwrap();
        let g = &m.get(&defs[0].name).unwrap().goals.as_ref().unwrap()[0];
        assert_eq!(g.kind, GoalKind::Require);
        assert_eq!(g.length, GoalLength::Integer(DecimalInt(0.into())));
        assert!(matches!(*defs[0].body.node, STermNode::SHole { .. }));
        assert!(matches!(*defs[1].body.node, STermNode::SIf { .. }));
    }
    #[test]
    fn examples_and_squared_errors_record_only_numeric_labels() {
        let mut m = Metadata::default();
        let defs=expand("@example(f 1 = 2)\n@minimize_int(f 2 - 3)\n@minimize_int((f 3-4)*(f 3-4))\ndef f(x:Int):Int:=?h;",&mut m).unwrap();
        let meta = m.get(&defs[0].name).unwrap();
        assert_eq!(meta.training_data.as_ref().unwrap().len(), 2);
        assert_eq!(meta.goals.as_ref().unwrap().len(), 3);
        assert_eq!(meta.examples.as_ref().unwrap()[0].text, "f 1 = 2");
        assert_eq!(defs.len(), 5);
    }
    #[test]
    fn unknown_and_invalid_decorators_do_not_disappear() {
        let mut m = Metadata::default();
        assert_eq!(
            expand("@not_a_decorator\ndef f:Int:=0;", &mut m)
                .unwrap_err()
                .category,
            "UnknownDecoratorError"
        );
        assert_eq!(
            expand("@bounded_cnf(true)\ndef f:Int:=0;", &mut m)
                .unwrap_err()
                .category,
            "InvalidDecoratorArgumentError"
        );
    }
    #[test]
    fn csv_preserves_types_and_quoted_newlines() {
        let rows = parse_rows(
            "\"a,b\",\"c\"\"d\"\n\"a\nb\",z",
            &[Column::String, Column::String],
        )
        .unwrap();
        assert_eq!(
            rows[0],
            [
                Literal::String("a,b".into()),
                Literal::String("c\"d".into())
            ]
        );
        assert_eq!(rows[1][0], Literal::String("a\nb".into()));
        assert_eq!(
            parse_rows("١٢,３", &[Column::Int, Column::Int]).unwrap()[0],
            [
                Literal::Int(DecimalInt(12.into())),
                Literal::Int(DecimalInt(3.into()))
            ]
        );
        assert!(parse_rows("1,inf", &[Column::Float, Column::Float]).is_err());
    }
    #[test]
    fn tactic_scripts_compose_without_dropping_documentation() {
        let mut md = Metadata::default();
        let mut defs = expand("@doc(\"hi\")\n@llvm\ndef f:Int:=0;", &mut md).unwrap();
        defs[0].body = STerm::synthetic(STermNode::SBy {
            steps: vec!["smt".into()],
        });
        let ds = lower_by_with_metadata(&defs, &mut md, &mut FreshCounter::default()).unwrap();
        let m = md.get(&defs[0].name).unwrap();
        assert_eq!(m.doc.as_deref(), Some("hi"));
        assert_eq!(m.tactic_scripts.as_ref().unwrap().len(), 1);
        assert!(matches!(*ds[0].body.node, STermNode::SHole { .. }));
        let _ = collect_core_queue(&ds, &mut md);
        assert_eq!(md.core_queue.unwrap().len(), 1);
    }
}
