//! Native Z3 discharge for the supported concrete carrier fragment.
//! This is an explicit partial verifier: Horn clauses and abstract/
//! inductive carrier encodings are not guessed. Guarded reflection uses actual
//! solver decisions, and unsupported paths remain unproved.
use crate::{
    ast::{Liquid, LiquidNode, Literal, Type, TypeNode},
    inductives::ConstructorRegistry,
    name::{FreshCounter, Name},
    smt_numeric::{self, HostNumber},
    smt_prepare::{Clause, Scope, prepare_clause_with_specializer, walk_scoped},
    smt_reflect::{GuardDecision, ReflectionPreparation, evaluate_guarded, prepare_reflection},
    vcs::Constraint,
};
use serde::Serialize;
use std::{cmp::Ordering, collections::HashMap, rc::Rc, str::FromStr, sync::Arc};
use z3::{
    Config, FuncDecl, Params, SatResult, Solver, Sort, Symbol,
    ast::{Ast, Bool, Dynamic, Int, Real, Seq, Set, String as ZString},
};

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum Verdict {
    Valid,
    Invalid { model: Option<String> },
    Unknown { reason: String },
    Unsupported { reason: String },
}
impl Verdict {
    pub fn proved(&self) -> bool {
        matches!(self, Self::Valid)
    }
}
pub fn solver_version() -> String {
    z3::full_version().into()
}
fn classify(result: SatResult, model: Option<String>, reason: Option<String>) -> Verdict {
    match result {
        SatResult::Unsat => Verdict::Valid,
        SatResult::Sat => Verdict::Invalid { model },
        SatResult::Unknown => Verdict::Unknown {
            reason: reason.unwrap_or_else(|| "unknown".into()),
        },
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum Carrier {
    Int,
    Real,
    Bool,
    String,
    Unit,
    Array(Box<Carrier>),
    SetInt,
    SetBool,
}
#[derive(Clone, Debug)]
struct Value {
    data: ValueData,
    carrier: Carrier,
    // Preserve literal-table element shape for the source's balanced symbolic
    // indexing encoding. Never assume a variable contains known elements.
    elements: Option<Rc<Vec<Value>>>,
}
#[derive(Clone, Debug)]
enum ValueData {
    Ast(Dynamic),
    Host(HostNumber),
}
type Result<T> = std::result::Result<T, String>;
fn unsupported<T>(reason: impl Into<String>) -> Result<T> {
    Err(reason.into())
}
impl Value {
    fn new(a: &dyn Ast, carrier: Carrier) -> Self {
        Self {
            data: ValueData::Ast(Dynamic::from_ast(a)),
            carrier,
            elements: None,
        }
    }
    fn bool(a: Bool) -> Self {
        Self::new(&a, Carrier::Bool)
    }
    fn int(a: Int) -> Self {
        Self::new(&a, Carrier::Int)
    }
    fn host(n: HostNumber) -> Self {
        let carrier = match n {
            HostNumber::Int(_) => Carrier::Int,
            HostNumber::Float(_) => Carrier::Real,
        };
        Self {
            data: ValueData::Host(n),
            carrier,
            elements: None,
        }
    }
    fn ast(&self) -> Result<Dynamic> {
        Ok(match &self.data {
            ValueData::Ast(a) => a.clone(),
            ValueData::Host(HostNumber::Int(v)) => Dynamic::from_ast(
                &Int::from_str(&v.to_string()).map_err(|_| "invalid integer numeral")?,
            ),
            ValueData::Host(HostNumber::Float(v)) => Dynamic::from_ast(&smt_numeric::real(*v)?),
        })
    }
    fn coerced(&self) -> Result<Self> {
        Ok(Self {
            data: ValueData::Ast(self.ast()?),
            carrier: self.carrier.clone(),
            elements: self.elements.clone(),
        })
    }
    fn as_int(&self) -> Result<Int> {
        self.ast()?.as_int().ok_or_else(|| "expected Int".into())
    }
    fn as_real(&self) -> Result<Real> {
        match self.carrier {
            Carrier::Int => Ok(self.as_int()?.to_real()),
            Carrier::Real => self.ast()?.as_real().ok_or_else(|| "expected Real".into()),
            _ => unsupported("expected numeric carrier"),
        }
    }
    fn numeric(&self) -> bool {
        matches!(self.carrier, Carrier::Int | Carrier::Real)
    }
    fn as_carrier(&self, c: &Carrier) -> Result<Dynamic> {
        if &self.carrier == c {
            self.ast()
        } else if *c == Carrier::Real && self.carrier == Carrier::Int {
            Ok(Dynamic::from_ast(&self.as_real()?))
        } else {
            unsupported("SMT domain mismatch")
        }
    }
    fn as_bool(&self) -> Result<Bool> {
        self.ast()?.as_bool().ok_or_else(|| "expected Bool".into())
    }
    fn as_array(&self) -> Result<Seq> {
        if !matches!(self.carrier, Carrier::Array(_)) {
            return unsupported("expected Array");
        }
        self.ast()?
            .as_seq()
            .ok_or_else(|| "expected Array sequence".into())
    }
    fn as_set(&self) -> Result<Set> {
        if !matches!(self.carrier, Carrier::SetInt | Carrier::SetBool) {
            return unsupported("expected concrete Set");
        }
        self.ast()?
            .as_set()
            .ok_or_else(|| "expected concrete Set".into())
    }
}
fn carrier(t: &Type, d: usize) -> Result<Carrier> {
    if d > 128 {
        return unsupported("carrier nesting limit");
    }
    match &*t.node {
        TypeNode::Top => Ok(Carrier::Int),
        TypeNode::Refined { base, .. } => carrier(base, d + 1),
        TypeNode::Constructor { name, args, .. } => match name.pretty() {
            "Int" | "Top" => Ok(Carrier::Int),
            "Bool" => Ok(Carrier::Bool),
            "String" => Ok(Carrier::String),
            "Unit" => Ok(Carrier::Unit),
            "Array" if args.len() == 1 => Ok(Carrier::Array(Box::new(carrier(&args[0], d + 1)?))),
            "Set" if args.is_empty() => Ok(Carrier::SetInt),
            "Set" => {
                let elem = args[0].base();
                match &*elem.node {
                    TypeNode::Constructor { name, args, .. }
                        if args.is_empty() && name.pretty() == "Int" =>
                    {
                        Ok(Carrier::SetInt)
                    }
                    TypeNode::Constructor { name, args, .. }
                        if args.is_empty() && name.pretty() == "Bool" =>
                    {
                        Ok(Carrier::SetBool)
                    }
                    _ => unsupported("abstract set macro expansion not yet ported"),
                }
            }
            "Float" => Ok(Carrier::Real),
            // Lowered scalar TypeVars use lowercase constructor names in
            // source get_sort. Open parametric carriers remain unsupported.
            _ if args.is_empty()
                && name
                    .pretty()
                    .chars()
                    .next()
                    .is_some_and(crate::vcs::python_is_lower) =>
            {
                Ok(Carrier::Int)
            }
            _ => unsupported(format!("unsupported carrier {t}")),
        },
        _ => unsupported(format!("unsupported carrier {t}")),
    }
}
fn signature(mut ty: &Type) -> Result<(Vec<Carrier>, Carrier)> {
    let mut args = vec![];
    while let TypeNode::Polymorphism { body, .. } = &*ty.node {
        ty = body;
    }
    while let TypeNode::Abstraction {
        var_type, result, ..
    } = &*ty.node
    {
        args.push(match &*var_type.node {
            TypeNode::Top => Carrier::Unit,
            TypeNode::Var { name }
                if name
                    .pretty()
                    .chars()
                    .next()
                    .is_some_and(crate::vcs::python_is_lower) =>
            {
                Carrier::Int
            }
            _ => carrier(var_type, 0)?,
        });
        ty = result;
        if args.len() > 512 {
            return unsupported("function arity limit");
        }
    }
    let ret = match &*ty.node {
        TypeNode::Top => Carrier::Unit,
        TypeNode::Var { name }
            if name
                .pretty()
                .chars()
                .next()
                .is_some_and(crate::vcs::python_is_lower) =>
        {
            Carrier::Int
        }
        _ => carrier(ty, 0)?,
    };
    Ok((args, ret))
}
struct Function {
    decl: FuncDecl,
    domain: Vec<Carrier>,
    result: Carrier,
}
struct Translator<'a> {
    scope: &'a Scope,
    registry: &'a ConstructorRegistry,
    unit_sort: Sort,
    unit: Dynamic,
    vars: HashMap<String, Value>,
    functions: HashMap<String, Function>,
    memo: HashMap<usize, (Liquid, Value)>,
    remaining: usize,
}
impl<'a> Translator<'a> {
    fn new(scope: &'a Scope, registry: &'a ConstructorRegistry) -> Self {
        let (unit_sort, ctors, _) = Sort::enumeration(
            Symbol::String("Unit".into()),
            &[Symbol::String("unit".into())],
        );
        let unit = ctors[0].apply(&[]);
        Self {
            scope,
            registry,
            unit_sort,
            unit,
            vars: HashMap::new(),
            functions: HashMap::new(),
            memo: HashMap::new(),
            remaining: 1_000_000,
        }
    }
    fn sort(&self, c: &Carrier) -> Sort {
        match c {
            Carrier::Int => Sort::int(),
            Carrier::Real => Sort::real(),
            Carrier::Bool => Sort::bool(),
            Carrier::String => Sort::string(),
            Carrier::Unit => self.unit_sort.clone(),
            Carrier::Array(e) => Sort::seq(&self.sort(e)),
            Carrier::SetInt => Sort::set(&Sort::int()),
            Carrier::SetBool => Sort::set(&Sort::bool()),
        }
    }
    fn declared_constructor(&self, n: &Name) -> bool {
        self.registry
            .groups
            .values()
            .flatten()
            .any(|c| c == n.pretty())
            || self
                .registry
                .measures
                .values()
                .flatten()
                .any(|m| m == n.pretty())
    }
    fn check_symbol(&self, n: &Name) -> Result<()> {
        if n.to_string().contains('\0') {
            return unsupported("NUL in SMT symbol");
        }
        if self.declared_constructor(n) {
            return unsupported("datatype constructor/measure translation not yet ported");
        }
        Ok(())
    }
    fn variable(&mut self, n: &Name) -> Result<Value> {
        self.check_symbol(n)?;
        let key = n.to_string();
        if let Some(v) = self.vars.get(&key) {
            return Ok(v.clone());
        }
        if self.scope.functions.contains_key(&key) {
            return unsupported(format!("function {n} referred to as a scalar"));
        }
        if let Some(t) = self.scope.variables.get(&key) {
            let c = carrier(t, 0)?;
            let v = Value::new(&Dynamic::new_const(key.clone(), &self.sort(&c)), c);
            self.vars.insert(key, v.clone());
            return Ok(v);
        }
        // Source Set_empty is a literal value, not a nullary callable.
        if key == "Set_empty" {
            return Ok(Value::new(&Set::empty(&Sort::int()), Carrier::SetInt));
        }
        unsupported(format!("undeclared scalar {n}"))
    }
    fn function(&mut self, n: &Name, args: &[Value]) -> Result<Value> {
        self.check_symbol(n)?;
        let key = n.to_string();
        if !self.functions.contains_key(&key) {
            let ty = self
                .scope
                .functions
                .get(&key)
                .ok_or_else(|| format!("undeclared function {n}"))?;
            let (domain, result) = signature(ty)?;
            let sorts: Vec<_> = domain.iter().map(|t| self.sort(t)).collect();
            let refs: Vec<_> = sorts.iter().collect();
            let decl = FuncDecl::new(key.clone(), &refs, &self.sort(&result));
            self.functions.insert(
                key.clone(),
                Function {
                    decl,
                    domain,
                    result,
                },
            );
        }
        let fun = &self.functions[&key];
        if fun.domain.len() != args.len() {
            return unsupported(format!("wrong SMT arity for {n}"));
        }
        let actual: Vec<Dynamic> = args
            .iter()
            .zip(&fun.domain)
            .map(|(v, t)| v.as_carrier(t))
            .collect::<Result<_>>()?;
        let args: Vec<&dyn Ast> = actual.iter().map(|v| v as &dyn Ast).collect();
        Ok(Value::new(&fun.decl.apply(&args), fun.result.clone()))
    }
    fn literal(&self, l: &Literal) -> Result<Value> {
        Ok(match l {
            Literal::Bool(v) => Value::bool(Bool::from_bool(*v)),
            Literal::Int(v) => Value::host(HostNumber::Int(v.0.clone())),
            Literal::String(s) => {
                // Match Z3Py StringVal's escape conversion (including embedded
                // NUL and non-ASCII; backslash escapes are passed through).
                let escaped = s
                    .chars()
                    .map(|c| {
                        if (' '..='~').contains(&c) {
                            c.to_string()
                        } else {
                            format!("\\u{{{:x}}}", c as u32)
                        }
                    })
                    .collect::<String>();
                let ast = ZString::from_str(&escaped).map_err(|_| "invalid string")?;
                Value::new(&ast, Carrier::String)
            }
            Literal::Unit => Value::new(&self.unit, Carrier::Unit),
            Literal::Float(bits) => Value::host(HostNumber::Float(f64::from_bits(*bits))),
        })
    }
    fn arity(args: &[Value], expected: usize) -> Result<()> {
        if args.len() != expected {
            unsupported("wrong primitive arity")
        } else {
            Ok(())
        }
    }
    fn array_literal(&self, args: &[Value]) -> Result<Value> {
        let Some(first) = args.first() else {
            return unsupported("empty raw array literal");
        };
        if !args.iter().all(|v| v.carrier == first.carrier) {
            return unsupported("heterogeneous SMT array literal");
        }
        let items = args
            .iter()
            .map(Value::coerced)
            .collect::<Result<Vec<_>>>()?;
        let seqs = items
            .iter()
            .map(|v| Ok(Seq::unit(&v.ast()?)))
            .collect::<Result<Vec<_>>>()?;
        let refs: Vec<_> = seqs.iter().collect();
        let seq = if seqs.len() == 1 {
            seqs[0].clone()
        } else {
            Seq::concat(&refs)
        };
        let mut v = Value::new(&seq, Carrier::Array(Box::new(first.carrier.clone())));
        v.elements = Some(Rc::new(items));
        Ok(v)
    }
    fn array_concat(&self, args: &[Value]) -> Result<Value> {
        if args.len() < 2 {
            return unsupported("array concat needs two arguments");
        }
        if !args.iter().all(|v| v.carrier == args[0].carrier) {
            return unsupported("array concat sort mismatch");
        }
        let seqs = args
            .iter()
            .map(Value::as_array)
            .collect::<Result<Vec<_>>>()?;
        let refs: Vec<_> = seqs.iter().collect();
        let mut v = Value::new(&Seq::concat(&refs), args[0].carrier.clone());
        v.elements = args
            .iter()
            .map(|v| v.elements.as_ref())
            .collect::<Option<Vec<_>>>()
            .and_then(|vs| {
                let total = vs
                    .iter()
                    .try_fold(0usize, |n, items| n.checked_add(items.len()))?;
                (total <= 65536)
                    .then(|| Rc::new(vs.into_iter().flat_map(|x| x.iter().cloned()).collect()))
            });
        Ok(v)
    }
    fn array_get(&self, a: &Value, j: &Value) -> Result<Value> {
        let Carrier::Array(elem) = &a.carrier else {
            return unsupported("expected array");
        };
        let array = a.as_array()?;
        let index = j.as_int()?;
        if let Some(items) = &a.elements
            && !items.is_empty()
        {
            if let Some(idx) = index.as_i64().and_then(|i| usize::try_from(i).ok())
                && idx < items.len()
            {
                return Ok(items[idx].clone());
            }
            fn choose(items: &[Value], index: &Int, lo: usize, hi: usize) -> Result<Dynamic> {
                if hi - lo == 1 {
                    return items[lo].ast();
                }
                let mid = (lo + hi) / 2;
                Ok(index.lt(Int::from_u64(mid as u64)).ite(
                    &choose(items, index, lo, mid)?,
                    &choose(items, index, mid, hi)?,
                ))
            }
            let valid = Bool::and(&[&index.ge(0), &index.lt(Int::from_u64(items.len() as u64))]);
            let selected = valid.ite(&choose(items, &index, 0, items.len())?, &array.nth(index));
            return Ok(Value::new(&selected, (**elem).clone()));
        }
        Ok(Value::new(&array.nth(index).simplify(), (**elem).clone()))
    }
    fn apply(&mut self, n: &Name, args: &[Value]) -> Result<Value> {
        let name = n.pretty();
        if n.id() == &0.into() {
            match name {
                "__array_literal" => return self.array_literal(args),
                "__array_concat" => return self.array_concat(args),
                "__array_get" => {
                    Self::arity(args, 2)?;
                    return self.array_get(&args[0], &args[1]);
                }
                "__array_size" => {
                    Self::arity(args, 1)?;
                    return Ok(Value::int(args[0].as_array()?.length().simplify()));
                }
                _ => {}
            }
        }
        Ok(match name {
            "==" | "!=" => {
                Self::arity(args, 2)?;
                let a = &args[0];
                let b = &args[1];
                let eq = if let (ValueData::Host(x), ValueData::Host(y)) = (&a.data, &b.data) {
                    Bool::from_bool(x.compare(y) == Some(Ordering::Equal))
                } else if a.numeric()
                    && b.numeric()
                    && (a.carrier == Carrier::Real || b.carrier == Carrier::Real)
                {
                    a.as_real()?
                        .safe_eq(&b.as_real()?)
                        .map_err(|_| "incompatible numeric equality")?
                } else {
                    if a.carrier != b.carrier {
                        return unsupported("incompatible equality carriers");
                    }
                    a.ast()?
                        .safe_eq(&b.ast()?)
                        .map_err(|_| "incompatible equality sorts")?
                };
                Value::bool(if name == "==" { eq } else { eq.not() })
            }
            "+" | "-" | "*" | "/" | "%" | "<" | "<=" | ">" | ">=" => {
                Self::arity(args, 2)?;
                let a = &args[0];
                let b = &args[1];
                if let (ValueData::Host(x), ValueData::Host(y)) = (&a.data, &b.data) {
                    match name {
                        "+" | "-" | "*" => return Ok(Value::host(x.arithmetic(name, y)?)),
                        "<" | "<=" | ">" | ">=" => {
                            let ord = x.compare(y);
                            return Ok(Value::bool(Bool::from_bool(match name {
                                "<" => ord == Some(Ordering::Less),
                                "<=" => matches!(ord, Some(Ordering::Less | Ordering::Equal)),
                                ">" => ord == Some(Ordering::Greater),
                                _ => matches!(ord, Some(Ordering::Greater | Ordering::Equal)),
                            })));
                        }
                        _ => {} // source explicitly coerces division/modulo
                    }
                }
                if a.carrier == Carrier::Real || b.carrier == Carrier::Real {
                    let a = a.as_real()?;
                    let b = b.as_real()?;
                    return Ok(match name {
                        "+" => Value::new(&Real::add(&[&a, &b]), Carrier::Real),
                        "-" => Value::new(&Real::sub(&[&a, &b]), Carrier::Real),
                        "*" => Value::new(&Real::mul(&[&a, &b]), Carrier::Real),
                        "/" => Value::new(&a.div(&b), Carrier::Real),
                        "%" => return unsupported("SMT modulo requires Int"),
                        "<" => Value::bool(a.lt(&b)),
                        "<=" => Value::bool(a.le(&b)),
                        ">" => Value::bool(a.gt(&b)),
                        _ => Value::bool(a.ge(&b)),
                    });
                }
                let a = args[0].as_int()?;
                let b = args[1].as_int()?;
                match name {
                    "+" => Value::int(Int::add(&[&a, &b])),
                    "-" => Value::int(Int::sub(&[&a, &b])),
                    "*" => Value::int(Int::mul(&[&a, &b])),
                    "/" => Value::int(
                        b.lt(0)
                            .ite(&a.unary_minus().div(b.unary_minus()), &a.div(&b)),
                    ),
                    "%" => Value::int(b.lt(0).ite(
                        &a.unary_minus().modulo(b.unary_minus()).unary_minus(),
                        &a.modulo(&b),
                    )),
                    "<" => Value::bool(a.lt(&b)),
                    "<=" => Value::bool(a.le(&b)),
                    ">" => Value::bool(a.gt(&b)),
                    _ => Value::bool(a.ge(&b)),
                }
            }
            "!" => {
                Self::arity(args, 1)?;
                Value::bool(args[0].as_bool()?.not())
            }
            "&&" | "||" | "-->" => {
                Self::arity(args, 2)?;
                let a = args[0].as_bool()?;
                let b = args[1].as_bool()?;
                Value::bool(match name {
                    "&&" => Bool::and(&[&a, &b]),
                    "||" => Bool::or(&[&a, &b]),
                    _ => a.implies(&b),
                })
            }
            "ite" => {
                Self::arity(args, 3)?;
                let carrier = if args[1].carrier == args[2].carrier {
                    args[1].carrier.clone()
                } else if args[1].numeric() && args[2].numeric() {
                    Carrier::Real
                } else {
                    return unsupported("ite branch sort mismatch");
                };
                Value::new(
                    &args[0].as_bool()?.ite(
                        &args[1].as_carrier(&carrier)?,
                        &args[2].as_carrier(&carrier)?,
                    ),
                    carrier,
                )
            }
            "String_len" => {
                Self::arity(args, 1)?;
                if args[0].carrier != Carrier::String {
                    return unsupported("expected String");
                }
                let seq = args[0].ast()?.as_seq().ok_or("String must be a sequence")?;
                Value::int(seq.length())
            }
            "Set_sng" => {
                Self::arity(args, 1)?;
                Value::new(
                    &Set::empty(&Sort::int()).add(&args[0].as_int()?),
                    Carrier::SetInt,
                )
            }
            "Set_cup" | "Set_cap" | "Set_dif" | "Set_sub" => {
                Self::arity(args, 2)?;
                if args[0].carrier != args[1].carrier {
                    return unsupported("set sort mismatch");
                }
                let a = args[0].as_set()?;
                let b = args[1].as_set()?;
                match name {
                    "Set_cup" => Value::new(&Set::set_union(&[&a, &b]), args[0].carrier.clone()),
                    "Set_cap" => Value::new(&Set::intersect(&[&a, &b]), args[0].carrier.clone()),
                    "Set_dif" => Value::new(&a.difference(&b), args[0].carrier.clone()),
                    _ => Value::bool(a.set_subset(&b)),
                }
            }
            "Set_mem" => {
                Self::arity(args, 2)?;
                let set = args[1].as_set()?;
                match args[1].carrier {
                    Carrier::SetInt => Value::bool(set.member(&args[0].as_int()?)),
                    Carrier::SetBool => Value::bool(set.member(&args[0].as_bool()?)),
                    _ => return unsupported("abstract set membership not yet ported"),
                }
            }
            _ => return self.function(n, args),
        })
    }
    fn term(&mut self, t: &Liquid, depth: usize) -> Result<Value> {
        if self.remaining == 0 || depth > 512 {
            return unsupported("SMT translation resource limit");
        }
        self.remaining -= 1;
        let key = Arc::as_ptr(&t.node) as usize;
        if let Some((_, v)) = self.memo.get(&key) {
            return Ok(v.clone());
        }
        let v = match &*t.node {
            LiquidNode::Literal { literal } => self.literal(literal)?,
            LiquidNode::Var { name } => self.variable(name)?,
            LiquidNode::App { fun, args } => {
                if crate::core_liquid::datatype_operation(fun)
                    .map_err(|e| format!("{e:?}"))?
                    .is_some()
                {
                    return unsupported("datatype operations require native datatype theory");
                }
                let args = args
                    .iter()
                    .map(|a| self.term(a, depth + 1))
                    .collect::<Result<Vec<_>>>()?;
                self.apply(fun, &args)?
            }
            LiquidNode::Horn { .. } => return unsupported("Horn assignment not yet ported"),
            _ => return unsupported("unresolved logical term"),
        };
        self.memo.insert(key, (t.clone(), v.clone()));
        Ok(v)
    }
}
fn solve_clause(clause: &Clause, registry: &ConstructorRegistry, timeout_ms: u32) -> Verdict {
    // One fresh native context and solver per independent clause; no proof
    // memo or search state shared, even after unknown or a counterexample.
    z3::with_z3_config(&Config::new(), || {
        let mut t = Translator::new(&clause.scope, registry);
        let formula = (|| {
            let premise = clause.premise();
            if matches!(
                *clause.conclusion.node,
                LiquidNode::Literal {
                    literal: Literal::Bool(true)
                }
            ) || matches!(
                *premise.node,
                LiquidNode::Literal {
                    literal: Literal::Bool(false)
                }
            ) {
                return Ok(Bool::from_bool(false));
            }
            let premise = t.term(&premise, 0)?.as_bool()?;
            let conclusion = t.term(&clause.conclusion, 0)?.as_bool()?;
            Ok::<_, String>(Bool::and(&[&premise, &conclusion.not()]))
        })();
        let formula = match formula {
            Ok(f) => f,
            Err(reason) => return Verdict::Unsupported { reason },
        };
        if formula.simplify().as_bool() == Some(false) {
            return Verdict::Valid;
        }
        let solver = Solver::new();
        let mut params = Params::new();
        params.set_u32("timeout", timeout_ms);
        if let Err(e) = solver.set_params(&params) {
            return Verdict::Unsupported {
                reason: e.to_string(),
            };
        }
        solver.assert(&formula);
        let r = solver.check();
        let model = if r == SatResult::Sat {
            solver.get_model().map(|m| m.to_string())
        } else {
            None
        };
        let reason = if r == SatResult::Unknown {
            solver.get_reason_unknown()
        } else {
            None
        };
        classify(r, model, reason)
    })
}
/// Native validity of the explicitly supported SMT fragment only. Any
/// unported path is Unsupported, never success or a manufactured SAT verdict.
fn decide_guard(
    scope: &Scope,
    guard: &Liquid,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> GuardDecision {
    let timeout_ms = timeout_ms.min(100);
    let pos = solve_clause(
        &Clause {
            scope: scope.clone(),
            conclusion: guard.clone(),
        },
        registry,
        timeout_ms,
    );
    if pos.proved() {
        return GuardDecision::True;
    }
    let neg = solve_clause(
        &Clause {
            scope: scope.clone(),
            conclusion: crate::core_typing::app(Name::new("!", 0), vec![guard.clone()]),
        },
        registry,
        timeout_ms,
    );
    if neg.proved() {
        return GuardDecision::False;
    }
    if matches!(pos, Verdict::Unsupported { .. }) || matches!(neg, Verdict::Unsupported { .. }) {
        GuardDecision::Unsupported
    } else {
        GuardDecision::Undecided
    }
}
fn verify_leaf(
    c: Clause,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> Verdict {
    let (c, mut spec) = match prepare_clause_with_specializer(c, registry) {
        Ok(v) => v,
        Err(e) => {
            return Verdict::Unsupported {
                reason: format!("{e:?}"),
            };
        }
    };
    let (c, incomplete_guard) = match prepare_reflection(c) {
        Ok(ReflectionPreparation::Acyclic(c)) => (c, false),
        Ok(ReflectionPreparation::Guarded(c)) => {
            match evaluate_guarded(c, &mut spec, fresh, registry, |scope, guard| {
                decide_guard(scope, guard, registry, timeout_ms)
            }) {
                Ok(r) => (r.clause, r.unsupported_decision),
                Err(e) => {
                    return Verdict::Unsupported {
                        reason: format!("{e:?}"),
                    };
                }
            }
        }
        Err(e) => {
            return Verdict::Unsupported {
                reason: format!("{e:?}"),
            };
        }
    };
    let v = solve_clause(&c, registry, timeout_ms);
    if incomplete_guard && matches!(v, Verdict::Invalid { .. }) {
        Verdict::Unsupported {
            reason: "incomplete guarded path translation".into(),
        }
    } else {
        v
    }
}
pub fn verify(
    vc: &Constraint,
    scope: Scope,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> Verdict {
    if scope.sorts.iter().any(|s| s != "Top") {
        return Verdict::Unsupported {
            reason: "explicit custom sort declarations not yet ported".into(),
        };
    }
    let mut result = Verdict::Valid;
    if let Err(e) = walk_scoped(vc, scope, fresh, registry, |c, fresh| {
        result = verify_leaf(c, fresh, registry, timeout_ms);
        Ok(result.proved())
    }) {
        return Verdict::Unsupported {
            reason: format!("{e:?}"),
        };
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ast::{DecimalInt, default_location},
        core_typing::app,
        vcs::ConstraintNode,
    };
    fn li(v: i64) -> Liquid {
        Liquid::literal(Literal::Int(DecimalInt(v.into())))
    }
    fn call(n: &str, args: Vec<Liquid>) -> Liquid {
        app(Name::new(n, 0), args)
    }
    fn prove(expr: Liquid) -> Verdict {
        verify(
            &Constraint::liquid(expr, None),
            Scope::default(),
            &mut FreshCounter::default(),
            &ConstructorRegistry::default(),
            1000,
        )
    }
    #[test]
    fn native_solver_version_and_independent_statuses() {
        assert!(solver_version().starts_with("5.4.1.0"));
        let valid = call("==", vec![call("/", vec![li(7), li(-3)]), li(-3)]);
        assert!(prove(valid).proved());
        let invalid = call("==", vec![call("%", vec![li(7), li(-3)]), li(1)]);
        assert!(matches!(
            prove(invalid),
            Verdict::Invalid { model: Some(_) }
        ));
        assert_eq!(
            classify(
                SatResult::Unknown,
                None,
                Some("injected resource exhaustion".into())
            ),
            Verdict::Unknown {
                reason: "injected resource exhaustion".into()
            }
        );
        assert!(!classify(SatResult::Unknown, None, None).proved());
    }
    #[test]
    fn first_counterexample_stops_before_unported_sibling() {
        let invalid = Constraint::truth(false);
        let unsupported = Constraint::new(ConstraintNode::TypeVariable {
            name: Name::new("a", 30),
            seq: Constraint::truth(false),
        });
        let vc = Constraint::new(ConstraintNode::Conjunction {
            left: invalid,
            right: unsupported,
            loc: None,
        });
        let v = verify(
            &vc,
            Scope::default(),
            &mut FreshCounter::default(),
            &ConstructorRegistry::default(),
            1000,
        );
        assert!(matches!(v, Verdict::Invalid { .. }));
    }
    #[test]
    fn unsupported_is_distinct_from_counterexample() {
        assert!(matches!(
            prove(call(
                "==",
                vec![
                    call(
                        "%",
                        vec![
                            Liquid::literal(Literal::from_float(1.0)),
                            Liquid::literal(Literal::from_float(1.0))
                        ]
                    ),
                    Liquid::literal(Literal::from_float(1.0))
                ]
            )),
            Verdict::Unsupported { .. }
        ));
        let horn = Liquid::new(
            LiquidNode::Horn {
                name: Name::new("k", 1),
                argtypes: vec![],
            },
            Some(default_location()),
        );
        assert!(matches!(prove(horn), Verdict::Unsupported { .. }));
    }
    #[test]
    fn host_float_and_symbolic_real_have_distinct_arithmetic() {
        let f = |x| Liquid::literal(Literal::from_float(x));
        let sum = call("+", vec![f(0.1), f(0.2)]);
        assert!(matches!(
            prove(call("==", vec![sum, f(0.3)])),
            Verdict::Invalid { .. }
        ));
        let x = Name::new("x", 30);
        let xv = Liquid::variable(x.clone());
        let vc = Constraint::new(ConstraintNode::Implication {
            name: x,
            base: Type::builtin("Float"),
            pred: call("==", vec![xv.clone(), f(0.1)]),
            seq: Constraint::liquid(call("==", vec![call("+", vec![xv, f(0.2)]), f(0.3)]), None),
            loc: None,
        });
        assert!(
            verify(
                &vc,
                Scope::default(),
                &mut FreshCounter::default(),
                &ConstructorRegistry::default(),
                1000
            )
            .proved()
        );
        assert!(
            prove(call(
                "==",
                vec![call("/", vec![f(7.0), f(-8.0)]), f(-0.875)]
            ))
            .proved()
        );
        assert!(matches!(
            prove(call(
                "==",
                vec![call("/", vec![f(f64::INFINITY), f(1.0)]), f(0.0)]
            )),
            Verdict::Unsupported { .. }
        ));
        assert!(prove(call("!=", vec![f(f64::NAN), f(f64::NAN)])).proved());
    }
    #[test]
    fn symbolic_array_index_and_out_of_bound_obligation() {
        let n = Name::new("idx", 20);
        let x = Liquid::variable(n.clone());
        let literal = call("__array_literal", vec![li(5), li(9), li(11)]);
        let pred = call(
            "&&",
            vec![
                call(">=", vec![x.clone(), li(0)]),
                call("<", vec![x.clone(), li(3)]),
            ],
        );
        let goal = call(
            ">=",
            vec![call("__array_get", vec![literal.clone(), x]), li(5)],
        );
        let vc = Constraint::new(ConstraintNode::Implication {
            name: n,
            base: Type::builtin("Int"),
            pred,
            seq: Constraint::liquid(goal, None),
            loc: None,
        });
        assert!(
            verify(
                &vc,
                Scope::default(),
                &mut FreshCounter::default(),
                &ConstructorRegistry::default(),
                1000
            )
            .proved()
        );
        assert!(matches!(
            prove(call(
                "==",
                vec![call("__array_get", vec![literal, li(3)]), li(0)]
            )),
            Verdict::Invalid { .. }
        ));
    }
}
