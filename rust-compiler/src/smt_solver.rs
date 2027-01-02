//! Native Z3 discharge for concrete, opaque and exact datatype carriers.
//! This is the SMT layer; whole-constraint Horn assignments are solved separately.
//! Abstract sets use the source macro; guarded reflection uses actual
//! solver decisions, and unsupported paths remain unproved.
use crate::{
    ast::{Liquid, LiquidNode, Literal, Type, TypeNode},
    decorators::GroundValue,
    inductives::ConstructorRegistry,
    name::{FreshCounter, Name},
    refinement_examples::{ExampleConstructors, example_constructor, scalar_base},
    smt_carriers::{Carrier, DatatypeInfo, SortTable, logical_name, strip_id},
    smt_numeric::{self, HostNumber},
    smt_prepare::{Clause, Scope, prepare_clause_with_specializer, walk_scoped},
    smt_reflect::{GuardDecision, ReflectionPreparation, evaluate_guarded, prepare_reflection},
    vcs::Constraint,
};
use serde::Serialize;
use std::{
    cmp::Ordering,
    collections::{HashMap, HashSet},
    rc::Rc,
    str::FromStr,
    sync::Arc,
};
use z3::{
    Config, FuncDecl, Params, SatResult, Solver, Sort, Symbol,
    ast::{Ast, Bool, Dynamic, Int, Real, Seq, Set, String as ZString},
};

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum Verdict {
    Valid,
    Invalid {
        model: Option<String>,
        // Live arity-0 values from the actual falsifying model of the
        // authoritative clause; not reparsed from a printed model.
        #[serde(skip)]
        bindings: Vec<(String, String)>,
    },
    Unknown {
        reason: String,
    },
    Unsupported {
        reason: String,
    },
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
        SatResult::Sat => Verdict::Invalid {
            model,
            bindings: vec![],
        },
        SatResult::Unknown => Verdict::Unknown {
            reason: reason.unwrap_or_else(|| "unknown".into()),
        },
    }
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
    HostBool(bool),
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
    fn host_bool(v: bool) -> Self {
        Self {
            data: ValueData::HostBool(v),
            carrier: Carrier::Bool,
            elements: None,
        }
    }
    fn host_number(&self) -> Option<HostNumber> {
        match &self.data {
            ValueData::Host(n) => Some(n.clone()),
            ValueData::HostBool(b) => Some(HostNumber::Int(u8::from(*b).into())),
            _ => None,
        }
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
            ValueData::HostBool(b) => Dynamic::from_ast(&Bool::from_bool(*b)),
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
    fn as_set_index(&self) -> Result<Int> {
        // Z3Py SetAdd/IsMember cast Real to Int with ToInt (floor) for
        // concrete integer sets. This is only this primitive boundary,
        // after source abstract set expansion, not general numeric coercion.
        match self.carrier {
            Carrier::Int => self.as_int(),
            Carrier::Real => Ok(self.as_real()?.to_int()),
            _ => unsupported("concrete set index is not numeric"),
        }
    }
    fn as_set(&self) -> Result<Set> {
        if !matches!(self.carrier, Carrier::SetInt) {
            return unsupported("expected concrete Set");
        }
        self.ast()?
            .as_set()
            .ok_or_else(|| "expected concrete Set".into())
    }
}
struct Function {
    decl: FuncDecl,
    domain: Vec<Carrier>,
    result: Carrier,
}
struct Translator<'a> {
    scope: &'a Scope,
    registry: &'a ConstructorRegistry,
    sorts: SortTable<'a>,
    unit: Dynamic,
    vars: HashMap<String, Value>,
    functions: HashMap<String, Function>,
    abstract_members: HashMap<(String, String), Function>,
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
        Self::with_unit(scope, registry, unit_sort, unit)
    }
    fn with_unit(
        scope: &'a Scope,
        registry: &'a ConstructorRegistry,
        unit_sort: Sort,
        unit: Dynamic,
    ) -> Self {
        Self {
            scope,
            registry,
            sorts: SortTable::new(registry, unit_sort),
            unit,
            vars: HashMap::new(),
            functions: HashMap::new(),
            abstract_members: HashMap::new(),
            memo: HashMap::new(),
            remaining: 1_000_000,
        }
    }
    fn check_symbol(s: &str) -> Result<()> {
        if s.contains('\0') {
            return unsupported("NUL in SMT symbol");
        }
        Ok(())
    }
    fn pre_materialize(&mut self, premise: &Liquid, goal: &Liquid) -> Result<HashSet<String>> {
        // Source materialises all *referenced* variable carriers followed by
        // referenced signature carriers before resolving any constructors.
        let mut names = HashSet::new();
        let mut seen = HashSet::new();
        let mut pending = vec![premise, goal];
        while let Some(t) = pending.pop() {
            if !seen.insert(Arc::as_ptr(&t.node) as usize) {
                continue;
            }
            if seen.len() > 1_000_000 {
                return unsupported("referenced symbol resource limit");
            }
            match &*t.node {
                LiquidNode::Var { name } => {
                    names.insert(name.to_string());
                }
                LiquidNode::App { fun, args } => {
                    names.insert(fun.to_string());
                    pending.extend(args);
                }
                _ => {}
            }
        }
        for name in &self.scope.sorts {
            self.sorts.carrier(&Type::builtin(name), 0)?;
        }
        for key in self.scope.variables.keys().filter(|k| names.contains(*k)) {
            let ty = self.scope.variables.get(key).ok_or("missing variable")?;
            self.sorts.variable_carrier(ty)?;
        }
        for key in self.scope.functions.keys().filter(|k| names.contains(*k)) {
            // Unprojectable polymorphic/higher-order templates are skipped by
            // the source; if they are actually applied, validate their domain.
            let ty = self.scope.functions.get(key).ok_or("missing function")?;
            let _ = self.sorts.signature(ty);
        }
        Ok(names)
    }
    fn scoped_variable(&mut self, key: &str) -> Result<Option<Value>> {
        Self::check_symbol(key)?;
        if let Some(v) = self.vars.get(key) {
            return Ok(Some(v.clone()));
        }
        let Some(t) = self.scope.variables.get(&key.to_owned()) else {
            return Ok(None);
        };
        let c = self.sorts.variable_carrier(t)?;
        let value = if let Some((info, i)) = self.sorts.ctor_at(key, &c)
            && info.domains[i].is_empty()
        {
            Value::new(&info.dt.variants[i].constructor.apply(&[]), c)
        } else {
            Value::new(&Dynamic::new_const(key, &self.sorts.sort(&c)?), c)
        };
        self.vars.insert(key.into(), value.clone());
        Ok(Some(value))
    }
    fn variable(&mut self, n: &Name) -> Result<Value> {
        let key = n.to_string();
        Self::check_symbol(&key)?;
        if let Some(v) = self.scoped_variable(&key)? {
            return Ok(v);
        }
        if self.scope.functions.contains_key(&key) {
            return unsupported(format!("function {n} referred to as a scalar"));
        }
        if let Some((info, i)) = self.sorts.constructor(&key)
            && info.domains[i].is_empty()
        {
            return Ok(Value::new(
                &info.dt.variants[i].constructor.apply(&[]),
                Carrier::Datatype(info.key.clone()),
            ));
        }
        // Source Set_empty is a literal value, not a nullary callable.
        if strip_id(&key) == "Set_empty" {
            return Ok(Value::new(&Set::empty(&Sort::int()), Carrier::SetInt));
        }
        unsupported(format!("undeclared scalar {n}"))
    }
    fn distinctness(&mut self, referenced: &HashSet<String>) -> Result<Vec<Bool>> {
        let mut by_base = HashMap::new();
        for key in self
            .scope
            .variables
            .keys()
            .filter(|k| referenced.contains(*k))
        {
            if let Some(v) = self.scoped_variable(key)? {
                by_base.insert(strip_id(key).to_owned(), v);
            }
        }
        let mut facts = vec![];
        for names in self.registry.groups.values() {
            let mut vars = vec![];
            for name in names {
                if self.sorts.constructor(name).is_some() {
                    continue;
                }
                if let Some(v) = by_base.get(name) {
                    vars.push((v.carrier.clone(), v.ast()?));
                }
            }
            if vars.len() >= 2 {
                facts.push(self.sorts.distinct(&vars)?);
            }
        }
        Ok(facts)
    }
    fn declare_function(&mut self, n: &Name) -> Result<()> {
        let key = n.to_string();
        Self::check_symbol(&key)?;
        if self.functions.contains_key(&key) {
            return Ok(());
        }
        let ty = self
            .scope
            .functions
            .get(&key)
            .ok_or_else(|| format!("undeclared function {n}"))?;
        let (domain, result) = self.sorts.signature(ty)?;
        let sorts: Vec<_> = domain
            .iter()
            .map(|t| self.sorts.sort(t))
            .collect::<Result<_>>()?;
        let refs: Vec<_> = sorts.iter().collect();
        let decl = FuncDecl::new(key.clone(), &refs, &self.sorts.sort(&result)?);
        self.functions.insert(
            key,
            Function {
                decl,
                domain,
                result,
            },
        );
        Ok(())
    }
    fn function(&mut self, n: &Name, args: &[Value]) -> Result<Value> {
        let key = n.to_string();
        self.declare_function(n)?;
        let fun = &self.functions[&key];
        if fun.domain.len() != args.len() {
            return unsupported(format!("wrong SMT arity for {n}"));
        }
        let actual: Vec<_> = args
            .iter()
            .zip(&fun.domain)
            .map(|(v, t)| v.as_carrier(t))
            .collect::<Result<_>>()?;
        let refs: Vec<&dyn Ast> = actual.iter().map(|v| v as &dyn Ast).collect();
        Ok(Value::new(&fun.decl.apply(&refs), fun.result.clone()))
    }
    fn constructor(
        &mut self,
        info: Rc<DatatypeInfo>,
        i: usize,
        args: &[Liquid],
        depth: usize,
    ) -> Result<Value> {
        let domain = &info.domains[i];
        if args.len() != domain.len() {
            return unsupported("datatype constructor arity mismatch");
        }
        let vals = args
            .iter()
            .zip(domain)
            .map(|(a, c)| self.term_at(a, c, depth + 1)?.as_carrier(c))
            .collect::<Result<Vec<_>>>()?;
        let refs: Vec<&dyn Ast> = vals.iter().map(|v| v as &dyn Ast).collect();
        Ok(Value::new(
            &info.dt.variants[i].constructor.apply(&refs),
            Carrier::Datatype(info.key.clone()),
        ))
    }
    fn term_at(&mut self, t: &Liquid, expected: &Carrier, depth: usize) -> Result<Value> {
        if depth > 512 || self.remaining == 0 {
            return unsupported("SMT translation resource limit");
        }
        // Expected-sort construction is intentionally not cached by term
        // identity alone: a single nil Arc may be consumed at List Int AND
        // List Bool. Exact lexical bindings keep their declared other sorts.
        let ctor = match &*t.node {
            LiquidNode::Var { name } => self
                .sorts
                .ctor_at(&name.to_string(), expected)
                .filter(|(d, i)| d.domains[*i].is_empty())
                .map(|(d, i)| (d, i, &[][..])),
            LiquidNode::App { fun, args } => self
                .sorts
                .ctor_at(&fun.to_string(), expected)
                .map(|(d, i)| (d, i, args.as_slice())),
            _ => None,
        };
        if let Some((info, i, args)) = ctor {
            self.remaining -= 1;
            return self.constructor(info, i, args, depth + 1);
        }
        self.term(t, depth + 1)
    }
    fn constructor_term(&self, t: &Liquid) -> bool {
        match &*t.node {
            LiquidNode::Var { name } => self.sorts.constructor(&name.to_string()).is_some(),
            LiquidNode::App { fun, .. } => self.sorts.constructor(&fun.to_string()).is_some(),
            _ => false,
        }
    }
    fn datatype_operation(
        &mut self,
        kind: &str,
        ctor: &str,
        index: &num_bigint::BigInt,
        args: &[Liquid],
        depth: usize,
    ) -> Result<Value> {
        if args.len() != 1 {
            return unsupported("datatype operation arity");
        }
        let arg = self.term(&args[0], depth + 1)?;
        let info = self
            .sorts
            .datatype(&arg.carrier)
            .ok_or("datatype operation on opaque carrier")?;
        let i = info
            .order
            .iter()
            .position(|c| c == ctor)
            .ok_or("constructor not in argument datatype")?;
        let ast = arg.ast()?;
        let v = &info.dt.variants[i];
        if kind == "$is" {
            return Ok(Value::new(&v.tester.apply(&[&ast]), Carrier::Bool));
        }
        let j = usize::try_from(index).map_err(|_| "invalid datatype selector index")?;
        let access = v
            .accessors
            .get(j)
            .ok_or("invalid datatype selector index")?;
        Ok(Value::new(
            &access.apply(&[&ast]),
            info.domains[i][j].clone(),
        ))
    }
    fn app_term(&mut self, fun: &Name, args: &[Liquid], depth: usize) -> Result<Value> {
        let name = fun.to_string();
        if let Some((kind, ctor, index)) =
            crate::core_liquid::datatype_operation(fun).map_err(|e| format!("{e:?}"))?
        {
            return self.datatype_operation(kind, ctor, &index, args, depth);
        }
        if fun.pretty() == "Set_mem" && args.len() == 2 {
            let element = self.term(&args[0], depth + 1)?;
            let container = self.term(&args[1], depth + 1)?;
            return self.set_member(&element, &container);
        }
        if matches!(fun.pretty(), "==" | "!=") && args.len() == 2 {
            let (left, right) =
                if self.constructor_term(&args[0]) && !self.constructor_term(&args[1]) {
                    let right = self.term(&args[1], depth + 1)?;
                    let left = self.term_at(&args[0], &right.carrier, depth + 1)?;
                    (left, right)
                } else {
                    let left = self.term(&args[0], depth + 1)?;
                    let right = self.term_at(&args[1], &left.carrier, depth + 1)?;
                    (left, right)
                };
            return self.apply(fun, &[left, right]);
        }
        if let Some((info, i)) = self.sorts.constructor(&name) {
            // A consuming sort or a specialised signature identifies the
            // correct monomorphic instance before the legacy default.
            let chosen = if let Some(ty) = self.scope.functions.get(&name)
                && let Ok((_, ret)) = self.sorts.signature(ty)
                && let Some(candidate) = self.sorts.ctor_at(&name, &ret)
            {
                candidate
            } else {
                (info, i)
            };
            return self.constructor(chosen.0, chosen.1, args, depth + 1);
        }
        if self.sorts.is_structural_measure(&name) && !args.is_empty() {
            let arg = self.term(&args[0], depth + 1)?;
            if let Some(dt) = self.sorts.datatype(&arg.carrier)
                && let Some(rec) = dt.measures.get(logical_name(&name))
            {
                if args.len() != 1 {
                    return unsupported("recursive measure arity");
                }
                return Ok(Value::new(&rec.apply(&[&arg.ast()?]), Carrier::Int));
            }
            // Only a genuinely declared specialised opaque UFD is allowed;
            // never manufacture a replacement for a recursive measure.
            if !name.contains("__spec__") {
                return unsupported("structural measure on different carrier");
            }
        }
        let is_builtin = matches!(
            fun.pretty(),
            "==" | "!="
                | "<"
                | "<="
                | ">"
                | ">="
                | "!"
                | "&&"
                | "||"
                | "+"
                | "-"
                | "*"
                | "/"
                | "%"
                | "-->"
                | "ite"
                | "String_len"
                | "Set_sng"
                | "Set_cup"
                | "Set_cap"
                | "Set_dif"
                | "Set_mem"
                | "Set_sub"
        ) || (fun.id() == &0.into()
            && matches!(
                fun.pretty(),
                "__array_literal" | "__array_concat" | "__array_get" | "__array_size"
            ));
        let vals = if !is_builtin && self.scope.functions.contains_key(&name) {
            self.declare_function(fun)?;
            let domain = self.functions[&name].domain.clone();
            if args.len() != domain.len() {
                return unsupported("wrong SMT arity");
            }
            args.iter()
                .zip(&domain)
                .map(|(a, c)| self.term_at(a, c, depth + 1))
                .collect::<Result<Vec<_>>>()?
        } else {
            args.iter()
                .map(|a| self.term(a, depth + 1))
                .collect::<Result<Vec<_>>>()?
        };
        self.apply(fun, &vals)
    }
    fn literal(&self, l: &Literal) -> Result<Value> {
        Ok(match l {
            Literal::Bool(v) => Value::host_bool(*v),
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
    fn set_member(&mut self, element: &Value, container: &Value) -> Result<Value> {
        if container.carrier == Carrier::SetInt {
            return Ok(Value::bool(
                container.as_set()?.member(&element.as_set_index()?),
            ));
        }
        // Source _abstract_member asks both values for .sort() rather
        // than coercing host literals. Preserve that boundary exactly.
        let (ValueData::Ast(elem), ValueData::Ast(set)) = (&element.data, &container.data) else {
            return unsupported("abstract set membership requires SMT expressions");
        };
        fn source_sort_name(c: &Carrier) -> String {
            match c {
                Carrier::Int => "Int".into(),
                Carrier::Real => "Real".into(),
                Carrier::Bool => "Bool".into(),
                Carrier::String => "String".into(),
                Carrier::Unit => "Unit".into(),
                Carrier::Array(e) => format!("Seq({})", source_sort_name(e)),
                Carrier::SetInt => "Array(Int, Bool)".into(),
                Carrier::Opaque(k) | Carrier::Datatype(k) => k.clone(),
            }
        }
        let key = (
            source_sort_name(&element.carrier),
            source_sort_name(&container.carrier),
        );
        if !self.abstract_members.contains_key(&key) {
            let name = format!("AeonSetMem_{}_{}", key.0, key.1).replace(' ', "_");
            Self::check_symbol(&name)?;
            let domain = vec![element.carrier.clone(), container.carrier.clone()];
            let decl = FuncDecl::new(name, &[&elem.get_sort(), &set.get_sort()], &Sort::bool());
            self.abstract_members.insert(
                key.clone(),
                Function {
                    decl,
                    domain,
                    result: Carrier::Bool,
                },
            );
        }
        let fun = &self.abstract_members[&key];
        if fun.domain != [element.carrier.clone(), container.carrier.clone()] {
            return unsupported("abstract membership sort name collision");
        }
        Ok(Value::new(&fun.decl.apply(&[elem, set]), Carrier::Bool))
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
                if let (Some(x), Some(y)) = (a.host_number(), b.host_number()) {
                    let eq = x.compare(&y) == Some(Ordering::Equal);
                    return Ok(Value::host_bool(if name == "==" { eq } else { !eq }));
                }
                let eq = if a.numeric()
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
                            return Ok(Value::host_bool(match name {
                                "<" => ord == Some(Ordering::Less),
                                "<=" => matches!(ord, Some(Ordering::Less | Ordering::Equal)),
                                ">" => ord == Some(Ordering::Greater),
                                _ => matches!(ord, Some(Ordering::Greater | Ordering::Equal)),
                            }));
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
                    &Set::empty(&Sort::int()).add(&args[0].as_set_index()?),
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
                return self.set_member(&args[0], &args[1]);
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
            LiquidNode::App { fun, args } => self.app_term(fun, args, depth)?,
            LiquidNode::Horn { .. } => return unsupported("Horn assignment not yet ported"),
            _ => return unsupported("unresolved logical term"),
        };
        self.memo.insert(key, (t.clone(), v.clone()));
        Ok(v)
    }
}
/// Characterization seam: translate the SAME term object at different
/// expected sorts, in one context and with one memo. Return actual AST
/// sorts and equality with the expected sorts, not an asserted proof.
pub fn inspect_shared_constructor(
    term: &Liquid,
    expected: &[Type],
    registry: &ConstructorRegistry,
) -> Result<Vec<(String, bool)>> {
    z3::with_z3_config(&Config::new(), || {
        let scope = Scope::default();
        let mut t = Translator::new(&scope, registry);
        let carriers = expected
            .iter()
            .map(|ty| t.sorts.carrier(ty, 0))
            .collect::<Result<Vec<_>>>()?;
        carriers
            .iter()
            .map(|c| {
                let v = t.term_at(term, c, 0)?.ast()?;
                let actual = v.get_sort();
                Ok((actual.to_string(), actual == t.sorts.sort(c)?))
            })
            .collect()
    })
}
struct ExpandedClause {
    scope: Scope,
    premise: Liquid,
    conclusion: Liquid,
}
fn expand_clause(clause: &Clause) -> Result<ExpandedClause> {
    let expanded = crate::smt_set_macros::expand_abstract_sets(
        &clause.premise(),
        &clause.conclusion,
        &clause.scope,
    )?;
    let mut scope = clause.scope.clone();
    for (name, ty) in expanded.extra_vars {
        scope.variables = scope.variables.set(name, ty);
    }
    Ok(ExpandedClause {
        scope,
        premise: expanded.premise,
        conclusion: expanded.conclusion,
    })
}
fn counterexample_formula<'a>(t: &mut Translator<'a>, clause: &'a ExpandedClause) -> Result<Bool> {
    // All atoms in a joint query share actual carriers (especially nominal
    // datatypes). Resolve declarations again in each lexical scope; never
    // reuse an expression memo under a different scope.
    t.scope = &clause.scope;
    t.vars.clear();
    t.functions.clear();
    t.abstract_members.clear();
    t.memo.clear();
    let premise = &clause.premise;
    let conclusion = &clause.conclusion;
    if matches!(
        *conclusion.node,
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
    let referenced = t.pre_materialize(premise, conclusion)?;
    let p = t.term(premise, 0)?;
    let c = t.term(conclusion, 0)?;
    if matches!(c.data, ValueData::HostBool(true)) {
        return Ok(Bool::from_bool(false));
    }
    if let (ValueData::HostBool(a), ValueData::HostBool(b)) = (&p.data, &c.data) {
        return Ok(Bool::from_bool(*a && !*b));
    }
    let mut facts = t.distinctness(&referenced)?;
    facts.push(p.as_bool()?);
    facts.push(c.as_bool()?.not());
    Ok(Bool::and(&facts.iter().collect::<Vec<_>>()))
}
fn solve_clause(
    clause: &Clause,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
    capture_bindings: bool,
) -> Verdict {
    // One fresh native context and solver per independent proof clause.
    z3::with_z3_config(&Config::new(), || {
        let expanded = match expand_clause(clause) {
            Ok(c) => c,
            Err(reason) => return Verdict::Unsupported { reason },
        };
        let mut t = Translator::new(&expanded.scope, registry);
        let formula = match counterexample_formula(&mut t, &expanded) {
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
            solver.get_model()
        } else {
            None
        };
        let reason = if r == SatResult::Unknown {
            solver.get_reason_unknown()
        } else {
            None
        };
        let mut verdict = classify(r, model.as_ref().map(ToString::to_string), reason);
        if capture_bindings
            && let (Some(model), Verdict::Invalid { bindings, .. }) = (model, &mut verdict)
        {
            // Match actual named variables in the authoritative clause.
            // Ignore uninterpreted functions, constructors, helper symbols
            // and unconstrained values not supplied by the existing model.
            for decl in model.iter() {
                if decl.arity() != 0 {
                    continue;
                }
                let name = decl.name();
                if !expanded.scope.variables.contains_key(&name) {
                    continue;
                }
                if let Some(z3::Interp::Const(value)) = model.get_interp(&decl) {
                    bindings.push((name, crate::smt_model_values::diagnostic_value(&value)));
                }
            }
        }
        verdict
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
        false,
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
        false,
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
fn prepare_leaf(
    c: Clause,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> Result<(Clause, bool)> {
    let (c, mut spec) =
        prepare_clause_with_specializer(c, registry).map_err(|e| format!("{e:?}"))?;
    match prepare_reflection(c).map_err(|e| format!("{e:?}"))? {
        ReflectionPreparation::Acyclic(c) => Ok((c, false)),
        ReflectionPreparation::Guarded(c) => {
            let r = evaluate_guarded(c, &mut spec, fresh, registry, |scope, guard| {
                decide_guard(scope, guard, registry, timeout_ms)
            })
            .map_err(|e| format!("{e:?}"))?;
            Ok((r.clause, r.unsupported_decision))
        }
    }
}
fn verify_leaf(
    c: Clause,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
    capture_bindings: bool,
) -> Verdict {
    let (c, incomplete_guard) = match prepare_leaf(c, fresh, registry, timeout_ms) {
        Ok(v) => v,
        Err(reason) => return Verdict::Unsupported { reason },
    };
    let v = solve_clause(&c, registry, timeout_ms, capture_bindings);
    if incomplete_guard && matches!(v, Verdict::Invalid { .. }) {
        Verdict::Unsupported {
            reason: "incomplete guarded path translation".into(),
        }
    } else {
        v
    }
}
/// Prepare each existential formula as source flattening emits it. Allocate
/// fresh guard/reflection names before constructing the next atom in the
/// shared search query, as the source does.
pub(crate) fn prepare_model_clauses(
    vc: &Constraint,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> Result<Vec<Clause>> {
    let mut clauses = vec![];
    let mut failure = None;
    walk_scoped(vc, Scope::default(), fresh, registry, |c, fresh| {
        if clauses.len() >= 4096 {
            failure = Some("literal query resource limit".into());
            return Ok(false);
        }
        match prepare_leaf(c, fresh, registry, timeout_ms) {
            Ok((c, false)) => {
                clauses.push(c);
                Ok(true)
            }
            Ok((_, true)) => {
                failure = Some("incomplete guarded path translation".into());
                Ok(false)
            }
            Err(reason) => {
                failure = Some(reason);
                Ok(false)
            }
        }
    })
    .map_err(|e| format!("{e:?}"))?;
    if let Some(reason) = failure {
        Err(reason)
    } else {
        Ok(clauses)
    }
}
/// Enumerate *typed* witness tuples in one native solver. Each atom is
/// an existential formula made from actual prepared counterexample leaves.
/// An empty group is false, not the identity true. No proof model is parsed.
pub(crate) struct ModelWitnesses {
    pub rows: Vec<Vec<Literal>>,
    pub first: Option<SatResult>,
    /// Actual UNSAT after all previously returned witnesses are blocked.
    /// No claim of exhaustion when the bound, UNKNOWN or decoding stops.
    pub exhausted: bool,
}
pub(crate) fn model_witnesses(
    groups: &[Vec<Clause>],
    selectors: bool,
    witnesses: &[(Name, Type)],
    registry: &ConstructorRegistry,
    max_models: usize,
    timeout_ms: u32,
) -> Result<ModelWitnesses> {
    if max_models > 1024
        || witnesses.len() > 1024
        || groups.len() > 1024
        || groups.iter().map(Vec::len).sum::<usize>() > 4096
    {
        return unsupported("literal query resource limit");
    }
    let groups = groups
        .iter()
        .map(|g| g.iter().map(expand_clause).collect::<Result<Vec<_>>>())
        .collect::<Result<Vec<_>>>()?;
    let empty_scope = Scope::default();
    z3::with_z3_config(&Config::new(), || {
        let mut t = Translator::new(&empty_scope, registry);
        let solver = Solver::new();
        let mut params = Params::new();
        params.set_u32("timeout", timeout_ms.clamp(1, 500));
        solver.set_params(&params).map_err(|e| e.to_string())?;
        let mut assumptions = Vec::new();
        for group in &groups {
            let formulas = group
                .iter()
                .map(|clause| counterexample_formula(&mut t, clause))
                .collect::<Result<Vec<_>>>()?;
            let formula = if formulas.is_empty() {
                Bool::from_bool(false)
            } else {
                Bool::and(&formulas.iter().collect::<Vec<_>>())
            };
            if selectors {
                let sel = Bool::fresh_const("tdsyn_branch");
                solver.assert(sel.implies(&formula));
                assumptions.push(sel);
            } else {
                solver.assert(&formula);
            }
        }
        let vars = witnesses
            .iter()
            .map(|(name, ty)| {
                let c = t.sorts.variable_carrier(ty)?;
                if !matches!(
                    c,
                    Carrier::Int | Carrier::Bool | Carrier::Real | Carrier::String
                ) {
                    return unsupported("non-scalar literal witness");
                }
                let key = name.to_string();
                Translator::check_symbol(&key)?;
                Ok(Dynamic::new_const(key, &t.sorts.sort(&c)?))
            })
            .collect::<Result<Vec<_>>>()?;
        let mut results = Vec::new();
        let mut first = None;
        let mut exhausted = false;
        for _ in 0..max_models {
            let status = solver.check_assumptions(&assumptions);
            if first.is_none() {
                first = Some(status);
            }
            if status != SatResult::Sat {
                exhausted = status == SatResult::Unsat;
                break;
            }
            let model = solver.get_model().ok_or("SAT without model")?;
            let mut row = Vec::new();
            let mut blocking = Vec::new();
            for var in &vars {
                let val = model
                    .eval(var, true)
                    .ok_or("missing completed model value")?;
                let Ok(lit) = crate::smt_model_values::extract(&model, &val) else {
                    return Ok(ModelWitnesses {
                        rows: results,
                        first,
                        exhausted: false,
                    });
                };
                row.push(lit);
                blocking.push(var.ne(&val));
            }
            results.push(row);
            if blocking.is_empty() {
                break;
            }
            solver.assert(Bool::or(&blocking.iter().collect::<Vec<_>>()));
        }
        Ok(ModelWitnesses {
            rows: results,
            first,
            exhausted,
        })
    })
}
/// The source domain is constructive: each actual constructor's tester
/// guards its field contracts and result refinement. Bounded sampling
/// excludes deeper values; the separate proof domain does NOT exclude them.
fn refinement_domain(
    t: &mut Translator<'_>,
    value: &Dynamic,
    ty: &Type,
    carrier: &Carrier,
    constructors: &ExampleConstructors,
    depth: usize,
    bounded: bool,
) -> Result<Bool> {
    let base = ty.base();
    if t.sorts.variable_carrier(&base)? != *carrier || value.get_sort() != t.sorts.sort(carrier)? {
        return unsupported("constructor field carrier mismatch");
    }
    let mut conditions = Vec::new();
    if let TypeNode::Refined {
        name, refinement, ..
    } = &*ty.node
    {
        conditions.push(refinement_predicate(t, name, refinement, value, carrier)?);
    }
    if scalar_base(ty).is_some() {
        return Ok(Bool::and(&conditions.iter().collect::<Vec<_>>()));
    }
    let TypeNode::Constructor {
        name,
        args,
        refinements,
    } = &*base.node
    else {
        return unsupported("non-constructor example domain");
    };
    if !refinements.is_empty() {
        return unsupported("abstract refinement parameters in example domain");
    }
    let info = t
        .sorts
        .datatype(carrier)
        .ok_or("Cannot sample opaque type")?;
    if t.registry.constructor_order(name.pretty()) != Some(info.order.as_slice()) {
        return unsupported("constructor order mismatch");
    }
    if depth == 0 {
        return Ok(if bounded {
            Bool::from_bool(false)
        } else {
            Bool::and(&conditions.iter().collect::<Vec<_>>())
        });
    }
    for (i, tag) in info.order.iter().enumerate() {
        let (_, mut current) = example_constructor(constructors, tag, args)?;
        let variant = &info.dt.variants[i];
        let saved = t.vars.clone();
        let mut fields = Vec::new();
        for (accessor, c) in variant.accessors.iter().zip(&info.domains[i]) {
            let TypeNode::Abstraction {
                var_name,
                var_type,
                result,
                ..
            } = &*current.node
            else {
                return unsupported("constructor model has the wrong arity");
            };
            let field = accessor.apply(&[value]);
            fields.push(refinement_domain(
                t,
                &field,
                var_type,
                c,
                constructors,
                depth - 1,
                bounded,
            )?);
            t.vars
                .insert(var_name.to_string(), Value::new(&field, c.clone()));
            t.memo.clear();
            current = result.clone();
        }
        if t.sorts.variable_carrier(&current.base())? != *carrier {
            return unsupported("constructor result carrier mismatch");
        }
        if let TypeNode::Refined {
            name, refinement, ..
        } = &*current.node
        {
            fields.push(refinement_predicate(t, name, refinement, value, carrier)?);
        }
        t.vars = saved;
        t.memo.clear();
        let tester = variant
            .tester
            .apply(&[value])
            .as_bool()
            .ok_or("constructor tester not Bool")?;
        conditions.push(tester.implies(Bool::and(&fields.iter().collect::<Vec<_>>())));
    }
    Ok(Bool::and(&conditions.iter().collect::<Vec<_>>()))
}

fn refinement_predicate(
    t: &mut Translator<'_>,
    binder: &Name,
    pred: &Liquid,
    value: &Dynamic,
    carrier: &Carrier,
) -> Result<Bool> {
    let key = binder.to_string();
    let prior = t
        .vars
        .insert(key.clone(), Value::new(value, carrier.clone()));
    t.memo.clear();
    let r = t.term(pred, 0).and_then(|v| v.as_bool());
    if let Some(v) = prior {
        t.vars.insert(key, v);
    } else {
        t.vars.remove(&key);
    }
    t.memo.clear();
    r
}

fn decode_refinement_value(
    t: &Translator<'_>,
    model: &z3::Model,
    value: &Dynamic,
    carrier: &Carrier,
    depth: usize,
) -> Result<GroundValue> {
    let literal = match carrier {
        Carrier::Unit => Literal::Unit,
        Carrier::Real => crate::smt_model_values::extract_rational_float(value)?,
        Carrier::String => crate::smt_model_values::extract_string(model, value, 256)?,
        Carrier::Int | Carrier::Bool => crate::smt_model_values::extract(model, value)?,
        Carrier::Datatype(_) if depth > 0 => {
            let info = t
                .sorts
                .datatype(carrier)
                .ok_or("missing datatype carrier")?;
            for (i, variant) in info.dt.variants.iter().enumerate() {
                let tester = variant
                    .tester
                    .apply(&[value])
                    .as_bool()
                    .ok_or("constructor tester not Bool")?;
                if model.eval(&tester, true).and_then(|v| v.as_bool()) != Some(true) {
                    continue;
                }
                let arguments = variant
                    .accessors
                    .iter()
                    .zip(&info.domains[i])
                    .map(|(accessor, c)| {
                        let child = model
                            .eval(&accessor.apply(&[value]), true)
                            .ok_or("missing constructor field model")?;
                        decode_refinement_value(t, model, &child, c, depth - 1)
                    })
                    .collect::<Result<Vec<_>>>()?;
                return Ok(GroundValue::Constructor {
                    tag: info.order[i].clone(),
                    arguments,
                });
            }
            return unsupported("missing decoded constructor tag");
        }
        _ => return unsupported("Cannot decode a bounded refinement example"),
    };
    Ok(GroundValue::Scalar(literal))
}

fn encode_refinement_value(
    t: &Translator<'_>,
    value: &GroundValue,
    carrier: &Carrier,
) -> Result<Dynamic> {
    match value {
        GroundValue::Scalar(literal) => t.literal(literal)?.as_carrier(carrier),
        GroundValue::Constructor { tag, arguments } => {
            let (info, i) = t
                .sorts
                .ctor_at(tag, carrier)
                .ok_or("invalid constructor example")?;
            if arguments.len() != info.domains[i].len() {
                return unsupported("constructor example arity mismatch");
            }
            let fields = arguments
                .iter()
                .zip(&info.domains[i])
                .map(|(v, c)| encode_refinement_value(t, v, c))
                .collect::<Result<Vec<_>>>()?;
            Ok(info.dt.variants[i]
                .constructor
                .apply(&fields.iter().map(|a| a as &dyn Ast).collect::<Vec<_>>()))
        }
        _ => unsupported("not a constructive refinement example"),
    }
}

/// Checked sampling of the actual refinement relation. The callback
/// performs the separate ground core judgment before a row may block its
/// inputs. Uniqueness and coverage use another solver with no sample blocks.
pub(crate) struct RelationWitnesses {
    pub rows: Vec<Vec<GroundValue>>,
    pub unique: bool,
    pub complete: bool,
    pub sample_end: &'static str,
    pub uniqueness_unknown: usize,
    pub coverage_unknown: bool,
    pub rejected_rows: usize,
    pub reencoded_rows: usize,
    pub duplicate_inputs: usize,
}

pub(crate) struct RelationOptions {
    pub max_rows: usize,
    pub budget: std::time::Duration,
    pub started: std::time::Instant,
    pub seed: u32,
    pub timeout_ms: u32,
    pub rlimit: Option<u32>,
}

pub(crate) fn checked_refinement_relation(
    clauses: &[Clause],
    bindings: &[(Name, Type)],
    constructors: &ExampleConstructors,
    registry: &ConstructorRegistry,
    options: RelationOptions,
    mut check: impl FnMut(&[GroundValue]) -> Result<bool>,
) -> Result<RelationWitnesses> {
    if bindings.is_empty() || bindings.len() > 1024 || options.max_rows > 1024 {
        return unsupported("refinement example resource limit");
    }
    let clauses = clauses
        .iter()
        .map(expand_clause)
        .collect::<Result<Vec<_>>>()?;
    // The Z3 crate requires Send on a fresh context closure. The lexical
    // core context contains Rc binders and must stay on the caller's thread.
    // Exchange only copied constructive tuples and ground-check verdicts; no Z3
    // ASTs, model handles, or compiler contexts cross the thread boundary.
    std::thread::scope(|scope| {
        let (row_tx, row_rx) = std::sync::mpsc::sync_channel::<Vec<GroundValue>>(0);
        let (check_tx, check_rx) = std::sync::mpsc::sync_channel::<Result<bool>>(0);
        let worker = scope.spawn(move || {
            let empty_scope = Scope::default();
            z3::with_z3_config(&Config::new(), move || {
                let mut t = Translator::new(&empty_scope, registry);
                let sample = Solver::new();
                let unique_solver = Solver::new();
                let mut params = Params::new();
                params.set_u32("timeout", options.timeout_ms);
                if let Some(limit) = options.rlimit {
                    params.set_u32("rlimit", limit);
                }
                unique_solver
                    .set_params(&params)
                    .map_err(|e| e.to_string())?;
                for c in &clauses {
                    let formula = counterexample_formula(&mut t, c)?;
                    sample.assert(&formula);
                    unique_solver.assert(&formula);
                }
                let (vars, carriers): (Vec<_>, Vec<_>) = bindings
                    .iter()
                    .map(|(name, ty)| {
                        let c = t.sorts.variable_carrier(&ty.base())?;
                        if !matches!(
                            c,
                            Carrier::Int
                                | Carrier::Bool
                                | Carrier::Unit
                                | Carrier::String
                                | Carrier::Real
                                | Carrier::Datatype(_)
                        ) {
                            return unsupported("Cannot sample opaque or unsupported type");
                        }
                        Translator::check_symbol(&name.to_string())?;
                        Ok((Dynamic::new_const(name.to_string(), &t.sorts.sort(&c)?), c))
                    })
                    .collect::<Result<Vec<_>>>()?
                    .into_iter()
                    .unzip();
                // Explicitly assert each parameter/output domain, as the source does,
                // in the actual final lexical scope expanded from entailment.
                let scope = clauses.last().ok_or("missing relation clause")?;
                t.scope = &scope.scope;
                t.vars.clear();
                t.functions.clear();
                t.abstract_members.clear();
                t.memo.clear();
                if carriers.iter().any(|c| matches!(c, Carrier::Datatype(_))) {
                    for ((name, _), (value, carrier)) in
                        bindings.iter().zip(vars.iter().zip(&carriers))
                    {
                        t.vars
                            .insert(name.to_string(), Value::new(value, carrier.clone()));
                    }
                    for ((_, ty), (value, carrier)) in
                        bindings.iter().zip(vars.iter().zip(&carriers))
                    {
                        sample.assert(refinement_domain(
                            &mut t,
                            value,
                            ty,
                            carrier,
                            constructors,
                            4,
                            true,
                        )?);
                        unique_solver.assert(refinement_domain(
                            &mut t,
                            value,
                            ty,
                            carrier,
                            constructors,
                            4,
                            false,
                        )?);
                    }
                } else {
                    // Keep the established scalar translation path exactly.
                    for (name, ty) in bindings {
                        if let crate::ast::TypeNode::Refined {
                            name: binder,
                            refinement,
                            ..
                        } = &*ty.node
                        {
                            let pred = refinement
                                .substitute(&Liquid::variable(name.clone()), binder)
                                .map_err(|e| format!("{e:?}"))?;
                            let domain = t.term(&pred, 0)?.as_bool()?;
                            sample.assert(&domain);
                            unique_solver.assert(domain);
                        }
                    }
                }
                let mut report = RelationWitnesses {
                    rows: vec![],
                    unique: true,
                    complete: false,
                    sample_end: "attempt_cap",
                    uniqueness_unknown: 0,
                    coverage_unknown: false,
                    rejected_rows: 0,
                    reencoded_rows: 0,
                    duplicate_inputs: 0,
                };
                let mut seen = HashSet::new();
                let mut input_blocks = Vec::new();
                let arity = vars.len() - 1;
                let mut exhausted = false;
                for _ in 0..options.max_rows * 4 {
                    let remaining = options.budget.saturating_sub(options.started.elapsed());
                    if remaining.is_zero() {
                        report.sample_end = "budget";
                        break;
                    }
                    if report.rows.len() >= options.max_rows {
                        report.sample_end = "row_cap";
                        break;
                    }
                    let mut params = Params::new();
                    params.set_u32(
                        "timeout",
                        remaining.as_millis().clamp(1, options.timeout_ms.into()) as u32,
                    );
                    params.set_u32("random_seed", options.seed);
                    if let Some(limit) = options.rlimit {
                        params.set_u32("rlimit", limit);
                    }
                    sample.set_params(&params).map_err(|e| e.to_string())?;
                    match sample.check() {
                        SatResult::Unsat => {
                            exhausted = true;
                            report.sample_end = "unsat";
                            break;
                        }
                        SatResult::Unknown => {
                            report.sample_end = "unknown";
                            break;
                        }
                        SatResult::Sat => {}
                    }
                    let model = sample.get_model().ok_or("SAT without model")?;
                    let values = vars
                        .iter()
                        .map(|v| {
                            model
                                .eval(v, true)
                                .ok_or_else(|| "missing completed model value".to_owned())
                        })
                        .collect::<Result<Vec<_>>>()?;
                    let row = values
                        .iter()
                        .zip(&carriers)
                        .map(|(v, c)| decode_refinement_value(&t, &model, v, c, 4))
                        .collect::<Result<Vec<_>>>()?;
                    let differences = vars
                        .iter()
                        .zip(&values)
                        .map(|(v, x)| v.ne(x))
                        .collect::<Vec<_>>();
                    row_tx
                        .send(row.clone())
                        .map_err(|_| "example checker disconnected")?;
                    if !check_rx
                        .recv()
                        .map_err(|_| "example checker disconnected")??
                    {
                        report.rejected_rows += 1;
                        sample.assert(Bool::or(&differences.iter().collect::<Vec<_>>()));
                        continue;
                    }
                    // The sampler blocks RAW accepted inputs. Uniqueness and
                    // coverage instead constrain the reconstructed executable
                    // values, matching the source's _encode (notably Float's
                    // Python shortest decimal after rounding). Encode once in
                    // this same Z3 context, including its Unit singleton.
                    let raw_block = Bool::or(&differences[..arity].iter().collect::<Vec<_>>());
                    sample.assert(&raw_block);
                    let encoded = row
                        .iter()
                        .zip(&carriers)
                        .map(|(v, c)| encode_refinement_value(&t, v, c))
                        .collect::<Result<Vec<_>>>()?;
                    // Z3's canonical numeral/constructor expression identity
                    // matches the source sexpr key, including both signed
                    // zeros encoding to the same mathematical real.
                    let identity = encoded[..arity]
                        .iter()
                        .map(ToString::to_string)
                        .collect::<Vec<_>>();
                    if !seen.insert(identity) {
                        report.duplicate_inputs += 1;
                        continue;
                    }
                    if values
                        .iter()
                        .zip(&encoded)
                        .any(|(raw, decoded)| raw.eq(decoded).simplify().as_bool() == Some(false))
                    {
                        report.reencoded_rows += 1;
                    }
                    let encoded_differences = vars
                        .iter()
                        .zip(&encoded)
                        .map(|(v, x)| v.ne(x))
                        .collect::<Vec<_>>();
                    let block = Bool::or(&encoded_differences[..arity].iter().collect::<Vec<_>>());
                    unique_solver.push();
                    for (v, x) in vars[..arity].iter().zip(&encoded[..arity]) {
                        unique_solver.assert(v.eq(x));
                    }
                    unique_solver.assert(&encoded_differences[arity]);
                    let uniqueness = unique_solver.check();
                    report.uniqueness_unknown += usize::from(uniqueness == SatResult::Unknown);
                    report.unique &= uniqueness == SatResult::Unsat;
                    unique_solver.pop(1).map_err(|e| e.to_string())?;
                    input_blocks.push(block);
                    report.rows.push(row);
                }
                if exhausted {
                    for block in input_blocks {
                        unique_solver.assert(block);
                    }
                    let coverage = unique_solver.check();
                    report.complete = coverage == SatResult::Unsat;
                    report.coverage_unknown = coverage == SatResult::Unknown;
                }
                Ok(report)
            })
        });
        while let Ok(row) = row_rx.recv() {
            if check_tx.send(check(&row)).is_err() {
                break;
            }
        }
        worker
            .join()
            .map_err(|_| "refinement relation solver panicked")?
    })
}

/// Scalar-only formula translation for one semantic-minimization session.
/// The Unit sort is deliberately created once per Z3 context, even when
/// unused: Z3 cannot redeclare the same enumeration sort in that context.
pub(crate) struct ScalarSearchFormulas {
    unit_sort: Sort,
    unit: Dynamic,
}

fn scalar_search_type(ty: &Type, depth: usize, functions: bool) -> bool {
    if depth > 128 {
        return false;
    }
    use crate::ast::TypeNode;
    match &*ty.node {
        TypeNode::Constructor {
            name,
            args,
            refinements,
        } => {
            args.is_empty()
                && refinements.is_empty()
                && name.id() == &0.into()
                && matches!(name.pretty(), "Int" | "Bool" | "Float" | "String" | "Unit")
        }
        TypeNode::Refined { base, .. } => scalar_search_type(base, depth + 1, functions),
        TypeNode::Abstraction {
            var_type, result, ..
        } if functions => {
            scalar_search_type(var_type, depth + 1, false)
                && scalar_search_type(result, depth + 1, true)
        }
        _ => false,
    }
}
pub(crate) fn scalar_search_constraint(vc: &Constraint, depth: usize) -> bool {
    if depth > 512 {
        return false;
    }
    use crate::vcs::ConstraintNode;
    match &*vc.0 {
        ConstraintNode::Liquid { .. } => true,
        ConstraintNode::Conjunction { left, right, .. } => {
            scalar_search_constraint(left, depth + 1) && scalar_search_constraint(right, depth + 1)
        }
        ConstraintNode::Implication { base, seq, .. } => {
            scalar_search_type(base, 0, false) && scalar_search_constraint(seq, depth + 1)
        }
        ConstraintNode::Uninterpreted { ty, seq, .. } => {
            scalar_search_type(ty, 0, true) && scalar_search_constraint(seq, depth + 1)
        }
        ConstraintNode::TypeVariable { .. } | ConstraintNode::Reflected { .. } => false,
    }
}
fn scalar_search_scope(scope: &Scope) -> bool {
    scope.reflected.is_empty()
        && scope.sorts.iter().all(|s| s == "Top")
        && scope.variables.keys().all(|k| {
            scope
                .variables
                .get(k)
                .is_some_and(|t| scalar_search_type(t, 0, false))
        })
        && scope.functions.keys().all(|k| {
            scope
                .functions
                .get(k)
                .is_some_and(|t| scalar_search_type(t, 0, true))
        })
}

impl ScalarSearchFormulas {
    pub(crate) fn new() -> Self {
        let (unit_sort, ctors, _) = Sort::enumeration(
            Symbol::String("Unit".into()),
            &[Symbol::String("unit".into())],
        );
        Self {
            unit_sort,
            unit: ctors[0].apply(&[]),
        }
    }
    /// Reuse genuine builtin carriers, but not lexical variable lookup,
    /// memoized expressions, or declaration tables across prepared leaves.
    pub(crate) fn formula(
        &self,
        clauses: &[Clause],
        registry: &ConstructorRegistry,
    ) -> Result<Bool> {
        if clauses.len() > 4096 {
            return unsupported("search formula resource limit");
        }
        let expanded = clauses
            .iter()
            .map(expand_clause)
            .collect::<Result<Vec<_>>>()?;
        if expanded.iter().any(|c| !scalar_search_scope(&c.scope)) {
            return unsupported("non-scalar search formula");
        }
        let empty = Scope::default();
        let mut translator =
            Translator::with_unit(&empty, registry, self.unit_sort.clone(), self.unit.clone());
        let forms = expanded
            .iter()
            .map(|c| counterexample_formula(&mut translator, c))
            .collect::<Result<Vec<_>>>()?;
        Ok(Bool::or(&forms.iter().collect::<Vec<_>>()))
    }
}

/// Translate source Synquid counterexample groups as ORs, sharing one
/// actual nominal carrier/symbol table within the current Z3 context.
/// Keep this distinct from joint literal model groups (which use AND).
pub(crate) fn search_counterexample_disjunctions(
    groups: &[Vec<Clause>],
    registry: &ConstructorRegistry,
) -> Result<Vec<Bool>> {
    if groups.iter().map(Vec::len).sum::<usize>() > 4096 {
        return unsupported("search formula resource limit");
    }
    let expanded = groups
        .iter()
        .map(|g| g.iter().map(expand_clause).collect::<Result<Vec<_>>>())
        .collect::<Result<Vec<_>>>()?;
    let empty = Scope::default();
    let mut t = Translator::new(&empty, registry);
    expanded
        .iter()
        .map(|group| {
            let formulas = group
                .iter()
                .map(|c| counterexample_formula(&mut t, c))
                .collect::<Result<Vec<_>>>()?;
            Ok(Bool::or(&formulas.iter().collect::<Vec<_>>()))
        })
        .collect()
}

pub fn verify(
    vc: &Constraint,
    scope: Scope,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> Verdict {
    verify_inner(vc, scope, fresh, registry, timeout_ms, false)
}
/// Diagnostic verification performs the same actual check as verify, but
/// copies live binder interpretations from a SAT model for the error view.
pub(crate) fn verify_diagnostic(
    vc: &Constraint,
    scope: Scope,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> Verdict {
    verify_inner(vc, scope, fresh, registry, timeout_ms, true)
}
fn verify_inner(
    vc: &Constraint,
    scope: Scope,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
    capture_bindings: bool,
) -> Verdict {
    let mut result = Verdict::Valid;
    if let Err(e) = walk_scoped(vc, scope, fresh, registry, |c, fresh| {
        result = verify_leaf(c, fresh, registry, timeout_ms, capture_bindings);
        Ok(result.proved())
    }) {
        return Verdict::Unsupported {
            reason: format!("{e:?}"),
        };
    }
    result
}

#[path = "joint_smt.rs"]
mod joint_smt;
pub use joint_smt::{JointSearch, SearchEnd, search_joint_z3};
#[path = "joint_witness.rs"]
mod joint_witness;
pub use joint_witness::{WitnessCheck, verify_joint_witness};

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
            Verdict::Invalid { model: Some(_), .. }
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
    fn diagnostic_witness_uses_live_actual_bound_model_and_not_display_recheck() {
        let x = Name::new("x", 77);
        let v = Liquid::variable(x.clone());
        let vc = Constraint::new(ConstraintNode::Implication {
            name: x.clone(),
            base: Type::builtin("Int"),
            pred: call("==", vec![v.clone(), li(-7)]),
            seq: Constraint::liquid(call("!=", vec![v, li(-7)]), None),
            loc: None,
        });
        let raw = vc.clone();
        let mut fresh = FreshCounter::default();
        let registry = ConstructorRegistry::default();
        let verdict = verify_diagnostic(&vc, Scope::default(), &mut fresh, &registry, 1000);
        let Verdict::Invalid { bindings, .. } = verdict else {
            panic!("real SAT falsifier required");
        };
        assert_eq!(bindings, vec![(x.to_string(), "-7".into())]);
        let prepared = crate::vc_display::prepare_vc_for_display(&vc, true, &mut fresh).unwrap();
        assert_eq!(
            crate::vc_display::constraint_goal(&prepared)
                .unwrap()
                .to_string(),
            "(-7 != -7)"
        );
        assert!(crate::vc_display::render_counterexample(&prepared, &bindings).is_none());
        assert_eq!(vc, raw);
        assert!(
            !verify(
                &vc,
                Scope::default(),
                &mut FreshCounter::default(),
                &registry,
                1000
            )
            .proved()
        );
    }
    #[test]
    fn diagnostic_witness_keeps_unbounded_and_exact_scalar_values() {
        let cases = [
            (
                "Int",
                Literal::Int(DecimalInt(
                    "1267650600228229401496703205376".parse().unwrap(),
                )),
                "1267650600228229401496703205376",
            ),
            ("Float", Literal::from_float(0.125), "1/8"),
            ("Bool", Literal::Bool(true), "True"),
            ("String", Literal::String("warm".into()), "\"warm\""),
        ];
        for (sort, value, expected) in cases {
            let name = Name::new("witness", 88);
            let var = Liquid::variable(name.clone());
            let lit = Liquid::literal(value);
            let vc = Constraint::new(ConstraintNode::Implication {
                name: name.clone(),
                base: Type::builtin(sort),
                pred: call("==", vec![var.clone(), lit.clone()]),
                seq: Constraint::liquid(call("!=", vec![var, lit]), None),
                loc: None,
            });
            let actual = verify_diagnostic(
                &vc,
                Scope::default(),
                &mut FreshCounter::default(),
                &ConstructorRegistry::default(),
                1000,
            );
            let Verdict::Invalid { bindings, .. } = actual else {
                panic!("expected real falsifying model for {sort}: {actual:?}");
            };
            assert_eq!(bindings, vec![(name.to_string(), expected.into())]);
        }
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
    fn exact_datatype_size_and_wrong_branch_are_not_uninterpreted() {
        let mut registry = ConstructorRegistry::default();
        registry.register_constructors(
            "Nat",
            vec!["Nat_zero".into(), "Nat_succ".into()],
            0,
            [("Nat_succ".into(), vec!["Nat".into()])]
                .into_iter()
                .collect(),
        );
        registry.register_measures("Nat", vec!["Nat_size".into()], vec!["Nat_size".into()]);
        let scope = Scope {
            sorts: vec!["Top".into(), "Nat".into()],
            ..Scope::default()
        };
        let zero = Liquid::variable(Name::new("Nat_zero", 0));
        let one = call("Nat_succ", vec![zero.clone()]);
        let two = call("Nat_succ", vec![one.clone()]);
        let verify_one = |term| {
            verify(
                &Constraint::liquid(term, None),
                scope.clone(),
                &mut FreshCounter::default(),
                &registry,
                1000,
            )
        };
        assert!(verify_one(call("==", vec![call("Nat_size", vec![two.clone()]), li(2)])).proved());
        assert!(matches!(
            verify_one(call("==", vec![call("Nat_size", vec![two]), li(3)])),
            Verdict::Invalid { .. }
        ));
        assert!(matches!(
            verify_one(call("$is:Nat_zero:0", vec![one.clone()])),
            Verdict::Invalid { .. }
        ));
        assert!(verify_one(call("==", vec![call("$field:Nat_succ:0", vec![one]), zero])).proved());
    }
    #[test]
    fn typed_abstract_float_and_untyped_concrete_float_remain_distinct() {
        use crate::ast::TypeNode;
        let f = |v| Liquid::literal(Literal::from_float(v));
        let x = Name::new("x", 14);
        let y = Name::new("y", 15);
        let s = Name::new("s", 16);
        let xv = Liquid::variable(x.clone());
        let yv = Liquid::variable(y.clone());
        let sv = Liquid::variable(s.clone());
        let set = Type::new(
            TypeNode::Constructor {
                name: Name::new("Set", 0),
                args: vec![Type::builtin("Float")],
                refinements: vec![],
            },
            crate::ast::default_location(),
        );
        let scope = Scope::default()
            .with_var(&x, Type::builtin("Float"))
            .with_var(&y, Type::builtin("Float"))
            .with_var(&s, set)
            .with_premise(call("==", vec![xv.clone(), f(0.1)]))
            .with_premise(call("==", vec![yv.clone(), f(0.2)]));
        let judge = |goal| {
            verify(
                &Constraint::liquid(goal, None),
                scope.clone(),
                &mut FreshCounter::default(),
                &ConstructorRegistry::default(),
                1000,
            )
        };
        // Here the singleton is typed abstract, so exact Float equality
        // distinguishes 0.1 and 0.2 even though their Int floors coincide.
        assert!(matches!(
            judge(call("Set_mem", vec![yv, call("Set_sng", vec![xv.clone()])])),
            Verdict::Invalid { .. }
        ));
        assert!(
            judge(call(
                "Set_mem",
                vec![xv.clone(), call("Set_sng", vec![xv.clone()])]
            ))
            .proved()
        );
        assert!(
            judge(call(
                "Set_mem",
                vec![li(-1), call("Set_sng", vec![f(-0.2)])]
            ))
            .proved()
        );
        assert!(matches!(
            judge(call("Set_mem", vec![f(0.1), sv.clone()])),
            Verdict::Unsupported { .. }
        ));
        let premise = call("Set_mem", vec![xv.clone(), sv.clone()]);
        let goal = call(
            "==",
            vec![
                call("Set_cup", vec![sv.clone(), call("Set_sng", vec![xv])]),
                sv,
            ],
        );
        let refined_scope = scope.with_premise(premise);
        assert!(
            verify(
                &Constraint::liquid(goal, None),
                refined_scope,
                &mut FreshCounter::default(),
                &ConstructorRegistry::default(),
                1000
            )
            .proved()
        );
    }
    #[test]
    fn concrete_bool_set_matches_frozen_integer_set_encoding() {
        use crate::ast::TypeNode;
        let set = |elem| {
            Type::new(
                TypeNode::Constructor {
                    name: Name::new("Set", 0),
                    args: vec![Type::builtin(elem)],
                    refinements: vec![],
                },
                crate::ast::default_location(),
            )
        };
        let x = Name::new("x", 14);
        let y = Name::new("y", 15);
        let xv = Liquid::variable(x.clone());
        let yv = Liquid::variable(y.clone());
        let singleton = call("Set_sng", vec![li(1)]);
        let scope = Scope::default()
            .with_var(&x, set("Bool"))
            .with_var(&y, set("Int"))
            .with_premise(call("==", vec![xv.clone(), singleton.clone()]))
            .with_premise(call("==", vec![yv.clone(), singleton]));
        let judge = |goal| {
            verify(
                &Constraint::liquid(goal, None),
                scope.clone(),
                &mut FreshCounter::default(),
                &ConstructorRegistry::default(),
                1000,
            )
        };
        assert!(judge(call("==", vec![xv.clone(), yv])).proved());
        assert!(judge(call("Set_mem", vec![li(1), xv.clone()])).proved());
        assert!(matches!(
            judge(call(
                "Set_mem",
                vec![Liquid::literal(Literal::Bool(true)), xv]
            )),
            Verdict::Unsupported { .. }
        ));
    }
    #[test]
    fn shared_nil_identity_has_separate_expected_sorts() {
        use crate::ast::TypeNode;
        let mut registry = ConstructorRegistry::default();
        registry.register_constructors(
            "List",
            vec!["List_nil".into(), "List_cons".into()],
            1,
            [("List_cons".into(), vec!["#0".into(), "List".into()])]
                .into_iter()
                .collect(),
        );
        let list = |n: &str, id| {
            Type::new(
                TypeNode::Constructor {
                    name: Name::new("List", id),
                    args: vec![Type::builtin(n)],
                    refinements: vec![],
                },
                crate::ast::default_location(),
            )
        };
        let nil = Liquid::variable(Name::new("List_nil", 9));
        let expected = vec![list("Int", 15), list("Bool", 16), list("Int", 17)];
        let actual = inspect_shared_constructor(&nil, &expected, &registry).unwrap();
        assert_eq!(
            actual,
            vec![
                ("List_Int".into(), true),
                ("List_Bool".into(), true),
                ("List_Int".into(), true)
            ]
        );
        let actual = inspect_shared_constructor(
            &nil,
            &[
                expected[1].clone(),
                expected[0].clone(),
                expected[1].clone(),
            ],
            &registry,
        )
        .unwrap();
        assert_eq!(
            actual,
            vec![
                ("List_Bool".into(), true),
                ("List_Int".into(), true),
                ("List_Bool".into(), true)
            ]
        );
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
