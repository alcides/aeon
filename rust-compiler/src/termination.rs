//! Construct lexicographic recursive-call obligations. The caller's measure
//! must decrease and every callee component must remain nonnegative;
//! this module does not claim that any constructed constraint is valid.
use crate::{
    ast::{DecimalInt, Liquid, Literal, Term, TermNode, Type, TypeNode, default_location},
    bindings::BinderData,
    branch_evidence::{MatchTarget, match_branch_evidence},
    core_check::{CheckError, Checker, Result},
    core_liquid::{inline_lets, liquefy, substitute_term},
    core_typing::{TypingContext, TypingError, app, liquid_and, type_substitution, var},
    core_value_substitute::{substitution_in_type, substitution_liquid_in_type},
    location::Location,
    name::Name,
    subtyping::{as_predicate_type, implication_constraint},
    vcs::{Constraint, ConstraintNode},
};
pub fn peel_abstractions(mut t: &Term) -> (Vec<Name>, &Term) {
    while let TermNode::TypeAbstraction { body, .. }
    | TermNode::RefinementAbstraction { body, .. } = &*t.node
    {
        t = body;
    }
    let mut names = vec![];
    while let TermNode::Abstraction { var_name, body } = &*t.node {
        names.push(var_name.clone());
        t = body;
    }
    (names, t)
}
pub fn peel_type_formals(mut t: &Type) -> Vec<Name> {
    while let TypeNode::Polymorphism { body, .. } | TypeNode::RefinementPolymorphism { body, .. } =
        &*t.node
    {
        t = body;
    }
    let mut names = vec![];
    while let TypeNode::Abstraction {
        var_name, result, ..
    } = &*t.node
    {
        names.push(var_name.clone());
        t = result;
    }
    names
}
fn bool_liq(b: bool) -> Liquid {
    Liquid::literal(Literal::Bool(b))
}
fn zero() -> Liquid {
    Liquid::literal(Literal::Int(DecimalInt(0.into())))
}
fn binary(op: &str, a: Liquid, b: Liquid) -> Liquid {
    app(Name::new(op, 0), vec![a, b])
}
fn liquid_or(a: Liquid, b: Liquid) -> Liquid {
    if a.source_eq(&bool_liq(true)) || b.source_eq(&bool_liq(true)) {
        bool_liq(true)
    } else if a.source_eq(&bool_liq(false)) {
        b
    } else if b.source_eq(&bool_liq(false)) {
        a
    } else {
        binary("||", a, b)
    }
}
fn align(mut l: Liquid, formals: &[Name], type_formals: &[Name]) -> Result<Liquid> {
    if formals.len() != type_formals.len() {
        return Err(TypingError::Value("Formal arity mismatch".into()).into());
    }
    for (n, t) in formals.iter().zip(type_formals) {
        if n != t {
            l = l.substitute(&Liquid::variable(t.clone()), n)?;
        }
    }
    Ok(l)
}
fn opened_refinement(
    ty: &Type,
    name: &Name,
    formals: &[Name],
    type_formals: &[Name],
) -> Result<Option<Liquid>> {
    if let TypeNode::Refined {
        name: binder,
        refinement,
        ..
    } = &*ty.node
    {
        Ok(Some(align(
            refinement.substitute(&Liquid::variable(name.clone()), binder)?,
            formals,
            type_formals,
        )?))
    } else {
        Ok(None)
    }
}
fn entry_refinements(
    mut ty: &Type,
    formals: &[Name],
    type_formals: &[Name],
) -> Result<Vec<Liquid>> {
    while let TypeNode::Polymorphism { body, .. } | TypeNode::RefinementPolymorphism { body, .. } =
        &*ty.node
    {
        ty = body;
    }
    let mut out = vec![];
    while let TypeNode::Abstraction {
        var_name,
        var_type,
        result,
        ..
    } = &*ty.node
    {
        if let Some(l) = opened_refinement(var_type, var_name, formals, type_formals)? {
            out.push(l);
        }
        ty = result;
    }
    Ok(out)
}
pub fn peel_application_chain(mut t: &Term) -> (&Term, Vec<&Term>) {
    let mut args = vec![];
    while let TermNode::Application { fun, arg } = &*t.node {
        args.push(arg);
        t = fun;
    }
    args.reverse();
    (t, args)
}
fn head(mut t: &Term) -> &Term {
    while let TermNode::TypeApplication { body, .. }
    | TermNode::RefinementApplication { body, .. } = &*t.node
    {
        t = body;
    }
    t
}
fn mk_var(name: Name) -> Term {
    Term::new(TermNode::Var { name }, default_location())
}
fn apply(fun: Term, arg: Term) -> Term {
    Term::new(TermNode::Application { fun, arg }, default_location())
}
fn neg(cond: Term) -> Term {
    let loc = cond.loc.clone();
    Term::new(
        TermNode::Application {
            fun: Term::new(
                TermNode::Var {
                    name: Name::new("!", 0),
                },
                loc.clone(),
            ),
            arg: cond,
        },
        loc,
    )
}
#[derive(Clone, Default)]
struct Path {
    guards: Vec<Term>,
    refs: Vec<Liquid>,
    env: Vec<(Name, Term)>,
    scope: Vec<(Name, Type)>,
}
impl Path {
    fn apply_env(&self, t: &Term) -> Result<Term> {
        let mut t = t.clone();
        for (n, v) in self.env.iter().rev() {
            t = substitute_term(&t, v, n)?;
        }
        Ok(inline_lets(&t)?)
    }
}
pub struct RecursiveCall {
    pub args: Vec<Term>,
    pub loc: Location,
    pub guards: Vec<Term>,
    pub refs: Vec<Liquid>,
    pub scope: Vec<(Name, Type)>,
}
struct Walker<'a, 'b> {
    checker: &'a mut Checker<'b>,
    target: &'a Name,
    arity: usize,
    formals: &'a [Name],
    type_formals: &'a [Name],
    base_vars: Vec<Name>,
    found: Vec<RecursiveCall>,
    remaining: usize,
}
impl Walker<'_, '_> {
    fn synth_type(
        &mut self,
        ctx: Option<&TypingContext>,
        t: &Term,
        depth: usize,
    ) -> Result<Option<Type>> {
        let Some(ctx) = ctx else { return Ok(None) };
        match self.checker.synth_at(ctx, t, depth + 1) {
            Ok((_, ty)) => Ok(Some(ty)),
            // A native-only limitation is not a source inference failure.
            Err(e @ (CheckError::Deferred(_) | CheckError::Typing(TypingError::ResourceLimit))) => {
                Err(e)
            }
            Err(_) => Ok(None),
        }
    }
    fn let_fact(&self, val: &Term, ty: Option<&Type>, path: &Path) -> Result<Option<Liquid>> {
        let Some(TypeNode::Refined {
            name, refinement, ..
        }) = ty.map(|t| &*t.node)
        else {
            return Ok(None);
        };
        let mut r = refinement.clone();
        if r.free_vars().contains(name) {
            let t = path.apply_env(val)?;
            let Some(l) = liquefy(&t, self.checker.registry)? else {
                return Ok(None);
            };
            r = r.substitute(&l, name)?;
        }
        if r.free_vars().iter().any(|v| !self.base_vars.contains(v)) {
            return Ok(None);
        }
        Ok(Some(align(r, self.formals, self.type_formals)?))
    }
    fn walk(
        &mut self,
        t: &Term,
        path: &Path,
        ctx: Option<&TypingContext>,
        expected: Option<&Type>,
        depth: usize,
    ) -> Result<()> {
        if depth > 512 || self.remaining == 0 {
            return Err(TypingError::ResourceLimit.into());
        }
        self.remaining -= 1;
        if matches!(*t.node, TermNode::Application { .. }) {
            let (h, args) = peel_application_chain(t);
            if matches!(&*head(h).node,TermNode::Var{name} if name==self.target)
                && args.len() == self.arity
            {
                self.found.push(RecursiveCall {
                    args: args
                        .iter()
                        .map(|t| path.apply_env(t))
                        .collect::<Result<_>>()?,
                    loc: t.loc.clone(),
                    guards: path.guards.clone(),
                    refs: path.refs.clone(),
                    scope: path.scope.clone(),
                });
            }
        }
        match &*t.node {
            TermNode::Application { fun, arg } => {
                if let TermNode::Abstraction { var_name, body } = &*fun.node {
                    self.walk(arg, path, ctx, None, depth + 1)?;
                    let mut p = path.clone();
                    p.env.push((var_name.clone(), path.apply_env(arg)?));
                    return self.walk(body, &p, ctx, expected, depth + 1);
                }
                let (raw, rec_args) = peel_application_chain(t);
                if let TermNode::Var { name } = &*head(raw).node
                    && let Some(tyname) = name.pretty().strip_suffix("_rec")
                    && let Some(order) = self.checker.registry.constructor_order(tyname)
                    && rec_args.len() == order.len() + 1
                    && let TermNode::Var { name: scrut } = &*rec_args[0].node
                {
                    self.walk(rec_args[0], path, ctx, None, depth + 1)?;
                    let mut partial = apply(raw.clone(), rec_args[0].clone());
                    for handler in &rec_args[1..] {
                        let ft = self.synth_type(ctx, &partial, depth + 1)?;
                        let mut ft = ft.as_ref();
                        while let Some(TypeNode::Existential { body, .. }) = ft.map(|t| &*t.node) {
                            ft = Some(body);
                        }
                        if let Some(TypeNode::Abstraction {
                            var_name, var_type, ..
                        }) = ft.map(|t| &*t.node)
                        {
                            let ctx = ctx.ok_or(TypingError::Assertion)?;
                            if let Some(e) = match_branch_evidence(
                                ctx,
                                handler,
                                var_type,
                                MatchTarget {
                                    tyname,
                                    case_name: var_name,
                                    scrut,
                                },
                                self.checker.fresh,
                                self.checker.registry,
                            )? {
                                let mut local = None;
                                for (n, ty) in &e.fields {
                                    local = Some(
                                        local
                                            .as_ref()
                                            .unwrap_or(ctx)
                                            .with_var(n.clone(), ty.clone()),
                                    );
                                }
                                let mut p = path.clone();
                                p.refs.push(align(e.fact, self.formals, self.type_formals)?);
                                p.scope.extend(e.fields);
                                self.walk(
                                    &e.body,
                                    &p,
                                    Some(local.as_ref().unwrap_or(ctx)),
                                    Some(&e.body_type),
                                    depth + 1,
                                )?;
                            } else {
                                self.walk(handler, path, Some(ctx), Some(var_type), depth + 1)?;
                            }
                        } else {
                            self.walk(handler, path, ctx, None, depth + 1)?;
                        }
                        partial = apply(partial, (*handler).clone());
                    }
                    return Ok(());
                }
                let fty = self.synth_type(ctx, fun, depth + 1)?;
                self.walk(fun, path, ctx, fty.as_ref(), depth + 1)?;
                let arg_ty = match fty.as_ref().map(|f| &*f.node) {
                    Some(TypeNode::Abstraction { var_type, .. }) => Some(var_type),
                    _ => None,
                };
                self.walk(arg, path, ctx, arg_ty, depth + 1)?;
            }
            TermNode::Abstraction { var_name, body } => {
                if let Some(TypeNode::Abstraction {
                    var_type, result, ..
                }) = expected.map(|t| &*t.node)
                {
                    let local = ctx.map(|c| c.with_var(var_name.clone(), var_type.clone()));
                    let mut p = path.clone();
                    if let Some(l) =
                        opened_refinement(var_type, var_name, self.formals, self.type_formals)?
                    {
                        p.refs.push(l);
                    }
                    p.scope.push((var_name.clone(), var_type.clone()));
                    self.walk(body, &p, local.as_ref(), Some(result), depth + 1)?;
                } else {
                    self.walk(body, path, ctx, None, depth + 1)?;
                }
            }
            TermNode::Let {
                var_name,
                var_value,
                body,
                ..
            } => {
                self.walk(var_value, path, ctx, None, depth + 1)?;
                let ty = self.synth_type(ctx, var_value, depth + 1)?;
                let mut p = path.clone();
                if let Some(fact) = self.let_fact(var_value, ty.as_ref(), path)? {
                    p.refs.push(fact);
                }
                let local = ctx.zip(ty).map(|(c, ty)| c.with_var(var_name.clone(), ty));
                p.env.push((var_name.clone(), path.apply_env(var_value)?));
                self.walk(body, &p, local.as_ref().or(ctx), expected, depth + 1)?;
            }
            TermNode::Rec {
                var_name,
                var_value,
                body,
                ..
            } => {
                self.walk(var_value, path, ctx, None, depth + 1)?;
                let mut p = path.clone();
                p.env.push((var_name.clone(), path.apply_env(var_value)?));
                self.walk(body, &p, ctx, expected, depth + 1)?;
            }
            TermNode::Annotation { expr, .. } => self.walk(expr, path, ctx, expected, depth + 1)?,
            TermNode::If {
                cond,
                then,
                otherwise,
            } => {
                let cond_s = path.apply_env(cond)?;
                self.walk(cond, path, ctx, None, depth + 1)?;
                let mut p = path.clone();
                p.guards.push(cond_s.clone());
                self.walk(then, &p, ctx, expected, depth + 1)?;
                p.guards.pop();
                p.guards.push(neg(cond_s));
                self.walk(otherwise, &p, ctx, expected, depth + 1)?;
            }
            TermNode::TypeApplication { body, .. }
            | TermNode::TypeAbstraction { body, .. }
            | TermNode::RefinementAbstraction { body, .. } => {
                self.walk(body, path, ctx, expected, depth + 1)?
            }
            TermNode::RefinementApplication { body, refinement } => {
                self.walk(body, path, ctx, expected, depth + 1)?;
                self.walk(refinement, path, ctx, None, depth + 1)?;
            }
            _ => {}
        }
        Ok(())
    }
}
fn aligned_schema(
    schema: &Type,
    value: &Term,
    checker: &mut Checker<'_>,
    depth: usize,
) -> Result<Type> {
    if depth > 512 {
        return Err(TypingError::ResourceLimit.into());
    }
    if let TermNode::Annotation { expr, .. } = &*value.node {
        return aligned_schema(schema, expr, checker, depth + 1);
    }
    match (&*schema.node, &*value.node) {
        (
            TypeNode::Polymorphism { name, body, .. },
            TermNode::TypeAbstraction {
                name: new,
                kind,
                body: val,
            },
        ) => {
            let body = type_substitution(body, name, &var(new.clone()))?;
            Ok(Type::new(
                TypeNode::Polymorphism {
                    name: new.clone(),
                    kind: kind.clone(),
                    body: aligned_schema(&body, val, checker, depth + 1)?,
                },
                default_location(),
            ))
        }
        (
            TypeNode::RefinementPolymorphism { name, body, .. },
            TermNode::RefinementAbstraction {
                name: new,
                sort,
                body: val,
            },
        ) => {
            let body = substitution_liquid_in_type(
                body,
                &Liquid::variable(new.clone()),
                name,
                checker.fresh,
            )?;
            Ok(Type::new(
                TypeNode::RefinementPolymorphism {
                    name: new.clone(),
                    sort: sort.clone(),
                    body: aligned_schema(&body, val, checker, depth + 1)?,
                },
                default_location(),
            ))
        }
        _ => Ok(schema.clone()),
    }
}
fn inner_context(
    ctx: &TypingContext,
    schema: &Type,
    formals: &[Name],
    checker: &mut Checker<'_>,
) -> Result<(Option<TypingContext>, Type)> {
    let mut local = None;
    let mut cur = schema.clone();
    loop {
        match &*cur.node {
            TypeNode::Polymorphism { name, kind, body } => {
                local = Some(
                    local
                        .as_ref()
                        .unwrap_or(ctx)
                        .with_binding(name.clone(), BinderData::TypeVariable(kind.clone())),
                );
                cur = body.clone();
            }
            TypeNode::RefinementPolymorphism { name, sort, body } => {
                local = Some(
                    local
                        .as_ref()
                        .unwrap_or(ctx)
                        .with_binding(name.clone(), BinderData::Refinement(sort.clone())),
                );
                cur = body.clone();
            }
            _ => break,
        }
    }
    for n in formals {
        let TypeNode::Abstraction {
            var_name,
            var_type,
            result,
            ..
        } = &*cur.node
        else {
            return Err(TypingError::Assertion.into());
        };
        local = Some(
            local
                .as_ref()
                .unwrap_or(ctx)
                .with_var(n.clone(), var_type.clone()),
        );
        cur = substitution_in_type(
            result,
            &mk_var(n.clone()),
            var_name,
            checker.fresh,
            checker.registry,
        )?;
    }
    Ok((local, cur))
}
fn full_guard(
    entry: &[Liquid],
    call: &RecursiveCall,
    formals: &[Name],
    type_formals: &[Name],
    checker: &Checker<'_>,
) -> Result<Option<Liquid>> {
    let mut parts: Vec<_> = entry.iter().chain(&call.refs).cloned().collect();
    if !call.guards.is_empty() {
        let mut guards = vec![];
        for g in &call.guards {
            let Some(l) = liquefy(&inline_lets(g)?, checker.registry)? else {
                return Ok(None);
            };
            guards.push(align(l, formals, type_formals)?);
        }
        let g = guards
            .into_iter()
            .reduce(liquid_and)
            .unwrap_or_else(|| bool_liq(true));
        if !g.source_eq(&bool_liq(true)) {
            parts.push(g);
        }
    }
    Ok(Some(
        parts
            .into_iter()
            .reduce(liquid_and)
            .unwrap_or_else(|| bool_liq(true)),
    ))
}
fn metric_at(
    metric: &Term,
    actual: Option<(&[Name], &[Term])>,
    formals: &[Name],
    type_formals: &[Name],
    checker: &Checker<'_>,
) -> Result<Option<Liquid>> {
    let mut t = inline_lets(metric)?;
    if let Some((params, args)) = actual {
        if params.len() != args.len() {
            return Err(TypingError::Value("Metric arity mismatch".into()).into());
        }
        for (n, a) in params.iter().zip(args) {
            t = substitute_term(&t, &inline_lets(a)?, n)?;
        }
        t = inline_lets(&t)?;
    }
    liquefy(&t, checker.registry)?
        .map(|l| align(l, formals, type_formals))
        .transpose()
}
pub fn lexicographic_less(call: &[Liquid], entry: &[Liquid]) -> Result<Liquid> {
    if call.is_empty() || call.len() != entry.len() {
        return Err(TypingError::Assertion.into());
    }
    let mut disjuncts = vec![];
    let mut prefix = None;
    for (a, b) in call.iter().zip(entry) {
        let lt = binary("<", a.clone(), b.clone());
        disjuncts.push(prefix.as_ref().map_or_else(
            || lt.clone(),
            |p: &Liquid| liquid_and(p.clone(), lt.clone()),
        ));
        let eq = binary("==", a.clone(), b.clone());
        prefix = Some(prefix.map_or_else(|| eq.clone(), |p| liquid_and(p, eq.clone())));
    }
    Ok(disjuncts
        .into_iter()
        .reduce(liquid_or)
        .ok_or(TypingError::Assertion)?)
}
pub fn termination_metric_constraints(
    rec: &Term,
    ctx: Option<&TypingContext>,
    checker: &mut Checker<'_>,
    depth: usize,
) -> Result<Constraint> {
    let TermNode::Rec {
        var_name,
        var_type,
        var_value,
        decreasing_by,
        companions,
        ..
    } = &*rec.node
    else {
        return Err(TypingError::Assertion.into());
    };
    if decreasing_by.is_empty() {
        return Ok(Constraint::truth(true));
    }
    let (formals, inner) = peel_abstractions(var_value);
    let schema = aligned_schema(var_type, var_value, checker, depth + 1)?;
    let type_formals = peel_type_formals(&schema);
    if formals.len() != type_formals.len() {
        return Ok(Constraint::truth(false));
    }
    let entry_refs = entry_refinements(&schema, &formals, &type_formals)?;
    let (inner_ctx, inner_expect) = if let Some(ctx) = ctx {
        let (c, t) = inner_context(ctx, &schema, &formals, checker)?;
        (c, Some(t))
    } else {
        (None, None)
    };
    let local = inner_ctx.as_ref().or(ctx);
    let mut entry = vec![];
    for m in decreasing_by {
        let Some(l) = metric_at(m, None, &formals, &type_formals, checker)? else {
            return Ok(Constraint::truth(false));
        };
        entry.push(l);
    }
    let mut targets = vec![(
        var_name,
        decreasing_by.as_slice(),
        formals.as_slice(),
        type_formals.len(),
    )];
    targets.extend(companions.iter().map(|c| {
        (
            &c.name,
            c.decreasing_by.as_slice(),
            c.formals.as_slice(),
            peel_type_formals(&c.ty).len(),
        )
    }));
    let mut parts = vec![];
    for (target, metrics, callee_formals, type_arity) in targets {
        let mut base_vars = formals.clone();
        base_vars.push(target.clone());
        if let Some(ctx) = local {
            base_vars.extend(ctx.vars().into_iter().map(|(n, _)| n));
        }
        let mut walk = Walker {
            checker,
            target,
            arity: callee_formals.len(),
            formals: &formals,
            type_formals: &type_formals,
            base_vars,
            found: vec![],
            remaining: 100_000,
        };
        walk.walk(
            inner,
            &Path::default(),
            local,
            inner_expect.as_ref(),
            depth + 1,
        )?;
        let calls = walk.found;
        if metrics.is_empty() || metrics.len() != entry.len() || type_arity != callee_formals.len()
        {
            if !calls.is_empty() {
                parts.push(Constraint::truth(false));
            }
            continue;
        }
        for call in calls {
            if call.args.len() != callee_formals.len() {
                parts.push(Constraint::truth(false));
                continue;
            }
            let mut ms = vec![];
            for m in metrics {
                if let Some(l) = metric_at(
                    m,
                    Some((callee_formals, &call.args)),
                    &formals,
                    &type_formals,
                    checker,
                )? {
                    ms.push(l);
                } else {
                    break;
                }
            }
            if ms.len() != metrics.len() {
                parts.push(Constraint::truth(false));
                continue;
            }
            let lex = lexicographic_less(&ms, &entry)?;
            let nonneg = ms
                .iter()
                .map(|m| binary(">=", m.clone(), zero()))
                .reduce(liquid_and)
                .ok_or(TypingError::Assertion)?;
            let oblig = liquid_and(lex, nonneg);
            let pred = match full_guard(&entry_refs, &call, &formals, &type_formals, checker)? {
                None => bool_liq(false),
                Some(g) if g.source_eq(&bool_liq(true)) => oblig,
                Some(g) => binary("-->", g, oblig),
            };
            let mut c = Constraint::liquid(pred, Some(call.loc));
            for (n, t) in call.scope.into_iter().rev() {
                c = implication_constraint(n, &t, c, None, None, false, checker.registry)?;
            }
            parts.push(c);
        }
    }
    let Some(mut c) = parts.into_iter().reduce(|left, right| {
        Constraint::new(ConstraintNode::Conjunction {
            left,
            right,
            loc: None,
        })
    }) else {
        return Ok(Constraint::truth(true));
    };
    let mut cur = &schema;
    let mut predicates = vec![];
    let mut params = vec![];
    loop {
        match &*cur.node {
            TypeNode::Polymorphism { body, .. } => cur = body,
            TypeNode::RefinementPolymorphism { name, sort, body } => {
                predicates.push((name, sort));
                cur = body;
            }
            _ => break,
        }
    }
    while let TypeNode::Abstraction {
        var_name,
        var_type,
        result,
        ..
    } = &*cur.node
    {
        params.push((var_name, var_type));
        cur = result;
    }
    for (n, t) in params.into_iter().rev() {
        c = implication_constraint(n.clone(), t, c, None, None, false, checker.registry)?;
    }
    for (n, s) in predicates.into_iter().rev() {
        c = Constraint::new(ConstraintNode::Uninterpreted {
            name: n.clone(),
            ty: as_predicate_type(s, checker.fresh),
            seq: c,
            is_refinement: true,
        });
    }
    Ok(c)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{core_typing::abstraction, inductives::ConstructorRegistry, name::FreshCounter};
    fn number(i: i64) -> Term {
        Term::new(
            TermNode::Literal {
                literal: crate::ast::CoreValue::Int(DecimalInt(i.into())),
                ty: Type::builtin("Int"),
            },
            default_location(),
        )
    }
    #[test]
    fn recursive_descent_must_include_nonnegativity() {
        let n = Name::new("n", 77);
        let f = Name::new("f", 78);
        let i = Type::builtin("Int");
        let dec = apply(
            apply(mk_var(Name::new("-", 0)), mk_var(n.clone())),
            number(1),
        );
        let body = apply(mk_var(f.clone()), dec.clone());
        let value = Term::new(
            TermNode::Abstraction {
                var_name: n.clone(),
                body,
            },
            default_location(),
        );
        let def = Term::new(
            TermNode::Rec {
                var_name: f,
                var_type: abstraction(n.clone(), i.clone(), i),
                var_value: value,
                body: number(0),
                decreasing_by: vec![mk_var(n.clone())],
                multiplicity: crate::multiplicity::Multiplicity::Omega,
                mutual_group_id: None,
                companions: vec![],
            },
            default_location(),
        );
        let reg = ConstructorRegistry::default();
        let mut fresh = FreshCounter::default();
        let c = termination_metric_constraints(&def, None, &mut Checker::new(&mut fresh, &reg), 0)
            .unwrap();
        let ConstraintNode::Implication { seq, .. } = &*c.0 else {
            panic!("formal must be bound")
        };
        let ConstraintNode::Liquid { expr, .. } = &*seq.0 else {
            panic!("expected obligation")
        };
        let dec = liquefy(&dec, &reg).unwrap().unwrap();
        assert_eq!(
            expr,
            &liquid_and(
                binary("<", dec.clone(), Liquid::variable(n)),
                binary(">=", dec, zero())
            )
        );
    }
    #[test]
    fn lexicographic_order_uses_equality_prefix() {
        let a = Liquid::variable(Name::new("a", 7));
        let b = Liquid::variable(Name::new("b", 8));
        let x = Liquid::variable(Name::new("x", 9));
        let y = Liquid::variable(Name::new("y", 10));
        assert_eq!(
            lexicographic_less(&[a.clone(), b.clone()], &[x.clone(), y.clone()]).unwrap(),
            binary(
                "||",
                binary("<", a.clone(), x.clone()),
                binary("&&", binary("==", a, x), binary("<", b, y))
            )
        );
    }
}
