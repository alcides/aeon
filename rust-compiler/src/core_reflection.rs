//! Candidate logical definitions. These are never checked artifacts. The
//! caller must separately generate body and (when needed) termination VCs.
use crate::{
    ast::{Liquid, LiquidNode, Term, TermNode, Type, TypeNode},
    core_liquid::{self, datatype_operation},
    core_typing::{Result, TypingContext, TypingError, app},
    inductives::ConstructorRegistry,
    name::Name,
    subtyping::is_first_order_function,
};
pub type Reflected = (Vec<Name>, Liquid);

pub fn erase_return_refinement(ty: &Type) -> Result<Type> {
    erase(ty, 0)
}
fn erase(ty: &Type, depth: usize) -> Result<Type> {
    if depth > 512 {
        return Err(TypingError::ResourceLimit);
    }
    let recurse = |t: &Type| erase(t, depth + 1);
    let node = match &*ty.node {
        TypeNode::Polymorphism { name, kind, body } => TypeNode::Polymorphism {
            name: name.clone(),
            kind: kind.clone(),
            body: recurse(body)?,
        },
        TypeNode::RefinementPolymorphism { name, sort, body } => TypeNode::RefinementPolymorphism {
            name: name.clone(),
            sort: sort.clone(),
            body: recurse(body)?,
        },
        TypeNode::Abstraction {
            var_name,
            var_type,
            result,
            multiplicity,
        } => TypeNode::Abstraction {
            var_name: var_name.clone(),
            var_type: var_type.clone(),
            result: recurse(result)?,
            multiplicity: *multiplicity,
        },
        TypeNode::Refined { base, .. } => return recurse(base),
        TypeNode::Constructor { name, args, .. } => TypeNode::Constructor {
            name: name.clone(),
            args: args.iter().map(recurse).collect::<Result<_>>()?,
            refinements: vec![],
        },
        _ => return Ok(ty.clone()),
    };
    Ok(Type::new(node, ty.loc.clone()))
}
fn strip_wrappers(mut t: &Term) -> &Term {
    loop {
        match &*t.node {
            TermNode::TypeAbstraction { body, .. }
            | TermNode::RefinementAbstraction { body, .. } => t = body,
            TermNode::Annotation { expr, .. } => t = expr,
            _ => return t,
        }
    }
}
fn strip_applications(mut t: &Term) -> &Term {
    while let TermNode::TypeApplication { body, .. }
    | TermNode::RefinementApplication { body, .. } = &*t.node
    {
        t = body;
    }
    t
}
fn named(t: &Term, n: &str) -> bool {
    matches!(&*t.node,TermNode::Var{name} if name==&Name::new(n,0))
}
/// Used only to choose the declaration's signature, not to add a name to the
/// trusted artifact set or skip checking arbitrary source declarations.
pub fn is_trusted_native_value(mut t: &Term) -> bool {
    loop {
        match &*t.node {
            TermNode::Abstraction { body, .. }
            | TermNode::TypeAbstraction { body, .. }
            | TermNode::RefinementAbstraction { body, .. } => t = body,
            TermNode::Annotation { expr, .. } => t = expr,
            _ => break,
        }
    }
    loop {
        match &*t.node {
            TermNode::Application { fun, .. } => t = fun,
            TermNode::TypeApplication { body, .. }
            | TermNode::RefinementApplication { body, .. } => t = body,
            _ => break,
        }
    }
    ["native", "native_import", "uninterpreted"]
        .iter()
        .any(|n| named(t, n))
}
fn array(t: &Type) -> bool {
    matches!(&*t.base().node,TypeNode::Constructor{name,args,..} if name.pretty()=="Array"&&args.len()==1)
}
fn array_constructor(n: &str) -> bool {
    matches!(
        n,
        "Array_mk_1"
            | "Array_mk_2"
            | "Array_mk_4"
            | "Array_mk_8"
            | "Array_mk_16"
            | "Array_mk_32"
            | "Array_mk_concat"
    )
}
pub fn has_copy_array_read_body(params: &[Name], body: &Liquid) -> bool {
    params.len() == 3
        && body.source_eq(&app(
            Name::new("__array_get", 0),
            vec![
                Liquid::variable(params[1].clone()),
                Liquid::variable(params[2].clone()),
            ],
        ))
}
pub fn array_logical_body(
    name: &Name,
    mut params: &[Name],
    mut types: &[Type],
    result: &Type,
    body: &Term,
) -> Result<Option<Liquid>> {
    if params.len() != types.len() {
        return Err(TypingError::Assertion);
    }
    let mut args: Vec<_> = params.iter().cloned().map(Liquid::variable).collect();
    let body = strip_applications(body);
    let n = name.pretty();
    let int = Type::builtin("Int");
    if n == "Array_size"
        && params.len() == 1
        && array(&types[0])
        && result.base().source_eq(&int)
        && named(body, "uninterpreted")
    {
        return Ok(Some(app(Name::new("__array_size", 0), args)));
    }
    let TermNode::Application { fun, arg } = &*body.node else {
        return Ok(None);
    };
    let TermNode::Literal {
        literal: crate::ast::CoreValue::String(code),
        ..
    } = &*arg.node
    else {
        return Ok(None);
    };
    if !named(strip_applications(fun), "native") {
        return Ok(None);
    }
    if array_constructor(n) && n != "Array_mk_concat" && array(result) {
        let arity = n
            .rsplit('_')
            .next()
            .and_then(|s| s.parse::<usize>().ok())
            .ok_or(TypingError::Assertion)?;
        if params.len() == arity
            && *code
                == format!(
                    "[{}]",
                    params
                        .iter()
                        .map(Name::pretty)
                        .collect::<Vec<_>>()
                        .join(", ")
                )
        {
            return Ok(Some(app(Name::new("__array_literal", 0), args)));
        }
    }
    if n == "Array_mk_concat"
        && params.len() == 2
        && types.iter().chain([result]).all(array)
        && *code == format!("{} + {}", params[0].pretty(), params[1].pretty())
    {
        return Ok(Some(app(Name::new("__array_concat", 0), args)));
    }
    if n == "Array_get"
        && params.len() == 3
        && matches!(&*types[0].base().node,TypeNode::Constructor{name,..} if matches!(name.pretty(),"Copy"|"Copy_Copy"))
    {
        params = &params[1..];
        types = &types[1..];
        args.remove(0);
    }
    if matches!(n, "Array_get" | "Array_take")
        && params.len() == 2
        && array(&types[0])
        && types[1].base().source_eq(&int)
        && *code == format!("{}[{}]", params[0].pretty(), params[1].pretty())
    {
        return Ok(Some(app(Name::new("__array_get", 0), args)));
    }
    Ok(None)
}
fn strip_schema(mut t: &Type) -> &Type {
    while let TypeNode::Polymorphism { body, .. } | TypeNode::RefinementPolymorphism { body, .. } =
        &*t.node
    {
        t = body;
    }
    t
}
fn reflected_identity(p: &Liquid, result: &Name, name: &Name, params: &[Name]) -> bool {
    let mut pending = vec![p];
    while let Some(p) = pending.pop() {
        let LiquidNode::App { fun, args } = &*p.node else {
            continue;
        };
        if fun.pretty() == "&&" {
            pending.extend(args);
            continue;
        }
        if fun.pretty() != "==" || args.len() != 2 {
            continue;
        }
        for (r, call) in [(&args[0], &args[1]), (&args[1], &args[0])] {
            if r.source_eq(&Liquid::variable(result.clone()))
                && matches!(&*call.node,LiquidNode::App{fun,args} if fun==name&&args.len()==params.len()&&args.iter().zip(params).all(|(a,p)|a.source_eq(&Liquid::variable(p.clone()))))
            {
                return true;
            }
        }
    }
    false
}
pub fn checking_reflected_result(name: &Name, ty: &Type) -> bool {
    let mut t = ty;
    loop {
        match &*t.node {
            TypeNode::Abstraction { result, .. } => t = result,
            TypeNode::Polymorphism { body, .. } | TypeNode::RefinementPolymorphism { body, .. } => {
                t = body
            }
            _ => break,
        }
    }
    matches!(&*t.node,TypeNode::Refined{refinement,..} if refinement.free_vars().contains(name))
}
fn has_horn(l: &Liquid) -> bool {
    let mut pending = vec![l];
    while let Some(l) = pending.pop() {
        match &*l.node {
            LiquidNode::Horn { .. } => return true,
            LiquidNode::App { args, .. } => pending.extend(args),
            _ => {}
        }
    }
    false
}
pub fn reflected_impl_for(
    name: &Name,
    ty: &Type,
    implementation: &Term,
    has_metric: bool,
    ctx: Option<&TypingContext>,
    registry: &ConstructorRegistry,
) -> Result<Option<Reflected>> {
    if !matches!(
        *ty.node,
        TypeNode::Abstraction { .. }
            | TypeNode::Polymorphism { .. }
            | TypeNode::RefinementPolymorphism { .. }
    ) {
        return Ok(None);
    }
    let mut current = strip_wrappers(implementation);
    let mut impl_params = vec![];
    while let TermNode::Abstraction { var_name, body } = &*current.node {
        impl_params.push(var_name.clone());
        current = body;
    }
    let mut cur = ty;
    let mut rparams = vec![];
    loop {
        match &*cur.node {
            TypeNode::Polymorphism { body, .. } => cur = body,
            TypeNode::RefinementPolymorphism { name, body, .. } => {
                rparams.push(name.clone());
                cur = body;
            }
            _ => break,
        }
    }
    let mut params = vec![];
    let mut types = vec![];
    while let TypeNode::Abstraction {
        var_name,
        var_type,
        result,
        ..
    } = &*cur.node
    {
        params.push(var_name.clone());
        types.push(var_type.clone());
        cur = result;
    }
    if impl_params.is_empty() && name.pretty() == "Array_size" {
        impl_params = params.clone();
    }
    if impl_params.is_empty() || impl_params.len() != params.len() {
        return Ok(None);
    }
    if let Some(mut body) = array_logical_body(name, &impl_params, &types, cur, current)? {
        for (src, dst) in impl_params.iter().zip(&params) {
            body = body.substitute(&Liquid::variable(dst.clone()), src)?;
        }
        return Ok(Some((params, body)));
    }
    let Some(mut liq) = core_liquid::liquefy(current, registry)? else {
        return Ok(None);
    };
    if has_horn(&liq) {
        return Ok(None);
    }
    for (src, dst) in impl_params.iter().zip(&params) {
        if src != dst {
            liq = liq.substitute(&Liquid::variable(dst.clone()), src)?;
        }
    }
    let free = liq.free_vars();
    if free
        .iter()
        .any(|v| v == &Name::new("native", 0) || v == &Name::new("native_import", 0))
    {
        return Ok(None);
    }
    let extended = matches!(&*cur.node,TypeNode::Refined{name:r,refinement,..} if reflected_identity(refinement,r,name,&params));
    for v in &free {
        if params.contains(v)
            || v == name
            || crate::core_check::op(v.pretty())
            || v.pretty() == "ite"
            || array_constructor(v.pretty())
        {
            continue;
        }
        if !extended {
            return Ok(None);
        }
        if datatype_operation(v)?.is_some()
            || registry
                .groups
                .values()
                .any(|g| g.iter().any(|c| c == v.pretty()))
            || registry.is_registered_measure(v.pretty())
        {
            continue;
        }
        let Some(external) = ctx.and_then(|c| c.scope.type_of(v)) else {
            return Ok(None);
        };
        let external = strip_schema(&external);
        if !matches!(*external.node, TypeNode::Abstraction { .. })
            || !is_first_order_function(external)?
        {
            return Ok(None);
        }
    }
    if !has_metric && free.contains(name) {
        return Ok(None);
    }
    if free.iter().any(|v| rparams.contains(v)) {
        return Ok(None);
    }
    Ok(Some((params, liq)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ast::{DecimalInt, default_location},
        core_typing::abstraction,
    };
    fn vt(name: Name) -> Term {
        Term::new(TermNode::Var { name }, default_location())
    }
    fn call(fun: Term, arg: Term) -> Term {
        Term::new(TermNode::Application { fun, arg }, default_location())
    }
    fn lam(name: Name, body: Term) -> Term {
        Term::new(
            TermNode::Abstraction {
                var_name: name,
                body,
            },
            default_location(),
        )
    }
    #[test]
    fn recursive_body_needs_metric_but_does_not_establish_termination() {
        let f = Name::new("f", 70);
        let x = Name::new("x", 71);
        let y = Name::new("y", 72);
        let sig = abstraction(x.clone(), Type::builtin("Int"), Type::builtin("Int"));
        let value = lam(y.clone(), call(vt(f.clone()), vt(y)));
        let reg = ConstructorRegistry::default();
        assert!(
            reflected_impl_for(&f, &sig, &value, false, None, &reg)
                .unwrap()
                .is_none()
        );
        let (params, body) = reflected_impl_for(&f, &sig, &value, true, None, &reg)
            .unwrap()
            .unwrap();
        assert_eq!(params, vec![x.clone()]);
        assert_eq!(body, app(f, vec![Liquid::variable(x)]));
    }
    #[test]
    fn array_body_gate_checks_exact_code_head_and_shape() {
        let x = Name::new("a", 80);
        let i = Type::builtin("Int");
        let array = Type::new(
            TypeNode::Constructor {
                name: Name::new("Array", 0),
                args: vec![i.clone()],
                refinements: vec![],
            },
            default_location(),
        );
        let code = Term::new(
            TermNode::Literal {
                literal: crate::ast::CoreValue::String("[a]".into()),
                ty: Type::builtin("String"),
            },
            default_location(),
        );
        let name = Name::new("Array_mk_1", 90);
        for id in [0, 2] {
            let value = call(vt(Name::new("native", id)), code.clone());
            assert_eq!(
                array_logical_body(
                    &name,
                    std::slice::from_ref(&x),
                    std::slice::from_ref(&i),
                    &array,
                    &value
                )
                .unwrap()
                .is_some(),
                id == 0
            );
        }
        let wrong = call(
            vt(Name::new("native", 0)),
            Term::new(
                TermNode::Literal {
                    literal: crate::ast::CoreValue::Int(DecimalInt(0.into())),
                    ty: i.clone(),
                },
                default_location(),
            ),
        );
        assert!(
            array_logical_body(&name, &[x], &[i], &array, &wrong)
                .unwrap()
                .is_none()
        );
    }
    #[test]
    fn erase_only_recursive_return_and_nested_datatype_elements() {
        let x = Name::new("x", 7);
        let i = Type::builtin("Int");
        let refined = Type::new(
            TypeNode::Refined {
                name: x.clone(),
                base: i.clone(),
                refinement: Liquid::literal(crate::ast::Literal::Bool(false)),
            },
            default_location(),
        );
        let sig = abstraction(x, refined.clone(), refined.clone());
        let erased = erase_return_refinement(&sig).unwrap();
        let TypeNode::Abstraction {
            var_type, result, ..
        } = &*erased.node
        else {
            panic!()
        };
        assert_eq!(var_type, &refined);
        assert_eq!(result, &i);
    }
}
