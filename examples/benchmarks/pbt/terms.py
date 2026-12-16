"""Syntax-directed SMT typing and independent executable STLC checks."""

from functools import cache
import z3


@cache
def context_sequence(sort):
    ty = sort.accessor(1, 0).range()
    seq = z3.SeqSort(ty)
    unfold = z3.RecFunction(str(z3.FreshInt("bindings")), sort, seq)
    c = z3.Const("ctx", sort)
    z3.RecAddDefinition(
        unfold,
        c,
        z3.If(
            sort.recognizer(0)(c),
            z3.Empty(seq),
            z3.Concat(z3.Unit(sort.accessor(1, 0)(c)), unfold(sort.accessor(1, 1)(c))),
        ),
    )
    return unfold


def bindings(c):
    return context_sequence(c.sort())(c)


@cache
def inference(term):
    """Both syntaxes share the first four constructors and the arrow rules."""
    ty = term.accessor(2, 0).range()
    suffix = str(z3.FreshInt("stlc"))
    seq = z3.SeqSort(ty)
    result = z3.Datatype("Result" + suffix)
    result.declare("error")
    result.declare("ok", ("value", ty))
    res = result.create()
    infer = z3.RecFunction("infer" + suffix, term, seq, res)
    x, env = z3.Const("x", term), z3.Const("env", seq)

    def field(i, j):
        return term.accessor(i, j)(x)

    i = field(1, 0)
    a = field(2, 0)
    b = infer(field(2, 1), z3.Concat(z3.Unit(a), env))
    f, arg = infer(field(3, 0), env), infer(field(3, 1), env)
    fun = res.value(f)
    base = res.ok(ty.constructor(0)())
    cases = [
        base,
        z3.If(z3.And(i >= 0, i < z3.Length(env)), res.ok(env[i]), res.error),
        z3.If(res.is_ok(b), res.ok(ty.constructor(1)(a, res.value(b))), res.error),
        z3.If(
            z3.And(res.is_ok(f), res.is_ok(arg), ty.recognizer(1)(fun), ty.accessor(1, 0)(fun) == res.value(arg)),
            res.ok(ty.accessor(1, 1)(fun)),
            res.error,
        ),
    ]
    if term.num_constructors() == 6:
        g, l, r = (infer(field(5, j), env) for j in range(3))
        cases.extend([base, z3.If(z3.And(g == base, l == r), l, res.error)])
    body = cases.pop()
    for k in reversed(range(len(cases))):
        body = z3.If(term.recognizer(k)(x), cases[k], body)
    z3.RecAddDefinition(infer, (x, env), body)

    def typed(t, c=None, arg=None):
        ctx = z3.Empty(seq) if c is None else bindings(c)
        if arg is not None:
            checked = infer(arg, ctx)
            ctx = z3.Concat(z3.Unit(res.value(checked)), ctx)
            return z3.And(res.is_ok(checked), res.is_ok(infer(t, ctx)))
        return res.is_ok(infer(t, ctx))

    return typed


@cache
def linearity(term):
    suffix = str(z3.FreshInt("linear"))
    x = z3.Const("x", term)
    i, body = term.accessor(1, 0)(x), term.accessor(2, 1)(x)
    uses = z3.RecFunction("uses" + suffix, term, z3.IntSort(), z3.IntSort())
    j = z3.Int("j")
    z3.RecAddDefinition(
        uses,
        (x, j),
        z3.If(
            term.recognizer(0)(x),
            0,
            z3.If(
                term.recognizer(1)(x),
                z3.If(i == j, 1, 0),
                z3.If(
                    term.recognizer(2)(x),
                    uses(body, j + 1),
                    uses(term.accessor(3, 0)(x), j) + uses(term.accessor(3, 1)(x), j),
                ),
            ),
        ),
    )
    linear = z3.RecFunction("linear" + suffix, term, z3.BoolSort())
    z3.RecAddDefinition(
        linear,
        x,
        z3.If(
            term.recognizer(2)(x),
            z3.And(uses(body, 0) == 1, linear(body)),
            z3.If(term.recognizer(3)(x), z3.And(linear(term.accessor(3, 0)(x)), linear(term.accessor(3, 1)(x))), True),
        ),
    )

    return linear


@cache
def transition(term):
    """One CBV step on arbitrary syntax. Stuck terms and values map to themselves."""
    suffix = str(z3.FreshInt("step"))
    x, arg = z3.Consts("x arg", term)
    index, delta = z3.Ints("index delta")
    integer = z3.IntSort()
    # shift and substitution use the same traversal; delta=-1 removes a binder.
    rewrite = z3.RecFunction("replace" + suffix, term, integer, term, integer, term)

    def get(t, i, j):
        return term.accessor(i, j)(t)

    def is_tag(t, i):
        return term.recognizer(i)(t)

    def value(t):
        return z3.Or(*(is_tag(t, i) for i in [0, 2, 4]))

    _, ref, fn, call, _, cond = (term.constructor(i) for i in range(6))
    i = get(x, 1, 0)
    f, a = get(x, 3, 0), get(x, 3, 1)
    g, l, r = (get(x, 5, j) for j in range(3))

    def visit(t):
        return rewrite(t, index, arg, delta)

    # The replacement is shifted once for each intervening binder.
    nextarg = z3.If(delta < 0, rewrite(arg, 0, term.constructor(0)(), 1), arg)
    variable = z3.If(i < index, x, z3.If(z3.And(delta < 0, i == index), arg, ref(i + delta)))
    z3.RecAddDefinition(
        rewrite,
        (x, index, arg, delta),
        z3.If(
            is_tag(x, 1),
            variable,
            z3.If(
                is_tag(x, 2),
                fn(get(x, 2, 0), rewrite(get(x, 2, 1), index + 1, nextarg, delta)),
                z3.If(
                    is_tag(x, 3), call(visit(f), visit(a)), z3.If(is_tag(x, 5), cond(visit(g), visit(l), visit(r)), x)
                ),
            ),
        ),
    )
    reduce = z3.RecFunction("step" + suffix, term, term)
    application = z3.If(
        value(f),
        z3.If(value(a), z3.If(is_tag(f, 2), rewrite(get(f, 2, 1), 0, a, -1), x), call(f, reduce(a))),
        call(reduce(f), a),
    )
    branch = z3.If(is_tag(g, 0), l, z3.If(is_tag(g, 4), r, cond(reduce(g), l, r)))
    z3.RecAddDefinition(reduce, x, z3.If(is_tag(x, 3), application, z3.If(is_tag(x, 5), branch, x)))
    return reduce


def typed_step(source):
    sort = source.sort()
    term = sort.accessor(0, 0).range()

    def build(i, k):
        return term.constructor(k)(*(sort.accessor(i, j)(source) for j in ((2, 1, 0) if i == 0 else (0, 1))))

    t = z3.If(sort.recognizer(0)(source), build(0, 5), build(1, 3))
    target = transition(term)(t)
    return z3.And(target != t, inference(term)(target))


ENCODINGS = {
    "closedUnit": lambda t: inference(t.sort())(t),
    "typed": lambda t, c: inference(t.sort())(t, c),
    "inContext": lambda t, c: inference(t.sort())(t, c),
    "closed": lambda t: inference(t.sort())(t),
    "underBinder": lambda t, arg, c: inference(t.sort())(t, c, arg),
    "typedStep": typed_step,
    "linear": lambda t: linearity(t.sort())(t),
}


def annotation(t):
    return "base" if t[0] == "Ty_base" else ("arr", annotation(t[1]), annotation(t[2]))


def context(c):
    result = []
    while c and len(c) > 1:
        result.append(annotation(c[1]))
        c = c[2]
    return tuple(result)


def decode(t):
    match t:
        case ("Term_unit",) | ("Lambda_yes",):
            return ("lit", True)
        case ("Lambda_no",):
            return ("lit", False)
        case ("Term_var", i) | ("Lambda_ref", i):
            return ("var", i)
        case ("Term_abs", a, b) | ("Lambda_fn", a, b):
            return ("abs", annotation(a), decode(b))
        case ("Term_app", f, x) | ("Lambda_call", f, x) | ("Source_apply", f, x):
            return ("app", decode(f), decode(x))
        case ("Lambda_cond", g, l, r) | ("Source_branch", r, l, g):
            return ("if", decode(g), decode(l), decode(r))
    raise ValueError(t)


def free(e):
    if e[0] == "var":
        return [e[1]]
    if e[0] == "lit":
        return []
    if e[0] == "abs":
        return [i - 1 for i in free(e[2]) if i]
    return [i for child in e[1:] for i in free(child)]


def linear(e):
    if e[0] == "abs":
        return free(e[2]).count(0) == 1 and linear(e[2])
    if e[0] == "app":
        return linear(e[1]) and linear(e[2])
    return True


def infer(e, ctx=()):
    match e:
        case ("lit", _):
            return "base"
        case ("var", i) if 0 <= i < len(ctx):
            return ctx[i]
        case ("abs", a, b):
            out = infer(b, (a, *ctx))
            if out is not None:
                return ("arr", a, out)
        case ("app", f, x):
            fun = infer(f, ctx)
            if isinstance(fun, tuple) and infer(x, ctx) == fun[1]:
                return fun[2]
        case ("if", g, l, r):
            out = infer(l, ctx)
            if infer(g, ctx) == "base" and out == infer(r, ctx):
                return out
    return None


def derivations(e, ctx):
    match e:
        case ("lit", _):
            yield "base"
        case ("var", i) if 0 <= i < len(ctx):
            yield ctx[i]
        case ("abs", a, b):
            for result in derivations(b, (a, *ctx)):
                yield ("arr", a, result)
        case ("app", f, x):
            for ty in derivations(f, ctx):
                if ty[0] == "arr" and ty[1] in derivations(x, ctx):
                    yield ty[2]
        case ("if", g, l, r):
            if "base" in derivations(g, ctx):
                yield from set(derivations(l, ctx)).intersection(derivations(r, ctx))


def substitute(e, arg, index=0):
    # None requests a shift of the free indices.
    match e:
        case ("lit", _):
            return e
        case ("var", i):
            if i < index:
                return e
            if arg is None:
                return ("var", i + 1)
            return arg if i == index else ("var", i - 1)
        case ("abs", a, b):
            return ("abs", a, substitute(b, substitute(arg, None) if arg else None, index + 1))
        case _:
            return (e[0], *(substitute(x, arg, index) for x in e[1:]))


def value(e):
    return e[0] in ("lit", "abs")


def step(e):
    match e:
        case ("if", ("lit", b), l, r):
            return l if b else r
        case ("if", g, l, r):
            guard = step(g)
            return ("if", guard, l, r) if guard else None
        case ("app", f, x):
            if not value(f):
                fun = step(f)
                return ("app", fun, x) if fun else None
            if not value(x):
                arg = step(x)
                return ("app", f, arg) if arg else None
            if f[0] == "abs":
                return substitute(f[2], x)
    return None


def law(t, name, c=None, arg=None):
    e = decode(t)
    ctx = context(c)
    if name == "scoped":
        return not free(e)
    if name == "expansion":
        target = step(e)
        if target is None or infer(target) is None:
            raise ValueError("invalid expansion premise")
        return infer(e) == infer(target)
    if name == "substitute":
        replacement = decode(arg)
        a = infer(replacement, ctx)
        ty = infer(e, (a, *ctx))
        return a is not None and ty is not None and infer(substitute(e, replacement), ctx) == ty
    ty = infer(e, () if name == "weakening" else ctx)
    if ty is None:
        return False
    if name == "typed":
        return ty in derivations(e, ctx)
    if name == "linear":
        return linear(e) and not free(e)
    if name == "weakening":
        return infer(e, ctx) == ty
    if name == "unique":
        return set(derivations(e, ctx)) == {ty}
    if name == "progress":
        return value(e) or step(e) is not None
    if name == "preservation":
        return value(e) or infer(step(e)) == ty
    if name == "soundness":
        while not value(e):
            e = step(e)
            if e is None or infer(e) != ty:
                return False
        return True
    raise ValueError(name)
