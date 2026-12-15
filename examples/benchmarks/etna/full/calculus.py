"""De Bruijn STLC and System F<: reference operations for Aeon's PBT inputs.

A plan is syntax with choices for binder references. Elaboration produces a
closed typed term even when an application chooses an incompatible operand.
The preservation checks infer the type again, independently of elaboration.
"""

BOOL = ("bool",)
TOP = ("top",)


def shift_type(t, cut=0):
    match t:
        case ("tv", n):
            return ("tv", n + int(n >= cut))
        case (tag, a, b):
            return (tag, shift_type(a, cut), shift_type(b, cut + (tag == "all")))
        case _:
            return t


def instantiate(t, arg, index=0):
    match t:
        case ("tv", i):
            return arg if i == index else ("tv", i - int(i > index))
        case ("all", a, b):
            return ("all", instantiate(a, arg, index), instantiate(b, shift_type(arg), index + 1))
        case ("arr", a, b):
            return ("arr", instantiate(a, arg, index), instantiate(b, arg, index))
        case _:
            return t


def map_types(e, transform, cut=0):
    match e:
        case ("app", f, a):
            return ("app", map_types(f, transform, cut), map_types(a, transform, cut))
        case ("tapp", f, a):
            return ("tapp", map_types(f, transform, cut), transform(a, cut))
        case (tag, t, body):
            return (tag, transform(t, cut), map_types(body, transform, cut + (tag == "tabs")))
        case _:
            return e


def shift(e, cut=0):
    match e:
        case ("var", i):
            return ("var", i + int(i >= cut))
        case ("app", f, a):
            return ("app", shift(f, cut), shift(a, cut))
        case ("tapp", f, a):
            return ("tapp", shift(f, cut), a)
        case (tag, t, body):
            return (tag, t, shift(body, cut + (tag == "abs")))
        case _:
            return e


def substitute(e, arg, index=0):
    match e:
        case ("var", i):
            return arg if i == index else ("var", i - int(i > index))
        case ("app", f, a):
            return ("app", substitute(f, arg, index), substitute(a, arg, index))
        case ("abs", t, body):
            return ("abs", t, substitute(body, shift(arg), index + 1))
        case ("tabs", t, body):
            return ("tabs", t, substitute(body, map_types(arg, shift_type), index))
        case ("tapp", f, a):
            return ("tapp", substitute(f, arg, index), a)
        case _:
            return e


def parallel(e):
    match e:
        case ("app", f, a):
            arg = parallel(a)
            if f[0] == "abs":
                return substitute(parallel(f[2]), arg)
            return ("app", parallel(f), arg)
        case ("tapp", f, a):
            if f[0] == "tabs":

                def replace(t, cut):
                    arg = a
                    for _ in range(cut):
                        arg = shift_type(arg)
                    return instantiate(t, arg, cut)

                return map_types(parallel(f[2]), replace)
            return ("tapp", parallel(f), a)
        case (tag, t, body):
            return (tag, t, parallel(body))
        case _:
            return e


def extend(bounds, bound):
    return tuple(map(shift_type, (bound, *bounds)))


def promote(t, bounds):
    while t[0] == "tv":
        t = bounds[t[1]]
    return t


def subtype(a, b, bounds):
    if b == TOP or a == b:
        return True
    if a[0] == "tv":
        return subtype(bounds[a[1]], b, bounds)
    if a[0] != b[0] or a[0] not in ("arr", "all"):
        return False
    inner = extend(bounds, b[1]) if b[0] == "all" else bounds
    return subtype(b[1], a[1], bounds) and subtype(a[2], b[2], inner)


def check_type(t, bounds):
    if t[0] == "tv":
        if not 0 <= t[1] < len(bounds):
            raise ValueError("unbound type variable")
    elif t[0] in ("arr", "all"):
        check_type(t[1], bounds)
        check_type(t[2], extend(bounds, t[1]) if t[0] == "all" else bounds)


def infer(e, env=(), bounds=()):
    match e:
        case ("lit", _):
            return BOOL
        case ("var", i) if 0 <= i < len(env):
            return env[i]
        case ("abs", t, body):
            check_type(t, bounds)
            return ("arr", t, infer(body, (t, *env), bounds))
        case ("tabs", t, body):
            check_type(t, bounds)
            return ("all", t, infer(body, tuple(map(shift_type, env)), extend(bounds, t)))
        case ("app", f, a):
            ty = promote(infer(f, env, bounds), bounds)
            if ty[0] == "arr" and subtype(infer(a, env, bounds), ty[1], bounds):
                return ty[2]
        case ("tapp", f, a):
            check_type(a, bounds)
            ty = promote(infer(f, env, bounds), bounds)
            if ty[0] == "all" and subtype(a, ty[1], bounds):
                return instantiate(ty[2], a)
    raise ValueError("invalid application or unbound variable")


def elaborate(plan, poly, env=(), bounds=()):
    """Interpret the full term grammar. Preserve already well-typed syntax."""

    def typ(p, scope):
        tag, *args = p
        if tag == "Ty_arrow":
            return ("arr", typ(args[0], scope), typ(args[1], scope))
        if tag == "Ty_forallTy":
            return ("all", typ(args[0], scope), typ(args[1], scope + 1))
        if tag == "Ty_parameter" and scope:
            return ("tv", args[0] % scope)
        return TOP if poly else BOOL

    def child(p):
        return elaborate(p, poly, env, bounds)

    tag, *args = plan
    if tag == "Plan_literal":
        return ("lit", args[0])
    if tag == "Plan_reference":
        if env:
            return ("var", args[0] % len(env))
        return ("abs", TOP if poly else BOOL, ("var", 0))
    if tag == "Plan_lambdaTerm":
        t = typ(args[0], len(bounds))
        return ("abs", t, elaborate(args[1], poly, (t, *env), bounds))
    if tag == "Plan_typeLambda":
        t = typ(args[0], len(bounds))
        return ("tabs", t, elaborate(args[1], poly, tuple(map(shift_type, env)), extend(bounds, t)))
    f = child(args[0])
    ty = promote(infer(f, env, bounds), bounds)
    if tag == "Plan_typeApply":
        t = typ(args[1], len(bounds))
        if ty[0] != "all" or not subtype(t, ty[1], bounds):
            f = ("tabs", TOP, map_types(f, shift_type))
        return ("tapp", f, t)
    if tag != "Plan_apply":
        raise ValueError(tag)
    a = child(args[1])
    domain = infer(a, env, bounds)
    if ty[0] != "arr" or not subtype(domain, ty[1], bounds):
        f = ("abs", domain, shift(f))
    return ("app", f, a)


def preserve(plan, poly, steps):
    term = elaborate(plan, poly)
    original = infer(term)
    for _ in range(steps):
        reduced = parallel(term)
        if reduced == term:
            break
        term = reduced
    result = infer(term)
    return subtype(result, original, ()) if poly else result == original
