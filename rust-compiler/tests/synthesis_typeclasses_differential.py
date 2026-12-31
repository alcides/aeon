"""Actual source type universe, kind-aware matching and checked evidence."""

from aeon.compilation.session import CompilationSession
from aeon.core import types as Y
from aeon.core.multiplicity import M1
from aeon.synthesis.typeclasses import DictionaryResolver, match_types, type_universe
from aeon.verification.constructor_registry import register_constructors
from aeon.utils.name import fresh_counter
from aeon.utils.location import FileLocation
from ast_differential import encode, decode
from core_typing_differential import ctx, n, v, ab, ref, lit, app, vr, ctor_entry, type_entry, var_entry

KINDS = ("synthesis_type_universe", "synthesis_type_match", "synthesis_dictionary_resolve")
I, B, F, S = Y.t_int, Y.t_bool, Y.t_float, Y.t_string
BASE, STAR = Y.Kind.BASE, Y.Kind.STAR
ARROW = Y.ArrowKind(BASE, BASE)
a, b, f, x = n("a", 100), n("b", 101), n("f", 102), n("x", 103)
A, C, H = Y.TypeVar(a), n("C", 110), n("H", 111)
D, E, PAIR, LIST = n("D", 112), n("Eq", 113), n("Pair", 114), n("Seq", 115)


def tc(name, *args):
    return Y.TypeConstructor(name, list(args))


def cls(name, args, kinds=()):
    entry = ctor_entry(name, args, kinds)
    entry["data"]["is_typeclass"] = True
    return entry


def forall(name, ty, kind=BASE):
    return Y.TypePolymorphism(name, kind, ty)


def req(kind, entries, **kw):
    return {"op": "verification_driver", "request": {"kind": kind, "entries": list(entries), **kw}}


def universe(entries, goal):
    return req(KINDS[0], entries, goal=encode("type", goal))


def match(entries, pattern, actual, params=(), bindings=()):
    return req(
        KINDS[1],
        entries,
        pattern=encode("type", pattern),
        actual=encode("type", actual),
        parameters=[[encode("name", name), encode("kind", kind)] for name, kind in params],
        bindings=[[encode("name", name), encode("type", ty)] for name, ty in bindings],
    )


def resolve(entries, goal, goals, given=(), exclude=(), expired=False, registry=None):
    return req(
        KINDS[2],
        entries,
        goal=encode("type", goal),
        goals=[encode("type", ty) for ty in goals],
        given=encode("names", given),
        exclude=encode("names", exclude),
        expired=expired,
        registry=registry
        or {"groups": {}, "parameter_counts": {}, "fields": {}, "measures": {}, "structural_measures": {}},
    )


def corpus():
    constructors = [
        ctor_entry(PAIR, [a, b]),
        ctor_entry(LIST, [a]),
        cls(C, [a]),
        cls(D, [a]),
        cls(E, [a]),
        cls(H, [f], [ARROW]),
    ]
    scope = constructors + [type_entry(a, BASE), type_entry(f, ARROW), type_entry(b, STAR)]

    def pair(i, j):
        return tc(PAIR, i, j)

    def seq(i):
        return tc(LIST, i)

    def dict_c(i):
        return tc(C, i)

    def dict_d(i):
        return tc(D, i)

    def dict_eq(i):
        return tc(E, i)

    hf = tc(H, tc(LIST))
    real_ref = ref(I, app(">", vr("v", 133), lit(0)))
    fun = Y.AbstractionType(x, real_ref, B, multiplicity=M1)
    invalid = ab(v("missing", 999), B, x)
    outer_poly = forall(n("bound", 800), ab(v("bound", 800), seq(S), x))
    loc_fun = Y.AbstractionType(x, I, B, loc=FileLocation("fixture.ae", (1, 2), (1, 10)), multiplicity=M1)
    mixed = scope + [
        var_entry(n("pairs", 201), pair(seq(I), B)),
        var_entry(n("fun", 202), fun),
        var_entry(n("invalid", 203), invalid),
        var_entry(n("poly", 204), outer_poly),
        var_entry(n("same", 205), S),
        var_entry(n("same", 206), F),
        var_entry(n("fcopy", 207), loc_fun),
        var_entry(n("logical", 208), seq(F), "uninterpreted"),
    ]
    for entries in ([], scope, mixed):
        for goal in (I, pair(I, B), seq(real_ref), tc(f, I), tc(H, tc(PAIR, I)), invalid, fun, outer_poly, tc(C, B, F)):
            yield universe(entries, goal)
    for pattern, actual, params in [
        (A, I, [(a, BASE)]),
        (A, fun, [(a, BASE)]),
        (A, fun, [(a, STAR)]),
        (A, invalid, [(a, STAR)]),
        (A, Y.TypeVar(b), [(a, BASE)]),
        (A, tc(LIST), [(a, STAR)]),
        (A, real_ref, [(a, BASE)]),
        (pair(A, A), pair(I, I), [(a, BASE)]),
        (pair(A, A), pair(I, B), [(a, BASE)]),
        (tc(f, A), pair(I, B), [(f, ARROW), (a, BASE)]),
        (tc(f, A), seq(I), [(f, ARROW), (a, BASE)]),
        (tc(f, A), I, [(f, ARROW), (a, BASE)]),
        (tc(f), tc(PAIR, I), [(f, ARROW)]),
        (tc(f), tc(PAIR), [(f, ARROW)]),
        (tc(f, A), pair(B, I), [(f, BASE), (a, BASE)]),
        (tc(f, A), tc(f, I), [(a, BASE)]),
        (A, I, []),
        (A, A, []),
        (ab(A, A, x), ab(B, B, n("y", 300)), [(a, BASE)]),
        (ab(A, A, x), ab(B, I, n("y", 300)), [(a, BASE)]),
        (pair(A, B), seq(B), [(a, BASE)]),
        (pair(A, I), pair(B, F), [(a, BASE)]),
        (pair(A, A), pair(real_ref, I), [(a, BASE)]),
        (tc(f, A), tc(LIST, invalid), [(f, ARROW), (a, STAR)]),
    ]:
        yield match(scope, pattern, actual, params)
    yield match(scope, A, I, [(a, BASE)], [(a, B)])
    yield match(scope, A, real_ref, [(a, BASE)], [(a, I)])

    global_c, newer_c, local_d = n("global_c", 301), n("newer_c", 302), n("given_d", 303)
    project, recurse, provider, extra = n("project", 304), n("recurse", 305), n("provider", 306), n("extra", 307)
    ctor = n("C_make", 308)
    reg = {
        "groups": {"C": [ctor.name]},
        "parameter_counts": {"C": 1},
        "fields": {},
        "measures": {},
        "structural_measures": {},
    }
    globals_ = [var_entry(global_c, dict_c(I)), var_entry(newer_c, dict_c(I))]
    projector = var_entry(project, forall(a, ab(dict_d(A), dict_c(A), x)))
    recursive = var_entry(recurse, forall(a, ab(dict_c(A), dict_c(seq(A)), x)))
    # An unbound parameter is enumerated from the finite universe, and
    # evidence must exist for the chosen instance before admission.
    extra_parameter = var_entry(extra, forall(a, forall(b, ab(dict_d(Y.TypeVar(b)), dict_c(A), x))))
    plain_provider = var_entry(provider, forall(a, dict_eq(A)))
    local = [var_entry(local_d, dict_d(I))]
    requests = [dict_c(I), dict_c(B), dict_c(seq(I)), dict_c(seq(seq(I))), dict_d(I), dict_eq(B), hf, I, dict_c(I)]
    for entries, given, exclude in [
        (constructors, (), ()),
        (constructors + globals_, (), ()),
        (constructors + globals_, (), (newer_c,)),
        (constructors + globals_, (global_c,), ()),
        (constructors + globals_ + [projector] + local, (), ()),
        (constructors + globals_ + [projector] + local, (local_d,), ()),
        (constructors + globals_ + [recursive], (), ()),
        (constructors + [recursive], (), ()),
        (constructors + [extra_parameter] + local, (), ()),
        (constructors + [plain_provider], (), ()),
        (constructors + [plain_provider], (local_d,), ()),
        (constructors + [var_entry(ctor, dict_c(I))], (), ()),
        (constructors + [var_entry(ctor, forall(a, dict_c(A)))], (), ()),
        (constructors + [var_entry(provider, ab(I, dict_c(I), x))], (), ()),
        (constructors + [var_entry(provider, forall(a, ab(dict_c(seq(A)), dict_c(A), x)))], (), ()),
        (constructors + [var_entry(provider, forall(a, ab(dict_c(A), dict_c(A), x)))], (), ()),
        (constructors + globals_ + [var_entry(n("newer_c", 400), B)], (), ()),
        (constructors + globals_ + [var_entry(n("newer_c", 400), dict_c(B))], (), ()),
        (constructors + [var_entry(provider, forall(f, tc(H, tc(f)), ARROW))], (), ()),
    ]:
        yield resolve(entries, dict_c(I), requests, given, exclude, registry=reg)
    yield resolve(constructors + globals_, dict_c(I), requests, expired=True, registry=reg)
    # The erased head is insufficient to admit a refined dictionary.
    for ty in (
        ref(dict_c(I), lit(True)),
        ref(dict_c(I), lit(False)),
        ref(dict_c(I), app("==", vr("v", 133), vr("v", 133))),
    ):
        yield resolve(constructors + globals_, dict_c(I), [ty, dict_c(I), ty], registry=reg)
    # Class identity is the actual bound declaration (same spelling, distinct ID).
    other = n("C", 411)
    yield resolve(
        constructors + [ctor_entry(other, [a]), var_entry(global_c, tc(other, I))],
        dict_c(I),
        [tc(other, I), dict_c(I)],
        registry=reg,
    )
    # No provider may bypass exclusion even when all other inputs are dictionaries.
    yield resolve(constructors + globals_ + [recursive], dict_c(I), requests, exclude=(recurse,), registry=reg)
    # Provider order is lexical declaration order, distinct from reverse values.
    yield resolve(constructors + [projector, extra_parameter] + local, dict_c(I), requests, registry=reg)
    yield resolve(constructors + [extra_parameter, projector] + local, dict_c(I), requests, registry=reg)


def oracle(query):
    r = query["request"]
    old = fresh_counter.counter
    try:
        with CompilationSession().activate():
            fresh_counter.counter = 0
            return _oracle(r)
    finally:
        fresh_counter.counter = old


def _oracle(r):
    context = ctx(r["entries"])
    if r["kind"] == KINDS[0]:
        return {"types": [encode("type", ty) for ty in type_universe(context, decode("type", r["goal"]))]}
    if r["kind"] == KINDS[1]:
        params = {decode("name", k): decode("kind", v) for k, v in r["parameters"]}
        bindings = {decode("name", k): decode("type", v) for k, v in r["bindings"]}
        matched = match_types(context, decode("type", r["pattern"]), decode("type", r["actual"]), params, bindings)
        return {
            "matched": matched,
            "bindings": [[encode("name", name), encode("type", ty)] for name, ty in bindings.items()],
        }
    reg = r["registry"]
    for name, cs in reg["groups"].items():
        register_constructors(name, cs, reg["parameter_counts"].get(name, 0), reg["fields"])
    resolver = DictionaryResolver(
        context,
        type_universe(context, decode("type", r["goal"])),
        deadline=0 if r["expired"] else float("inf"),
        given=frozenset(decode("names", r["given"])),
        exclude=frozenset(decode("names", r["exclude"])),
    )
    terms = [resolver.resolve(decode("type", t)) for t in r["goals"]]
    return {"terms": [None if t is None else encode("term", t) for t in terms], "fresh": str(fresh_counter.counter)}
