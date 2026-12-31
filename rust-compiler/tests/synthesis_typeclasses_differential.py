"""Actual source type universe, kind-aware matching and checked evidence."""

from aeon.compilation.session import CompilationSession
from aeon.core import types as Y, terms as T
from aeon.core.multiplicity import M1
from aeon.synthesis.typeclasses import DictionaryResolver, match_types, type_universe, prepare_typeclass_components
from aeon.verification.constructor_registry import register_constructors
from aeon.utils.name import fresh_counter
from aeon.utils.location import FileLocation
from ast_differential import encode, decode
from core_typing_differential import ctx, n, v, ab, ref, lit, app, vr, ctor_entry, type_entry, var_entry

KINDS = (
    "synthesis_type_universe",
    "synthesis_type_match",
    "synthesis_dictionary_resolve",
    "synthesis_typeclass_prepare",
    "synthesis_scope",
)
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


def prepare(entries, goal, exclude=(), owner=None, expired=False, registry=None):
    return req(
        KINDS[3],
        entries,
        goal=encode("type", goal),
        exclude=encode("names", exclude),
        owner=encode("name", owner) if owner is not None else None,
        expired=expired,
        registry=registry
        or {"groups": {}, "parameter_counts": {}, "fields": {}, "measures": {}, "structural_measures": {}},
    )


def prepare_corpus():
    cty, dty = tc(C, A), tc(D, A)
    dict_arg, second, method, owner, global_dict, local_dict, arg = (
        n("evidence", 401),
        n("second", 402),
        n("methodÜ", 403),
        n("owner", 404),
        n("global", 405),
        n("local", 406),
        n("x", 407),
    )
    concrete = [cls(C, [a]), cls(D, [a]), ctor_entry(LIST, [a]), cls(H, [f], [ARROW]), ctor_entry(PAIR, [a, b])]
    owner_entry = var_entry(owner, ab(I, I, x))
    global_entry = var_entry(global_dict, tc(C, I))
    local_entry = var_entry(local_dict, tc(C, I))
    method_entry = var_entry(method, forall(a, ab(cty, ab(A, A, x), dict_arg)))
    simple = concrete + [global_entry, method_entry, owner_entry, var_entry(arg, I)]
    for es in (
        [],
        [ctor_entry(C, [a]), method_entry],
        concrete + [method_entry, owner_entry],
        simple,
        simple + [local_entry],
    ):
        for goal in (I, B):
            yield prepare(es, goal, exclude=(owner,))
    yield prepare(simple, I, exclude=(owner,), expired=True)
    yield prepare(simple, I, exclude=(owner, method))
    yield prepare(simple + [local_entry], I, exclude=(owner,), owner=global_dict)
    yield prepare(simple + [local_entry], I, exclude=(owner, local_dict))
    yield prepare(simple + [local_entry], I, exclude=(owner, local_dict), owner=owner)
    yield prepare(simple + [var_entry(n("x", 408), I)], I, exclude=(owner,))
    # Multiple arguments, source refinement-check rejects the wrong existing value.
    refined = ref(I, app(">", vr("v", 133), lit(0)))
    method2 = var_entry(n("refined", 410), ab(tc(C, I), ab(refined, ab(I, B, second), arg), dict_arg))
    yield prepare(
        concrete + [global_entry, method2, var_entry(arg, I), var_entry(second, refined), owner_entry],
        B,
        exclude=(owner,),
    )
    # Several dictionaries, superclass projection, nested prerequisite, and all-dictionary providers.
    project = var_entry(n("project", 411), forall(a, ab(dty, cty, dict_arg)))
    combined = var_entry(n("multi", 412), forall(a, ab(cty, ab(dty, ab(A, A, x), second), dict_arg)))
    given_d = var_entry(n("given_d", 413), tc(D, I))
    recurse = var_entry(n("recurse", 414), forall(a, ab(cty, tc(C, tc(LIST, A)), dict_arg)))
    for es in (
        simple + [project, given_d, combined],
        simple + [project, combined],
        simple + [recurse, var_entry(n("seq", 415), tc(LIST, I))],
    ):
        yield prepare(es, I, exclude=(owner,))
        yield prepare(es, tc(LIST, I), exclude=(owner,))
    # Unrelated polymorphic arguments are enumerated only after the
    # now-kind-correct dictionary constraint succeeds.
    poly = var_entry(n("poly", 416), forall(a, forall(b, ab(cty, ab(Y.TypeVar(b), A, x), dict_arg))))
    yield prepare(simple + [poly, var_entry(n("bool", 417), B)], I, exclude=(owner,))
    yield prepare(concrete + [poly], I)
    # Higher-kinded scoped class and partial constructor instantiation.
    higher = var_entry(n("higher", 418), forall(f, forall(a, ab(tc(H, tc(f)), ab(A, tc(f, A), x), dict_arg)), ARROW))
    for ctor in (tc(LIST), tc(PAIR, I)):
        yield prepare(
            concrete + [higher, var_entry(n("higher_given", 419), tc(H, ctor)), var_entry(arg, I)],
            tc(ctor.name, *ctor.args, I),
        )
    # No raw constructor can manufacture evidence.
    registry = {
        "groups": {"C": ["C_make"]},
        "parameter_counts": {"C": 1},
        "fields": {},
        "measures": {},
        "structural_measures": {},
    }
    yield prepare(
        concrete + [method_entry, var_entry(n("C_make", 420), tc(C, I)), var_entry(arg, I)], I, registry=registry
    )
    # Non-class datatype, absent owner, same-spelling distinct binder ID.
    yield prepare(
        concrete + [method_entry, global_entry, var_entry(n("owner", 450), B), var_entry(arg, I)], I, owner=owner
    )
    yield prepare(concrete + [method_entry, global_entry, var_entry(n("global", 451), B), var_entry(arg, I)], I)


def scope_corpus():
    from aeon.synthesis.decorators import Goal, Example
    from decorator_differential import metadata_wire

    hidden, size, cluster, other = (n("hidden", 501), n("size", 502), n("cluster", 503), n("other", 504))
    names = [hidden, size, cluster, other, n("á", 505), n("a", 506), n("Ω", 507)]
    excluded = [n(text, 600 + j) for j, text in enumerate(("native", "native_import", "print", "$", "__index__"))]
    reflected = {
        "name": encode("name", hidden),
        "data": {
            "category": "reflected",
            "ty": encode("type", ab(I, I, x)),
            "params": [encode("name", x)],
            "body": encode("liquid", vr("x", 103)),
        },
    }
    categories = [
        var_entry(hidden, I),
        var_entry(hidden, B, "uninterpreted"),
        reflected,
        type_entry(n("hidden", 509), BASE),
        var_entry(n("hidden", 510), I, "refinement"),
        ctor_entry(n("hidden", 511)),
        var_entry(size, I),
        var_entry(cluster, B),
    ]
    all_values = [var_entry(name, I) for name in names + excluded]
    all_categories = (
        all_values
        + categories
        + [var_entry(name, I, "uninterpreted") for name in excluded]
        + [var_entry(n(name.name, 800 + j), B, "refinement") for j, name in enumerate(excluded)]
        + [type_entry(n("native", 820), BASE), ctor_entry(n("print", 821))]
    )
    empty = {}
    meta = {
        other: {
            "goals": [Goal(True, 1, hidden, "expression"), Goal(True, 1, size, "size")],
            "examples": [Example(other, "test")],
            "cluster": cluster,
        }
    }
    multi = {
        size: {
            "goals": [
                Goal(True, 1, nm, kind)
                for nm, kind in zip(
                    names, ("expression", "size", "cputime", "energy", "property", "example", "require"), strict=True
                )
            ]
        },
        hidden: {
            "examples": [Example(n("absent", 999), "absent"), Example(n("native", 999), "intrinsic")],
            "cluster": n("print", 9999),
        },
    }
    for entries, metadata in (
        ([], empty),
        (all_categories, empty),
        (all_categories, meta),
        (all_categories, multi),
        (categories, meta),
        (all_values, multi),
        (all_values, {other: {"goals": [Goal(True, 1, size, "size")]}}),
        ([type_entry(hidden, BASE), ctor_entry(hidden), var_entry(hidden, I, "refinement")], meta),
        ([var_entry(hidden, I), var_entry(n("hidden", 522), B)], meta),
        ([var_entry(n("native", 650), I), var_entry(n("native", 651), B, "refinement")], multi),
    ):
        for mode in ("shadow", "excluded", "both"):
            yield req(KINDS[4], entries, metadata=metadata_wire(metadata), mode=mode)


def scope_oracle(r, context):
    from aeon.typechecking import context as C
    from aeon.synthesis.decorators import Goal, Example
    from aeon.synthesis.scope import shadow_fitness_helpers, without_excluded_names, fitness_relevant_names

    metadata = {}
    for name, data in r["metadata"]["functions"]:
        md = {}
        if "goals" in data:
            md["goals"] = [
                Goal(g["minimize"], int(g["length"]), decode("name", g["function"]), g["kind"]) for g in data["goals"]
            ]
        if "examples" in data:
            md["examples"] = [Example(decode("name", e["function"]), e["text"]) for e in data["examples"]]
        if "cluster" in data:
            md["cluster"] = decode("name", data["cluster"])
        metadata[decode("name", name)] = md

    def wire(ctx):
        out = []
        for entry in ctx.entries:
            if isinstance(entry, C.TypeBinder):
                out.append(type_entry(entry.type_name, entry.type_kind))
            elif isinstance(entry, C.TypeConstructorBinder):
                value = ctor_entry(entry.name, entry.args, entry.arg_kinds, entry.rforalls)
                value["data"]["linear"] = entry.linear
                value["data"]["is_typeclass"] = entry.is_typeclass
                out.append(value)
            elif isinstance(entry, C.ReflectedBinder):
                out.append(
                    {
                        "name": encode("name", entry.name),
                        "data": {
                            "category": "reflected",
                            "ty": encode("type", entry.type),
                            "params": encode("names", entry.params),
                            "body": encode("liquid", entry.body),
                        },
                    }
                )
            else:
                category = {
                    C.VariableBinder: "variable",
                    C.UninterpretedBinder: "uninterpreted",
                    C.RefinementBinder: "refinement",
                }[type(entry)]
                out.append(var_entry(entry.name, entry.type, category))
        return out

    original = wire(context)
    prepared = context
    if r["mode"] in ("shadow", "both"):
        prepared = shadow_fitness_helpers(prepared, metadata)
    if r["mode"] in ("excluded", "both"):
        prepared = without_excluded_names(prepared)
    assert wire(context) == original
    return {
        "hidden": sorted(fitness_relevant_names(metadata)),
        "original": original,
        "prepared": wire(prepared),
        "concrete": [[encode("name", n), encode("type", t)] for n, t in prepared.concrete_vars()],
        "vars": [[encode("name", n), encode("type", t)] for n, t in prepared.vars()],
    }


def corpus():
    yield from scope_corpus()
    yield from prepare_corpus()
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
    if r["kind"] == KINDS[4]:
        return scope_oracle(r, context)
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
    if r["kind"] == KINDS[3]:
        prepared = prepare_typeclass_components(
            context,
            decode("type", r["goal"]),
            exclude=frozenset(decode("names", r["exclude"])),
            owner=decode("name", r["owner"]) if r["owner"] is not None else None,
            deadline=0 if r["expired"] else float("inf"),
        )
        definitions = []
        expanded = []
        simplified = []
        from aeon.optimization.normal_form import simplify_boolean_conditionals

        for name, term in prepared.definitions.items():
            definitions.append(
                [encode("name", name), encode("type", prepared.context.type_of(name)), encode("term", term)]
            )
            variable, hole = T.Var(name), T.Hole(name)
            for candidate in (variable, hole, T.Application(variable, hole), T.Abstraction(name, variable)):
                expanded.append(encode("term", prepared.expand(candidate)))
            identity = T.If(variable, T.Literal(True, B), T.Literal(False, B))
            reversed_cond = T.If(variable, T.Literal(False, B), T.Literal(True, B))
            refinement = T.RefinementApplication(identity, identity)
            for candidate in (identity, reversed_cond, refinement):
                simplified.append(encode("term", simplify_boolean_conditionals(prepared.expand(candidate))))
        return {
            "definitions": definitions,
            "vars": [[encode("name", n), encode("type", ty)] for n, ty in prepared.context.concrete_vars()],
            "expanded": expanded,
            "simplified": simplified,
            "fresh": str(fresh_counter.counter),
        }
    resolver = DictionaryResolver(
        context,
        type_universe(context, decode("type", r["goal"])),
        deadline=0 if r["expired"] else float("inf"),
        given=frozenset(decode("names", r["given"])),
        exclude=frozenset(decode("names", r["exclude"])),
    )
    terms = [resolver.resolve(decode("type", t)) for t in r["goals"]]
    return {"terms": [None if t is None else encode("term", t) for t in terms], "fresh": str(fresh_counter.counter)}
