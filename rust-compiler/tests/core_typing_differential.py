"""Independent core typing-context, primitive, sort and WF characterizations.

Compare all returned type fields/freshness, bool outcomes, and error classes.
No proof or term checking occurs. Context maps are compared unordered, and
known type entries as a multiset (source uses an unordered needed set).
"""

import itertools
import json
import random

from aeon.core import types as Y, liquid as L, terms as T, instantiation as I
from aeon.typechecking import context as C, liquid as Q, typeinfer as P
from aeon.typechecking.well_formed import wellformed
from aeon.utils.name import Name, fresh_counter
from ast_differential import encode, decode, encode_literal
import lowering_differential


def value(f):
    try:
        return {"value": f()}
    except (AssertionError, ValueError, Q.LiquidTypeCheckException, IndexError, KeyError) as e:
        return {"error": type(e).__name__}


def n(s, ident=0):
    return Name(s, ident)


def t(s, *args, ident=0, refinements=None):
    return Y.TypeConstructor(n(s, ident), list(args), refinements=refinements or [])


def v(s, ident=0):
    return Y.TypeVar(n(s, ident))


def ref(ty, p, name=None):
    return Y.RefinedType(name or n("v", 133), ty, p)


def ab(a, r, name=None):
    return Y.AbstractionType(name or n("arg", 217), a, r)


def vr(s, ident=0):
    return L.LiquidVar(n(s, ident))


def app(s, *args, ident=0):
    return L.LiquidApp(n(s, ident), list(args))


def lit(x):
    return {
        type(None): lambda x: L.LiquidLiteralUnit(),
        int: L.LiquidLiteralInt,
        float: L.LiquidLiteralFloat,
        bool: L.LiquidLiteralBool,
        str: L.LiquidLiteralString,
    }[type(x)](x)


def var_entry(name, ty, category="variable"):
    return {"name": encode("name", name), "data": {"category": category, "ty": encode("type", ty)}}


def ctor_entry(name, args=(), kinds=(), rforalls=()):
    return {
        "name": encode("name", name),
        "data": {
            "category": "constructor",
            "args": encode("names", args),
            "arg_kinds": [encode("kind", k) for k in kinds],
            "rforalls": [[encode("name", n), encode("type", t)] for n, t in rforalls],
        },
    }


def type_entry(name, kind):
    return {"name": encode("name", name), "data": {"category": "type_variable", "kind": encode("kind", kind)}}


def ctx(entries):
    out = []
    for e in entries:
        name = decode("name", e["name"])
        data = e["data"]
        category = data["category"]
        if category == "constructor":
            out.append(
                C.TypeConstructorBinder(
                    name,
                    decode("names", data["args"]),
                    rforalls=[(decode("name", n), decode("type", t)) for n, t in data["rforalls"]],
                    linear=data.get("linear", False),
                    arg_kinds=tuple(decode("kind", k) for k in data["arg_kinds"]),
                    is_typeclass=data.get("is_typeclass", False),
                )
            )
        elif category == "type_variable":
            out.append(C.TypeBinder(name, decode("kind", data["kind"])))
        elif category == "reflected":
            out.append(
                C.ReflectedBinder(
                    name,
                    decode("type", data["ty"]),
                    tuple(decode("names", data["params"])),
                    decode("liquid", data["body"]),
                )
            )
        else:
            out.append(
                {
                    "variable": C.VariableBinder,
                    "uninterpreted": C.UninterpretedBinder,
                    "refinement": C.RefinementBinder,
                }[category](name, decode("type", data["ty"]))
            )
    return C.TypingContext(out)


def sort_json(items):
    return sorted(items, key=lambda v: json.dumps(v, ensure_ascii=False, sort_keys=True, separators=(",", ":")))


def lc_wire(lc):
    return {
        "known_types": sort_json([encode("type", t) for t in lc.known_types]),
        "variables": sort_json([[encode("name", n), encode("type", t)] for n, t in lc.variables.items()]),
        "functions": sort_json([[encode("name", n), encode("types", t)] for n, t in lc.functions.items()]),
        "implicit_evidence": sort_json([encode("name", n) for n in lc.implicit_evidence]),
    }


def oracle(r):
    req = r["request"]
    a = req["action"]
    old = fresh_counter.counter
    fresh_counter.counter = 0
    try:
        c = ctx(req.get("entries", []))

        def action():
            match a["kind"]:
                case "literal":
                    l = decode("literal", a["literal"])
                    return encode(
                        "type",
                        P.prim_litunit()
                        if l is None
                        else {bool: P.prim_litbool, int: P.prim_litint, float: P.prim_litfloat, str: P.prim_litstring}[
                            type(l)
                        ](l),
                    )
                case "operator":
                    return encode("type", P.prim_op(decode("name", a["name"])))
                case "substitute":
                    f = I.type_variable_instantiation if a["instantiate"] else I.type_substitution
                    return encode(
                        "type",
                        f(decode("type", a["ty"]), decode("name", a["target"]), decode("type", a["replacement"])),
                    )
                case "info":
                    name = decode("name", a["name"])

                    def nt(xs):
                        return [[encode("name", n), encode("type", t)] for n, t in xs]

                    ty = c.type_of(name)
                    ctor = c.get_type_constructor(name)
                    return {
                        "lookup": encode("type", ty) if ty is not None else None,
                        "vars": nt(c.vars()),
                        "concrete_vars": nt(c.concrete_vars()),
                        "typevars": [[encode("name", n), encode("kind", k)] for n, k in c.typevars()],
                        "uninterpreted": c.has_uninterpreted_fun(name),
                        "constructor": encode("names", ctor) if ctor is not None else None,
                    }
                case "kind":
                    return encode("kind", c.kind_of(decode("type", a["ty"])))
                case "sorts":
                    return encode("types", c.datatype_predicate_sorts(decode("type", a["ty"])))
                case "admissible":
                    result = Q.liquid_admissible(decode("type", a["ty"]))
                    return encode("type", result) if result is not None else None
                case "abstraction":
                    return encode("types", Q.lower_abstraction_type(decode("type", a["ty"])))
                case "lower" | "infer":
                    bound = a.get("bound")
                    bound = None if bound is None else (decode("name", bound[0]), decode("type", bound[1]))
                    if a["kind"] == "infer":
                        return encode("type", Q.typecheck_liquid(c, decode("liquid", a["predicate"]), bound))
                    needed = a.get("needed")
                    return lc_wire(Q.lower_context(c, None if needed is None else set(decode("names", needed)), bound))
                case "check":
                    return Q.check_liquid(
                        Q.lower_context(c), decode("liquid", a["predicate"]), decode("type", a["expected"])
                    )
                case "wf":
                    return wellformed(c, decode("type", a["ty"]), decode("kind", a["expected"]))
                case _:
                    raise Exception(a)

        return {"result": value(action), "fresh": str(fresh_counter.counter)}
    finally:
        fresh_counter.counter = old


def connected(ctx, term):
    records = []
    for e in ctx.entries:
        if isinstance(e, (C.VariableBinder, C.UninterpretedBinder, C.ReflectedBinder, C.RefinementBinder)):
            records.append([encode("name", e.name), value(lambda: wellformed(ctx, e.type))])
    while isinstance(term, T.Rec):
        records.append([encode("name", term.var_name), value(lambda: wellformed(ctx, term.var_type))])
        ctx = ctx.with_var(term.var_name, term.var_type)
        term = term.body
    return {"stage": "wellformed", "declarations": records}


def req(action, entries=(), **kwargs):
    return {"op": "core_typing", "request": {"entries": list(entries), "action": {"kind": action, **kwargs}}}


def corpus():
    B, S = Y.Kind.BASE, Y.Kind.STAR
    A = Y.ArrowKind(B, B)
    integer, real, boolean, string, unit = map(t, ["Int", "Float", "Bool", "String", "Unit"])
    a, b = v("a", 31), v("b", 32)
    va = n("v", 133)
    # Exact selfified signatures and fresh counters, including nonzero divisors.
    for l in [None, False, True, 0, 1, -17, 2**190, -(2**190), 0.0, -0.0, 1.5, float("inf"), "hello", "é😀"]:
        yield req("literal", literal=encode_literal(l))
    for op in [
        "+",
        "-",
        "*",
        "/",
        "%",
        "==",
        "!=",
        ">",
        ">=",
        "<",
        "<=",
        "&&",
        "||",
        "!",
        "-->",
        "Set_sng",
        "Set_cup",
        "Set_cap",
        "Set_dif",
        "Set_mem",
        "Set_sub",
        "nope",
    ]:
        for ident in [0, 83]:
            yield req("operator", name=encode("name", n(op, ident)))
    p = Y.LiquidPredicate([va], app(">", vr("v", 133), lit(0)), False)
    pred_sort = ab(a, boolean)
    vars = [type_entry(n("a", 31), B), type_entry(n("b", 32), S), type_entry(n("f", 33), A)]
    constructors = [
        ctor_entry(n("Box", 10), [n("a", 31)], [B], [(n("p", 22), pred_sort)]),
        ctor_entry(n("Higher", 11), [n("f", 33)], [A]),
    ]
    # Same exact name vs lexical shadowing; reflected/refinement distinctions.
    reflected = var_entry(n("r", 101), ab(integer, integer), "reflected")
    reflected["data"].update(params=encode("names", [n("arg", 217)]), body=encode("liquid", vr("arg", 217)))
    ctxs = [[], vars, constructors, vars + constructors]
    shadow = [
        var_entry(n("x", 1), integer),
        var_entry(n("y", 2), boolean),
        var_entry(n("x", 3), real),
        var_entry(n("x", 3), string),
        var_entry(n("y", 4), ab(real, boolean), "refinement"),
        var_entry(n("z", 5), ab(integer, boolean), "uninterpreted"),
        reflected,
    ]
    for es in [shadow, shadow + [var_entry(n("y", 6), integer)], vars + constructors + shadow]:
        for name in [
            n("x", 1),
            n("x", 3),
            n("y", 2),
            n("y", 4),
            n("z", 5),
            n("r", 101),
            n("Box", 10),
            n("Int"),
            n("unknown"),
        ]:
            yield req("info", es, name=encode("name", name))
    types = [
        integer,
        real,
        boolean,
        string,
        unit,
        Y.Top(),
        a,
        b,
        v("unknown", 999),
        v("f", 33),
        t("Set"),
        t("Set", integer),
        t("Set", integer, real),
        t("Missing"),
        t("Box", ident=10),
        t("Box", integer, ident=10),
        t("Higher", t("Box", ident=10), ident=11),
        t("f", integer, ident=33),
        ab(integer, a),
        Y.TypePolymorphism(n("a", 31), B, ab(a, a)),
        Y.RefinementPolymorphism(n("p", 22), pred_sort, ref(a, app("p", vr("v", 133), ident=22))),
        ref(integer, lit(True)),
        ref(integer, lit(False)),
        ref(a, lit(True)),
        ref(b, lit(True)),
        ref(a, lit(False)),
        ref(integer, lit(7)),
        ref(integer, app(">", vr("v", 133), lit(0))),
        t("Box", integer, ident=10, refinements=[p]),
        t("Box", integer, ident=10, refinements=[Y.LiquidPredicate([], vr("p", 22), False)]),
        Y.ExistentialType([(n("z", 80), integer)], integer),
    ]
    # Context-specific operator signatures are actual source primitive signatures.
    old = fresh_counter.counter
    try:
        fresh_counter.counter = 1000
        ops = [
            var_entry(n(op), P.prim_op(n(op)))
            for op in [
                "+",
                "-",
                "*",
                "/",
                "%",
                "==",
                "!=",
                ">",
                ">=",
                "<",
                "<=",
                "&&",
                "||",
                "!",
                "-->",
                "Set_sng",
                "Set_cup",
                "Set_cap",
                "Set_dif",
                "Set_mem",
                "Set_sub",
            ]
        ]
    finally:
        fresh_counter.counter = old
    for ty in types:
        et = encode("type", ty)
        yield req("admissible", ty=et)
        yield req("abstraction", ty=et)
        for es in ctxs:
            yield req("kind", es, ty=et)
            for k in [B, S, A]:
                yield req("wf", es + ops, ty=et, expected=encode("kind", k))
        if isinstance(ty, Y.TypeConstructor):
            yield req("sorts", vars + constructors, ty=et)
        for replacement in [
            integer,
            b,
            ref(integer, app(">", vr("v", 133), lit(5))),
            t("Box", ident=10),
            ab(integer, integer),
        ]:
            for inst in [False, True]:
                yield req(
                    "substitute",
                    ty=et,
                    target=encode("name", n("a", 31)),
                    replacement=encode("type", replacement),
                    instantiate=inst,
                )
    # Constructor-parameter substitution and Horn-sort rewriting retain actual
    # predicate bodies and locations (refined arguments project to base sorts).
    horn = Y.LiquidHornApplication(n("h", 222), [(vr("v", 133), a)])
    horn_pred = Y.LiquidPredicate([va], horn, True)
    ctor = t("Box", a, ident=10, refinements=[horn_pred])
    bad_pred = Y.LiquidPredicate([va], lit(2), False)
    arity_bad = Y.LiquidPredicate([va, n("w", 134)], lit(True), False)
    for ty in [
        ctor,
        t("a", integer, ident=31),
        t("Box", integer, ident=10, refinements=[bad_pred]),
        t("Box", integer, ident=10, refinements=[arity_bad]),
        t("Box", integer, ident=10, refinements=[horn_pred, p]),
    ]:
        yield req("wf", vars + constructors + ops, ty=encode("type", ty), expected=encode("kind", S))
        for repl in [integer, ref(integer, lit(True)), b, ab(integer, integer), Y.Top()]:
            for inst in [True, False]:
                yield req(
                    "substitute",
                    ty=encode("type", ty),
                    target=encode("name", n("a", 31)),
                    replacement=encode("type", repl),
                    instantiate=inst,
                )
        # Existential expansion, filtered/fast lookup and evidence argument omission.
    arr = t("Array", a)
    copy = t("Copy", a)
    func = Y.TypePolymorphism(n("a", 31), B, ab(copy, ab(arr, ab(integer, a))))
    es = (
        vars
        + constructors
        + ops
        + [
            var_entry(n("x", 1), integer),
            var_entry(n("x", 1), boolean),
            var_entry(n("i", 2), integer),
            var_entry(n("r", 3), real),
            var_entry(n("a", 4), a),
            var_entry(n("b", 5), b),
            var_entry(n("xs", 6), t("Box", integer, ident=10)),
            var_entry(n("ys", 7), t("Box", real, ident=10)),
            var_entry(n("nil", 8), Y.TypePolymorphism(n("a", 31), B, t("Box", a, ident=10))),
            var_entry(n("get", 9), Y.TypePolymorphism(n("a", 31), B, ab(t("Box", a, ident=10), a)), "uninterpreted"),
            var_entry(n("Array_get", 13), func),
            var_entry(n("arr", 12), t("Array", integer)),
            var_entry(n("copy", 14), t("Copy", integer)),
            var_entry(n("rel", 15), ab(a, ab(a, boolean)), "refinement"),
            var_entry(n("exist", 17), Y.ExistentialType([(n("hidden", 18), ref(integer, lit(True)))], boolean)),
            var_entry(n("set", 19), t("Set", integer)),
            var_entry(n("strset", 20), t("Set", string)),
            var_entry(n("legacyset", 21), t("Set")),
            reflected,
        ]
    )
    for needed in [
        None,
        [],
        [n("i", 2)],
        [n("x", 1), n("rel", 15)],
        [n("hidden", 18)],
        [n("exist", 17)],
        [n("Array_get", 13), n("arr", 12)],
        [n("a", 4), n("b", 5)],
        [n("missing")],
    ]:
        for bound in [None, [encode("name", n("x", 1)), encode("type", real)]]:
            yield req("lower", es, needed=None if needed is None else encode("names", needed), bound=bound)
    atoms = [
        lit(0),
        lit(-1),
        lit(2.5),
        lit(False),
        lit("x"),
        lit(None),
        vr("x", 1),
        vr("i", 2),
        vr("r", 3),
        vr("a", 4),
        vr("b", 5),
        vr("xs", 6),
        vr("ys", 7),
        vr("nil", 8),
        vr("hidden", 18),
        vr("set", 19),
        vr("strset", 20),
        vr("legacyset", 21),
    ]
    special = [
        app("Array_get", vr("arr", 12), lit(0), ident=13),
        app("Array_get", vr("copy", 14), vr("arr", 12), lit(0), ident=13),
        app("get", vr("xs", 6), ident=9),
        app("get", vr("ys", 7), ident=9),
        app("get", vr("arr", 12), ident=9),
        app("rel", vr("a", 4), vr("i", 2), ident=15),
        app("rel", vr("a", 4), vr("a", 4), ident=15),
        app("!", lit(1)),
        app("missing", lit(True)),
        app("==", lit(1)),
        app("=="),
        app("Set_sng", lit("x")),
        app("Set_mem", lit("x"), vr("strset", 20)),
        app("Set_mem", lit(1), vr("legacyset", 21)),
        app("ite", lit(True), lit(1), lit(2.5)),
        app("ite", lit(True), vr("a", 4), lit(1)),
        app("ite", lit(1), lit(2), lit(3)),
    ]
    rng = random.Random(3017)
    for l in (
        atoms
        + special
        + [
            app(op, *rng.choices(atoms, k=2))
            for op in [
                "+",
                "-",
                "*",
                "/",
                "%",
                "==",
                "!=",
                ">",
                "<",
                "&&",
                "||",
                "Set_cup",
                "Set_cap",
                "Set_dif",
                "Set_mem",
                "Set_sub",
            ]
            for _ in range(25)
        ]
    ):
        yield req("infer", es, predicate=encode("liquid", l), bound=None)
        if l in special or l in atoms:
            yield req("check", es, predicate=encode("liquid", l), expected=encode("type", boolean))
    for x, y in itertools.product([vr("v", 133), vr("i", 2), lit(0), lit(2.5), lit("a")], repeat=2):
        l = app(">", x, y)
        yield req("infer", es, predicate=encode("liquid", l), bound=[encode("name", va), encode("type", integer)])
        yield req("wf", es, ty=encode("type", ref(integer, l)), expected=encode("kind", S))


def connected_corpus():
    for index, r in enumerate(lowering_differential.connected_corpus()):
        # Sample across every source family in the lowering corpus, not only
        # hand-picked successful programs. Also include all new source gates.
        if index % 3 == 0 or index >= 250:
            yield {**r, "request": {**r["request"], "wellformed": True}}
