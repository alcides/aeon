"""Independent native VC construction and core subtyping oracle.

Compare structural wire fields, the actual legacy alpha key and free-variable
projection, order and fresh allocations. No solver acceptance is measured.
"""

import itertools
from dataclasses import replace
import random

from aeon.compilation.session import CompilationSession
from aeon.core import liquid as L, types as Y, terms as T, multiplicity as M
from aeon.core.substitutions import substitution_in_type, substitution_liquid_in_type
from aeon.typechecking import context as C, typeinfer as P
from aeon.utils.location import FileLocation, SynthesizedLocation
from aeon.utils.name import fresh_counter
from aeon.verification import sub as S, vcs as V
from aeon.verification.constructor_registry import register_measures
from ast_differential import encode, decode, encode_location, decode_location
from core_typing_differential import n, t, v, ref, ab, vr, app, lit, var_entry, ctor_entry, type_entry, ctx, value
import core_typing_differential


def enc_c(c):
    if isinstance(c, V.LiquidConstraint):
        return {"tag": "liquid", "expr": encode("liquid", c.expr), "loc": encode_location(c.loc)}
    if isinstance(c, V.Conjunction):
        return {"tag": "conjunction", "left": enc_c(c.c1), "right": enc_c(c.c2), "loc": encode_location(c.loc)}
    if isinstance(c, V.UninterpretedFunctionDeclaration):
        return {
            "tag": "uninterpreted",
            "name": encode("name", c.name),
            "ty": encode("type", c.type),
            "seq": enc_c(c.seq),
            "is_refinement": c.is_refinement,
        }
    if isinstance(c, V.ReflectedFunctionDeclaration):
        return {
            "tag": "reflected",
            "name": encode("name", c.name),
            "ty": encode("type", c.type),
            "params": encode("names", c.params),
            "body": encode("liquid", c.body),
            "seq": enc_c(c.seq),
        }
    if isinstance(c, V.Implication):
        return {
            "tag": "implication",
            "name": encode("name", c.name),
            "base": encode("type", c.base),
            "pred": encode("liquid", c.pred),
            "seq": enc_c(c.seq),
            "loc": encode_location(c.loc),
        }
    if isinstance(c, V.TypeVarDeclaration):
        return {"tag": "type_variable", "name": encode("name", c.name), "seq": enc_c(c.seq)}
    raise AssertionError(type(c))


def dec_c(c):
    k = c["tag"]
    if k == "liquid":
        return V.LiquidConstraint(decode("liquid", c["expr"]), decode_location(c["loc"]))
    if k == "conjunction":
        return V.Conjunction(dec_c(c["left"]), dec_c(c["right"]), decode_location(c["loc"]))
    name = decode("name", c["name"])
    seq = dec_c(c["seq"])
    if k == "uninterpreted":
        return V.UninterpretedFunctionDeclaration(name, decode("type", c["ty"]), seq, is_refinement=c["is_refinement"])
    if k == "reflected":
        return V.ReflectedFunctionDeclaration(
            name, decode("type", c["ty"]), tuple(decode("names", c["params"])), decode("liquid", c["body"]), seq
        )
    if k == "type_variable":
        return V.TypeVarDeclaration(name, seq)
    if k == "implication":
        return V.Implication(
            name, decode("type", c["base"]), decode("liquid", c["pred"]), seq, decode_location(c["loc"])
        )
    raise AssertionError(k)


def observe(c):
    if c is None:
        return None
    return {"vc": enc_c(c), "alpha": V.alpha_key(c), "free": list(V.variables_free_in(c))}


def oracle(r):
    req = r["request"]
    a = req["action"]
    old = fresh_counter.counter
    fresh_counter.counter = 0
    session = CompilationSession()
    try:
        with session.activate():
            for ty, names in req.get("registry", {}).get("measures", {}).items():
                register_measures(ty, names)
            c = ctx(req.get("entries", []))

            def action():
                match a["kind"]:
                    case "inspect":
                        return observe(dec_c(a["vc"]))
                    case "conjoin":
                        return observe(V.conjoin(dec_c(a["a"]), dec_c(a["b"])))
                    case "compare":
                        return dec_c(a["a"]) == dec_c(a["b"])
                    case "ensure_refined":
                        return encode("type", S.ensure_refined(decode("type", a["ty"])))
                    case "as_predicate":
                        return encode("type", Y.as_predicate_type(decode("type", a["ty"])))
                    case "first_order":
                        return S.is_first_order_function(decode("type", a["ty"]))
                    case "lower":
                        return encode(
                            "type",
                            (S.lower_constraint_type_keep_refinements if a["keep"] else S.lower_constraint_type)(
                                decode("type", a["ty"])
                            ),
                        )
                    case "concrete_result":
                        return S._has_concrete_base_result(decode("type", a["ty"]))
                    case "reflection_signature":
                        return encode("type", S._reflection_signature(decode("type", a["ty"])))
                    case "substitute_liquid":
                        return encode(
                            "type",
                            substitution_liquid_in_type(
                                decode("type", a["ty"]), decode("liquid", a["replacement"]), decode("name", a["target"])
                            ),
                        )
                    case "substitute_term":
                        return encode(
                            "type",
                            substitution_in_type(
                                decode("type", a["ty"]), decode("term", a["replacement"]), decode("name", a["target"])
                            ),
                        )
                    case "implication":
                        refl = a.get("reflected")
                        reflected = (
                            None if refl is None else (tuple(decode("names", refl[0])), decode("liquid", refl[1]))
                        )
                        return observe(
                            S.implication_constraint(
                                decode("name", a["name"]),
                                decode("type", a["ty"]),
                                dec_c(a["seq"]),
                                decode_location(a.get("loc")),
                                reflected_impl=reflected,
                                keep_refinements=a["keep"],
                            )
                        )
                    case "sub":
                        f = S.base_subtype_constraint if a["base_only"] else S.sub
                        return observe(
                            f(c, decode("type", a["a"]), decode("type", a["b"]), decode_location(a.get("loc")))
                        )
                    case _:
                        raise Exception(a)

            try:
                result = value(action)
            except Exception as exc:
                if type(exc) is not Exception or not str(exc).startswith("Unable to liquefy "):
                    raise
                result = {"error": "Exception"}
            return {"result": result, "fresh": str(fresh_counter.counter)}
    finally:
        fresh_counter.counter = old


def connected(ctx, term):
    records = []
    defs = []
    for e in ctx.entries:
        if isinstance(e, (C.VariableBinder, C.UninterpretedBinder, C.ReflectedBinder, C.RefinementBinder)):
            records.append(
                [encode("name", e.name), value(lambda: observe(S.implication_constraint(e.name, e.type, S.cfalse)))]
            )
    while isinstance(term, T.Rec):
        defs.append(
            [encode("name", term.var_name), value(lambda: observe(S.sub(ctx, term.var_type, term.var_type, term.loc)))]
        )
        ctx = ctx.with_var(term.var_name, term.var_type)
        term = term.body
    return {"stage": "constraints", "declarations": records, "subtypes": defs}


def req(action, entries=(), registry=None, **kwargs):
    return {
        "op": "subtyping",
        "request": {
            "entries": list(entries),
            "registry": registry
            or {"groups": {}, "parameter_counts": {}, "fields": {}, "measures": {}, "structural_measures": {}},
            "action": {"kind": action, **kwargs},
        },
    }


def corpus():
    integer, real, boolean, string, unit = map(t, ["Int", "Float", "Bool", "String", "Unit"])
    a, b = v("a", 31), v("b", 32)
    B, SKind = Y.Kind.BASE, Y.Kind.STAR
    F = Y.ArrowKind(B, B)
    x, y, p = n("x", 77), n("y", 78), n("p", 22)
    va = n("v", 133)
    loc = FileLocation("α.ae", (2, 3), (5, 7))
    dx = SynthesizedLocation('source\'s "span"')
    top = Y.Top()
    positive = ref(integer, app(">", L.LiquidVar(va), lit(0)))
    positive2 = ref(integer, app(">", vr("y", 78), lit(1)), y)
    negative = ref(integer, app("<", L.LiquidVar(va), lit(0)))
    dependent = ref(integer, app("==", L.LiquidVar(va), L.LiquidVar(x)))
    domain = ref(integer, app(">=", L.LiquidVar(va), lit(0)))
    relation = Y.LiquidPredicate((va,), app(">", L.LiquidVar(va), lit(0)), False)
    rel_other = Y.LiquidPredicate((y,), app(">=", L.LiquidVar(y), lit(0)), False)
    rel_capture = Y.LiquidPredicate((va,), app(">", L.LiquidVar(va), L.LiquidVar(x)), False)
    rel_bad = Y.LiquidPredicate((va,), lit(5), False)
    rel_wrong = Y.LiquidPredicate((va, y), lit(True), False)
    rel_free = Y.LiquidPredicate((), L.LiquidVar(p), False)
    rel_horn = Y.LiquidPredicate(
        (va,), Y.LiquidHornApplication(n("h", 33), [(L.LiquidVar(va), integer), (lit(7), integer)]), True
    )

    def box(ty, rs=()):
        return t("Box", ty, ident=10, refinements=list(rs))

    def pair(a, b):
        return t("Pair", a, b, ident=11)

    predsort = ab(a, boolean)
    vars = [type_entry(n("a", 31), B), type_entry(n("b", 32), SKind), type_entry(n("f", 33), F)]
    constructors = [
        ctor_entry(n("Box", 10), [n("a", 31)], [B], [(p, predsort)]),
        ctor_entry(n("Pair", 11), [n("a", 31), n("b", 32)], [B, B]),
    ]
    old = fresh_counter.counter
    fresh_counter.counter = 2000
    try:
        ops = [
            var_entry(n(op), P.prim_op(n(op)))
            for op in [">", ">=", "<", "<=", "==", "!=", "+", "-", "*", "/", "&&", "||", "!", "%"]
        ]
    finally:
        fresh_counter.counter = old
    es = (
        vars
        + constructors
        + ops
        + [var_entry(x, integer), var_entry(y, integer), var_entry(p, ab(integer, boolean), "refinement")]
    )
    fun = Y.AbstractionType(x, domain, dependent, loc=loc, multiplicity=M.M1)
    fun2 = Y.AbstractionType(y, positive, positive2, loc=dx, multiplicity=M.MBorrow)
    poly = Y.TypePolymorphism(n("a", 31), B, ab(a, ref(a, app("==", L.LiquidVar(va), L.LiquidVar(x))), x), loc=loc)
    poly2 = Y.TypePolymorphism(n("b", 32), B, ab(b, ref(b, lit(True))), loc=dx)
    rpoly = Y.RefinementPolymorphism(
        p, ab(integer, boolean), ab(integer, ref(integer, app("p", L.LiquidVar(va), ident=22)), x)
    )
    rpoly2 = Y.RefinementPolymorphism(
        n("q", 23), integer, ab(integer, ref(integer, app("q", L.LiquidVar(va), ident=23)), x)
    )
    rpoly_sort = Y.RefinementPolymorphism(
        p, ref(integer, app("p", L.LiquidVar(va), ident=22)), ref(integer, app("p", L.LiquidVar(va), ident=22))
    )
    ex = Y.ExistentialType(((x, positive), (y, dependent)), box(integer, [rel_capture]), loc=loc)
    nested = ab(ab(integer, integer), integer)
    mono = Y.TypePolymorphism(n("a", 31), B, ab(a, integer))
    poly_result = Y.TypePolymorphism(n("a", 31), B, ab(integer, a))
    poly_ho = Y.TypePolymorphism(n("a", 31), B, ab(ab(a, a), integer))
    literal_true = V.LiquidConstraint(lit(True))
    literal_false = V.LiquidConstraint(lit(False))
    raw_types = [
        integer,
        real,
        boolean,
        string,
        unit,
        top,
        a,
        b,
        t("f", a, ident=33),
        positive,
        positive2,
        negative,
        dependent,
        ref(integer, lit(True)),
        ref(integer, lit(False)),
        ref(a, lit(True)),
        box(integer),
        box(positive),
        box(integer, [relation]),
        box(integer, [rel_other]),
        box(integer, [rel_capture]),
        box(integer, [rel_bad]),
        box(integer, [rel_wrong]),
        box(integer, [rel_free]),
        box(integer, [rel_horn]),
        pair(integer, positive),
        fun,
        fun2,
        ab(integer, integer),
        nested,
        poly,
        poly2,
        rpoly,
        rpoly2,
        rpoly_sort,
        ex,
        ab(ex, integer),
        mono,
        poly_result,
        poly_ho,
        ab(integer, poly),
        Y.TypePolymorphism(n("a", 31), F, ab(a, a)),
    ]
    rng = random.Random(3018)
    # Exact VC repr/key with order, locs, scopes and constructors.
    literals = [
        None,
        True,
        False,
        0,
        -1,
        2**150,
        0.0,
        -0.0,
        1.3e-7,
        1e16,
        float("inf"),
        "A/B",
        "a'b",
        'a"b',
        "'\n\t\"",
        "é😀",
        "\u200b\u00ad\u0085\u00a0\x00\u2028\U000f0000",
        "\u0378",
    ]
    liqs = [lit(i) for i in literals] + [
        L.LiquidVar(x),
        L.LiquidVar(y),
        app(">", L.LiquidVar(x), lit(0)),
        app("p", L.LiquidVar(x), ident=22),
        app("_", lit(1), lit(2)),
        app("²", lit(1), lit(2)),
        app("😀", lit(1), lit(2)),
        Y.LiquidHornApplication(n("h", 33), [(L.LiquidVar(x), integer), (lit(2), integer)]),
    ]
    seqs = [V.LiquidConstraint(l, loc=loc if i % 2 else None) for i, l in enumerate(liqs)]
    for c in seqs:
        yield req("inspect", vc=enc_c(c))
        for d in [literal_true, literal_false, replace(literal_true, loc=loc)]:
            yield req("conjoin", a=enc_c(c), b=enc_c(d))
            yield req("conjoin", a=enc_c(d), b=enc_c(c))
    for ty in raw_types:
        q = V.Implication(
            x,
            ty,
            app(">", L.LiquidVar(x), lit(0)),
            V.Conjunction(
                V.Implication(x, integer, L.LiquidVar(x), V.LiquidConstraint(L.LiquidVar(y)), loc=loc),
                V.LiquidConstraint(L.LiquidVar(x)),
            ),
            loc=dx,
        )
        u = V.UninterpretedFunctionDeclaration(p, ty, q, is_refinement=True)
        r = V.ReflectedFunctionDeclaration(p, ty, (x, y, x), app("==", L.LiquidVar(x), L.LiquidVar(y)), q)
        for vc in [q, u, r, V.TypeVarDeclaration(n("a", 31), V.Conjunction(q, r))]:
            yield req("inspect", vc=enc_c(vc))
        yield req("compare", a=enc_c(u), b=enc_c(replace(u, is_refinement=False)))
        yield req("compare", a=enc_c(q), b=enc_c(replace(q, loc=None)))
        yield req("compare", a=enc_c(r), b=enc_c(replace(r, body=app("==", L.LiquidVar(x)))))
        et = encode("type", ty)
        for op in ["ensure_refined", "as_predicate", "first_order", "concrete_result", "reflection_signature"]:
            yield req(op, ty=et)
        for keep in [False, True]:
            yield req("lower", ty=et, keep=keep)
            for refl in [None, [encode("names", [x]), encode("liquid", L.LiquidVar(x))]]:
                for seq in [literal_true, literal_false]:
                    yield req(
                        "implication",
                        name=encode("name", p),
                        ty=et,
                        seq=enc_c(seq),
                        loc=encode_location(loc),
                        keep=keep,
                        reflected=refl,
                    )
    registry = {
        "groups": {},
        "parameter_counts": {},
        "fields": {},
        "measures": {"Box": ["measure"]},
        "structural_measures": {},
    }
    for ty in [poly_result, mono, poly_ho, poly, positive]:
        for name in [n("measure", 10), n("ordinary", 10)]:
            yield req(
                "implication",
                registry=registry,
                name=encode("name", name),
                ty=encode("type", ty),
                seq=enc_c(literal_false),
                loc=None,
                keep=False,
                reflected=None,
            )
    # Value/type substitution is not the previous type-variable substitution.
    replacements = [L.LiquidVar(y), L.LiquidVar(va), lit(5), app("+", L.LiquidVar(x), lit(1))]
    terms = [
        T.Var(y),
        T.Var(va),
        T.Literal(5, integer),
        T.Application(T.Application(T.Var(n("+")), T.Var(x)), T.Literal(1, integer)),
        T.Abstraction(x, T.Var(x)),
        T.ImplicitRefinementHole(n("unsupported", 820)),
    ]
    for ty in raw_types:
        et = encode("type", ty)
        for target in [x, va, p]:
            for replacement in replacements:
                yield req(
                    "substitute_liquid", ty=et, target=encode("name", target), replacement=encode("liquid", replacement)
                )
            for replacement in terms:
                yield req(
                    "substitute_term", ty=et, target=encode("name", target), replacement=encode("term", replacement)
                )
    # Constructor covariance, invariant predicate relation, borrowed types,
    # dependent codomains, existential and polymorphic opening.
    for a, b in itertools.product(raw_types, repeat=2):
        yield req(
            "sub",
            es,
            a=encode("type", a),
            b=encode("type", b),
            loc=encode_location(loc if rng.randrange(2) else None),
            base_only=False,
        )
    base_types = [
        integer,
        real,
        v("a", 31),
        v("b", 32),
        box(integer),
        box(positive),
        box(integer, [relation]),
        box(integer, [rel_other]),
        box(integer, [rel_capture]),
        box(integer, [rel_bad]),
        box(integer, [rel_wrong]),
        box(integer, [rel_free]),
        box(integer, [rel_horn]),
        pair(integer, positive),
    ]
    for a, b in itertools.product(base_types, repeat=2):
        yield req(
            "sub",
            es,
            a=encode("type", a),
            b=encode("type", b),
            loc=encode_location(loc if rng.randrange(2) else None),
            base_only=True,
        )
    # Vary recursive binder structure and ensure restoration across branches.
    for i in range(60):
        leaf = V.LiquidConstraint(app("==", L.LiquidVar(x), lit(i)))
        a = V.Implication(x, integer, lit(True), leaf)
        b = V.Implication(x, integer, lit(True), V.TypeVarDeclaration(n("a", i + 3), leaf))
        q = V.Conjunction(a, V.Conjunction(b, leaf))
        yield req("inspect", vc=enc_c(q))


def connected_corpus():
    for index, r in enumerate(core_typing_differential.connected_corpus()):
        if index % 2 == 0 or index >= 105:
            yield {**r, "request": {**r["request"], "wellformed": False, "subtyping": True}}
