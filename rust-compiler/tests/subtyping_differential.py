"""Independent native VC construction and core subtyping oracle.

Compare structural wire fields, the actual legacy alpha key and free-variable
projection, order and fresh allocations. No solver acceptance is measured.
"""

import itertools
import json
from dataclasses import replace
import random

from aeon.compilation.session import CompilationSession
from aeon.core import liquid as L, types as Y, terms as T, multiplicity as M
from aeon.core.substitutions import (
    substitution_in_type,
    substitution_liquid_in_type,
    substitution_liquid_in_term,
    instantiate_refinement_in_liquid,
    instantiate_refinement_in_type,
    instantiate_refinement_with_horn_in_liquid,
    instantiate_refinement_with_horn_in_type,
)
from aeon.core.predicates import instantiate_predicate, instantiate_predicate_horn
from aeon.verification import horn as H
from aeon.typechecking import context as C, typeinfer as P
from aeon.typechecking.entailment import entailment_context
from aeon.typechecking.qualifiers import extract_qualifier_atoms
from aeon.utils.location import FileLocation, SynthesizedLocation
from aeon.utils.name import fresh_counter
from aeon.verification import sub as S, vcs as V
from aeon.verification.constructor_registry import register_measures, register_constructors
from aeon.verification.array_logic import array_logical_body
from aeon.typechecking import termination as TM, branch_evidence as BE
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
            registry = req.get("registry", {})
            for ty, names in registry.get("groups", {}).items():
                register_constructors(
                    ty, names, registry.get("parameter_counts", {}).get(ty, 0), registry.get("fields", {})
                )
            for ty, names in req.get("registry", {}).get("measures", {}).items():
                register_measures(ty, names)
            c = ctx(req.get("entries", []))

            def action():
                match a["kind"]:
                    case "qualifiers":
                        atoms = extract_qualifier_atoms(
                            c,
                            None if a["goal"] is None else decode("type", a["goal"]),
                            None if a["term"] is None else decode("term", a["term"]),
                            max_atoms=a["max_atoms"],
                        )
                        return sorted(
                            (encode("liquid", atom) for atom in atoms),
                            key=lambda a: json.dumps(a, ensure_ascii=False, sort_keys=True, separators=(",", ":")),
                        )
                    case "entailment_context":
                        return observe(entailment_context(c, dec_c(a["vc"])))
                    case "reflection":
                        r = P._reflected_impl_for(
                            decode("name", a["name"]),
                            decode("type", a["ty"]),
                            decode("term", a["term"]),
                            has_termination_metric=a["metric"],
                            context=c if a["context"] else None,
                        )
                        return None if r is None else [encode("names", r[0]), encode("liquid", r[1])]
                    case "erase_return":
                        return encode("type", P._erase_return_refinement(decode("type", a["ty"])))
                    case "native_value":
                        return P._is_trusted_native_value(decode("term", a["term"]))
                    case "reflect_result":
                        with P._checking_reflected_result(decode("name", a["name"]), decode("type", a["ty"])):
                            return P._reflection_call_identities.get()
                    case "array_body":
                        r = array_logical_body(
                            decode("name", a["name"]),
                            decode("names", a["params"]),
                            decode("types", a["types"]),
                            decode("type", a["result"]),
                            decode("term", a["term"]),
                        )
                        return None if r is None else encode("liquid", r)
                    case "termination":
                        return observe(
                            TM.termination_metric_constraints(decode("term", a["term"]), c if a["context"] else None)
                        )
                    case "lexicographic":
                        return encode(
                            "liquid",
                            TM._lexicographic_less(decode("liquids", a["call"]), decode("liquids", a["entry"])),
                        )
                    case "branch_evidence":
                        r = BE.match_branch_evidence(
                            c,
                            decode("term", a["handler"]),
                            decode("type", a["case"]),
                            a["tyname"],
                            decode("name", a["case_name"]),
                            T.Var(decode("name", a["scrut"])),
                        )
                        return (
                            None
                            if r is None
                            else {
                                "body": encode("term", r.body),
                                "body_type": encode("type", r.body_type),
                                "fields": [[encode("name", n), encode("type", t)] for n, t in r.fields],
                                "fact": encode("liquid", r.fact),
                            }
                        )
                    case "match_obligation":
                        return observe(
                            BE.match_refinement_obligation(
                                c,
                                decode("term", a["handler"]),
                                decode("type", a["safe_case"]),
                                decode("type", a["case"]),
                                a["tyname"],
                                decode("name", a["case_name"]),
                                T.Var(decode("name", a["scrut"])),
                            )
                        )
                    case "stored_predicate":
                        return encode(
                            "predicate",
                            BE.stored_match_predicate(
                                decode("type", a["actual"]), a["index"], decode("type", a["sort"])
                            ),
                        )

                    case "synth":
                        c0, ty = P.synth(c, decode("term", a["term"]))
                        return {"vc": observe(c0), "type": encode("type", ty)}
                    case "check":
                        return observe(P.check(c, decode("term", a["term"]), decode("type", a["ty"])))
                    case "selfify":
                        ex = P._exact_application_identities.set(a["exact"])
                        rf = P._reflection_call_identities.set(a["reflection"])
                        try:
                            return encode(
                                "type",
                                P._selfify_application_type(c, decode("term", a["term"]), decode("type", a["ty"])),
                            )
                        finally:
                            P._exact_application_identities.reset(ex)
                            P._reflection_call_identities.reset(rf)

                    case "fresh":
                        return encode("type", H.fresh(c, decode("type", a["ty"])))
                    case "holes":
                        l = decode("liquid", a["liquid"])
                        return H.contains_horn(l) if a["contains"] else encode("liquids", H.obtain_holes(l))
                    case "constraint_holes":
                        v = dec_c(a["vc"])
                        return (
                            H.contains_horn_constraint(v)
                            if a["contains"]
                            else encode("liquids", H.obtain_holes_constraint(v))
                        )
                    case "substitute_embedded":
                        return encode(
                            "term",
                            substitution_liquid_in_term(
                                decode("term", a["term"]),
                                decode("liquid", a["replacement"]),
                                decode("name", a["target"]),
                            ),
                        )
                    case "instantiate":
                        r, i = a["replacement"], a["input"]
                        name = decode("name", a["target"])
                        tag = i["kind"]
                        item = decode(tag, i["ty"] if tag == "type" else i[tag])
                        if r["kind"] == "horn":
                            f = {
                                "liquid": instantiate_refinement_with_horn_in_liquid,
                                "type": instantiate_refinement_with_horn_in_type,
                                "predicate": instantiate_predicate_horn,
                            }[tag]
                            return encode(tag, f(item, name, decode("type", r["sort"]), decode("name", r["name"])))
                        f = {
                            "liquid": instantiate_refinement_in_liquid,
                            "type": instantiate_refinement_in_type,
                            "predicate": instantiate_predicate,
                        }[tag]
                        return encode(
                            tag,
                            f(
                                item,
                                name,
                                decode("predicate", r["predicate"])
                                if r["kind"] == "predicate"
                                else decode("term", r["term"]),
                            ),
                        )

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
            except TypeError as exc:
                if a["kind"] != "qualifiers":
                    raise
                result = {"error": type(exc).__name__}
            except P.CoreTypeCheckingError as exc:
                result = {"error": type(exc).__name__}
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
    fresh_signatures = []
    for e in ctx.entries:
        if isinstance(e, (C.VariableBinder, C.UninterpretedBinder, C.ReflectedBinder, C.RefinementBinder)):
            records.append(
                [encode("name", e.name), value(lambda: observe(S.implication_constraint(e.name, e.type, S.cfalse)))]
            )
    while isinstance(term, T.Rec):
        defs.append(
            [encode("name", term.var_name), value(lambda: observe(S.sub(ctx, term.var_type, term.var_type, term.loc)))]
        )
        fresh_signatures.append(
            [encode("name", term.var_name), value(lambda: encode("type", H.fresh(ctx, term.var_type)))]
        )
        ctx = ctx.with_var(term.var_name, term.var_type)
        term = term.body
    return {"stage": "constraints", "declarations": records, "subtypes": defs, "fresh_signatures": fresh_signatures}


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


def horn_corpus():
    p, q, x, y = n("p", 22), n("q", 23), n("x", 77), n("y", 78)
    h = n("h", 31)
    i, b, s = t("Int"), t("Bool"), t("String")
    a = v("a", 41)
    va = L.LiquidVar(x)
    vb = L.LiquidVar(y)
    examples = [
        va,
        vb,
        lit(0),
        lit(True),
        lit("é"),
        app("p", va, ident=22),
        app("p", va, vb, ident=22),
        app("p", ident=22),
        app("p", lit(True), ident=22),
        app("p", lit("é"), ident=22),
        app("p", lit(1), lit(2), lit(3), ident=22),
        app("p", app("p", va, ident=22), ident=22),
        app("q", app("p", va, ident=22), ident=23),
    ]
    examples += [
        Y.LiquidHornApplication(h, [(l, i)])
        for l in examples
        if not isinstance(l, (L.LiquidLiteralBool, L.LiquidLiteralString))
    ]
    predicates = [
        Y.LiquidPredicate((x,), app(">", va, lit(0))),
        Y.LiquidPredicate((x, y), app("==", va, vb)),
        Y.LiquidPredicate((), L.LiquidVar(q)),
        Y.LiquidPredicate((), lit(True)),
        Y.LiquidPredicate((p,), app("p", va, ident=22), True),
        Y.LiquidPredicate((), L.LiquidVar(p), True),
    ]
    ty_examples = [ref(i, l) for l in examples]
    ty_examples += [
        i,
        a,
        Y.Top(),
        ab(i, b),
        Y.RefinementPolymorphism(p, ab(i, b), ref(i, examples[5])),
        Y.TypePolymorphism(n("a", 41), Y.Kind.BASE, ref(i, examples[-1])),
        Y.ExistentialType(((x, ref(i, examples[-1])),), ref(i, examples[5])),
    ]
    ty_examples += [t("Box", i, ident=55, refinements=[pr]) for pr in predicates]
    ty_examples += [ab(t0, t1) for t0, t1 in zip(ty_examples[:8], reversed(ty_examples[-8:]))]
    lams = [
        T.Abstraction(x, T.Var(x)),
        T.Abstraction(x, T.Abstraction(y, T.Var(y))),
        T.Abstraction(x, T.Let(y, T.Var(x), T.Var(y))),
        T.Abstraction(x, T.Abstraction(y, T.Var(x))),
        T.Var(q),
        T.Abstraction(x, T.Hole(n("missing", 7))),
    ]
    sorts = [i, ab(i, b), ab(i, ab(b, b)), ab(ref(i, lit(True)), b), ab(a, b), ab(ab(i, b), b)]
    replacements = [{"kind": "predicate", "predicate": encode("predicate", p0)} for p0 in predicates]
    replacements += [{"kind": "lambda", "term": encode("term", lam)} for lam in lams]
    replacements += [{"kind": "horn", "sort": encode("type", sort), "name": encode("name", h)} for sort in sorts]
    for replacement in replacements:
        for tag, items, field in [
            ("liquid", examples, "liquid"),
            ("type", ty_examples, "ty"),
            ("predicate", predicates, "predicate"),
        ]:
            for item in items:
                yield req(
                    "instantiate",
                    target=encode("name", p),
                    replacement=replacement,
                    input={"kind": tag, field: encode(tag, item)},
                )
    box = ctor_entry(n("Box", 55), [n("a", 41)], [Y.Kind.BASE], [(p, ab(a, b))])
    two = ctor_entry(n("Box", 55), [n("a", 41)], [Y.Kind.BASE], [(p, ab(a, ab(i, b))), (q, ab(i, b))])
    bad = ctor_entry(n("Box", 55), [n("a", 41)], [Y.Kind.BASE], [(p, ab(ab(i, b), b))])
    for entries in [
        [],
        [box],
        [two],
        [bad],
        [box, var_entry(x, i), var_entry(y, ref(i, lit(True))), var_entry(q, ab(i, b))],
        [var_entry(x, a), var_entry(y, s), type_entry(n("a", 41), Y.Kind.BASE)],
    ]:
        for ty in ty_examples:
            yield req("fresh", entries, ty=encode("type", ty))
    for l in examples:
        for contains in [True, False]:
            yield req("holes", liquid=encode("liquid", l), contains=contains)
        vc = V.LiquidConstraint(l)
        for c in [
            vc,
            V.Implication(x, i, l, vc),
            V.Conjunction(vc, vc),
            V.UninterpretedFunctionDeclaration(p, ab(i, b), vc),
            V.ReflectedFunctionDeclaration(p, ab(i, b), (x,), l, V.LiquidConstraint(lit(True))),
            V.TypeVarDeclaration(x, vc),
        ]:
            for contains in [True, False]:
                yield req("constraint_holes", vc=enc_c(c), contains=contains)
    annotation = T.Annotation(T.Var(x), ref(i, app("p", va, ident=22)))
    terms = [
        annotation,
        T.Abstraction(p, annotation),
        T.Let(p, annotation, annotation),
        T.TypeAbstraction(n("a", 41), Y.Kind.BASE, annotation),
        T.RefinementAbstraction(p, ref(i, app("p", va, ident=22)), annotation),
        T.RefinementAbstraction(q, ref(i, app("p", va, ident=22)), annotation),
        T.TypeApplication(annotation, ref(i, app("p", va, ident=22))),
        T.RefinementApplication(annotation, annotation),
        T.If(annotation, annotation, annotation),
        T.Rec(p, ref(i, app("p", va, ident=22)), annotation, annotation, decreasing_by=[annotation]),
        T.Literal(1, ref(i, app("p", va, ident=22))),
    ]
    for term in terms:
        for target in [p, x, y]:
            for replacement in examples[:13]:
                yield req(
                    "substitute_embedded",
                    term=encode("term", term),
                    replacement=encode("liquid", replacement),
                    target=encode("name", target),
                )


def checker_corpus():
    from aeon.core.types import t_unit, t_int, t_bool, t_float, t_string

    i, b, f, s, u = t_int, t_bool, t_float, t_string, t_unit
    x, y, z, p, a = n("x", 77), n("y", 78), n("z", 79), n("p", 22), n("a", 41)
    fn, g, broken, identity, rel = [n(nm, idx + 60) for idx, nm in enumerate(["f", "g", "broken", "id", "rel"])]
    va = L.LiquidVar(x)
    pos = ref(i, app(">", va, lit(0)), x)
    bot = ref(i, lit(False))
    dep = ab(i, ref(i, app("==", L.LiquidVar(z), va), z), x)
    poly = Y.TypePolymorphism(a, Y.Kind.BASE, ab(v("a", 41), v("a", 41)))
    sort = ab(i, b)
    rpoly = Y.RefinementPolymorphism(
        p, sort, ab(ref(i, app("p", va, ident=22), x), ref(i, app("p", L.LiquidVar(z), ident=22), z), x)
    )
    existential = Y.ExistentialType(((y, pos),), ab(i, ref(i, app("==", L.LiquidVar(z), L.LiquidVar(y)), z)))
    entries = [
        var_entry(x, i),
        var_entry(y, pos),
        var_entry(fn, dep),
        var_entry(g, ab(i, ab(i, i))),
        var_entry(broken, ab(pos, bot)),
        var_entry(identity, poly),
        var_entry(rel, rpoly),
        var_entry(n("ex", 68), existential),
        var_entry(p, sort, "refinement"),
    ]

    def call(fun, *args):
        for arg in args:
            fun = T.Application(fun, arg)
        return fun

    def var(n):
        return T.Var(n)

    def val(x, ty=i):
        return T.Literal(x, ty)

    def tp(fun, ty):
        return T.TypeApplication(fun, ty)

    def rp(fun, pred):
        return T.RefinementApplication(fun, pred)

    plus = tp(var(n("+")), i)
    div = tp(var(n("/")), i)
    pred = T.Abstraction(x, call(tp(var(n(">")), i), var(x), val(0)))
    hole = T.Hole(n("h", 11))
    implicit = T.ImplicitRefinementHole(n("rh", 12))
    types = [
        i,
        b,
        f,
        s,
        u,
        pos,
        bot,
        dep,
        poly,
        rpoly,
        Y.Top(),
        ab(i, i),
        Y.RefinedType(y, i, lit(True)),
        Y.RefinedType(y, i, L.LiquidApp(n("p", 22), [L.LiquidVar(y)])),
    ]
    terms = [
        val(0),
        val(-1),
        val(5),
        val(True, b),
        val(2.5, f),
        val("é", s),
        val(None, u),
        var(x),
        var(y),
        var(z),
        var(n("+")),
        var(n("+", 50)),
        var(fn),
        var(identity),
        var(rel),
        var(p),
        var(n("ex", 68)),
        hole,
        T.Abstraction(x, var(x)),
        T.Annotation(val(1), pos),
        T.Annotation(val(-1), pos),
        T.Annotation(hole, bot),
        T.Annotation(T.Abstraction(x, var(x)), dep),
        tp(var(identity), i),
        tp(var(identity), pos),
        tp(var(identity), Y.Top()),
        tp(var(fn), i),
        tp(val(2), i),
        rp(var(rel), implicit),
        rp(var(rel), pred),
        rp(var(rel), var(p)),
        rp(var(fn), implicit),
        rp(var(fn), pred),
        T.RefinementAbstraction(p, sort, val(3)),
        T.TypeAbstraction(a, Y.Kind.BASE, T.Abstraction(x, var(x))),
        call(var(fn), val(1)),
        call(var(fn), var(y)),
        call(var(fn), hole),
        call(var(fn), val(True, b)),
        call(plus, val(1), val(2)),
        call(div, val(1), val(0)),
        call(div, val(1), val(2)),
        call(var(fn), call(plus, val(1), val(2))),
        call(var(g), call(var(broken), val(0)), val(3)),
        call(var(n("ex", 68)), val(5)),
        call(tp(var(identity), i), val(2)),
        call(rp(var(rel), pred), val(2)),
        call(rp(var(rel), implicit), val(2)),
        call(var(fn), T.Annotation(val(1), i)),
        call(var(g), val(3), call(var(fn), val(4))),
        call(call(var(broken), val(0)), val(1)),
    ]
    # Real prelude declarations are needed for refinement well-formedness;
    # contrast the deliberately incomplete contexts above with a supplied
    # compiler context, including actual operator names and signatures.
    from aeon.elaboration.context import build_typing_context
    from aeon.prelude.prelude import typing_vars
    from aeon.sugar.lowering import lower_to_core_context

    old = fresh_counter.counter
    try:
        fresh_counter.counter = 500
        prelude = [
            var_entry(e.name, e.type)
            for e in lower_to_core_context(build_typing_context(typing_vars)).entries
            if isinstance(e, C.VariableBinder)
        ]
    finally:
        fresh_counter.counter = old
    complete = [*prelude, *entries]
    contexts = [
        [],
        entries,
        [var_entry(y, ref(i, app("==", L.LiquidVar(y), lit(1)), y)), *entries[2:]],
        [type_entry(a, Y.Kind.BASE), *entries],
        complete,
    ]
    for es in contexts:
        for term in terms:
            yield req("synth", es, term=encode("term", term))
        for term, ty in itertools.product(terms, types):
            if es is contexts[1] or es is complete or types.index(ty) % 3 == 0:
                yield req("check", es, term=encode("term", term), ty=encode("type", ty))
    # Identity construction covers unknown functions, primitive spellings,
    # polymorphic results, native identities, and the 64-node cutoff.
    big = val(0)
    for _ in range(35):
        big = call(var(fn), big)
    for term in [
        *terms[:17],
        *terms[35:],
        big,
        call(var(n("native")), val("x", s)),
        call(var(n("native", 99)), val("x", s)),
    ]:
        for ty in [i, u, pos, dep]:
            for exact, reflection in [(False, False), (True, False), (False, True)]:
                yield req(
                    "selfify",
                    entries,
                    term=encode("term", term),
                    ty=encode("type", ty),
                    exact=exact,
                    reflection=reflection,
                )
    # Frozen existential_preconditions_test.py regression: a call requiring
    # positive Int returns a purported impossible Bool. Compare actual VC
    # shape now, not a proof result. Later native entailment must reject all
    # three placements, and accept a valid matched comparison.
    guard, consume, result = n("guard", 200), n("consume", 201), n("result", 202)
    impossible = ref(b, lit(False))
    for contract in [impossible, b, ref(b, lit(True))]:
        for arg in [val(0), val(1), val(-1)]:
            guard_call = call(var(guard), arg)
            common = [*complete, var_entry(guard, ab(pos, contract))]
            curried = call(var(consume), guard_call, val(1))
            es = [*common, var_entry(consume, ab(b, ab(i, i)))]
            yield req("synth", es, term=encode("term", curried))
            yield req("check", es, term=encode("term", curried), ty=encode("type", i))
            es = [*common, var_entry(consume, ab(b, b))]
            condition = call(var(consume), guard_call)
            checked = T.If(condition, val(1), val(2))
            inferred = T.Let(result, checked, var(result))
            for term in [checked, inferred]:
                yield req("synth", es, term=encode("term", term))
                yield req("check", es, term=encode("term", term), ty=encode("type", i))
    es = [*complete, var_entry(n("flag", 200), b)]
    for c in [val(True, b), val(False, b), hole, var(n("flag", 200)), call(tp(var(n(">")), i), val(7), val(0)), val(6)]:
        for then, other in [
            (val(1), val(2)),
            (call(var(fn), call(plus, val(1), val(2))), call(var(fn), call(div, val(4), val(2)))),
            (val(1), val(True, b)),
            (var(fn), var(fn)),
        ]:
            for term in (
                [T.If(c, then, other), T.Let(z, T.If(c, then, other), var(z))]
                if not isinstance(then, T.Var)
                else [T.If(c, then, other)]
            ):
                yield req("synth", es, term=encode("term", term))
                yield req("check", es, term=encode("term", term), ty=encode("type", i))


def connected_bodies(ctx, term):
    records = []
    while isinstance(term, T.Rec):
        if term.var_name.name.startswith("port_"):
            try:
                result = value(lambda: observe(P.check(ctx, term.var_value, term.var_type)))
            except P.CoreTypeCheckingError as exc:
                result = {"error": type(exc).__name__}
            records.append([encode("name", term.var_name), result])
        ctx = ctx.with_var(term.var_name, term.var_type)
        term = term.body
    return {"stage": "body_constraints", "records": records}


def connected_checker_corpus():
    from desugar_differential import corpus as sources

    prototype = next(iter(sources()))
    for source in [
        "def port_one:Int:=1;",
        "def port_inc(x:Int):Int:=x+1;",
        "def port_positive(x:{v:Int|v>0}):{r:Int|r>0}:=x+1;",
        "def port_wrong(x:Int):{r:Int|r>0}:=x;",
        "def port_div(x:Int):Int:=x/0;",
        "def port_div(x:Int)(y:{v:Int|v!=0}):Int:=x/y;",
        "def port_if(x:Int):Int:=if x>0 then x else 0-x;",
        "def port_if(x:Int):{r:Int|r>=0}:=if x>=0 then x else 0-x;",
        "def port_let(x:Int):Int:=let y:=x+1 in y*y;",
        "def port_hole(x:Int):Int:=?h;",
        "def port_id(x:a):a:=x;",
        "def port_pos(x:{v:Int|v>0}):{r:Int|r>0}:=x; def port_bad:Int:=port_pos 0;",
        "def port_pos(x:{v:Int|v>0}):{r:Int|r>0}:=x; def port_good:Int:=port_pos 4;",
        "def port_f(x:Int):Int:=x+1; def port_nested(x:Int):Int:=port_f (port_f x);",
        "def port_f(x:{v:Int|v>0}):{r:Bool|false}:=true; def port_bad:Int:=if port_f 0 then 1 else 2;",
        "def port_type(x:Int):Bool:=x;",
        "def port_id : forall a:B, forall <p:a -> Bool>, (x:a<p>)->a<p> := Λ a:B => Λ <p:a -> Bool> => fun x=>x; def port_use(x:Int):Int:=port_id{Int}{|fun v=>v>0|} x;",
    ]:
        yield {
            **prototype,
            "request": {
                **prototype["request"],
                "source": source,
                "lower": True,
                "bind_result": True,
                "check_bodies": True,
                "wellformed": False,
                "subtyping": False,
            },
        }


def recursion_corpus():
    from aeon.elaboration.context import build_typing_context
    from aeon.prelude.prelude import typing_vars
    from aeon.sugar.lowering import lower_to_core_context
    from aeon.core.types import t_int, t_bool, t_string

    old = fresh_counter.counter
    try:
        fresh_counter.counter = 500
        prelude = [
            var_entry(e.name, e.type)
            for e in lower_to_core_context(build_typing_context(typing_vars)).entries
            if isinstance(e, C.VariableBinder)
        ]
    finally:
        fresh_counter.counter = old
    i, b, s = t_int, t_bool, t_string
    x, y, z, r, p, a = [n(nm, id) for nm, id in zip(["x", "y", "z", "r", "p", "a"], range(201, 207))]
    fn, g, h = [n(nm, id) for nm, id in zip(["f", "g", "h"], range(220, 223))]
    tx, tyformal = [n(nm, id) for nm, id in zip(["x", "y"], range(240, 242))]
    vx, vy, vr0 = L.LiquidVar(tx), L.LiquidVar(tyformal), L.LiquidVar(r)
    pos = ref(i, app(">=", vx, lit(0)), tx)
    zero = ref(i, lit(False))
    codomain = ref(i, app("==", vr0, L.LiquidApp(fn, [vx])), r)
    two = ab(pos, ab(i, ref(i, app("==", vr0, L.LiquidApp(fn, [vx, vy])), r), tyformal), tx)
    schema = ab(pos, codomain, tx)
    poly = Y.TypePolymorphism(a, Y.Kind.BASE, schema)
    rpoly = Y.RefinementPolymorphism(p, ab(i, b), schema)
    types = [
        i,
        Y.Top(),
        pos,
        schema,
        ab(i, i),
        two,
        poly,
        rpoly,
        ab(pos, zero, tx),
        ab(i, ref(i, app("==", vr0, L.LiquidApp(fn, [app("-", vx, lit(1))])), r), tx),
        t("Box", pos, ident=70, refinements=[Y.LiquidPredicate((x,), lit(False))]),
    ]

    def var(n):
        return T.Var(n)

    def val(v, ty=i):
        return T.Literal(v, ty)

    def call(fun, *args):
        for arg in args:
            fun = T.Application(fun, arg)
        return fun

    def op(name, *args):
        return call(T.TypeApplication(var(n(name)), i), *args)

    def lam(body, *params):
        for param in reversed(params):
            body = T.Abstraction(param, body)
        return body

    dec = op("-", var(x), val(1))
    guard = op("==", var(x), val(0))

    def native(code):
        return call(T.TypeApplication(var(n("native")), i), val(code, s))

    body_values = [
        var(x),
        val(3),
        op("+", var(x), val(1)),
        call(var(fn), dec),
        call(var(g), var(x)),
        call(var(h), var(x)),
        call(var(n("Box_mk", 99)), var(x)),
        call(var(n("$field:Box:0")), var(x)),
        T.If(guard, val(0), call(var(fn), dec)),
        native("x + 1"),
        call(var(n("native", 99)), var(x)),
        call(var(n("uninterpreted")), var(x)),
        call(var(p), var(x)),
        T.Let(
            z,
            dec,
            call(var(fn), var(z)),
        ),
        T.Hole(n("missing", 7)),
    ]
    implementations = (
        [lam(v, x) for v in body_values]
        + [lam(v, x, y) for v in body_values[0:5]]
        + [
            var(n("native")),
            var(n("uninterpreted")),
            T.TypeAbstraction(a, Y.Kind.BASE, lam(var(x), x)),
            T.RefinementAbstraction(p, ab(i, b), lam(call(var(p), var(x)), x)),
            T.Annotation(lam(var(x), x), schema),
        ]
    )
    es = [*prelude, var_entry(g, ab(i, i)), var_entry(h, ab(ab(i, i), i)), var_entry(fn, schema)]
    registry = {
        "groups": {"Box": ["Box_mk"]},
        "fields": {"Box_mk": ["Int"]},
        "parameter_counts": {"Box": 0},
        "measures": {"Box": ["Box_size"]},
        "structural_measures": {},
    }
    for ty in types:
        yield req("erase_return", ty=encode("type", ty))
        for name in [fn, g]:
            yield req("reflect_result", name=encode("name", name), ty=encode("type", ty))
        for term, metric, context in itertools.product(implementations, [False, True], [False, True]):
            yield req(
                "reflection",
                es,
                registry=registry,
                name=encode("name", fn),
                ty=encode("type", ty),
                term=encode("term", term),
                metric=metric,
                context=context,
            )
    for term in implementations:
        yield req("native_value", term=encode("term", term))
    # Array native body recognition uses exact code, head identity and type
    # shape, including borrowed-read Copy evidence and shadowed natives.
    array = t("Array", i)
    ev = t("Copy", i)
    array_cases = [
        ("Array_size", [x], [array], i, var(n("uninterpreted"))),
        ("Array_mk_1", [x], [i], array, native("[x]")),
        ("Array_mk_2", [x, y], [i, i], array, native("[x, y]")),
        ("Array_mk_concat", [x, y], [array, array], array, native("x + y")),
        ("Array_get", [x, y], [array, i], i, native("x[y]")),
        ("Array_take", [x, y], [array, i], i, native("x[y]")),
        ("Array_get", [z, x, y], [ev, array, i], i, native("x[y]")),
    ]
    for name, params, args, ret, term in array_cases:
        for body in [
            term,
            native("bad code"),
            var(n("uninterpreted", 2)),
            call(var(n("native", 3)), val("x[y]", s)),
            T.TypeApplication(term, i),
        ]:
            for out in [ret, b]:
                yield req(
                    "array_body",
                    name=encode("name", n(name)),
                    params=encode("names", params),
                    types=encode("types", args),
                    result=encode("type", out),
                    term=encode("term", body),
                )
            ty = ret
            for n0, t0 in reversed(list(zip(params, args))):
                ty = ab(t0, ty, n0)
            for name0 in [n(name), fn]:
                yield req(
                    "reflection",
                    es,
                    name=encode("name", name0),
                    ty=encode("type", ty),
                    term=encode("term", lam(body, *params)),
                    metric=False,
                    context=True,
                )
    # Termination metrics, including lexicographic tuples, no metric, malformed
    # arity, branch and let scopes, explicit non-decrease/unbounded descent.
    for call_ms, entry_ms in itertools.product([[lit(0)], [vx], [vx, vy], [lit(1), lit(0)], []], repeat=2):
        yield req("lexicographic", call=encode("liquids", call_ms), entry=encode("liquids", entry_ms))
    recursive_bodies = [
        call(var(fn), dec),
        call(var(fn), var(x)),
        call(var(fn), op("+", var(x), val(1))),
        T.If(guard, val(0), call(var(fn), dec)),
        T.Let(z, dec, call(var(fn), var(z))),
        T.If(guard, call(var(fn), var(x)), call(var(fn), dec)),
        call(var(g), dec),
        val(0),
        call(lam(call(var(fn), var(z)), z), dec),
        T.Annotation(call(var(fn), dec), i),
        T.If(T.Hole(n("guard", 88)), call(var(fn), var(x)), val(0)),
        call(var(fn), dec, var(y)),
    ]
    for sig in [ab(i, i, tx), ab(pos, i, tx), ab(pos, zero, tx), schema]:
        for body in recursive_bodies:
            for metrics in [[], [var(x)], [val(0)], [T.Hole(n("metric", 99))]]:
                rec = T.Rec(fn, sig, lam(body, x), val(0), decreasing_by=tuple(metrics))
                entries = [*prelude, var_entry(fn, sig), var_entry(g, ab(i, i))]
                for context in [False, True]:
                    yield req("termination", entries, term=encode("term", rec), context=context)
                # The actual body checker includes the declared binding itself;
                # use the lexical prelude, not a second prebound signature.
                if body is not recursive_bodies[8]:
                    yield req(
                        "check",
                        [*prelude, var_entry(g, ab(i, i))],
                        term=encode("term", rec),
                        ty=encode("type", Y.Top()),
                    )
                    yield req("synth", [*prelude, var_entry(g, ab(i, i))], term=encode("term", rec))
    for sig in [two, ab(i, ab(i, zero, tyformal), tx), ab(i, ab(i, i, tyformal), tx)]:
        for body in [
            call(var(fn), dec, var(y)),
            call(var(fn), var(x), op("-", var(y), val(1))),
            call(var(fn), var(x), var(y)),
            call(var(g), dec, var(y)),
            T.If(guard, val(0), call(var(fn), dec, var(y))),
        ]:
            for metrics in [[], [var(x)], [var(x), var(y)]]:
                comp = T.MutualCompanion(g, sig, tuple(metrics), (x, y), lam(val(0), x, y))
                for companions in [(), (comp,), (T.MutualCompanion(g, sig, (), (x, y), None),)]:
                    rec = T.Rec(fn, sig, lam(body, x, y), val(0), decreasing_by=tuple(metrics), companions=companions)
                    entries = [*prelude, var_entry(fn, sig), var_entry(g, sig)]
                    yield req("termination", entries, term=encode("term", rec), context=True)
                    yield req("check", prelude, term=encode("term", rec), ty=encode("type", Y.Top()))
                    yield req("synth", prelude, term=encode("term", rec))
    # Branch evidence and retained/erased relation checks, source actual
    # constructor signatures and dependent field case.
    box = t("Box", ident=70)
    ctor = n("Box_mk", 99)
    boxref = ref(box, app("==", L.LiquidVar(r), app("Box_mk", L.LiquidVar(tx), ident=99)), r)
    ctor_ty = ab(i, boxref, tx)
    bes = [*prelude, ctor_entry(n("Box", 70)), var_entry(ctor, ctor_ty), var_entry(z, box)]
    handlers = [lam(var(x), x), lam(val(1), x), lam(lam(var(y), y), x), val(0)]
    cases = [ab(i, i, tx), ab(pos, i, tx), ab(i, ab(i, i, tyformal), tx), i]
    for handler, case, case_name in itertools.product(
        handlers, cases, [n("case_mk", 90), n("case_missing", 91), n("mk", 90)]
    ):
        args = dict(
            handler=encode("term", handler),
            case=encode("type", case),
            tyname="Box",
            case_name=encode("name", case_name),
            scrut=encode("name", z),
        )
        yield req("branch_evidence", bes, registry=registry, **args)
        yield req("match_obligation", bes, registry=registry, safe_case=encode("type", ab(i, i, tx)), **args)
    for actual, sort, index in itertools.product(
        [
            box,
            t("Box", ident=70, refinements=[Y.LiquidPredicate((x,), app(">", L.LiquidVar(x), lit(0)))]),
            ref(box, lit(True)),
            Y.Top(),
        ],
        [ab(i, b), ab(i, ab(i, b)), i],
        [0, 1],
    ):
        yield req(
            "stored_predicate",
            bes,
            registry=registry,
            actual=encode("type", actual),
            sort=encode("type", sort),
            index=index,
        )


def connected_recursive(ctx, term):
    try:
        result = value(lambda: observe(P.check(ctx, term, Y.Top())))
    except P.CoreTypeCheckingError as exc:
        result = {"error": type(exc).__name__}
    return {"stage": "recursive_constraints", "result": result}


def connected_recursion_corpus():
    from desugar_differential import corpus as sources

    prototype = next(iter(sources()))
    for source in [
        "def f(x:Int):Int:=x+1;",
        "def f(x:Int):{r:Int|r>x}:=x+1;",
        "def f(x:Int):{r:Int|_}:=x+1;",
        "def f(x:Int):{r:Int|r>x}:=x;",
        "def f(n:Int|n>=0):Int decreasing_by [n]:=if n=0 then 1 else n*f(n-1); def main(_:Int):Int:=f 5;",
        "def f(n:Int):Int decreasing_by [n]:=f(n-1); def main(_:Int):Int:=0;",
        "def f(n:Int):{r:Int|r>r} decreasing_by [n]:=f(n-1); def exploit(n:Int):{b:Bool|b}:=let x:=f n in false; def main(_:Int):Int:=0;",
        "def f(n:Int)(m:Int):{r:Int|r>r}:=f n m; def main(_:Int):Int:=0;",
        "def f(n:Int|n>=0)(m:Int|m>=0):Int decreasing_by [n,m]:=if n>0 then f(n-1)m else if m>0 then f n (m-1) else 0;",
        "def f(n:Int|n>=0):Int decreasing_by [n]:=if n=0 then 0 else let p:=n-1 in f p;",
        "def f(n:Int|n>=0):{r:Int|r=n+n} decreasing_by [n]:=if n=0 then 0 else f(n-1)+2;",
        "def f(n:Int|n>=0):Int:=if n=0 then 0 else f(n-1);",
        "def f(n:Int):Int:=f(n-1);",
        "def f(x:Int):Int:=x+1; def g(x:Int):{r:Int|_}:=f x;",
        "def f(x:Int):Int:=x+1; def g(x:Int):{r:Int|r=f x}:=f x;",
        "def f(x:a):a:=x;",
        "def id : forall t:B, forall <p:t -> Bool>, (x:t<p>)->t<p>:=Λ t:B=>Λ <p:t -> Bool>=>fun x=>x;",
    ]:
        yield {
            **prototype,
            "request": {
                **prototype["request"],
                "source": source,
                "lower": True,
                "bind_result": True,
                "check_recursive": True,
                "wellformed": False,
                "subtyping": False,
            },
        }
    # Actual frozen recursion_soundness constructor decrease/nondecrease and
    # mutual group source syntax. Compare generated obligations, not solver
    # acceptance. The scrutinee type is bare, so no auxiliary query is needed.
    extra = [
        """inductive Nat
        | zero : {n:Nat | size n = 0}
        | succ (p:{q:Nat | size q >= 0}) : {n:Nat | size n = size p + 1}
        + size (n:Nat) : Int
        def depth (n:Nat) : Int decreasing_by [size n] :=
          match n with
          | zero => 0
          | succ p => depth p + 1;
        def main (_:Int) : Int := 0""",
        """inductive Nat
        | zero : {n:Nat | size n = 0}
        | succ (p:{q:Nat | size q >= 0}) : {n:Nat | size n = size p + 1}
        + size (n:Nat) : Int
        def loop (n:Nat) : Int decreasing_by [size n] :=
          match n with
          | zero => 0
          | succ p => loop n;
        def main (_:Int) : Int := 0""",
        """inductive T | nil:T | cons(x:Int):T
        def f(t:T):Int:=match t with | T.nil=>0 | T.cons x=>x;""",
        """mutual
        def even(n:{x:Int|x>=0}):Bool decreasing_by [n]:=if n=0 then true else odd(n-1);
        def odd(n:{x:Int|x>=0}):Bool decreasing_by [n]:=if n=0 then false else even(n-1);
        end
        def main(x:Int):Int:=if even 10 then 1 else 0;""",
        """mutual
        def f(n:Int):Int decreasing_by [n]:=g n;
        def g(n:Int):Int decreasing_by [n]:=f(n-1);
        end
        def main(x:Int):Int:=0;""",
        """mutual
        def f(n:Int)(m:Int):{r:Int|r>r}:=g n m;
        def g(n:Int)(m:Int):{r:Int|r>r}:=f n m;
        end
        def main(x:Int):Int:=0;""",
    ]
    extra += [
        """inductive Box a forall <p:a -> Bool>
        | mk (value:a<p>) : (Box a)
        def unwrap : forall a:B, forall <q:a -> Bool>, (b:(Box a<q>)) -> a<q> :=
          Λ a:B => Λ <q:a -> Bool> => fun b => match b with | Box.mk value => value;""",
        """inductive Box forall <p:Int -> Bool>
        | mk (value:Int<p>) : Box
        def unwrap(b:Box):{v:Int|v>0}:=match b with | Box.mk value=>value;""",
        """inductive Nat
        | zero : {n:Nat | size n = 0}
        | succ (p:{q:Nat | size q >= 0}) : {n:Nat | size n = size p + 1}
        + size (n:Nat) : Int
        def impossible(n:{v:Nat|size v>0}):Int:=match n with | Nat.zero=>0 | Nat.succ p=>1;""",
    ]
    for source in extra:
        yield {
            **prototype,
            "request": {
                **prototype["request"],
                "source": source,
                "lower": True,
                "bind_result": True,
                "check_recursive": True,
                "wellformed": False,
                "subtyping": False,
            },
        }


def array_entailment_corpus():
    """Solver-returned values and the actual lexical projection before SMT."""
    from aeon.core.types import t_int, t_bool, t_float, t_string

    a, x, y = n("a", 19), n("x", 20), n("y", 21)
    arr, arr_other = n("Array", 81), n("Array", 82)
    size = n("Array_size", 91)
    i, b, f, s = t_int, t_bool, t_float, t_string
    positive = ref(i, app(">", L.LiquidVar(x), lit(0)), x)
    nested = t("Array", i, ident=81)

    def array(element, ident=81):
        return t("Array", element, ident=ident)

    sig = Y.TypePolymorphism(a, Y.Kind.STAR, ab(array(Y.TypeVar(a)), i, x))
    declarations = [
        ctor_entry(arr, [a], [Y.Kind.STAR]),
        ctor_entry(arr_other, [a], [Y.Kind.STAR]),
    ]
    old = fresh_counter.counter
    fresh_counter.counter = 2000
    try:
        operators = [var_entry(n(op), P.prim_op(n(op))) for op in [">", ">=", "==", "&&", "+"]]
    finally:
        fresh_counter.counter = old
    operators += [var_entry(x, i)]
    good = var_entry(size, sig, "uninterpreted")
    contexts = [
        declarations + operators,
        declarations + operators + [good],
        declarations + operators + [good, var_entry(n("Array_size", 92), ab(array(i, 82), i), "uninterpreted")],
        declarations + operators + [good, var_entry(n("Array_size", 93), ab(array(i), i), "uninterpreted")],
        declarations + operators + [var_entry(size, ab(array(i), ref(i, lit(True))), "uninterpreted")],
        declarations + operators + [var_entry(size, sig, "variable")],
        operators,
    ]
    values = [
        [],
        [0],
        [1, 2],
        [1, -2],
        [True, False],
        [1.0, 2.0],
        ["é", "😀"],
        [1, "wrong"],
        [None],
        [[1], [2, 3]],
        [[1], [True]],
        [[[]]],
        [[], []],
        [2**128, -(2**128)],
        [0.0, -0.0],
        [True, 1],
        [1, [2]],
        None,
        1,
        "not a list",
    ]
    types = [
        array(i),
        array(b),
        array(f),
        array(s),
        array(positive),
        array(nested),
        array(array(positive)),
        array(i, 82),
        array(i, 0),
        t("Array", ident=81),
        t("Array", i, i, ident=81),
        array(Y.Top()),
    ]
    loc = FileLocation("solver-array.ae", (4, 8), (4, 14))
    for k, entries in enumerate(contexts):
        for ty in types:
            for val in values:
                term = T.Literal(val, ty, loc)
                yield req("synth", entries, term=encode("term", term))
                # Also prove length as a real checker obligation, not an
                # unconditional success returned by the array-specific rule.
                if k == 1 and ty in types[:7] and isinstance(val, list):
                    for length in (len(val), len(val) + 1):
                        expected = ref(ty, app("==", app("Array_size", L.LiquidVar(y), ident=91), lit(length)), y)
                        yield req("check", entries, term=encode("term", term), ty=encode("type", expected))
    # Lexical assumptions, exact type identities and retained function contracts.
    fn, p = n("f", 27), n("p", 31)
    refined = ref(i, app("==", L.LiquidVar(y), L.LiquidVar(x)), y)
    fun = Y.AbstractionType(x, positive, refined, multiplicity=M.M1, loc=loc)
    reflected = {
        "name": encode("name", fn),
        "data": {
            "category": "reflected",
            "ty": encode("type", fun),
            "params": encode("names", [x]),
            "body": encode("liquid", app("+", L.LiquidVar(x), lit(1))),
        },
    }
    variants = [
        var_entry(x, i),
        var_entry(x, positive),
        var_entry(y, refined),
        var_entry(y, nested),
        var_entry(x, Y.TypeVar(a)),
        var_entry(x, Y.Top()),
        var_entry(fn, fun),
        var_entry(n("+"), fun),
        var_entry(n("+", 2), fun),
        var_entry(fn, ab(fun, i)),
        var_entry(fn, sig),
        var_entry(fn, Y.RefinementPolymorphism(p, ab(i, b), fun)),
        var_entry(p, ab(i, b), "refinement"),
        var_entry(p, i, "refinement"),
        good,
        var_entry(size, i, "uninterpreted"),
        reflected,
        type_entry(a, Y.Kind.STAR),
        declarations[0],
        var_entry(y, Y.ExistentialType(((x, i),), i)),
    ]
    for j, entry in enumerate(variants):
        for later in [
            [],
            [var_entry(x, i)],
            [good],
            [reflected],
            [var_entry(p, ab(i, b), "refinement")],
            [variants[(j + 3) % len(variants)]],
        ]:
            for goal in [
                S.ctrue,
                S.cfalse,
                V.LiquidConstraint(app(">", L.LiquidVar(x), lit(0))),
                V.LiquidConstraint(app("==", L.LiquidVar(x), L.LiquidVar(y))),
            ]:
                yield req("entailment_context", declarations + operators + [entry] + later, vc=enc_c(goal))


def qualifier_corpus():
    i, b = Y.t_int, Y.t_bool
    a, x, y, z, p = [n(s, j + 40) for j, s in enumerate(["a", "x", "y", "z", "p"])]
    av = Y.TypeVar(a)
    xv, yv, zv = map(L.LiquidVar, [x, y, z])
    hole = Y.LiquidHornApplication(n("h", 82), [(xv, i)])
    atoms = [
        app(">", xv, lit(0)),
        app("<=", yv, lit(42)),
        app("==", zv, xv),
        app("||", lit(False), app("!=", xv, yv)),
        hole,
        lit(True),
        lit(False),
        app("&&", app(">", xv, lit(0)), app("&&", hole, app("<=", yv, lit(42)))),
        app("&&", xv),
        L.LiquidHole(),
    ]
    list_a, list_i = t("List", av, ident=81), t("List", i, ident=81)
    set_a = t("Set", av)
    measure = Y.TypePolymorphism(a, Y.Kind.STAR, ab(list_a, set_a))
    # Exact IDs of logical names retained, membership shape matching by
    # source text across type constructors/type variables.
    entries = [
        var_entry(n("xs", 100), t("List", v("a", 222), ident=82)),
        var_entry(x, av),
        var_entry(y, v("a", 222)),
        var_entry(z, i),
        var_entry(n("ys", 101), list_i),
        var_entry(n("elems", 97), measure, "uninterpreted"),
        var_entry(n("Set_excluded", 98), measure, "uninterpreted"),
        var_entry(n("not_unary", 99), ab(list_a, ab(av, set_a))),
        var_entry(n("elems_int", 96), ab(list_i, t("Set", i))),
    ]
    goal_types = [
        None,
        ref(i, atoms[7], x),
        ab(ref(i, atoms[0], x), ref(i, atoms[1], y)),
        t("Box", ref(i, atoms[0], x), refinements=[L.LiquidPredicate((x,), atoms[3])]),
        Y.TypePolymorphism(a, Y.Kind.BASE, ref(i, atoms[1], y)),
        Y.RefinementPolymorphism(p, ab(ref(i, atoms[0], x), b), ref(i, atoms[2], z)),
        Y.ExistentialType(((x, ref(i, atoms[1], y)),), ref(i, atoms[0], x)),
    ]
    ann = T.Annotation(T.Literal(1, ref(i, atoms[2], z)), ref(i, atoms[0], x))
    ignored = T.Annotation(T.Literal(0, i), ref(i, app("<", xv, lit(123)), x))
    terms = [
        None,
        ann,
        T.Application(ann, ann),
        T.Abstraction(x, ann),
        T.Let(x, ann, ann),
        T.If(ann, ann, ann),
        T.TypeAbstraction(a, Y.Kind.BASE, ann),
        T.TypeApplication(ann, ref(i, atoms[1], y)),
        T.RefinementApplication(ann, ignored),
        T.RefinementAbstraction(p, ab(i, b), ignored),
        T.Rec(x, ref(i, atoms[1], y), ann, ann, decreasing_by=[ignored]),
        T.Literal([1, 2], t("Array", ref(i, atoms[1], y))),
    ]
    for context in [
        [],
        entries,
        entries + [var_entry(x, ref(i, atoms[7], x))],
        [
            var_entry(x, ref(i, atoms[0], x)),
            var_entry(y, ref(i, atoms[1], y), "uninterpreted"),
            var_entry(p, ab(ref(i, atoms[2], z), b), "refinement"),
        ],
    ]:
        for goal in goal_types:
            for term in terms:
                for max_atoms in [None, 0, 1, 4, 512, -1]:
                    yield req(
                        "qualifiers",
                        context,
                        goal=None if goal is None else encode("type", goal),
                        term=None if term is None else encode("term", term),
                        max_atoms=max_atoms,
                    )
    # Error behavior, duplicate atoms with distinct locations, signed zero.
    for p0 in atoms:
        yield req("qualifiers", [var_entry(x, ref(i, p0, x))], goal=None, term=None, max_atoms=512)
    one = app(">", xv, lit(0))
    two = L.LiquidApp(n(">"), [xv, lit(0)], FileLocation("q.ae", (1, 1), (1, 5)))
    for pred in [app("&&", one, two), app("&&", app("==", xv, lit(0.0)), app("==", xv, lit(-0.0)))]:
        yield req("qualifiers", [var_entry(x, ref(i, pred, x))], goal=None, term=None, max_atoms=512)


def connected_entailment(ctx, term):
    records = []
    while isinstance(term, T.Rec):
        if term.var_name.name.startswith("port_"):

            def projection(val):
                try:
                    return value(lambda: observe(entailment_context(ctx, P.check(ctx, val, term.var_type))))
                except P.CoreTypeCheckingError as exc:
                    return {"error": type(exc).__name__}

            projected = projection(term.var_value)
            try:
                atoms = extract_qualifier_atoms(ctx)
                qualifiers = {
                    "value": sorted(
                        (encode("liquid", a) for a in atoms),
                        key=lambda a: json.dumps(a, ensure_ascii=False, sort_keys=True, separators=(",", ":")),
                    )
                }
            except TypeError as exc:
                qualifiers = {"error": type(exc).__name__}
            base = Y.base(term.var_type)
            candidates = []
            if isinstance(base, Y.TypeConstructor) and base.name.name == "Array":
                for items in [[], [1, 2], [True]]:
                    candidates.append(projection(T.Literal(items, base, term.var_value.loc)))
            records.append([encode("name", term.var_name), projected, qualifiers, candidates])
        ctx = ctx.with_var(term.var_name, term.var_type)
        term = term.body
    return {"stage": "entailment_context", "records": records}


def connected_entailment_corpus():
    from desugar_differential import corpus as sources
    from pathlib import Path

    prototype = next(iter(sources()))
    for r in connected_checker_corpus():
        yield {**r, "request": {**r["request"], "check_bodies": False, "check_entailment": True}}
    for source in [
        "import Array; def port_values:{a:(Array Int)|Array.size a=2}:=?h;",
        "import Array; def port_values:{a:(Array Int)|Array.size a=1}:=?h;",
        "import Array; def port_values:(Array {v:Int|v>0}):=?h;",
        "import Array; def port_values:(Array (Array Int)):=?h;",
        "import Array; def port_values:(Array Bool):=?h;",
        "import Array; def port_length(borrow a:(Array Int)):Int:=Array.length a;",
        "import List; def port_length(xs:(List Int)):Int:=List.length xs;",
    ]:
        yield {
            **prototype,
            "request": {
                **prototype["request"],
                "source": source,
                "package": str(Path(__file__).resolve().parents[2] / "aeon"),
                "lower": True,
                "bind_result": True,
                "check_entailment": True,
                "wellformed": False,
            },
        }
