"""Actual source flattening, guarded contracts and specialization.

The independent oracle instruments the real flatten generator at its
canonical-clause construction boundary before actual reflection. It never
copies the flatten logic and never claims these clauses have been proved.
"""

import itertools
import json
from unittest.mock import patch
import random

from aeon.compilation.session import CompilationSession
from aeon.core import liquid as L, types as Y
from aeon.utils.name import fresh_counter
from aeon.utils.location import FileLocation
from aeon.verification import smt as S, vcs as V, reflection as R
from aeon.verification.constructor_registry import register_constructors, register_measures
from ast_differential import encode, decode
from subtyping_differential import enc_c, dec_c
from core_typing_differential import n, t, v, vr, ref, ab, app, lit


def scope_wire(ctx):
    return {
        "sorts": ctx.sorts,
        "functions": [[k, encode("type", ty)] for k, ty in ctx.functions.items()],
        "variables": [[k, encode("type", ty)] for k, ty in ctx.variables.items()],
        "premises": encode("liquids", ctx.premises),
        "reflected": [
            [k, [encode("names", params), encode("liquid", body)]]
            for k, (params, body) in ctx.reflected_functions.items()
        ],
    }


def scope_from_wire(ctx):
    if ctx is None:
        return S.SMTContext(["Top"], {}, {}, [], {})
    return S.SMTContext(
        ctx["sorts"],
        {k: decode("type", ty) for k, ty in ctx["functions"]},
        {k: decode("type", ty) for k, ty in ctx["variables"]},
        decode("liquids", ctx["premises"]),
        {k: (tuple(decode("names", p)), decode("liquid", b)) for k, (p, b) in ctx["reflected"]},
    )


def flatten_at(c, ctx, phase):
    records = []
    original = S.CanonicConstraint

    def record(scope, pos):
        clause = original(scope, pos)
        records.append(
            {
                "scope": scope_wire(scope),
                "premise": encode("liquid", clause.premise),
                "conclusion": encode("liquid", pos),
            }
        )
        return clause

    def no_specialize(term, funcs, _vars, reflected, _spec):
        return term, funcs, reflected

    # Source actual traversal + contract extraction + specialization. We
    # disable only downstream reflection/PLE, and optionally specialization
    # and contract injection to characterize the preceding two seams.
    from contextlib import ExitStack

    with ExitStack() as stack:
        stack.enter_context(patch.object(S, "CanonicConstraint", record))
        stack.enter_context(patch.object(R, "needs_guarded_evaluation", lambda _: False))
        stack.enter_context(patch.object(S, "ple_unfold_fixpoint", lambda term, _: term))
        if phase in ("scoped", "contracts"):
            stack.enter_context(patch.object(S, "_specialize_liquid_term", no_specialize))
        if phase == "scoped":
            stack.enter_context(patch.object(S, "_refined_return_contracts", lambda *args: []))
        list(S.flatten(c, ctx))
    return records


def horn_candidate_wire(term):
    """Compare complete logical ASTs, ignoring only source location."""

    def strip_locs(v):
        if isinstance(v, dict):
            return {k: strip_locs(x) for k, x in v.items() if k != "loc"}
        if isinstance(v, list):
            return [strip_locs(x) for x in v]
        return v

    return strip_locs(encode("liquid", term))


def oracle(r):
    r = r["request"]
    a = r["action"]
    old = fresh_counter.counter
    fresh_counter.counter = 0
    try:
        with CompilationSession().activate():
            reg = r.get("registry", {})
            for ty, names in reg.get("groups", {}).items():
                register_constructors(ty, names, reg.get("parameter_counts", {}).get(ty, 0), reg.get("fields", {}))
            for ty, names in reg.get("measures", {}).items():
                register_measures(ty, names, structural=reg.get("structural_measures", {}).get(ty, []))
            ctx = scope_from_wire(r.get("scope"))

            if a["kind"] == "shared_constructor":
                import z3
                from aeon.verification.smt_datatypes import constructors_for_env

                expr = decode("liquid", a["expr"])
                try:
                    expected = [S.get_sort(decode("type", ty)) for ty in a["expected"]]
                    memo = {}
                    env = constructors_for_env()
                    actual = [S._translate_at_sort(expr, sort, env, memo) for sort in expected]
                    result = [
                        [str(value.sort()), value.sort() == sort] for value, sort in zip(actual, expected, strict=True)
                    ]
                except (z3.Z3Exception, AssertionError, KeyError, TypeError, ValueError, AttributeError):
                    result = "unsupported"
                return {"result": {"value": result}}

            if a["kind"] == "expand_sets":
                from aeon.verification.set_macros import expand_abstract_sets

                p, c, extra = expand_abstract_sets(
                    decode("liquid", a["premise"]), decode("liquid", a["conclusion"]), ctx.variables, ctx.functions
                )
                return {
                    "result": {
                        "value": {
                            "premise": encode("liquid", p),
                            "conclusion": encode("liquid", c),
                            "extra_vars": [[name, encode("type", ty)] for name, ty in extra.items()],
                        }
                    }
                }

            if a["kind"] == "horn":
                from aeon.verification import horn as H
                from core_typing_differential import ctx as typing_context
                import z3

                c = dec_c(a["vc"])
                tc = None if a["entries"] is None else typing_context(a["entries"])
                atoms = None if a["atoms"] is None else frozenset(decode("liquids", a["atoms"]))
                try:
                    if a["initial"]:
                        assignment = H.build_initial_assignment(c, tc, atoms)
                        status = "initial"
                    else:
                        assignment = H.horn_assignment(c, tc, atoms)
                        status = "valid" if H.solve(c, tc, atoms) else "invalid"
                    result = {
                        "assignment": [
                            [
                                encode("name", n),
                                sorted(
                                    (horn_candidate_wire(q) for q in qs),
                                    key=lambda v: json.dumps(
                                        v, ensure_ascii=False, sort_keys=True, separators=(",", ":")
                                    ),
                                ),
                            ]
                            for n, qs in assignment.items()
                        ],
                        "status": status,
                    }
                except (z3.Z3Exception, AssertionError, KeyError, TypeError, ValueError, AttributeError):
                    result = {"assignment": [], "status": "unsupported"}
                return {"result": {"value": result}}

            if a["kind"] == "verify":
                return {"result": {"value": {"status": source_verdict(dec_c(a["vc"]), ctx, a["timeout_ms"])}}}

            def action():
                match a["kind"]:
                    case "guarded":
                        return R.needs_guarded_evaluation(ctx.reflected_functions)
                    case "ple":
                        return encode(
                            "liquid",
                            S.ple_unfold_fixpoint(decode("liquid", a["expr"]), ctx.reflected_functions, a["max_steps"]),
                        )
                    case "reflection":
                        records = []
                        original = S.CanonicConstraint

                        def record(sc, pos):
                            clause = original(sc, pos)
                            records.append(
                                {
                                    "mode": "guarded"
                                    if R.needs_guarded_evaluation(sc.reflected_functions)
                                    else "acyclic",
                                    "clause": {
                                        "scope": scope_wire(sc),
                                        "premise": encode("liquid", clause.premise),
                                        "conclusion": encode("liquid", pos),
                                    },
                                }
                            )
                            return clause

                        with (
                            patch.object(S, "CanonicConstraint", record),
                            patch.object(R, "evaluate_reflections", lambda sc, *_: sc),
                        ):
                            list(S.flatten(dec_c(a["vc"]), ctx))
                        return records
                    case "flatten":
                        return flatten_at(dec_c(a["vc"]), ctx, a["phase"])
                    case "rename":
                        return enc_c(
                            S.rename_constraint(dec_c(a["vc"]), decode("name", a["old"]), decode("name", a["new"]))
                        )
                    case "contracts":
                        return encode("liquids", S._refined_return_contracts(decode("liquid", a["expr"]), ctx))
                    case "contract":
                        result = S._refined_return_contract(decode("liquid", a["expr"]), decode("type", a["ty"]))
                        return None if result is None else encode("liquid", result)
                    case "mangle":
                        return S._mangle_sort_name(decode("type", a["ty"]))
                    case "specialize_type":
                        return encode(
                            "type",
                            S._specialize_type(
                                decode("type", a["ty"]), {k: decode("type", v) for k, v in a["subst"].items()}
                            ),
                        )
                    case "term_type":
                        result = S._term_base_type(decode("liquid", a["expr"]), ctx.variables, ctx.functions)
                        return None if result is None else encode("type", result)
                    case "specialize_terms":
                        spec = {}
                        terms = []
                        for term in decode("liquids", a["terms"]):
                            term, funcs, reflected = S._specialize_liquid_term(
                                term, ctx.functions, ctx.variables, ctx.reflected_functions, spec
                            )
                            ctx.functions = funcs
                            ctx.reflected_functions = reflected
                            terms.append(term)
                        return {"terms": encode("liquids", terms), "scope": scope_wire(ctx)}
                    case _:
                        raise AssertionError(a["kind"])

            try:
                result = {"value": action()}
            except (AssertionError, ValueError, IndexError) as e:
                result = {"error": type(e).__name__}
            except Exception as e:
                if type(e) is not Exception or not str(e).startswith("Unable to liquefy "):
                    raise
                result = {"error": "Exception"}
            return {"result": result, "fresh": str(fresh_counter.counter)}
    finally:
        fresh_counter.counter = old


def req(kind, scope=None, registry=None, **kw):
    return {
        "op": "smt_prepare",
        "request": {
            "scope": None if scope is None else scope_wire(scope),
            "registry": {
                "groups": {},
                "parameter_counts": {},
                "fields": {},
                "measures": {},
                "structural_measures": {},
                **(registry or {}),
            },
            "action": {"kind": kind, **kw},
        },
    }


def cases():
    i, b, f, s, u = Y.t_int, Y.t_bool, Y.t_float, Y.t_string, Y.t_unit
    x, y, z, p, a, c = [n(s, idx) for s, idx in zip(["x", "y", "z", "p", "a", "b"], [1, 2, 3, 7, 9, 10])]
    xv, yv, zv = map(L.LiquidVar, [x, y, z])
    fn, gn, read, ctor = [n(s, idx) for s, idx in zip(["f", "g", "Array_get", "Pair_mk"], [70, 71, 72, 73])]
    loc = FileLocation("scope.ae", (1, 3), (4, 7))
    positive = ref(i, app(">", xv, lit(0)), x)
    post = ref(i, app("==", zv, app("+", xv, lit(1))), z)
    dep = ab(positive, post, x)
    bottom = ab(positive, ref(i, lit(False), z), x)
    curried = ab(positive, ab(ref(i, app(">", yv, xv), y), ref(i, app("==", zv, app("+", xv, yv)), z), y), x)
    av = t("a", ident=9)
    bv = t("b", ident=10)

    def arr(x):
        return t("Array", x, ident=81)

    def pair(a, b):
        return t("Pair", a, b, ident=82)

    def copy(a):
        return t("Copy", a, ident=83)

    generic = ab(av, av, x)
    genpair = ab(av, ab(bv, pair(av, bv), y), x)
    select = ab(pair(av, bv), av, x)
    identity = ab(av, ref(av, app("==", zv, xv), z), x)
    read_sig = ab(copy(av), ab(arr(av), ab(i, av, y), x), p)
    funcs = {str(fn): dep, str(gn): curried, str(read): read_sig, str(ctor): genpair}
    refs = {str(read): ((p, x, y), app("__array_get", xv, yv))}
    types = {str(x): i, str(y): i, str(z): arr(i), str(n("q", 8)): pair(i, b), str(n("ev", 14)): copy(i)}
    scope = S.SMTContext(["Top"], funcs, types, [app(">", xv, lit(0))], refs)
    reg = {
        "groups": {"Pair": ["Pair_mk"], "Nat": ["Nat_zero", "Nat_succ"]},
        "parameter_counts": {"Pair": 2, "Nat": 0},
        "fields": {"Pair_mk": ["#0", "#1"], "Nat_zero": [], "Nat_succ": ["Nat"]},
    }
    apps = [
        app("f", xv, ident=70),
        app("f", lit(0), ident=70),
        app("g", xv, yv, ident=71),
        app("g", xv, ident=71),
        app("f", app("g", xv, yv, ident=71), ident=70),
        app("f", vr("out", 44), ident=70),
        app("Array_get", zv, lit(0), ident=72),
        app("Array_get", vr("ev", 14), zv, lit(0), ident=72),
        app("Pair_mk", lit(3), lit(True), ident=73),
        app("Pair_mk", lit(True), lit(3), ident=73),
        app("$field:Pair_mk:0", vr("q", 8)),
        app("$field:Pair_mk:1", vr("q", 8)),
        app("$is:Nat_zero:0", xv),
        app("$field:Pair_mk:4", vr("q", 8)),
        app("$field:Pair_mk:-1", vr("q", 8)),
        app("$field:Pair_mk:0"),
        app("=", xv, lit(3)),
        app("native", xv),
        app("?", xv),
        app("String_len", lit("abc")),
        lit(1),
        lit(1.0),
        lit(True),
        lit("é"),
        lit(None),
        xv,
        yv,
        zv,
        vr("not_in_scope", 9),
    ]
    schemas = [
        dep,
        bottom,
        curried,
        generic,
        genpair,
        select,
        identity,
        read_sig,
        ab(i, i, x),
        ab(i, ref(i, lit(True), z), x),
        ab(i, ref(i, app("unknown_fun", xv), z), x),
        ab(i, ref(i, Y.LiquidHornApplication(n("h", 6), [(xv, i)]), z), x),
        ab(i, ref(i, app("==", zv, vr("unknown_value", 77)), z), x),
        ab(i, ref(i, app("==", zv, vr("Nat_zero", 42)), z), x),
    ]
    for term in apps:
        yield req("term_type", scope, reg, expr=encode("liquid", term))
        for sig in schemas:
            if isinstance(term, L.LiquidApp):
                yield req("contract", scope, reg, expr=encode("liquid", term), ty=encode("type", sig))
    extra_scopes = [
        scope,
        S.SMTContext(["Top"], {str(fn): generic, str(gn): identity}, types, [], {}),
        S.SMTContext(["Top"], {str(fn): select, str(gn): genpair}, types, [], {}),
        S.SMTContext(["Top"], {str(fn): bottom}, types, [app("f", lit(9), ident=70)], {}),
        S.SMTContext(["Top"], {str(fn): schemas[-2]}, types, [], {}),
        S.SMTContext(["Top"], {str(fn): schemas[-1]}, types, [], {}),
        S.SMTContext(["Top"], {str(read): read_sig}, types, [], {}),
        S.SMTContext(["Top"], {str(read): read_sig}, types, [], refs),
    ]
    for sc in extra_scopes:
        for term in apps:
            yield req("contracts", sc, reg, expr=encode("liquid", term))
        for term in apps:
            for next_term in [None, apps[6], apps[8], apps[9]]:
                ts = [term] if next_term is None else [term, next_term]
                yield req("specialize_terms", sc, reg, terms=encode("liquids", ts))
    ts = [
        i,
        b,
        f,
        s,
        u,
        av,
        bv,
        pair(av, bv),
        pair(i, arr(i)),
        arr(v("a", 9)),
        arr(ref(av, lit(True))),
        t("Arr", ident=2**100),
        v("α", 4),
        Y.Top(),
        positive,
        dep,
        curried,
        read_sig,
        Y.TypePolymorphism(a, Y.Kind.BASE, genpair),
        Y.RefinementPolymorphism(p, ab(i, b), identity),
        Y.ExistentialType(((x, i),), av),
    ]
    maps = [
        {},
        {"a": i},
        {"a": b, "b": i},
        {"a": pair(i, b), "b": arr(i)},
        {"Int": s},
        {"α": i},
        {"a": v("a", 9)},
        {"a": Y.Top()},
    ]
    for ty in ts:
        yield req("mangle", ty=encode("type", ty))
        for subst in maps:
            yield req("specialize_type", ty=encode("type", ty), subst={k: encode("type", v) for k, v in subst.items()})

    def goal(p):
        return V.LiquidConstraint(p, loc)

    def imp(name, base, pred, seq):
        return V.Implication(name, base, pred, seq, loc)

    def decl(name, ty, seq, refinement=False):
        return V.UninterpretedFunctionDeclaration(name, ty, seq, is_refinement=refinement)

    goals = [
        V.LiquidConstraint(lit(True)),
        V.LiquidConstraint(lit(False)),
        goal(app(">", xv, lit(0))),
        goal(app("==", app("f", xv, ident=70), lit(1))),
        goal(app("==", app("Array_get", zv, lit(0), ident=72), lit(1))),
        goal(app("==", app("Pair_mk", lit(3), lit(True), ident=73), vr("q", 8))),
    ]
    shapes = []
    for g in goals:
        shapes.extend(
            [
                g,
                imp(x, i, lit(True), g),
                imp(x, i, lit(False), g),
                imp(x, v("a", 9), lit(True), g),
                imp(z, arr(v("a", 9)), lit(True), g),
                imp(x, i, app(">", xv, lit(0)), imp(x, i, app(">", xv, yv), g)),
                V.Conjunction(imp(x, i, lit(True), g), imp(x, i, lit(True), g), loc),
                V.Conjunction(imp(x, i, lit(True), g), imp(y, i, lit(True), g), loc),
                imp(x, i, lit(True), V.Conjunction(imp(x, i, lit(True), g), imp(x, i, lit(True), g), loc)),
                decl(fn, dep, g),
                decl(fn, curried, g),
                decl(fn, ab(ab(i, i), i), g),
                decl(p, ab(i, b), g, True),
                V.ReflectedFunctionDeclaration(fn, dep, (x,), app("+", xv, lit(1)), g),
                V.ReflectedFunctionDeclaration(read, read_sig, (p, x, y), app("__array_get", xv, yv), g),
                V.TypeVarDeclaration(a, g),
                imp(x, Y.Top(), lit(True), g),
                imp(x, i, lit(True), decl(fn, dep, g)),
                imp(x, i, lit(True), V.ReflectedFunctionDeclaration(fn, dep, (x,), app("+", xv, lit(1)), g)),
            ]
        )
    # Collision-only renaming with repeated siblings, function symbols and
    # initial scope already using the first generated fresh name.
    for shape in shapes:
        for sc in [None, scope, S.SMTContext(["Top"], {str(x): dep}, {str(n("x", 2)): i}, [], {})]:
            for phase in ["scoped", "contracts", "prepared"]:
                yield req("flatten", sc, reg, vc=enc_c(shape), phase=phase)
        for old, new in [(x, y), (y, x), (x, n("x", 99)), (fn, gn), (p, n("p", 99))]:
            yield req("rename", None, reg, vc=enc_c(shape), old=encode("name", old), new=encode("name", new))
    rng = random.Random(3471)
    for _ in range(250):
        c = rng.choice(goals)
        for _ in range(rng.randrange(1, 6)):
            nm = rng.choice([x, y, z, fn, n("x", 0), n("x", 4)])
            opt = rng.randrange(4)
            if opt == 0:
                c = imp(
                    nm,
                    rng.choice([i, b, pair(i, b), arr(i)]),
                    rng.choice([lit(True), lit(False), app("==", xv, yv)]),
                    c,
                )
            elif opt == 1:
                c = decl(nm, rng.choice(schemas), c)
            elif opt == 2:
                c = V.ReflectedFunctionDeclaration(
                    nm, rng.choice([dep, curried, generic]), (x,), app("+", xv, lit(1)), c
                )
            else:
                c = V.Conjunction(c, rng.choice(goals), loc)
        yield req("flatten", scope, reg, vc=enc_c(c), phase=rng.choice(["scoped", "contracts", "prepared"]))


def reflection_cases():
    i = Y.t_int
    x, y, z = n("x", 14), n("y", 15), n("z", 16)
    f, g, h = n("f", 70), n("g", 71), n("h", 72)
    xv, yv, zv = map(L.LiquidVar, [x, y, z])
    fty = ab(i, i, x)
    gty = ab(i, ab(i, i, y), x)
    ref_cases = [
        {},
        {str(f): ((x,), app("+", xv, lit(1)))},
        {str(f): ((x,), app("g", xv, lit(2), ident=71)), str(g): ((x, y), app("+", xv, yv))},
        {str(f): ((x,), app("f", xv, ident=70))},
        {str(f): ((x,), app("f", app("+", xv, lit(1)), ident=70))},
        {str(f): ((x,), app("g", xv, lit(1), ident=71)), str(g): ((x, y), app("f", yv, ident=70))},
        {str(f): ((x,), app("$is:Nat_zero:0", xv))},
        {str(f): ((x,), app("$field:Nat_succ:0", xv))},
        {str(f): ((x,), app("$is:Nat_zero:0", xv, ident=8))},
        {str(f): ((x,), app("ite", app(">", xv, lit(0)), xv, lit(0)))},
        {
            str(f): ((x,), app("g", xv, lit(1), ident=71)),
            str(g): ((x, y), app("h", app("+", xv, yv), ident=72)),
            str(h): ((x,), app("*", xv, lit(2))),
        },
        {str(f): ((x,), app("+", xv, xv))},
    ]
    terms = [
        xv,
        lit(2),
        app("f", xv, ident=70),
        app("f", lit(2), ident=70),
        app("g", xv, yv, ident=71),
        app("f", app("g", xv, lit(2), ident=71), ident=70),
        app("f", app("f", xv, ident=70), ident=70),
        app("f", xv, yv, ident=70),
        app("f", ident=70),
        app("==", app("f", xv, ident=70), app("f", yv, ident=70)),
        app("g", yv, xv, ident=71),
    ]
    for refs in ref_cases:
        sc = S.SMTContext(["Top"], {str(f): fty, str(g): gty, str(h): fty}, {str(x): i, str(y): i, str(z): i}, [], refs)
        yield req("guarded", sc)
        for t0 in terms:
            for steps in [0, 1, 2, 6]:
                yield req("ple", sc, expr=encode("liquid", t0), max_steps=steps)
            yield req("reflection", sc, vc=enc_c(V.LiquidConstraint(t0)))
    # Source bounded growth test: a recursive expansion is only inspected as
    # raw PLE, never accepted as guarded recursive proof.
    sc = S.SMTContext(
        ["Top"],
        {str(f): fty},
        {str(x): i},
        [],
        {str(f): ((x,), app("+", app("f", xv, ident=70), app("f", xv, ident=70)))},
    )
    yield req("ple", sc, expr=encode("liquid", app("f", xv, ident=70)), max_steps=20)


def source_verdict(vc, ctx=None, timeout_ms=1000):
    """Use actual source flatten and translate, and native Python Z3
    as the independent oracle; compare proof status, not witness choices."""
    import z3

    try:
        for clause in S.flatten(vc, ctx):
            query = S.translate(clause)
            if query is False:
                continue
            solver = z3.Solver()
            solver.set(timeout=timeout_ms)
            solver.add(query)
            verdict = solver.check()
            if verdict == z3.sat:
                return "invalid"
            if verdict == z3.unknown:
                return "unknown"
        return "valid"
    except (
        z3.Z3Exception,
        AssertionError,
        KeyError,
        TypeError,
        ValueError,
        ZeroDivisionError,
        AttributeError,
        OverflowError,
    ):
        return "unsupported"


def validity_cases():
    i, b, s, u = Y.t_int, Y.t_bool, Y.t_string, Y.t_unit
    x, y, z, p, q, r = n("x", 14), n("y", 15), n("z", 16), n("p", 17), n("q", 18), n("r", 19)
    xv, yv, zv, pv, qv, rv = map(L.LiquidVar, [x, y, z, p, q, r])

    f = n("f", 70)

    def ar(elem):
        return t("Array", elem, ident=81)

    def goal(l):
        return V.LiquidConstraint(l)

    def verify(l, sc=None, vc=None):
        return req("verify", sc, vc=enc_c(goal(l) if vc is None else vc), timeout_ms=1000)

    sc = S.SMTContext(["Top"], {}, {str(x): i, str(y): i, str(z): i, str(p): b, str(q): b}, [], {})
    for a, c in itertools.product([-9, -3, -1, 0, 1, 2, 7, 2**95], [-5, -2, -1, 1, 2, 5]):
        for op, expected in [("/", a // c), ("%", a % c), ("+", a + c), ("-", a - c), ("*", a * c)]:
            yield verify(app("==", app(op, lit(a), lit(c)), lit(expected)))
            yield verify(app("==", app(op, lit(a), lit(c)), lit(expected + 1)))
    for l in [
        app("==", app("+", xv, lit(0)), xv),
        app("==", app("-", xv, xv), lit(0)),
        app("==", app("*", xv, lit(2)), app("+", xv, xv)),
        app("==", app("*", xv, lit(2)), xv),
        app("==", app("/", lit(1), lit(0)), lit(1)),
        app("==", app("%", lit(1), lit(0)), lit(1)),
        app("-->", app("&&", pv, qv), pv),
        app("-->", pv, qv),
        app("||", pv, app("!", pv)),
        app("&&", pv, app("!", pv)),
        app("==", app("ite", pv, xv, yv), app("ite", pv, xv, yv)),
        app("==", app("ite", pv, xv, yv), xv),
    ]:
        yield verify(l, sc)
    for x0 in ["", "simple", "é😀", "\x00", "\\u{41}", "󰀀", "line\nfeed"]:
        import z3

        length = z3.simplify(z3.Length(z3.StringVal(x0))).as_long()
        yield verify(app("==", app("String_len", lit(x0)), lit(length)))
        yield verify(app("==", app("String_len", lit(x0)), lit(length + 1)))
    string_sc = S.SMTContext(["Top"], {}, {str(x): s, str(y): s, str(z): u}, [app("==", xv, lit("é😀"))], {})
    for l in [
        app("==", app("String_len", xv), lit(2)),
        app("==", xv, yv),
        app("==", zv, lit(None)),
        app("!=", zv, lit(None)),
        app("==", lit(None), lit(None)),
    ]:
        yield verify(l, string_sc)
    # Guarded postcondition with a second parameter dependent on the first;
    # call appears in premise only. Match direct and let-bound #378 shapes.
    pos = ref(i, app(">", xv, lit(0)), x)
    dep = ref(i, app(">", yv, xv), y)
    post = ref(i, app("==", rv, app("+", xv, yv)), r)
    sig = ab(pos, ab(dep, post, y), x)
    call = app("f", xv, yv, ident=70)
    for guards in [[app(">", xv, lit(0)), app(">", yv, xv)], [app(">", xv, lit(0))], [app(">", yv, xv)], []]:
        sc2 = S.SMTContext(
            ["Top"], {str(f): sig}, {str(x): i, str(y): i, str(z): i}, guards + [app("==", zv, call)], {}
        )
        yield verify(app("==", zv, app("+", xv, yv)), sc2)
        yield verify(app(">", zv, xv), sc2)
        yield verify(app("==", zv, lit(42)), sc2)
    for ty in [sig, ab(i, ab(i, i, y), x), ab(i, ab(i, ref(i, lit(False), r), y), x)]:
        sc2 = S.SMTContext(["Top"], {str(f): ty}, {str(x): i, str(y): i}, [app(">", xv, lit(0)), app(">", yv, xv)], {})
        yield verify(app("==", call, app("+", xv, yv)), sc2)
        yield verify(lit(False), sc2)
    sc2 = S.SMTContext(
        ["Top"], {str(f): ab(i, i, x)}, {str(x): i, str(y): i}, [], {str(f): ((x,), app("+", xv, lit(1)))}
    )
    yield verify(app("==", app("f", xv, ident=70), app("+", xv, lit(1))), sc2)
    yield verify(app("==", app("f", xv, ident=70), xv), sc2)
    # Nested and symbolic native finite sequences.
    arr = app("__array_literal", lit(5), lit(9), lit(11), lit(17))
    cat = app("__array_concat", app("__array_literal", lit(1)), arr)
    sc3 = S.SMTContext(
        ["Top"], {}, {str(x): i, str(z): ar(i)}, [app(">=", xv, lit(0)), app("<", xv, lit(4)), app("==", zv, arr)], {}
    )
    for index, _ in enumerate([5, 9, 11, 17]):
        expected = [5, 9, 11, 17][index]
        yield verify(app("==", app("__array_get", arr, lit(index)), lit(expected)))
        yield verify(app("==", app("__array_get", arr, lit(index)), lit(expected + 1)))
    for expr, expected in [
        (app("__array_size", arr), 4),
        (app("__array_size", cat), 5),
        (app("__array_get", cat, lit(3)), 11),
        (app("__array_size", zv), 4),
    ]:
        yield verify(app("==", expr, lit(expected)), sc3)
        yield verify(app("==", expr, lit(expected + 1)), sc3)
    for l in [
        app(">=", app("__array_get", arr, xv), lit(5)),
        app("<", app("__array_get", arr, xv), lit(17)),
        app("==", app("__array_get", arr, xv), app("__array_get", zv, xv)),
        app("==", app("__array_get", arr, lit(4)), lit(0)),
        app("==", app("__array_get", app("__array_literal", arr, cat), lit(1)), cat),
    ]:
        yield verify(l, sc3)
    for typ, values in [(b, [True, False]), (s, ["é😀", "a"])]:
        ar0 = app("__array_literal", *(lit(v) for v in values))
        yield verify(app("==", app("__array_size", ar0), lit(len(values))))
        yield verify(app("==", app("__array_get", ar0, lit(1)), lit(values[1])))
    set_a = app("Set_sng", lit(3))
    set_b = app("Set_sng", lit(7))
    cup = app("Set_cup", set_a, set_b)
    for l in [
        app("Set_mem", lit(3), cup),
        app("Set_mem", lit(0), cup),
        app("Set_sub", set_a, cup),
        app("Set_sub", cup, set_a),
        app("Set_mem", lit(3), app("Set_dif", cup, set_b)),
        app("Set_mem", lit(7), app("Set_dif", cup, set_b)),
        app("==", set_a, app("Set_cap", cup, set_a)),
    ]:
        yield verify(l)
    # Actual source VC binder traversal, repeated sibling scope, independent
    # clauses and conditional domains.
    for l in [app(">", xv, lit(0)), app(">=", xv, lit(1)), app("==", xv, lit(2))]:
        c0 = V.Implication(x, i, app(">", xv, lit(0)), goal(l))
        yield verify(l, vc=c0)
        yield verify(l, vc=V.Conjunction(c0, c0))


def connected_smt(ctx, term, horn=False, trace_reachability=False):
    from aeon.typechecking import typeinfer as P
    from aeon.typechecking.entailment import entailment_context
    from aeon.core import terms as T

    local = ctx
    current = term
    while isinstance(current, T.Rec):
        if current.var_name.name == "port_values":
            base = Y.base(current.var_type)
            if isinstance(base, Y.TypeConstructor) and base.name.name == "Array":
                results = []
                samples = [[], [1, 2], [1, -2], [True, False], [[1], [2, 3]], [[1], [True]]]
                if base.args and Y.base(base.args[0]) == Y.t_float:
                    samples = [[], [0.1, 0.2], [0.1, -0.2], [0.0], [1, 2], [True, False]]
                for items in samples:
                    literal = T.Literal(items, base, current.var_value.loc)
                    try:
                        c = P.check(local, literal, current.var_type)
                    except (P.CoreTypeCheckingError, AssertionError, ValueError) as e:
                        results.append({"status": "type_error", "result": {"error": type(e).__name__}})
                        continue
                    try:
                        vc = entailment_context(local, c)
                    except (AssertionError, ValueError) as e:
                        results.append({"status": "projection_error", "result": {"error": type(e).__name__}})
                        continue
                    results.append({"status": source_verdict(vc)})
                return {"stage": "native_array_values", "results": results}
        local = local.with_var(current.var_name, current.var_type)
        current = current.body
    auxiliary = []
    actual_entailment = P.entailment

    def trace(ctx, goal):
        try:
            result = actual_entailment(ctx, goal)
        except Exception:
            auxiliary.append(False)
            raise
        auxiliary.append(result)
        return result

    def traced(result):
        if trace_reachability:
            result["auxiliary"] = auxiliary
        return result

    try:
        if trace_reachability:
            with patch.object(P, "entailment", trace):
                vc = P.check(ctx, term, Y.top)
        else:
            vc = P.check(ctx, term, Y.top)
    except (P.CoreTypeCheckingError, AssertionError, ValueError) as e:
        result = {"stage": "core_check", "result": {"error": type(e).__name__}}
        if trace_reachability and type(e).__name__ == "UnreachablePatternError":
            from ast_differential import encode_location

            result["loc"] = encode_location(e.position())
        return traced(result)
    try:
        projected = entailment_context(ctx, vc)
    except (AssertionError, ValueError) as e:
        return {"stage": "projection", "result": {"error": type(e).__name__}}
    if horn:
        from aeon.verification import horn as H
        import z3

        try:
            status = "valid" if H.solve(projected, typing_ctx=ctx) else "invalid"
        except (z3.Z3Exception, AssertionError, KeyError, TypeError, ValueError, AttributeError):
            status = "unsupported"
        return traced({"stage": "native_horn", "status": status})
    return {"stage": "native_smt", "status": source_verdict(projected)}


def connected_smt_corpus():
    import ast
    from pathlib import Path
    from desugar_differential import corpus as sources

    prototype = next(iter(sources()))
    root = Path(__file__).resolve().parents[2]
    tree = ast.parse((root / "tests/native_refinement_recursion_test.py").read_text())
    programs = []
    for fn in tree.body:
        if isinstance(fn, ast.FunctionDef) and fn.name.startswith("test_"):
            for node in fn.body:
                if (
                    isinstance(node, ast.Assign)
                    and isinstance(node.value, ast.Constant)
                    and isinstance(node.value.value, str)
                ):
                    programs.append(node.value.value)
    programs += [
        "def main(x:Int):{r:Int|r=x+1}:=x+1;",
        "def main(x:Int):{r:Int|r>x}:=x;",
        "def main(x:{v:Int|v>=0}):{r:Int|r>=0}:=x+1;",
        "def main(x:Int):{r:Int|r>=0}:=x+1;",
        "def main(x:Int):{r:Int|r>=0}:=if x>=0 then x else 0-x;",
        "def main(x:Int):{r:Int|r>=0}:=if x>=0 then x else x;",
        "def main(_:Int):{r:Int|r = (0-3)}:=7 / (0-3);",
        "def main(_:Int):{r:Int|r = 3}:=7 / (0-3);",
        "def main(_:Int):{r:Int|r = (0-2)}:=(0-7) % (0-5);",
        "def main(_:Int):{r:Int|r = 2}:=(0-7) % (0-5);",
        "def main(_:Int):{r:Int|r = 0}:=1/0;",
        "def main(x:Int):Int:=let 1 y:=x in y;",
        "import Array; def port_values:{a:(Array Int)|Array.size a=2}:=?h;",
        "import Array; def port_values:{a:(Array Int)|Array.size a=1}:=?h;",
        "import Array; def port_values:(Array {v:Int|v>0}):=?h;",
        "import Array; def port_values:(Array (Array Int)):=?h;",
        "import Array; def port_values:(Array Bool):=?h;",
    ]
    for source in programs:
        yield {
            **prototype,
            "request": {
                **prototype["request"],
                "source": source,
                "package": str(root / "aeon"),
                "lower": True,
                "bind_result": True,
                "check_smt": True,
                "wellformed": False,
            },
        }


def guarded_validity_cases():
    i = Y.t_int
    x, y = n("x", 14), n("y", 15)
    xv, yv = L.LiquidVar(x), L.LiquidVar(y)
    f, g = n("f", 70), n("g", 71)
    nonnegative = ref(i, app(">=", xv, lit(0)), x)
    positive = ref(i, app(">", xv, lit(0)), x)
    fty = ab(nonnegative, i, x)
    decrement = app("-", xv, lit(1))
    body = app("ite", app("==", xv, lit(0)), lit(0), app("+", lit(1), app("f", decrement, ident=70)))
    mutual_f = app("ite", app("==", xv, lit(0)), lit(0), app("+", lit(1), app("g", decrement, ident=71)))
    mutual_g = app("ite", app("==", xv, lit(0)), lit(0), app("+", lit(1), app("f", decrement, ident=70)))
    for functions, reflections in [
        ({str(f): fty}, {str(f): ((x,), body)}),
        ({str(f): ab(positive, i, x)}, {str(f): ((x,), body)}),
        ({str(f): fty, str(g): fty}, {str(f): ((x,), mutual_f), str(g): ((x,), mutual_g)}),
    ]:
        for premises in [[], [app("==", xv, lit(3))], [app(">", xv, lit(0))]]:
            sc = S.SMTContext(["Top"], functions, {str(x): i, str(y): i}, premises, reflections)
            for actual, expect in [(lit(0), 0), (lit(1), 1), (lit(3), 3), (lit(5), 5), (xv, 3)]:
                for r in [expect, expect + 1]:
                    yield req(
                        "verify",
                        sc,
                        vc=enc_c(V.LiquidConstraint(app("==", app("f", actual, ident=70), lit(r)))),
                        timeout_ms=1000,
                    )
    # A two-parameter recursive call with swapped formal identities must
    # instantiate simultaneously, not sequentially capture the other actual.
    ty = ab(nonnegative, ab(nonnegative, i, y), x)
    swap = app("ite", app("==", xv, lit(0)), yv, app("f", yv, app("-", xv, lit(1)), ident=70))
    sc = S.SMTContext(
        ["Top"],
        {str(f): ty},
        {str(x): i, str(y): i},
        [app("==", xv, lit(0)), app("==", yv, lit(1))],
        {str(f): ((x, y), swap)},
    )
    for args, expect in [([lit(0), lit(4)], 4), ([lit(1), lit(2)], 0), ([yv, xv], 0)]:
        for r in [expect, expect + 1]:
            yield req(
                "verify",
                sc,
                vc=enc_c(V.LiquidConstraint(app("==", app("f", *args, ident=70), lit(r)))),
                timeout_ms=1000,
            )


def unicode_cases():
    # U+1C8A was assigned after the reference's Unicode 15.0. A native
    # library with newer Unicode tables must not treat it as a lowercase
    # polymorphic placeholder when Python 3.12 does not.
    for name in ["α", "\u1c8a", "ñ", "A"]:
        fun = n("f", 70)
        x = n("x", 14)
        ty = ab(t(name, ident=5), t(name, ident=5), x)
        ctx = S.SMTContext(["Top"], {str(fun): ty}, {}, [], {})
        yield req("specialize_terms", ctx, terms=encode("liquids", [app("f", lit(1), ident=70)]))


def real_validity_cases():
    """Use actual source SMT translation for raw IEEE and symbolic Real cases.

    Compare the exact decimal coefficient in the solver, not a rounded model
    or a tolerance. Each host-literal test and each symbolic test crosses a
    different boundary of Python's _translate_liq.
    """
    import math
    import struct
    from decimal import Decimal

    f, i = Y.t_float, Y.t_int
    x, y, j, h = n("x", 14), n("y", 15), n("j", 16), n("h", 70)
    xv, yv, jv = map(L.LiquidVar, (x, y, j))

    def prove(goal, premises=(), functions=None, variables=None):
        sc = S.SMTContext(["Top"], functions or {}, variables or {str(x): f, str(y): f, str(j): i}, list(premises), {})
        return req("verify", sc, vc=enc_c(V.LiquidConstraint(goal)), timeout_ms=1000)

    for a, b in itertools.product([-7.0, -0.0, 0.1, 0.2, 1.5, 7.0], [-8.0, 0.0, 0.3, 2.5]):
        for op, result in [("+", a + b), ("-", a - b), ("*", a * b)]:
            yield prove(app("==", app(op, lit(a), lit(b)), lit(result)))
            yield prove(app("!=", app(op, lit(a), lit(b)), lit(result)))
        for op in ["<", "<=", ">", ">=", "==", "!="]:
            yield prove(app(op, lit(a), lit(b)))
        if b != 0:
            # Python host division is NOT used here. Known exact fractions of
            # binary-friendly inputs and raw decimal coercion are checked by
            # the source oracle instead of assuming host a / b is the target.
            yield prove(app("==", app("/", lit(a), lit(b)), lit(a / b)))
        else:
            yield prove(app("==", app("/", lit(a), lit(b)), lit(0.0)))
    yield prove(app("!=", app("+", lit(0.1), lit(0.2)), lit(0.3)))
    yield prove(app("==", app("+", xv, lit(0.2)), lit(0.3)), [app("==", xv, lit(0.1))])
    yield prove(app("==", app("/", lit(7.0), lit(-8.0)), lit(-0.875)))
    yield prove(app("==", app("%", lit(7.0), lit(-8.0)), lit(0.0)))
    for value in [math.inf, -math.inf, math.nan]:
        # Host-only comparison does not call RealVal; coercion does.
        for op in ["==", "!=", "<", ">="]:
            yield prove(app(op, lit(value), lit(value)))
            yield prove(app(op, xv, lit(value)))
        yield prove(app("==", app("/", lit(value), lit(1.0)), lit(1.0)))
    for k in [2**53, 2**53 + 1, -(2**53 + 1), 2**80 + 1, 10**400]:
        for op in ["==", "<", ">=", "+"]:
            expr = app(op, lit(k), lit(9007199254740992.0))
            yield prove(app("==", expr, lit(0.0)) if op == "+" else expr)
    # Exact Python repr roundtrips across the whole finite exponent range,
    # including subnormal and adjacent representable values. The test divides
    # neither with Python nor with a rounded Float to form the expected value.
    rng = random.Random(49024)
    values = [
        0.1,
        -0.0,
        1e23,
        1e-300,
        1e300,
        5e-324,
        float.fromhex("0x1.fffffffffffffp1023"),
        math.nextafter(1.0, 0.0),
        math.nextafter(1.0, 2.0),
        1.0000000000000002,
    ]
    while len(values) < 160:
        v0 = struct.unpack(">d", rng.getrandbits(64).to_bytes(8, "big"))[0]
        if math.isfinite(v0):
            values.append(v0)
    # Every asymmetric power-of-two rounding boundary whose nearest decimal
    # at repr precision fails to roundtrip, plus sampled adjacent floats.
    from fractions import Fraction

    for exponent in range(-1074, 1024):
        value = math.ldexp(1.0, exponent)
        d = Decimal(str(value)).normalize()
        scale = d.as_tuple().exponent
        coeff = int(d.scaleb(-scale))
        nearest = round(Fraction(value) / Fraction(10) ** scale)
        if nearest != coeff:
            values.extend((value, -value))
        if exponent % 113 == 0:
            values.extend((value, math.nextafter(value, 0.0), math.nextafter(value, math.inf)))
    for v0 in values:
        numerator, denominator = Decimal(str(v0)).as_integer_ratio()
        premise = [app("==", xv, lit(v0))]
        product = app("*", xv, lit(denominator))
        yield prove(app("==", product, lit(numerator)), premise)
        yield prove(app("==", product, lit(numerator + 1)), premise)
    for a, b in [(0.1, 0.2), (-7.0, 8.0), (1e-10, 2.0), (5e-324, 1.0)]:
        premise = [app("==", xv, lit(a)), app("==", yv, lit(b))]
        for op in ["+", "-", "*", "/", "<", ">=", "=="]:
            expr = app(op, xv, yv)
            if op in ["+", "-", "*", "/"]:
                yield prove(app("==", expr, app(op, lit(a), lit(b))), premise)
            else:
                yield prove(expr, premise)
    # Native first-order calls and symbolic sequence read preserve SMT values
    # after coercion, rather than accidentally resuming host float arithmetic.
    arr = app("__array_literal", lit(0.1), lit(0.2))
    selected = app("__array_get", arr, jv)
    concat = app("__array_concat", arr, arr)
    for premises in [
        [app("==", jv, lit(0))],
        [app("==", jv, lit(1))],
        [app(">=", jv, lit(0)), app("<", jv, lit(2))],
        [],
    ]:
        for goal in [
            app("==", selected, lit(0.1)),
            app(">", selected, lit(0.0)),
            app("==", app("+", selected, lit(0.2)), lit(0.3)),
            app("==", app("__array_get", concat, app("+", jv, lit(2))), selected),
        ]:
            yield prove(goal, premises)
    yield prove(app("==", app("+", app("__array_get", arr, lit(0)), lit(0.2)), lit(0.3)))
    yield prove(app("==", app("+", app("ite", lit(True), lit(0.1), lit(0.2)), lit(0.2)), lit(0.3)))
    fn = {str(h): ab(f, f, x)}
    for v0 in [lit(0.1), lit(1), xv, jv]:
        call = app("h", v0, ident=70)
        yield prove(app("==", call, lit(0.3)), [app("==", call, lit(0.3))], fn)
        yield prove(app("==", call, lit(0.4)), [app("==", call, lit(0.3))], fn)


def connected_real_corpus():
    import ast
    from pathlib import Path
    from desugar_differential import corpus as sources

    proto = next(iter(sources()))
    root = Path(__file__).resolve().parents[2]
    tree = ast.parse((root / "tests/division_by_zero_test.py").read_text())
    programs = []
    for fn in tree.body:
        if isinstance(fn, ast.FunctionDef) and fn.name.startswith("test_float_"):
            for node in ast.walk(fn):
                if isinstance(node, ast.Constant) and isinstance(node.value, str) and "def " in node.value:
                    programs.append(node.value)
    programs += [
        "def f(x:Float):{r:Float|r = x + 0.1}:=x + 0.1; def main(_:Int):Int:=0;",
        "def f(x:Float):{r:Float|r = x + 0.2}:=x + 0.1; def main(_:Int):Int:=0;",
        "def f(x:{v:Float|v>=0.0}):{r:Float|r>=0.0}:=x*2.0; def main(_:Int):Int:=0;",
        "def f(x:Float):{r:Float|r>=0.0}:=x*2.0; def main(_:Int):Int:=0;",
        "def main(_:Int):{r:Float|r=0.875}:=7.0/8.0;",
        "def main(_:Int):{r:Float|r=0.876}:=7.0/8.0;",
        "def f(x:Float):Float:=x/0.0; def main(_:Int):Int:=0;",
        "import Array; def port_values:(Array {v:Float|v>0.0}):=?h;",
        "import Array; def port_values:{a:(Array Float)|Array.size a=2}:=?h;",
    ]
    programs += [
        (root / "examples/probabilistic" / f"normal_below_7_{kind}.ae").read_text() for kind in ("good", "bad")
    ]
    for source in programs:
        yield {
            **proto,
            "request": {
                **proto["request"],
                "source": source,
                "package": str(root / "aeon"),
                "lower": True,
                "bind_result": True,
                "check_smt": True,
                "wellformed": False,
            },
        }


def datatype_validity_cases():
    """Actual source flatten/translate/Z3 oracle, with explicit registry data."""
    i, b, u, f = Y.t_int, Y.t_bool, Y.t_unit, Y.t_float
    x, y, z, w = [n(name, idx) for idx, name in enumerate(("x", "y", "z", "w"), 14)]
    xv, yv, zv, wv = map(L.LiquidVar, (x, y, z, w))
    groups = {"Nat": ["Nat_zero", "Nat_succ"], "List": ["List_nil", "List_cons"], "Tree": ["Tree_leaf", "Tree_branch"]}
    fields = {"Nat_succ": ["Nat"], "List_cons": ["#0", "List"], "Tree_branch": ["Tree", "Tree"]}
    measures = {"Nat": ["Nat_size", "Nat_weight"], "List": ["List_size"], "Tree": ["Tree_size"]}
    structural = {"Nat": ["Nat_size"], "List": ["List_size"], "Tree": ["Tree_size"]}
    reg = {
        "groups": groups,
        "fields": fields,
        "parameter_counts": {"Nat": 0, "List": 1, "Tree": 0},
        "measures": measures,
        "structural_measures": structural,
    }
    nat = t("Nat")
    li, lb, lf = t("List", i, ident=78), t("List", b, ident=79), t("List", f, ident=80)
    zero, nil, leaf = [L.LiquidVar(n(name, 0)) for name in ("Nat_zero", "List_nil", "Tree_leaf")]

    def prove(goal, variables=None, premises=(), functions=None, sorts=("Top",), registry=reg):
        scope = S.SMTContext(list(sorts), functions or {}, variables or {}, list(premises), {})
        return req("verify", scope, registry, vc=enc_c(V.LiquidConstraint(goal)), timeout_ms=1000)

    def succ(v0):
        return app("Nat_succ", v0)

    def cons(a, v0):
        return app("List_cons", a, v0)

    # Type declarations in the source sorts list force exact Nat and Tree
    # materialization even for entirely ground queries.
    nums = [zero]
    for _ in range(5):
        nums.append(succ(nums[-1]))
    for j, a in enumerate(nums):
        for k, c in enumerate(nums):
            for op in ("==", "!="):
                yield prove(app(op, a, c), sorts=("Top", "Nat"))
            yield prove(app("==", app("Nat_size", a), lit(k)), sorts=("Top", "Nat"))
        for goal in [
            app("$is:Nat_zero:0", a),
            app("$is:Nat_succ:0", a),
            app("==", app("$field:Nat_succ:0", a), nums[max(j - 1, 0)]),
        ]:
            yield prove(goal, sorts=("Top", "Nat"))
        # Wrong selector on zero is unconstrained, not an asserted equation.
        yield prove(app("==", app("$field:Nat_succ:0", zero), a), sorts=("Top", "Nat"))
    tr = app("Tree_branch", leaf, leaf)
    tr2 = app("Tree_branch", tr, tr)
    for v0, sz in [(leaf, 0), (tr, 1), (tr2, 3)]:
        for goal in [
            app("==", app("Tree_size", v0), lit(sz)),
            app("==", app("Tree_size", v0), lit(sz + 1)),
            app("$is:Tree_branch:0", v0),
        ]:
            yield prove(goal, sorts=("Top", "Tree"))
    for v0 in nums[:4]:
        for guard in [app("==", xv, v0), app("$is:Nat_zero:0", xv), app("$is:Nat_succ:0", xv)]:
            for goal in [
                app("==", xv, v0),
                app("==", app("Nat_size", xv), lit(0)),
                app("$is:Nat_zero:0", xv),
                app("==", app("Nat_size", v0), lit(1)),
            ]:
                yield prove(goal, {str(x): t("Nat", ident=9501)}, [guard])
    # Different monomorphic instances and head binder identities. Both typed
    # nil occurrences are actually consumed at their own sort (and each
    # selector/measure sees its argument's actual native datatype).
    for types, vals in [
        ([li, lb], [lit(3), lit(True)]),
        ([lb, li], [lit(False), lit(7)]),
        ([li, lf], [lit(1), lit(0.1)]),
        ([lf, li], [lit(0.2), lit(2)]),
    ]:
        vars_ = {str(x): types[0], str(y): types[1]}
        for px, py in [
            (nil, nil),
            (cons(vals[0], nil), nil),
            (nil, cons(vals[1], nil)),
            (cons(vals[0], nil), cons(vals[1], nil)),
        ]:
            premises = [app("==", xv, px), app("==", yv, py)]
            for goal in [
                app("==", xv, nil),
                app("==", nil, yv),
                app("==", app("List_size", xv), lit(0)),
                app("==", app("List_size", yv), lit(1)),
                app("$is:List_cons:0", xv),
                app("$is:List_nil:0", yv),
                app("==", app("$field:List_cons:0", xv), vals[0]),
                app("==", app("$field:List_cons:0", yv), vals[1]),
                app("==", app("$field:List_cons:1", xv), nil),
                app("==", app("$field:List_cons:1", yv), nil),
                app("==", xv, yv),
            ]:
                yield prove(goal, vars_, premises)
        # Native uninterpreted functions consume monomorphic constructors via
        # declared domain; both sides of the goal must use the right sort.
        funcs = {str(z): ab(types[0], i, x), str(w): ab(types[1], i, y)}
        premises = [app("==", app("z", nil, ident=16), lit(1)), app("==", app("w", nil, ident=17), lit(2))]
        for goal in [
            app("==", app("z", nil, ident=16), lit(1)),
            app("==", app("w", nil, ident=17), lit(2)),
            app("==", app("z", nil, ident=16), app("w", nil, ident=17)),
        ]:
            yield prove(goal, functions=funcs, premises=premises)
    # Unlike separate JSON occurrences, this action translates the single
    # decoded object repeatedly inside one native/source context and memo.
    for expected in [[li, lb, li], [lb, li, lb], [lf, li, lf], [li, t("List", i, ident=99), lb]]:
        yield req(
            "shared_constructor",
            registry=reg,
            expr=encode("liquid", nil),
            expected=[encode("type", ty) for ty in expected],
        )
    # Actual source guarded reflection selects a constructor branch with
    # native datatype recognizers. Recursive equations are admitted only
    # on the justified branch; the unknown branch is left opaque.
    formal = n("arg", 95)
    fv = L.LiquidVar(formal)
    fn = n("count", 96)
    fn_ty = ab(nat, i, formal)
    recursive = app(
        "ite", app("$is:Nat_zero:0", fv), lit(0), app("+", lit(1), app("count", app("$field:Nat_succ:0", fv), ident=96))
    )
    simple = app("ite", app("$is:Nat_zero:0", fv), lit(7), lit(9))
    for body, base, step in [(recursive, 0, 1), (simple, 7, 9)]:
        for j, v0 in enumerate(nums[:4]):
            expected = j if body is recursive else (base if j == 0 else step)
            for actual, guards in [(v0, []), (xv, [app("==", xv, v0)])]:
                sc = S.SMTContext(["Top", "Nat"], {str(fn): fn_ty}, {str(x): nat}, guards, {str(fn): ((formal,), body)})
                for value in (expected, expected + 1):
                    yield req(
                        "verify",
                        sc,
                        reg,
                        vc=enc_c(V.LiquidConstraint(app("==", app("count", actual, ident=96), lit(value)))),
                        timeout_ms=1000,
                    )
    # Nullary constructors shadowed with local Int/Unit bindings: the typed
    # scalar remains a normal variable, never a free datatype constructor.
    shadow = n("List_nil", 9509)
    for ty, value in [(i, lit(7)), (u, lit(None))]:
        for goal in [
            app("==", L.LiquidVar(shadow), value),
            app("!=", L.LiquidVar(shadow), value),
            app("==", lit(1), lit(2)),
        ]:
            yield prove(
                goal, {str(shadow): ty, str(x): li}, [app("==", L.LiquidVar(shadow), value), app("==", xv, nil)]
            )
    # Non-structural measure with a declared signature remains uninterpreted,
    # including a misleading canonical spelling and both negative controls.
    for name in ("Nat_weight", "Nat_size"):
        no_struct = {**reg, "structural_measures": {}}
        sig = ab(nat, i, x)
        funcs = {name: sig}
        for v0 in nums[:3]:
            for result in (0, 1, 2):
                call = app(name, v0)
                for premises in ([], [app("==", call, lit(2))]):
                    yield prove(
                        app("==", call, lit(result)),
                        premises=premises,
                        functions=funcs,
                        sorts=("Top", "Nat"),
                        registry=no_struct,
                    )
    # Source opaque names preserve full identity. Lowercase/non-uppercase
    # sorts use Int fallback as in get_sort; registered under-applied List
    # remains opaque, so only referenced opaque constants gain Distinct.
    for a, c in [
        (t("Token", ident=23), t("Token", ident=23)),
        (t("Token", ident=23), t("Token", ident=24)),
        (t("Box", i, ident=23), t("Box", b, ident=23)),
        (t("État"), t("État")),
        (t("a"), t("_opaque")),
        (t("List"), t("List")),
    ]:
        for goal in [app("==", xv, xv), app("==", xv, yv), app("!=", xv, yv)]:
            yield prove(goal, {str(x): a, str(y): c})
    opaque = {"groups": {"Token": ["Token_a", "Token_b"]}, "parameter_counts": {"Token": 1}}
    ca, cb = n("Token_a", 1), n("Token_b", 2)
    for goal in [app("==", L.LiquidVar(ca), L.LiquidVar(cb)), app("!=", L.LiquidVar(ca), L.LiquidVar(cb))]:
        yield prove(goal, {str(ca): t("Token"), str(cb): t("Token")}, registry=opaque)
    # Parameter fields retain their actual sorts; opaque open/under-applied
    # carriers do not accidentally become the fully instantiated datatype.
    pair_reg = {"groups": {"Pair": ["Pair_mk"]}, "parameter_counts": {"Pair": 2}, "fields": {"Pair_mk": ["#0", "#1"]}}
    for types, values in [((i, b), (lit(7), lit(True))), ((b, i), (lit(False), lit(4))), ((f, i), (lit(0.1), lit(9)))]:
        pair = t("Pair", *types, ident=109)
        actual = app("Pair_mk", *values)
        for goal in [
            app("==", xv, actual),
            app("$is:Pair_mk:0", xv),
            app("==", app("$field:Pair_mk:0", xv), values[0]),
            app("==", app("$field:Pair_mk:1", xv), values[1]),
            app("!=", app("$field:Pair_mk:0", xv), values[0]),
        ]:
            yield prove(goal, {str(x): pair}, [app("==", xv, actual)], registry=pair_reg)
    open_list = t("List", Y.TypeVar(n("a", 9501)), ident=9502)
    for ty in [open_list, t("List"), t("List", i, b)]:
        yield prove(app("==", xv, xv), {str(x): ty})
        yield prove(app("==", xv, yv), {str(x): ty, str(y): ty})
    # Z3 rejects a datatype without any well-founded inhabitant; malformed
    # field skeletons are explicit translation failures rather than proofs.
    for bad in [
        {"groups": {"Loop": ["Loop_next"]}, "fields": {"Loop_next": ["Loop"]}},
        {"groups": {"Loop": ["Loop_next"]}, "fields": {"Loop_next": ["#1"]}, "parameter_counts": {"Loop": 0}},
    ]:
        yield prove(app("==", xv, yv), {str(x): t("Loop"), str(y): t("Loop")}, registry=bad)
    # Unicode version boundary: U+1C89 is uppercase in newer Unicode,
    # but unassigned in Python 3.12's frozen Unicode 15.0.
    for name in ["Ᲊ", "État", "Ωmega", "ǅ"]:
        for goal in [app("==", xv, lit(7)), app("==", xv, xv)]:
            yield prove(goal, {str(x): t(name)})
    # Frozen get_sort classifies Bool as concrete but encodes BOTH Set Bool
    # and Set Int as Array(Int, Bool). Pin the real behavior, not the comment.
    sb = t("Set", b)
    si = t("Set", i)
    singleton = app("Set_sng", lit(1))
    empty = L.LiquidVar(n("Set_empty", 0))
    for ty in (sb, si):
        for goal in [
            app("==", xv, yv),
            app("!=", xv, yv),
            app("Set_mem", lit(1), xv),
            app("Set_mem", lit(2), xv),
            app("Set_mem", lit(True), xv),
            app("Set_mem", zv, xv),
            app("Set_sub", empty, xv),
            app("Set_sub", xv, empty),
        ]:
            yield prove(goal, {str(x): ty, str(y): si, str(z): b}, [app("==", xv, singleton), app("==", yv, singleton)])
    yield prove(app("==", app("Set_sng", lit(True)), empty))
    yield prove(app("Set_mem", lit(True), singleton))
    # Source initial scope has actual opaque nominal types, with no constructor
    # declarations; same-sort functions preserve exact equality, distinct
    # parameter instantiations and uppercase names don't alias.
    for ty in [t("Token", ident=22), t("Pair", i, b, ident=32), t("Ω"), t("a")]:
        fn = {str(z): ab(ty, ty, x)}
        for goal in [app("==", app("z", xv, ident=16), xv), app("==", app("z", xv, ident=16), app("z", yv, ident=16))]:
            yield prove(goal, {str(x): ty, str(y): ty}, [app("==", xv, yv)], fn)


def connected_datatype_corpus():
    from pathlib import Path
    from desugar_differential import corpus as sources

    proto = next(iter(sources()))
    root = Path(__file__).resolve().parents[2]
    programs = [
        "open List\ndef main (x:Int) : Int := if empty (cons 1 nil) then 1 else 0;",
        "open List\ndef f(x:Int):{r:(List Int)|List.size r = 1}:=cons x nil; def main(_:Int):Int:=0;",
        "open List\ndef f(x:Int):{r:(List Int)|List.size r = 2}:=cons x nil; def main(_:Int):Int:=0;",
        "open List\ndef f(x:Bool):{r:(List Bool)|List.size r = 1}:=cons x nil; def main(_:Int):Int:=0;",
        "open List\ndef f(x:Bool):{r:(List Bool)|List.size r = 0}:=cons x nil; def main(_:Int):Int:=0;",
    ]
    for measure, leaf, increment in [("size", 0, 1), ("cardinality", 0, 1), ("size", 1, 1), ("size", 0, 2)]:
        program = f"""
inductive Counter
| zero : {{v:Counter | {measure} v = {leaf}}}
| next (tail:Counter) : {{v:Counter | {increment} + {measure} tail = {measure} v}}
+ {measure} (v:Counter) : Int
"""
        for result in [leaf + 2 * increment, leaf + 2 * increment + 1]:
            programs.append(
                program
                + f"\ndef f(_:Int):{{r:Counter|Counter.{measure} r = {result}}}:=Counter.next (Counter.next Counter.zero); def main(_:Int):Int:=0;"
            )
    for source in programs:
        yield {
            **proto,
            "request": {
                **proto["request"],
                "source": source,
                "package": str(root / "aeon"),
                "lower": True,
                "bind_result": True,
                "check_smt": True,
                "wellformed": False,
            },
        }


def set_macro_cases():
    """Frozen macro AST/extra-vars and actual native/source Z3 validity."""
    i, b, f = Y.t_int, Y.t_bool, Y.t_float
    x, y, s, q, fn, g = [n(name, idx) for idx, name in enumerate(("x", "y", "s", "q", "elts", "f"), 70)]
    xv, yv, sv, qv = map(L.LiquidVar, (x, y, s, q))
    empty = L.LiquidVar(n("Set_empty", 0))

    def singleton(v0):
        return app("Set_sng", v0)

    def cup(a, b):
        return app("Set_cup", a, b)

    def cap(a, b):
        return app("Set_cap", a, b)

    def dif(a, b):
        return app("Set_dif", a, b)

    def member(a, b):
        return app("Set_mem", a, b)

    def eq(a, b):
        return app("==", a, b)

    def ne(a, b):
        return app("!=", a, b)

    def conj(a, b):
        return app("&&", a, b)

    def macro(p, c, sc):
        return req("expand_sets", sc, premise=encode("liquid", p), conclusion=encode("liquid", c))

    def prove(c, sc):
        return req("verify", sc, vc=enc_c(V.LiquidConstraint(c)), timeout_ms=1000)

    abstract = [t("a"), t("Token", ident=23), f, t("List", i, ident=44), Y.TypeVar(n("u", 712))]
    for element in [i, b, *abstract]:
        st = t("Set", element)
        sc = S.SMTContext(["Top"], {}, {str(x): element, str(y): element, str(s): st, str(q): st}, [], {})
        # Source's shape inference is intentionally not an eager typechecker.
        values = [
            empty,
            sv,
            qv,
            singleton(xv),
            singleton(yv),
            cup(singleton(xv), sv),
            cap(cup(sv, qv), singleton(yv)),
            dif(sv, singleton(xv)),
            dif(cup(sv, qv), cap(sv, qv)),
        ]
        for a, b0 in itertools.product(values, repeat=2):
            for op in ("==", "!="):
                yield macro(lit(True), app(op, a, b0), sc)
            if a is b0 or a is values[0] or b0 is values[1]:
                yield macro(eq(a, b0), member(xv, cup(a, b0)), sc)
        for a in values:
            for v0 in [xv, yv, lit(1), lit(0.1), lit(True)]:
                yield macro(lit(True), member(v0, a), sc)
            for goal in [
                eq(cup(a, empty), a),
                ne(cup(a, empty), a),
                eq(cup(a, sv), cup(sv, a)),
                member(xv, dif(a, singleton(xv))),
                member(xv, cap(a, singleton(xv))),
                app("Set_sub", a, sv),
            ]:
                yield prove(goal, sc)
        # Shared skolem across both premise and conclusion; no separate witness
        # of disequality, and the original goal (last-first traversal) chooses
        # the element carrier. Actual accepted/rejected VCs, not intended algebra.
        for premises in [[], [member(xv, sv)], [eq(sv, qv)], [ne(sv, qv)], [eq(sv, empty)], [eq(sv, singleton(yv))]]:
            test = S.SMTContext(["Top"], {}, sc.variables, premises, {})
            p = lit(True) if not premises else premises[0]
            for goal in [
                eq(cup(singleton(xv), sv), sv),
                eq(cup(sv, qv), cup(qv, sv)),
                eq(dif(sv, sv), empty),
                ne(singleton(xv), empty),
                member(xv, sv),
                ne(sv, qv),
            ]:
                yield macro(p, goal, test)
                yield prove(goal, test)
    # Exact nested typed function application, refinement-polymorphism and
    # TypeVar substitution. Source type lookup tries exact, stripped ID,
    # then base name. A literal argument has no typeof.
    for e in [t("a"), t("Token", ident=3), f, i]:
        ty_var = Y.TypeVar(n("a", 30))
        declared = Y.TypePolymorphism(n("a", 30), Y.Kind.BASE, ab(ty_var, t("Set", ty_var), x))
        funcs = {str(fn): ab(e, t("Set", e), x), "f": declared}
        sc = S.SMTContext(["Top"], funcs, {str(x): e, str(s): t("Set", e)}, [], {})
        for expr in [
            app("elts", xv, ident=74),
            app("f", xv, ident=99),
            app("f", lit(1), ident=99),
            app("elts", ident=74),
            app("f", xv, xv, ident=99),
        ]:
            for goal in [member(xv, expr), eq(cup(expr, empty), expr), eq(expr, sv), app("Set_sub", expr, sv)]:
                yield macro(lit(True), goal, sc)
        call = app("elts", xv, ident=74)
        for premises in [[eq(call, sv)], [eq(call, singleton(xv))], []]:
            sc1 = S.SMTContext(["Top"], funcs, sc.variables, premises, {})
            for goal in [eq(call, sv), member(xv, call), eq(cup(call, empty), call), ne(call, empty)]:
                yield prove(goal, sc1)
    # Different element types use source's single shared skolem, not one
    # independently invented witness per equality. A fixed-name collision
    # is also proven against source behavior (not a soundness claim).
    elem = t("Token", ident=4)
    sk = n("__aeon_set_elem", 0)
    sc = S.SMTContext(
        ["Top"], {}, {str(x): f, str(y): elem, str(s): t("Set", f), str(q): t("Set", elem), str(sk): i}, [], {}
    )
    for p, c in [
        (eq(sv, empty), eq(qv, empty)),
        (eq(qv, empty), eq(sv, empty)),
        (member(xv, sv), conj(eq(qv, empty), eq(sv, empty))),
        (eq(sv, singleton(xv)), eq(qv, singleton(yv))),
        (eq(sv, sv), eq(L.LiquidVar(sk), lit(0))),
    ]:
        yield macro(p, c, sc)
        yield prove(c, S.SMTContext(sc.sorts, {}, sc.variables, [p], {}))
    # Source concrete fallback for an untyped Float literal versus typed
    # abstract Float singleton: 0.1 and 0.2 don't become identical because
    # both round down to the same Int inside the abstract formula.
    vf = S.SMTContext(
        ["Top"], {}, {str(x): f, str(y): f, str(s): t("Set", f)}, [eq(xv, lit(0.1)), eq(yv, lit(0.2))], {}
    )
    for goal in [
        member(yv, singleton(xv)),
        ne(singleton(xv), singleton(yv)),
        eq(singleton(xv), singleton(yv)),
        member(xv, singleton(xv)),
        member(lit(0.1), sv),
        member(lit(True), sv),
        member(app("==", lit(1), lit(1)), sv),
        member(app("+", lit(1), lit(2)), sv),
    ]:
        yield macro(lit(True), goal, vf)
        yield prove(goal, vf)
    for a in [0.2, 0.9, 1.9, -0.2, -1.1]:
        for c in [int(a), int(a) - 1, int(a) + 1, a]:
            sc = S.SMTContext(["Top"], {}, {}, [], {})
            for goal in [member(lit(c), singleton(lit(a))), eq(singleton(lit(a)), singleton(lit(c)))]:
                yield macro(lit(True), goal, sc)
                yield prove(goal, sc)
    # Opaque membership with symbolic Real in a genuinely concrete IntSet
    # uses the source's native Z3 floor coercion only at that boundary.
    for value in [0.1, 1.9, -0.2]:
        sc = S.SMTContext(
            ["Top"], {}, {str(x): f, str(s): t("Set", i)}, [eq(xv, lit(value)), eq(sv, singleton(lit(1)))], {}
        )
        yield prove(member(xv, sv), sc)
        yield prove(member(xv, singleton(lit(1))), sc)


def connected_set_corpus():
    import ast
    from pathlib import Path
    from desugar_differential import corpus as sources

    proto = next(iter(sources()))
    root = Path(__file__).resolve().parents[2]
    programs = []
    tree = ast.parse((root / "tests/smt_sets_test.py").read_text())
    for fn in tree.body:
        if isinstance(fn, ast.FunctionDef) and fn.name.startswith("test_set_"):
            for node in ast.walk(fn):
                if isinstance(node, ast.Constant) and isinstance(node.value, str) and "type IntList" in node.value:
                    programs.append(node.value)
    # Actual #720 pinned witnesses and the identity negatives. They are
    # verification inputs, not synthesis. The current seam still may stop
    # at unresolved imported Horns before reaching the target declaration.
    suite = ast.parse((root / "tests/synquid_benchmark_test.py").read_text())
    snoc = next(
        node.value.value
        for node in suite.body
        if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == "SNOC_BODY" for t in node.targets)
    )
    reverse_fn = next(
        node
        for node in suite.body
        if isinstance(node, ast.FunctionDef) and node.name == "test_reverse_identity_no_longer_satisfies_the_contract"
    )
    reverse = next(
        node.value.value
        for node in reverse_fn.body
        if isinstance(node, ast.Assign) and isinstance(node.value, ast.Constant) and isinstance(node.value.value, str)
    )
    for name, witness in [("List-Snoc", snoc), ("List-Reverse", reverse)]:
        source = (root / "examples/benchmarks/synquid" / f"{name}.ae").read_text()
        programs.extend([source.replace("?hole", witness), source.replace("?hole", "xs")])
    # Small connected abstract set postconditions with no imported List
    # and thus no Horn-assignment dependency.
    programs.extend(
        [
            """type Token
def f (x:Token) : {v:Token | Set_mem v (Set_sng x)} := x;
def main (_:Int) : Int := 0;""",
            """type Token
def f (x:Token) (y:Token) : {v:Token | Set_mem v (Set_sng x)} := y;
def main (_:Int) : Int := 0;""",
            """def f (x:Float) : {v:Float | Set_mem v (Set_sng x)} := x;
def main (_:Int) : Int := 0;""",
            """def f (x:Float) (y:Float) : {v:Float | Set_mem v (Set_sng x)} := y;
def main (_:Int) : Int := 0;""",
        ]
    )
    for source in programs:
        yield {
            **proto,
            "request": {
                **proto["request"],
                "source": source,
                "package": str(root / "aeon"),
                "lower": True,
                "bind_result": True,
                "check_smt": True,
                "wellformed": False,
            },
        }


def horn_cases():
    """Exercise exact source vocabulary and a globally shared assignment."""
    from core_typing_differential import var_entry

    x, y = n("x", 80), n("y", 81)
    p, f, k, j = n("p", 82), n("measure", 83), n("k", 84), n("j", 85)
    xv, yv = L.LiquidVar(x), L.LiquidVar(y)
    i, b, r = Y.t_int, Y.t_bool, Y.t_float

    def hole(name, *slots):
        return Y.LiquidHornApplication(name, list(slots))

    def goal(l):
        return V.LiquidConstraint(l)

    def invoke(c, entries=None, atoms=(), initial=True):
        return req(
            "horn",
            vc=enc_c(c),
            entries=entries,
            atoms=None if atoms is None else encode("liquids", atoms),
            initial=initial,
        )

    def imp(name, ty, predicate, body):
        return V.Implication(name, ty, predicate, body)

    def conjunction(*cs):
        return itertools.accumulate(cs, V.Conjunction)

    def both(*cs):
        return list(conjunction(*cs))[-1]

    def hf(h, v, ty=i):
        return hole(h, (v, ty))

    # Actual source vocabulary, including ordered typed products, abstract
    # types, literal slots, repeated argument names and adapted user atoms.
    sets = [Y.t_set, Y.TypeConstructor(n("Set", 0), [i]), Y.TypeConstructor(n("Token", 0))]
    types = [i, b, r, Y.t_string, Y.TypeVar(n("a", 91)), *sets]
    for ty in types:
        for slots in [
            [],
            [(xv, ty)],
            [(xv, ty), (yv, i)],
            [(xv, ty), (xv, ty)],
            *([[(lit(0), ty)]] if ty == i else []),
        ]:
            c = goal(hole(k, *slots))
            yield invoke(c)
            yield invoke(c, atoms=[app(">=", xv, lit(7)), app("==", xv, yv), app("!=", xv, lit(0)), lit(True)])

    pred_ty = Y.AbstractionType(x, i, b)
    meas_ty = Y.AbstractionType(x, i, i)
    h = goal(hf(k, xv))
    for category in ["variable", "uninterpreted", "refinement"]:
        entries = [var_entry(p, pred_ty, category), var_entry(f, meas_ty, category)]
        for slots in [[(xv, i)], [(xv, i), (yv, b)], [(xv, r), (yv, i)]]:
            c = goal(hole(k, *slots))
            yield invoke(c, entries, [app("==", app("measure", xv), yv), app(">", xv, lit(4)), L.LiquidApp(p, [xv])])
    outside = goal(hf(j, xv))
    for c in [
        V.UninterpretedFunctionDeclaration(p, pred_ty, h, is_refinement=True),
        V.UninterpretedFunctionDeclaration(p, pred_ty, h),
        V.ReflectedFunctionDeclaration(p, pred_ty, (x,), lit(True), h),
    ]:
        yield invoke(both(c, outside))
        # Same unknown seen in two scopes: the first occurrence controls the vocabulary.
        yield invoke(both(c, h))
        yield invoke(both(h, c))
    # One unknown receives one solution for both seed and consumers.
    # Invalid side cannot be made valid by solving each consumer independently.
    for seed in [0, 1, -1, 2]:
        head = imp(x, i, app("==", xv, lit(seed)), goal(hf(k, xv)))
        for op, value in [(">", 0), (">=", 0), ("==", seed), ("!=", seed)]:
            use = imp(y, i, hf(k, yv), goal(app(op, yv, lit(value))))
            c = both(head, use)
            yield invoke(c, initial=False)
            yield invoke(both(c, goal(lit(False))), initial=False)
    yield invoke(imp(x, i, lit(True), goal(hf(k, xv))), initial=False)
    yield invoke(both(imp(x, i, lit(True), goal(hf(k, xv))), imp(y, i, hf(k, yv), goal(lit(True)))), initial=False)
    # Coupled unknowns: a second head must see the weakened first head.
    seed = imp(x, i, app("==", xv, lit(0)), goal(hf(k, xv)))
    link = imp(x, i, hf(k, xv), goal(hf(j, xv)))
    for op in [">", ">=", "==", "!="]:
        consumer = imp(y, i, hf(j, yv), goal(app(op, yv, lit(0))))
        for c in [both(seed, link, consumer), both(link, seed, consumer)]:
            yield invoke(c, initial=False)

    # Explicit atoms from the source user's refinement can express bounds
    # outside the built-in constant pool. An adapted atom that needs an
    # out-of-scope variable must not become a new assumption.
    for limit in [7, 42]:
        seed = imp(x, i, app(">=", xv, lit(limit)), goal(hf(k, xv)))
        consumer = imp(y, i, hf(k, yv), goal(app(">=", yv, lit(limit))))
        for atoms in [[], [app(">=", xv, lit(limit))], [app(">=", xv, yv)]]:
            yield invoke(both(seed, consumer), atoms=atoms, initial=False)

    dataset = Y.TypeConstructor(n("Dataset", 0))
    measure_ty = Y.AbstractionType(x, dataset, i)
    m = L.LiquidApp(f, [xv])
    h = goal(hole(k, (xv, dataset), (yv, i)))
    for op in ["==", "!=", ">="]:
        seed = imp(x, dataset, lit(True), imp(y, i, app("==", yv, m), h))
        consumer = imp(x, dataset, lit(True), imp(y, i, hole(k, (xv, dataset), (yv, i)), goal(app(op, m, yv))))
        c = V.UninterpretedFunctionDeclaration(f, measure_ty, both(seed, consumer))
        yield invoke(c, [var_entry(f, measure_ty, "uninterpreted")], initial=False)


def connected_horn_corpus():
    from pathlib import Path
    from desugar_differential import corpus as sources

    prototype = next(iter(sources()))
    root = Path(__file__).resolve().parents[2]
    tournament = (root / "examples/verification/horn_tournament.ae").read_text()
    for source in [tournament, tournament.replace("winner > 0", "winner > 10")]:
        yield {
            **prototype,
            "request": {
                **prototype["request"],
                "source": source,
                "package": str(root / "aeon"),
                "bind_result": True,
                "lower": True,
                "check_horn": True,
            },
        }

    for r in itertools.islice(connected_datatype_corpus(), 5):
        r["request"]["check_smt"] = False
        r["request"]["check_horn"] = True
        yield r


def connected_reachability_corpus():
    from pathlib import Path
    from desugar_differential import corpus as sources

    prototype = next(iter(sources()))
    root = Path(__file__).resolve().parents[2]
    cases = [
        # Exact source tests and an SMT-only variant: >= is not considered by
        # the narrow syntactic equality/strict-inequality helper.
        """import List
        def size_of_nonempty (l:{l:(List Int) | List.size l > 0}) : {n:Int | n > 0} :=
            match l with
            | nil => 0
            | cons hd tl => List.size l;""",
        """import List
        def possible (l:(List Int)) : Int :=
            match l with
            | nil => 0
            | cons hd tl => 1;""",
    ]
    cases.extend(
        [
            cases[0].replace("List.size l > 0", "List.size l >= 1"),
            cases[0].replace("List.size l > 0", "List.size l + 1 > 1"),
            cases[1].replace("l:(List Int)", "l:{l:(List Int) | List.size l >= 0}"),
            cases[1]
            .replace("l:(List Int)", "l:{l:(List Int) | List.size l >= 0}")
            .replace(": Int :=", ": {n:Int|n>=0} :=")
            .replace("nil => 0", "nil => (0-1)"),
            cases[1]
            .replace("l:(List Int)", "l:{l:(List Int) | List.size l >= 0}")
            .replace(": Int :=", ": {n:Int|n>=0} :=")
            .replace("cons hd tl => 1", "cons hd tl => (0-1)"),
        ]
    )
    for src in cases:
        yield {
            **prototype,
            "request": {
                **prototype["request"],
                "source": src,
                "package": str(root / "aeon"),
                "bind_result": True,
                "lower": True,
                "check_reachability": True,
            },
        }


def connected_preconditions_corpus():
    from pathlib import Path
    from desugar_differential import corpus as sources

    prototype = next(iter(sources()))
    root = Path(__file__).resolve().parents[2]
    base = "def positive (x:{x:Int | x > 0}) : {r:Int | r > 0} := x;\n"
    programs = []
    for arg in ["0 - 1", "0", "1", "2", "n"]:
        for domain in ["Int", "{v:Int | v > 0}", "{v:Int | v >= 0}"]:
            programs.append(base + f"def f(n:{domain}):{{p:Unit | positive ({arg}) > 0}} := unit;")
    programs.extend(
        [
            # exact frozen precondition regressions and higher-order fallback
            "def positive (x:{x:Int | x > 0}):Int := x;\ndef wrong (n:Int):{p:Unit | positive n > 0} := unit;",
            base + "def wrong : Int := positive (0 - 1);",
            "import List;\ndef positive (x:{x:Int | x > 0}):Int := x;\ndef wrong : {p:Unit | List.all (fun x => positive (0 - 1) > 0) [1]} := unit;",
            "import List;\ndef positive (x:{x:Int | x > 0}):Int := x;\ndef right : {p:Unit | List.all (fun x => positive 1 > 0) [1]} := unit;",
            base + "def f(n:Int):{p:Unit | if n>0 then positive n>0 else true}:=unit;",
            base + "def f(n:Int):{p:Unit | if n>0 then true else positive n>0}:=unit;",
            base + "def f(n:Int):{p:Unit | (n>0) --> (positive n>0)}:=unit;",
            base + "def f(n:Int):{p:Unit | (n>=0) --> (positive n>0)}:=unit;",
            base + "def f(n:Int):{p:Unit | (n>0) && (positive n>0)}:=unit;",
            base + "def f(n:Int):{p:Unit | (n>0) || (positive n>0)}:=unit;",
            base + "def f(n:Int):{p:Unit | positive (positive n)>0}:=unit;",
            base + "def f(n:{v:Int|v>0}):{p:Unit | positive (positive n)>0}:=unit;",
            base + "def f(n:Int):{p:Unit | (positive 0>0) --> true}:=unit;",
            base + "def f(n:{v:Int|false}):{p:Unit | positive n>0}:=unit;",
            "def f(x:{x:Int|false}):Int:=x;",
            "def f(x:{x:Bool|x=false}):Bool:=x;",
        ]
    )

    programs.extend(
        [
            base + "def f(n:Int):Int:=if n>0 then (1 : {p:Int | positive n > 0}) else 1;",
            base + "def f(n:Int):Int:=if n>0 then 1 else (1 : {p:Int | positive n > 0});",
            base + "def f(n:Int):Int:=let y:=1 in (1 : {p:Int | positive y > 0});",
            base + "def f(n:Int):Int:=let y:=0 in (1 : {p:Int | positive y > 0});",
            base + "def f(n:{v:Int|v>=0}):Int:=let y:=n+1 in (1 : {p:Int | positive y > 0});",
            base + "def f(n:Int):Int:=let y:=n+1 in (1 : {p:Int | positive y > 0});",
            base
            + "def consume(f:(x:{v:Int|v>0})->Int):Int:=f 1; def f(n:Int):Int:=consume (fun x => (1 : {p:Int | positive x > 0}));",
            base
            + "def consume(f:(x:Int)->Int):Int:=f 0; def f(n:Int):Int:=consume (fun x => (1 : {p:Int | positive x > 0}));",
            base + "def f(n:Int):Unit:=let y:=1 in let z : {p:Unit | positive y > 0} := unit in z;",
            base + "def f(n:Int):Unit:=let y:=0 in let z : {p:Unit | positive y > 0} := unit in z;",
            "def f(n:Int):{p:Unit | 7 / n > 0}:=unit;",
            "def f(n:{v:Int|v!=0}):{p:Unit | 7 / n > 0}:=unit;",
            "def f(n:Int):{p:Unit | n!=0 --> 7/n>0}:=unit;",
            "def f(n:Int):{p:Unit | 7 / 0 > 0}:=unit;",
            "def f(n:Int):{p:Unit | 7 % 0 = 0}:=unit;",
            "def f(n:Int):{p:Unit | 7 % 2 = 1}:=unit;",
            "def f(n:Float):{p:Unit | 7.0 / 0.0 > 0.0}:=unit;",
            "def f(n:Float):{p:Unit | 7.0 / 2.0 > 0.0}:=unit;",
            "def wrap : forall t : B, forall <p : t -> Bool>, (x : t | p x) -> {v : t | p v} := Λ t : B => fun x => x; def f(n:Int):{p:Unit | wrap{Int} n = n}:=unit;",
        ]
    )
    box = "inductive Box forall <p:Int -> Bool>\n| mk (x:Int<p>) : Box{|p|}\n"
    for pred in ["positive 1 > 0", "positive 0 > 0", "positive v > 0", "v > 0 --> positive v > 0"]:
        programs.append(box + base + f"def f(b:Box{{|fun v => {pred}|}}):Int:=0;")
    duo = "inductive Duo a forall <r:a -> a -> Bool>\n| mk (x:a) (y:{{v:a|r x v}}) : (Duo a){{|r|}}\n"
    # Two relation slots require correct lexical adaptation.
    duo = duo.replace("{{", "{").replace("}}", "}")
    for pred in ["positive y > 0", "y > 0 --> positive y > 0"]:
        programs.append(duo + base + f"def f(b:(Duo Int){{|fun x => fun y => {pred}|}}):Int:=0;")
    curried = "def increasing(x:Int)(y:{v:Int | v>x}):Int:=y;\n"
    for a, b in [("1", "2"), ("2", "1"), ("1", "1"), ("n", "n+1"), ("n", "n")]:
        programs.append(curried + f"def f(n:Int):{{p:Unit | increasing ({a}) ({b}) >= 0}}:=unit;")
    for src in programs:
        yield {
            **prototype,
            "request": {
                **prototype["request"],
                "source": src,
                "package": str(root / "aeon"),
                "bind_result": True,
                "lower": True,
                "check_preconditions": True,
            },
        }
