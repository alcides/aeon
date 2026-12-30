"""Actual source indexed library and typed component production comparisons."""

from aeon.compilation.session import CompilationSession
from aeon.core import types as Y
from aeon.synthesis.grammar.nonterminals import ExpressionDomain
from aeon.synthesis.modules.tdsyn import actions as A, constraints as C
from aeon.synthesis.modules.tdsyn.helpers import make_skip_fn
from aeon.synthesis.modules.tdsyn.library import (
    get_component_library,
    iter_concrete_vars,
    clear_component_library_cache,
)
from aeon.utils.name import fresh_counter
from ast_differential import encode, decode
from core_typing_differential import ctx, n, var_entry, ref, lit, app, vr, ab, ctor_entry, type_entry, t
from literal_models_differential import eq
from tactic_state_differential import prelude_entries
from search_worklist_differential import typed, decode_hole, encode_hole
from property_sampling_differential import remove_loc

I, B, F, S = Y.t_int, Y.t_bool, Y.t_float, Y.t_string
H = n("h", 103)
V = vr("v", 133)
TARGET = n("self", 99)


def policy(target=TARGET, recursion=False, unavailable=()):
    return {
        "target": encode("name", target),
        "recursion": recursion,
        "unavailable": [encode("name", name) for name in unavailable],
    }


def request(kind, entries, **kwargs):
    return {"op": "verification_driver", "request": {"kind": kind, "entries": list(entries), **kwargs}}


def library(entries, goal, queries, logical=False, skip=None, registry=None):
    return request(
        "search_library",
        entries,
        goal=encode("type", goal),
        logical=logical,
        policy=skip or policy(),
        queries=[encode("type", q) for q in queries],
        registry=registry
        or {"groups": {}, "parameter_counts": {}, "fields": {}, "measures": {}, "structural_measures": {}},
    )


def productions(
    entries,
    goal,
    constructors_only=False,
    eager=False,
    forward=False,
    logical=False,
    skip=None,
    registry=None,
    **hole_kwargs,
):
    return request(
        "search_productions",
        entries,
        hole=typed(H, goal, domain=logical, **hole_kwargs),
        policy=skip or policy(),
        constructors_only=constructors_only,
        eager=eager,
        forward=forward,
        registry=registry
        or {"groups": {}, "parameter_counts": {}, "fields": {}, "measures": {}, "structural_measures": {}},
    )


def corpus():
    a = n("a", 170)
    av = Y.TypeVar(a)
    unary = ab(I, I, n("x", 178))
    list_name = n("List", 200)
    pair_name = n("Pair", 201)
    nat_name = n("Nat", 202)

    def li(x):
        return t("List", x, ident=200)

    def pair(x, y):
        return t("Pair", x, y, ident=201)

    nat = t("Nat", ident=202)
    ctors = [ctor_entry(list_name, [a]), ctor_entry(pair_name, [a, n("b", 171)]), ctor_entry(nat_name)]
    c_nil = n("List_nil", 210)
    c_cons = n("List_cons", 211)
    c_zero = n("Nat_zero", 212)
    c_succ = n("Nat_succ", 213)
    entries = ctors + [
        var_entry(c_nil, Y.TypePolymorphism(a, Y.Kind.BASE, li(av))),
        var_entry(
            c_cons, Y.TypePolymorphism(a, Y.Kind.BASE, ab(av, ab(li(av), li(av), n("tail", 176)), n("head", 175)))
        ),
        var_entry(c_zero, nat),
        var_entry(c_succ, ab(nat, nat, n("prev", 179))),
        var_entry(n("xs", 215), li(I)),
        var_entry(n("x", 216), I),
        var_entry(n("higher", 217), ab(unary, I, n("fn", 219))),
        var_entry(n("consume", 218), ab(I, ab(B, I, n("flag", 221)), n("x", 220))),
        var_entry(TARGET, ab(I, I, n("s", 222))),
        var_entry(n("self", 199), I),
    ]
    reg = {
        "groups": {"List": ["List_nil", "List_cons"], "Nat": ["Nat_zero", "Nat_succ"]},
        "parameter_counts": {"List": 1, "Nat": 0},
        "fields": {"List_cons": ["#0", "List"], "Nat_succ": ["Nat"]},
        "measures": {},
        "structural_measures": {},
    }
    queries = (I, B, li(I), li(B), nat, unary, av, pair(I, B))
    # Independent ordered buckets, including _OTHER, polymorphic values,
    # exact self skip, same printed name shadowing, and constructor labels.
    for goal in (I, li(I), li(B), li(ref(I, app(">=", V, lit(5)))), nat, av, unary):
        for logical in (False, True):
            yield library(entries, goal, queries, logical=logical, registry=reg)
    for skip in (policy(recursion=True), policy(n("self", 199), True), policy(unavailable=(c_nil, n("x", 216)))):
        yield library(entries, li(I), queries, skip=skip, registry=reg)
    # Logical declarations shadow a runtime declaration with the same
    # spelling, even with different identity. Dictionary methods are
    # omitted when their first argument is a raw class.
    cls = n("EqClass", 230)
    klass = t("EqClass", I, ident=230)
    cls_entry = ctor_entry(cls, [a])
    cls_entry["data"]["is_typeclass"] = True
    mix = entries + [
        var_entry(n("x", 250), I, "uninterpreted"),
        var_entry(n("p", 251), ab(I, B, n("u", 252)), "refinement"),
        cls_entry,
        var_entry(n("method", 253), ab(klass, I, n("d", 254))),
        var_entry(n("weird", 255), ab(unary, unary, n("q", 256))),
    ]
    for logical in (False, True):
        yield library(mix, li(I), queries, logical=logical, registry=reg)
    # Exact operator monomorphization domains versus unrelated ADT,
    # in-scope type variable, and excluded native runtime plumbing.
    prelude = prelude_entries()
    for goal in (I, B, li(I), li(ref(I, eq(V, lit(7))))):
        yield library(prelude + entries + [type_entry(a, Y.Kind.BASE)], goal, queries, registry=reg)
    for goal in (li(I), li(B), nat):
        for only in (False, True):
            yield productions(entries, goal, constructors_only=only, registry=reg)
    yield productions(entries, li(ref(I, eq(V, lit(7)))), constructors_only=True, registry=reg)
    # Dependent application result: actual source freshens every argument
    # before contributing the final result relation to sibling obligations.
    x = n("x", 300)
    y = n("y", 301)
    f = n("sum", 302)
    dep = ab(I, ab(ref(I, app(">=", V, vr("x", 300))), ref(I, eq(V, app("+", vr("x", 300), vr("y", 301)))), y), x)
    dep_entries = [
        var_entry(f, dep),
        var_entry(n("seed", 303), ref(I, eq(V, lit(2)))),
        var_entry(n("other", 304), I),
        var_entry(n("gte", 305), ab(I, ab(I, B, n("r", 307)), n("l", 306))),
    ]
    for goal in (I, ref(I, eq(V, lit(7))), ref(I, app(">=", V, lit(0)))):
        yield productions(dep_entries, goal, forward=True)
        yield productions(dep_entries, goal, logical=True, forward=True)
    # Small eager proof checks distinguish actual eligible and rejected
    # close values and supplied first argument types.
    plain_entries = [
        var_entry(n("a", 330), ref(I, eq(V, lit(3)))),
        var_entry(n("b", 331), I),
        var_entry(n("require3", 332), ab(ref(I, eq(V, lit(3))), I, n("z", 333))),
    ]
    for eager in (False, True):
        yield productions(plain_entries, ref(I, eq(V, lit(3))), eager=eager, forward=True)
        yield productions(plain_entries, I, eager=eager, forward=True)
    # Refined result variables and unknown model constraint still use the
    # source's deferred consistency filter.
    yield productions(dep_entries, ref(I, eq(V, lit(4))), constraints=[eq(vr("h", 103), lit(5))])
    # Refined polymorphic value/application: actual implicit predicate
    # argument and type relation retained.
    p = n("p", 401)
    pred_sort = ab(I, B, n("x", 402))
    pred_result = ref(I, app("p", V, ident=401))
    poly = Y.RefinementPolymorphism(p, pred_sort, ab(I, pred_result, n("x", 403)))
    for goal in (I, ref(I, eq(V, lit(3)))):
        yield library([var_entry(n("refined", 404), poly)], goal, (I, B))
        yield productions([var_entry(n("refined", 404), poly)], goal)

    # Retained relation matches by actual predicate identity and is
    # lifted/re-elaborated/lowered in both implementations. Specialised
    # nullary values are retained as well as constructor applications.
    from aeon.core.liquid import LiquidPredicate, LiquidVar

    p = n("r", 450)
    u = n("u", 451)
    box = n("RelBox", 452)
    sort = ab(I, B, u)
    box_decl = ctor_entry(box, [a], [Y.Kind.BASE], [(p, sort)])
    plain = Y.TypeConstructor(box, [I])
    direct = Y.TypeConstructor(box, [I], refinements=[LiquidPredicate((), LiquidVar(p))])
    eta = Y.TypeConstructor(box, [I], refinements=[LiquidPredicate((u,), app("r", LiquidVar(u), ident=450))])
    positive = Y.TypeConstructor(box, [I], refinements=[LiquidPredicate((u,), app(">", LiquidVar(u), lit(0)))])
    always = Y.TypeConstructor(box, [I], refinements=[LiquidPredicate((u,), lit(True))])
    for body, goal in ((direct, positive), (eta, positive), (direct, always), (direct, plain)):
        e = prelude + [
            box_decl,
            var_entry(n("rel", 453), Y.RefinementPolymorphism(p, sort, ab(I, body, n("arg", 454)))),
            var_entry(n("rel_nil", 455), Y.RefinementPolymorphism(p, sort, body)),
        ]
        yield library(e, goal, (goal, I, B))

    # Actual checked source compilation creates the lexical hole goal,
    # registry, constructor signatures and identities on each side.
    from llvm_cpu_differential import request as source_request

    for source, eager in [
        ("inductive Box | box (x:Int) : Box\ndef f:Box := ?body;", False),
        ("inductive Box | box (x:Int) : Box\ndef f:Box := ?body;", True),
        (
            "inductive PosList\n| pnil : PosList\n| pcons (hd:{v:Int | v > 10}) (tl:PosList) : PosList\ndef f(xs:PosList):PosList := ?body;",
            False,
        ),
        (
            "inductive Nat\n| zero : {v:Nat | size v = 0}\n| succ (p:{v:Nat | size v >= 0}) : {v:Nat | size v = size p + 1}\n+ size (v:Nat) : Int\ndef build : {v:Nat | size v = 2} := ?body;",
            False,
        ),
        ("type Empty; def f:Empty := ?body;", False),
    ]:
        q = source_request(source)
        q["op"] = "verification_driver"
        q["request"].update(kind="search_source_constructors", eager=eager)
        yield q


def source_constructor_oracle(r):
    import os
    from aeon.facade.driver import AeonConfig, AeonDriver
    from aeon.synthesis.uis.api import SilentSynthesisUI
    from aeon.synthesis.identification import incomplete_functions_and_holes, get_holes_info
    from aeon.synthesis.fitness_eval import without_main_placeholder
    from aeon.synthesis.modules.tdsyn.worklist import PartialAST, TypedHole, expand_at_hole
    from aeon.core.terms import Hole
    from search_worklist_differential import encode_partial

    old = fresh_counter.counter
    fresh_counter.counter = 0
    cwd = os.getcwd()
    try:
        os.chdir(r["cwd"])
        driver = AeonDriver(AeonConfig("none", SilentSynthesisUI(), 0, no_main=True, check_only=True))
        errors = driver.parse(r["path"])
        if errors:
            return {"error": "SourceRejected", "reason": str(errors)}
        with driver.session.activate():
            clear_component_library_cache()
            program = without_main_placeholder(driver.core)
            context = driver.typing_ctx
            targets = incomplete_functions_and_holes(context, program)
            info = get_holes_info(context, program, Y.Top(), targets, refined_types=True)
            sites = []
            for fun, names in targets:
                skip = make_skip_fn(fun, driver.metadata)
                for name in names:
                    goal, local = info[name]
                    hole = TypedHole(name, goal, local)
                    root = PartialAST(Hole(name), [hole], 0, expected_type=goal, context=local)
                    token = C.eager_pruning.set(r["eager"])
                    try:
                        close = []
                        applications = []
                        for fn, out in [
                            (A.iter_forward_close_candidates, close),
                            (A.iter_backward_app_candidates, applications),
                        ]:
                            for term, children in fn(hole, skip, constructors_only=True):
                                next = expand_at_hole(root, hole, term, children, int(bool(children)))
                                if next.qtt_feasible():
                                    out.append(encode_partial(next))
                    finally:
                        C.eager_pruning.reset(token)
                    sites.append(
                        {
                            "name": encode("name", name),
                            "function": encode("name", fun),
                            "goal": encode("type", goal),
                            "expansions": {"close": close, "applications": applications},
                        }
                    )
            return normalize({"sites": sites})
    finally:
        os.chdir(cwd)
        fresh_counter.counter = old


def pack(entries):
    return [[encode("term", t), encode("type", ty)] for t, ty in entries]


def pack_productions(entries):
    return [{"replacement": encode("term", t), "children": [encode_hole(h) for h in hs]} for t, hs in entries]


def oracle(query):
    r = query["request"]
    if r["kind"] == "search_source_constructors":
        return source_constructor_oracle(r)
    with CompilationSession().activate():
        from aeon.verification.constructor_registry import register_constructors, register_measures

        reg = r["registry"]
        for name, cs in reg.get("groups", {}).items():
            register_constructors(name, cs, reg.get("parameter_counts", {}).get(name, 0), reg.get("fields", {}))
        for name, ms in reg.get("measures", {}).items():
            register_measures(name, ms, structural=reg.get("structural_measures", {}).get(name, []))
        context = ctx(r["entries"])
        pol = r["policy"]
        name = decode("name", pol["target"])
        excluded = {decode("name", n) for n in pol["unavailable"]}
        base = make_skip_fn(name, {name: {"recursion": pol["recursion"]}})

        def skip(n):
            return n in excluded or base(n)

        old = fresh_counter.counter
        fresh_counter.counter = 0
        clear_component_library_cache()
        try:
            if r["kind"] == "search_library":
                logical = ExpressionDomain.REFINEMENT if r["logical"] else ExpressionDomain.TERM
                goal = decode("type", r["goal"])
                lib = get_component_library(context, skip, goal, domain=logical)
                again = get_component_library(context, skip, goal, domain=logical)
                qs = [decode("type", t) for t in r["queries"]]
                return normalize(
                    {
                        "library": {"functions": pack(lib.functions), "values": pack(lib.values)},
                        "reused": again is lib,
                        "concrete": [
                            [encode("name", n), encode("type", ty)]
                            for n, ty in iter_concrete_vars(context, skip, logical)
                        ],
                        "queries": [
                            {
                                "returning": pack(lib.functions_returning(q)),
                                "accepting": pack(lib.functions_accepting(q)),
                                "matching": pack(lib.values_matching(q)),
                            }
                            for q in qs
                        ],
                    }
                )
            h = decode_hole(r["hole"], context)
            only = r["constructors_only"]
            token = C.eager_pruning.set(r["eager"])
            try:
                close = list(A.iter_forward_close_candidates(h, skip, constructors_only=only))
                apps = list(A.iter_backward_app_candidates(h, skip, constructors_only=only))
                forward = list(A.iter_forward_candidates(h, skip)) if r["forward"] and not only else []
            finally:
                C.eager_pruning.reset(token)
            return normalize(
                {
                    "close": pack_productions(close),
                    "applications": pack_productions(apps),
                    "forward": pack_productions(forward),
                }
            )
        finally:
            clear_component_library_cache()
            fresh_counter.counter = old


def normalize(native):
    # Source and native compiler allocate fresh internal IDs at separate
    # points during actual type inference. Normalize only introduced
    # grammar hole/predicate/guard names by first occurrence, retaining
    # exact source lexical/nominal identifiers and repeated references.
    ids = {}

    def visit(value):
        if isinstance(value, dict):
            if set(value) == {"text", "id"} and value["text"] in ("tdsyn_hole", "tdsyn_guard", "_pred"):
                key = (value["text"], value["id"])
                if key not in ids:
                    ids[key] = str(len(ids) + 1)
                return {"text": value["text"], "id": ids[key]}
            return {k: visit(v) for k, v in sorted(value.items()) if k != "loc"}
        if isinstance(value, list):
            return [visit(v) for v in value]
        return value

    return visit(remove_loc(native))
