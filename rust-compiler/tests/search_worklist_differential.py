"""Actual source deferred obligations, zipper expansion and scalar grammar."""

import random

from aeon.core import types as Y, terms as T
from aeon.synthesis.grammar.constant_constraints import conflicting_integer_equalities
from aeon.synthesis.grammar.nonterminals import ExpressionDomain
from aeon.synthesis.modules.native_search import expansions_for_hole
from aeon.synthesis.modules.tdsyn import constraints as C, worklist as W
from aeon.utils.name import fresh_counter
from ast_differential import encode, decode
from core_typing_differential import ctx, n, var_entry, ref, lit, app, vr, ab
from literal_models_differential import hole, eq
from property_sampling_differential import remove_loc

I, B, F, S = Y.t_int, Y.t_bool, Y.t_float, Y.t_string
H, J, K, CND, X, FUNC = (
    n(s, i) for s, i in [("h", 103), ("j", 104), ("k", 105), ("cond", 106), ("x", 101), ("f", 102)]
)
V = vr("v", 133)


def lv(name):
    return vr(name.name, name.id)


def term_h(name):
    return T.Hole(name)


def integer(value):
    return T.Literal(value, I)


def request(kind, **kwargs):
    return {"op": "verification_driver", "request": {"kind": kind, **kwargs}}


def typed(name, ty, path=(), **kwargs):
    return {**hole(name, ty, **kwargs), "path": list(path)}


def partial(term, holes, expected=None, depth=0):
    return {
        "term": encode("term", term),
        "holes": holes,
        "depth": depth,
        "constraints": [],
        "expected_type": encode("type", expected) if expected is not None else None,
    }


def expand_request(p, index, replacement, children=(), entries=(), eager=False, actual=None):
    return request(
        "search_expand",
        entries=list(entries),
        partial=p,
        index=index,
        replacement=encode("term", replacement),
        children=list(children),
        actual_type=encode("type", actual) if actual is not None else None,
        eager=eager,
    )


def corpus():
    h, j, k = map(lv, (H, J, K))
    # Independent source conflict checker, including opaque applications,
    # exact binder identities, disconnected chains and non-conjunctive guards.
    cases = [
        [],
        [eq(h, lit(3))],
        [eq(h, lit(3)), eq(h, lit(4))],
        [eq(h, j), eq(j, k), eq(k, lit(2)), eq(h, lit(3))],
        [eq(h, j), eq(j, k), eq(k, lit(2)), eq(h, lit(2))],
        [app("&&", eq(h, lit(3)), eq(h, lit(4)))],
        [app("||", eq(h, lit(3)), eq(h, lit(4)))],
        [app("-->", lit(True), app("&&", eq(h, lit(3)), eq(h, lit(4))))],
        [eq(app("size", h), lit(2)), eq(app("size", h), app("size", j)), eq(app("size", j), lit(0))],
        [eq(app("size", h), lit(2)), eq(app("size", j), lit(0))],
        [eq(vr("x", 1), lit(2)), eq(vr("x", 2), lit(3))],
        [eq(h, lit(2**100)), eq(h, lit(2**100 + 1))],
        [eq(h, lit(-(2**100))), eq(h, lit(-(2**100)))],
        [eq(h, lit(True)), eq(h, lit(False))],
        [eq(h, lit(2.0)), eq(h, lit(3.0))],
        [eq(h, lit(2)), eq(h, lit(3.0))],
        [eq(app("+", h, lit(1)), lit(4)), eq(h, lit(2))],
        [app("==", h, lit(3), lit(4))],
        [app("&&", eq(h, lit(2)), eq(h, lit(3)), lit(True))],
        [app("==", h, lit(2), ident=77), eq(h, lit(3))],
    ]
    rng = random.Random(8671)
    for _ in range(50):
        nodes = [h, j, k, app("size", h), app("size", j), lit(-1), lit(0), lit(1), lit(2**80)]
        preds = [eq(rng.choice(nodes), rng.choice(nodes)) for _ in range(rng.randrange(1, 9))]
        if rng.randrange(2):
            preds = [app("||", preds[0], preds[-1]), *preds[1:-1]]
        cases.append(preds)
    for preds in cases:
        yield request("search_equalities", predicates=[encode("liquid", p) for p in preds])

    # Ordinary and refined terminal candidates in the actual minimal
    # context. Closed terminals are selected from source expansions_for_hole,
    # not from a reproduced list of literal values.
    for ty in (
        I,
        B,
        F,
        S,
        ref(I, lit(True)),
        ref(I, lit(False)),
        ref(I, eq(V, lit(7))),
        ref(I, eq(V, lit(70))),
        ref(I, app(">=", V, lit(0))),
        ref(I, app("missing_symbol", V)),
        ref(B, eq(V, lit(True))),
        ref(F, eq(V, lit(0.5))),
        ref(S, eq(V, lit("hello"))),
    ):
        p = partial(term_h(H), [typed(H, ty)], ty)
        yield request("search_terminals", entries=[], partial=p, index=0)

    # Actual source obligations and surviving/placed worklist entries.
    for ty in (I, ref(I, eq(V, lit(3))), ref(I, app(">", V, lit(0)))):
        for value in (0, 3, -2):
            for eager in (False, True):
                p = partial(term_h(H), [typed(H, ty)], ty)
                yield expand_request(p, 0, integer(value), eager=eager)
    # Sibling choices retained even when a leaf disappears: both forward
    # and backward selection, same-spelled disjoint binders, and propagated
    # initial constraints, in an actual typed application spine.
    spine = T.Application(T.Application(T.Var(FUNC), term_h(H)), term_h(J))
    entries = [var_entry(FUNC, ab(I, ab(I, I, n("b", 134)), n("a", 135)))]
    for index in (0, 1):
        for value in (2, 4):
            hs = [typed(H, ref(I, eq(V, lit(2))), ("fun", "arg")), typed(J, ref(I, eq(V, h)), ("arg",))]
            p = partial(spine, hs, I, 2)
            yield expand_request(p, index, integer(value), entries=entries)
    # Root expansion introduces children with exact relative paths and
    # constraints. Conditional branches preserve guarded obligations and
    # not unconditional contradictions from the unselected arm.
    for typ in (I, ref(I, eq(V, lit(3)))):
        p = partial(term_h(H), [typed(H, typ)], typ)
        replacement = T.If(term_h(CND), term_h(J), term_h(K))
        children = [typed(CND, B), typed(J, typ), typed(K, typ)]
        yield expand_request(p, 0, replacement, children)
        yield expand_request(p, 0, replacement, children, eager=True)
        for val in (True, False):
            # A selected condition carries the value equation to siblings.
            hs = [
                typed(CND, B, ("cond",), bindings=[(H, typ)], constraints=[eq(h, app("ite", lv(CND), j, k))]),
                typed(J, typ, ("then",), guards=[lv(CND)]),
                typed(K, typ, ("otherwise",), guards=[app("!", lv(CND))]),
            ]
            yield expand_request(partial(replacement, hs, typ, 1), 0, T.Literal(val, B))
    # Nested application insertion and logical-domain exclusion.
    nested = T.Application(T.Var(FUNC), term_h(H))
    p = partial(nested, [typed(H, ref(I, eq(V, lit(3))), ("arg",))], I)
    yield expand_request(
        p, 0, T.If(term_h(CND), term_h(J), term_h(K)), [typed(CND, B), typed(J, I), typed(K, I)], entries=entries
    )
    p = partial(term_h(H), [typed(H, ref(I, eq(V, lit(3))), domain=True)], None)
    yield expand_request(p, 0, integer(9), eager=True)
    # Exact value relation for supported logical operators vs runtime
    # polymorphic opaque function, with a supplied return contract.
    a = Y.TypeVar(n("a", 244))
    schema = Y.TypePolymorphism(n("a", 244), Y.Kind.BASE, ab(a, a, n("x", 245)))
    replacement = T.Application(T.TypeApplication(T.Var(FUNC), I), term_h(J))
    p = partial(term_h(H), [typed(H, ref(I, eq(V, lit(3))))], None)
    yield expand_request(p, 0, replacement, [typed(J, I)], entries=[var_entry(FUNC, schema)], actual=I)


def decode_hole(raw, context):
    return W.TypedHole(
        decode("name", raw["name"]),
        decode("type", raw["expected"]),
        context,
        constraints=[decode("liquid", p) for p in raw["constraints"]],
        path=tuple(W.Child[s.upper()] for s in raw["path"]),
        bindings={decode("name", n): decode("type", ty) for n, ty in raw["bindings"]},
        domain=ExpressionDomain.REFINEMENT if raw["refinement_domain"] else ExpressionDomain.TERM,
        guards=tuple(decode("liquid", p) for p in raw["guards"]),
    )


def encode_hole(h):
    return typed(
        h.name,
        h.expected_type,
        tuple(s.name.lower() for s in h.path),
        bindings=list(h.bindings.items()),
        constraints=h.constraints,
        guards=h.guards,
        domain=h.domain is ExpressionDomain.REFINEMENT,
    )


def encode_partial(p):
    result = partial(p.term, [encode_hole(h) for h in p.holes], p.expected_type, p.depth)
    result["constraints"] = [encode("liquid", c) for c in p.constraints]
    return result


def oracle(query):
    r = query["request"]
    if r["kind"] == "search_equalities":
        return {"conflict": conflicting_integer_equalities([decode("liquid", p) for p in r["predicates"]])}
    context = ctx(r["entries"])
    raw = r["partial"]
    p = W.PartialAST(
        decode("term", raw["term"]),
        [decode_hole(h, context) for h in raw["holes"]],
        raw["depth"],
        constraints=[decode("liquid", c) for c in raw["constraints"]],
        expected_type=decode("type", raw["expected_type"]) if raw["expected_type"] is not None else None,
        context=context,
    )
    h = p.holes[r["index"]]
    old = fresh_counter.counter
    fresh_counter.counter = 0
    try:
        if r["kind"] == "search_terminals":
            choices = expansions_for_hole(p, h, lambda _: False, max_depth=10, prune=False)
            closed = [
                c for c in choices if len(c.holes) < len(p.holes) and isinstance(W.term_at(c.term, h.path), T.Literal)
            ]
            return remove_loc({"partials": [encode_partial(c) for c in closed]})
        replacement = decode("term", r["replacement"])
        children = [decode_hole(c, context) for c in r["children"]]
        actual = decode("type", r["actual_type"]) if r["actual_type"] is not None else None
        bindings, predicates = C.obligations(h, replacement, children, actual)
        token = C.eager_pruning.set(r["eager"])
        try:
            feasible = C.candidate_feasible(h, replacement, children, actual)
        finally:
            C.eager_pruning.reset(token)
        result = {
            "obligations": {
                "bindings": [[encode("name", n), encode("type", t)] for n, t in bindings.items()],
                "predicates": [encode("liquid", c) for c in predicates],
            },
            "feasible": feasible,
        }
        if feasible:
            nxt = W.expand_at_hole(p, h, replacement, children, p.depth + bool(children))
            result.update(qtt_feasible=nxt.qtt_feasible(), partial=encode_partial(nxt))
        return remove_loc(result)
    finally:
        fresh_counter.counter = old


def normalize(native):
    return remove_loc(native)
