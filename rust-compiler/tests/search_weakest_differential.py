"""Actual source weakest finite Horn assignment search; compare solution sets."""

import json
from time import monotonic
from aeon.compilation.session import CompilationSession
from aeon.core.types import t_int, t_bool, LiquidHornApplication
from aeon.synthesis.modules.synquid.solver import SMTQuery, Predicate, weakest_assignments
from aeon.typechecking.liquid import lower_context
from aeon.verification.vcs import Implication, LiquidConstraint, Conjunction
from aeon.verification.horn import mk_arg
from aeon.utils.name import fresh_counter
from ast_differential import encode, decode
from subtyping_differential import enc_c, dec_c
from core_typing_differential import ctx, n, lit, app, vr
from search_components_differential import normalize as normalize_grammar, request
from search_walk_differential import EMPTY

I, B = t_int, t_bool
X, Y = n("x", 910), n("y", 911)
x, y = vr("x", 910), vr("y", 911)
P, Q = n("k", 912), n("q", 913)
a = vr(mk_arg(0).name, mk_arg(0).id)
b = vr(mk_arg(1).name, mk_arg(1).id)


def bind(body, vars=((X, I), (Y, I)), premise=None):
    if premise is not None:
        name, ty = vars[-1]
        body = Implication(name, ty, premise, body)
        vars = vars[:-1]
    for name, ty in reversed(vars):
        body = Implication(name, ty, lit(True), body)
    return body


def pred(name, slots, quals, nonempty=None):
    h = LiquidHornApplication(name, slots)
    bound = tuple((v.name, t) for v, t in slots)
    return h, {
        "occurrence": encode("liquid", h),
        "qualifiers": [encode("liquid", q) for q in quals],
        "nonempty": enc_c(nonempty or bind(LiquidConstraint(app("!", h)), bound)),
    }


def req(constraints, predicates, initial=None, max_checks=None, timeout_ms=5000, entries=()):
    if initial is None:
        initial = [[]]
    return request(
        "search_weakest",
        entries,
        constraints=[enc_c(c) for c in constraints],
        predicates=predicates,
        initial=initial,
        max_checks=max_checks,
        timeout_ms=timeout_ms,
        registry=EMPTY,
    )


def corpus():
    # Weakest x>=0 wins over strict or equal strengthenings.
    for op in (">=", ">", "==", "!="):
        qs = [app(">=", a, lit(0)), app(">", a, lit(0)), app("==", a, lit(0)), app("<", a, lit(0))]
        h, p = pred(P, [(x, I)], qs)
        yield req([bind(LiquidConstraint(app(op, x, lit(0))), ((X, I),), h)], [p])
    # Incomparable strict-positive/negative alternatives.
    h, p = pred(P, [(x, I)], [app(">", a, lit(0)), app("<", a, lit(0))])
    vc = bind(LiquidConstraint(app("!=", x, lit(0))), ((X, I),), h)
    yield req([vc], [p])
    for nchecks in (0, 1, 2, 4, 50):
        yield req([vc], [p], max_checks=nchecks)
    yield req([vc], [p], timeout_ms=0)
    # Syntactically minimal conjunction x>=0 && y>=0, semantically
    # weaker sum>=0 alternative; native must retain actual weakest set.
    weak = app(">=", app("+", a, b), lit(0))
    h, p = pred(P, [(x, I), (y, I)], [app(">=", a, lit(0)), app(">=", b, lit(0)), weak])
    yield req([bind(LiquidConstraint(app(">=", app("+", x, y), lit(0))), premise=h)], [p])
    # Real scalar semantic-minimum comparisons over a common Unit scope:
    # strict and nonnegative sufficient sets imply the same coarse head,
    # but the negative alternative is incomparable. The same names recur
    # across comparisons, so prior SMT assumptions must not leak.
    from aeon.core.types import t_unit

    uv = n("unit", 0)
    quals = [app(">=", a, lit(0)), app(">", a, lit(0)), app("<", a, lit(0))]
    h, p = pred(P, [(x, I)], quals)
    p["nonempty"] = enc_c(bind(LiquidConstraint(app("!", h)), ((uv, t_unit), (X, I))))
    vc = bind(LiquidConstraint(app("||", app(">=", x, lit(0)), app("<", x, lit(-1)))), ((uv, t_unit), (X, I)), h)
    # Use distinct strict-negative qualifier to make the negative alternative
    # genuinely sufficient for this head.
    p["qualifiers"][-1] = encode("liquid", app("<", a, lit(-1)))
    yield req([vc], [p])
    # Distinct predicates, same variable; contradictory strengthening
    # must not count as a proof of an arbitrary head.
    h, p = pred(P, [(x, I)], [app(">", a, lit(0))])
    k, q = pred(Q, [(x, I)], [app("<", a, lit(0))])
    yield req([bind(LiquidConstraint(lit(False)), ((X, I),), app("&&", h, k))], [p, q])
    # Both unknowns are independently nonempty. Either can constrain
    # the fixed head; actual minimal solutions distinguish partitions.
    h, p = pred(P, [(x, I)], [app(">=", a, lit(0))])
    k, q = pred(Q, [(x, I)], [app(">=", a, lit(0))])
    yield req([bind(LiquidConstraint(app(">=", x, lit(0))), ((X, I),), app("&&", h, k))], [p, q])
    # Horn-head propagation: freeze old head, strengthen negative
    # occurrences only, then revisit the remaining violated clauses.
    yield req(
        [bind(LiquidConstraint(k), ((X, I),), h), bind(LiquidConstraint(app(">=", x, lit(0))), ((X, I),), k)], [p, q]
    )
    # No admissible qualifier and unsatisfiable nonempty valuation.
    h, p = pred(P, [(x, I)], [])
    yield req([bind(LiquidConstraint(app(">=", x, lit(0))), ((X, I),), h)], [p])
    h, p = pred(P, [(x, I)], [lit(False)])
    yield req([bind(LiquidConstraint(lit(False)), ((X, I),), h)], [p])
    # Source initial valuation (already holding one clause), and
    # repeated branches with no predicate authority.
    h, p = pred(P, [(x, I)], [app(">=", a, lit(0)), app(">", a, lit(0))])
    seed = [[encode("name", P), [encode("liquid", app(">=", a, lit(0)))]]]
    yield req([bind(LiquidConstraint(app(">", x, lit(0))), ((X, I),), h)], [p], initial=[seed])
    for c in (LiquidConstraint(lit(True)), LiquidConstraint(lit(False)), LiquidConstraint(app("<", lit(True), lit(1)))):
        yield req([c], [])
    # Boolean selector as a genuine qualifier.
    flag = n("flag", 920)
    flagv = vr("flag", 920)
    h, p = pred(P, [(flagv, B)], [a, app("!", a)])
    yield req([bind(LiquidConstraint(flagv), ((flag, B),), h)], [p])
    # Distinct two-argument qualifier and equations.
    h, p = pred(P, [(x, I), (y, I)], [app("==", a, b), app(">=", a, b), app("<=", a, b)])
    yield req([bind(Conjunction(LiquidConstraint(app(">=", x, y)), LiquidConstraint(app("<=", x, y))), premise=h)], [p])


def normalize(value):
    out = normalize_grammar(value)
    out.pop("stats", None)
    if "solutions" in out:
        # Alternative assignment sets are compared independent of
        # solver discovery order. Each exact syntactic valuation is
        # retained, not collapsed to an arbitrary one.
        for assignment in out["solutions"]["assignments"]:
            for _, qs in assignment:
                qs.sort(key=lambda q: json.dumps(q, sort_keys=True, ensure_ascii=False))
            assignment.sort(key=lambda a: json.dumps(a[0], sort_keys=True, ensure_ascii=False))
        out["solutions"]["assignments"].sort(key=lambda a: json.dumps(a, sort_keys=True, ensure_ascii=False))
    return out


def oracle(q):
    r = q["request"]
    old = fresh_counter.counter
    fresh_counter.counter = 0
    try:
        with CompilationSession().activate():
            context = ctx(r["entries"])
            predicates = {}
            for p in r["predicates"]:
                h = decode("liquid", p["occurrence"])
                predicates[h.name] = Predicate(
                    h, tuple(decode("liquid", q) for q in p["qualifiers"]), dec_c(p["nonempty"])
                )
            initial = [{decode("name", n): [decode("liquid", q) for q in qs] for n, qs in a} for a in r["initial"]]
            result = weakest_assignments(
                tuple(dec_c(c) for c in r["constraints"]),
                predicates,
                initial,
                SMTQuery(liquid_context=lower_context(context), deadline=monotonic() + r["timeout_ms"] / 1000),
                max_checks=r["max_checks"],
            )
            return normalize(
                {
                    "solutions": {
                        "status": result.status.value,
                        "assignments": [
                            [[encode("name", n), [encode("liquid", q) for q in qs]] for n, qs in a.items()]
                            for a in result.assignments
                        ],
                    }
                }
            )
    finally:
        fresh_counter.counter = old
