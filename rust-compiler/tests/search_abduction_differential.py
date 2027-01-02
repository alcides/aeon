"""Actual source branch-first IFAB and finite weakest-condition semantics."""

import json
from time import monotonic
from aeon.compilation.session import CompilationSession
from aeon.core import terms as T, types as Y
from aeon.synthesis.modules.synquid.abduction import abduce
from aeon.synthesis.modules.synquid.constraints import ConstraintState
from ast_differential import encode, decode
from core_typing_differential import ctx, n, var_entry, ref, lit, app, vr, ab
from search_components_differential import request, policy, pack_productions
from tactic_state_differential import prelude_entries
from literal_models_differential import eq
from search_walk_differential import EMPTY, walk, root, run_walk, decode_partial
from search_worklist_differential import typed, decode_hole
from aeon.synthesis.modules.tdsyn.actions import abduced_if_candidates
from aeon.synthesis.modules.tdsyn import constraints as C
from aeon.synthesis.modules.tdsyn.helpers import make_skip_fn
from aeon.synthesis.modules.tdsyn.library import clear_component_library_cache

I, B = Y.t_int, Y.t_bool
X, YN, FLAG = n("x", 910), n("y", 911), n("flag", 912)
x, y, flag = vr("x", 910), vr("y", 911), vr("flag", 912)
v = vr("v", 133)


def req(entries, branch, goal, quals=None, max_checks=None, timeout_ms=5000, registry=None):
    return request(
        "search_abduction",
        entries,
        branch=encode("term", branch),
        goal=encode("type", goal),
        qualifiers=None if quals is None else [encode("liquid", q) for q in quals],
        max_checks=max_checks,
        timeout_ms=timeout_ms,
        registry=registry or EMPTY,
    )


def branches(entries, goal, eager=True, skip=None, domain=False):
    return request(
        "search_abduced_branches",
        entries,
        hole=typed(n("h", 701), goal, domain=domain),
        policy=skip or policy(),
        eager=eager,
        registry=EMPTY,
    )


def corpus():
    prelude = prelude_entries()
    e = prelude + [var_entry(X, I), var_entry(YN, I), var_entry(FLAG, B)]
    maximum = ref(I, app("&&", app("&&", app(">=", v, x), app(">=", v, y)), app("||", eq(v, x), eq(v, y))))
    qs = [app(">=", x, y), app(">", x, y), app("!=", x, y)]
    yield req(e, T.Var(X), maximum, qs)
    yield req(e, T.Var(YN), maximum, [app(">=", y, x), app(">", y, x), app("!=", x, y)])
    yield req(e, T.Var(X), maximum, [])
    yield req(e, T.Var(X), maximum, None, max_checks=0)
    yield req(e, T.Var(X), maximum, qs, max_checks=1)
    yield req(e, T.Var(X), maximum, None)
    yield req(e, T.Var(YN), maximum, None)
    yield req(e, T.Var(X), I, None)
    yield req(e, T.Literal(0, I), ref(I, flag), [flag])
    yield req(e, T.Literal(0, I), ref(I, flag), [])
    yield req(e, T.Literal(0, I), ref(I, flag), [flag, app("!", flag)])
    yield req(e, T.Literal(0, I), ref(I, app("!=", x, lit(0))), [app(">", x, lit(0)), app("<", x, lit(0))])
    yield req(
        e,
        T.Literal(0, I),
        ref(I, app(">=", app("+", x, y), lit(0))),
        [app(">=", x, lit(0)), app(">=", y, lit(0)), app(">=", app("+", x, y), lit(0))],
    )
    yield req(e + [var_entry(n("impossible", 920), ref(I, lit(False)))], T.Var(X), maximum, qs)
    yield req(e, T.Var(n("missing", 921)), maximum, qs)
    # A logical condition may be proved but have no executable realization.
    p = n("predicate", 923)
    px = app("predicate", x, ident=923)
    yield req(e + [var_entry(p, ab(I, B), "uninterpreted")], T.Literal(0, I), ref(I, px), [px])
    # Actual source branch that applies a function with a dependent
    # requirement. Abduction must also satisfy the argument precondition.
    f = n("positive", 925)
    arg = n("arg", 926)
    positive = ab(ref(I, app(">", v, lit(0))), ref(I, eq(v, vr("arg", 926))), arg)
    goal = ref(I, app("&&", app(">=", v, x), app(">=", v, lit(0))))
    branch = T.Application(T.Var(f), T.Var(X))
    yield req(e + [var_entry(f, positive)], branch, goal, [app(">", x, lit(0)), app(">=", x, lit(0))])
    # Actual source TDSyn branch-first production, including empty
    # inference and ordinary unrefined/refinement-domain rejection.
    yield branches(e, maximum)
    yield branches(e, maximum, False)
    yield branches(e, maximum, skip=policy(unavailable=(X,)))
    yield branches(e, ref(I, flag))
    yield branches(e, ref(I, lit(False)))
    yield branches(e, I)
    yield branches(e, maximum, domain=True)
    yield branches([], ref(I, lit(False)), False)
    # Real source lazy scheduler at a refined focal goal. Compare actual
    # chosen branch/typed child, not a reconstruction of the policy.
    for seed in range(10):
        yield walk(e, root(ref(I, flag)), seed, first_index=0, eager=True)
    for seed in (0, 2, 5):
        yield walk(e, root(maximum), seed, first_index=0, eager=True)
    # Actual source-compiled max specification. Native compilation and
    # ordinary source hole identification provide real lexical context.
    from llvm_cpu_differential import request as source_request

    for seed in (2, 4, 8):
        q = source_request("def max(x:Int)(y:Int):{v:Int | ((v>=x)&&(v>=y))&&((v=x)||(v=y))} := ?body;")
        q["op"] = "verification_driver"
        q["request"].update(kind="search_source_walk", seed=str(seed), max_depth=3, eager=True)
        yield q


def normalize(value):
    from search_walk_differential import normalize as walk_normalize

    out = walk_normalize(value)
    if "abduction" in out:
        for k in ("conditions", "guards"):
            out["abduction"][k].sort(key=lambda q: json.dumps(q, sort_keys=True, ensure_ascii=False))
    return out


def oracle(q):
    r = q["request"]
    if r["kind"] == "search_source_walk":
        from search_walk_differential import source_oracle

        return normalize(source_oracle(r))
    with CompilationSession().activate():
        context = ctx(r["entries"])
        clear_component_library_cache()
        if r["kind"] in ("search_abduced_branches", "search_lazy_walk"):
            pol = r["policy"]
            target = decode("name", pol["target"])
            excluded = {decode("name", n) for n in pol["unavailable"]}
            base = make_skip_fn(target, {target: {"recursion": pol["recursion"]}})

            def skip(n):
                return n in excluded or base(n)

            if r["kind"] == "search_lazy_walk":
                return normalize(
                    run_walk(
                        decode_partial(r["partial"], context),
                        skip,
                        r["seed"],
                        r["max_depth"],
                        r["eager"],
                        r.get("first_index"),
                    )
                )
            token = C.eager_pruning.set(r["eager"])
            try:
                return normalize(
                    {"branches": pack_productions(abduced_if_candidates(decode_hole(r["hole"], context), skip))}
                )
            finally:
                C.eager_pruning.reset(token)
        result = abduce(
            ConstraintState(context, deadline=monotonic() + r["timeout_ms"] / 1000, max_checks=r["max_checks"]),
            decode("term", r["branch"]),
            decode("type", r["goal"]),
            qualifiers=None if r["qualifiers"] is None else frozenset(decode("liquid", q) for q in r["qualifiers"]),
        )
        return normalize(
            {
                "abduction": {
                    "status": result.status.value,
                    "guards": [[encode("liquid", g), encode("term", t)] for g, t in result.guards],
                    "conditions": [encode("liquid", g) for g in result.conditions],
                }
            }
        )
