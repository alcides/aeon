"""Actual source lazy walk and shared leaf completion, including RNG continuation."""

import random
import struct
from collections import Counter
from unittest.mock import patch

from aeon.compilation.session import CompilationSession
from aeon.core import types as Y, terms as T
from aeon.synthesis.modules import native_search as S
from aeon.synthesis.modules.tdsyn import constraints as C, worklist as W
from aeon.synthesis.modules.tdsyn.helpers import make_skip_fn
from aeon.synthesis.modules.tdsyn.library import clear_component_library_cache
from aeon.synthesis.modules.tdsyn.synthesizer import TDSynSynthesizer
from aeon.utils.name import fresh_counter
from aeon.verification.constructor_registry import register_constructors, register_measures
from ast_differential import encode, decode
from core_typing_differential import ctx, n, var_entry, ref, lit, vr, ab, ctor_entry, t
from literal_models_differential import eq
from search_components_differential import normalize as normalize_grammar, policy, request
from search_worklist_differential import typed, decode_hole, encode_partial, partial

STREAM_MODELS: Counter[str] = Counter()

I, B, F, SType = Y.t_int, Y.t_bool, Y.t_float, Y.t_string
H, J, K = n("h", 701), n("j", 702), n("k", 703)
V = vr("v", 133)
EMPTY: dict[str, dict] = {"groups": {}, "parameter_counts": {}, "fields": {}, "measures": {}, "structural_measures": {}}


def root(goal):
    return partial(T.Hole(H), [typed(H, goal)], goal)


def walk(entries, p, seed, max_depth=5, eager=False, first_index=None, registry=None, skip=None, attempts=None):
    return request(
        "search_lazy_walk",
        entries,
        partial=p,
        seed=str(seed),
        max_depth=max_depth,
        eager=eager,
        first_index=first_index,
        attempts=attempts,
        registry=registry or EMPTY,
        policy=skip or policy(),
    )


def completions(entries, p, registry=None):
    return request("search_literal_completions", entries, partial=p, registry=registry or EMPTY)


def corpus():
    # Fixed scalar/no-component grammar, includes actual RNG shuffles of all
    # scalar descriptions, empty constructor buckets and conditional route.
    for seed in range(12):
        yield walk([], root(I), seed, first_index=0)
    for ty in (I, B, F, SType):
        for seed in (0, 1, 7, -13, 2**100 + 7):
            yield walk([], root(ty), seed, max_depth=2)
    # Two real constructors plus unrelated entries in both indexed buckets.
    # Constructor-only search must shuffle them BEFORE filtering. Ordinary
    # fallback explores nonconstructor entries in the same fixed scope.
    box = t("Box", ident=710)
    box_decl = ctor_entry(n("Box", 710))
    make, empty, another = n("Box_make", 711), n("Box_empty", 712), n("other", 713)
    entries = [
        box_decl,
        var_entry(make, ab(I, box, n("payload", 714))),
        var_entry(empty, box),
        var_entry(another, box),
        var_entry(n("produce", 715), ab(B, box, n("flag", 716))),
        var_entry(n("scalar", 717), I),
    ]
    reg = {
        **EMPTY,
        "groups": {"Box": ["Box_make", "Box_empty"]},
        "parameter_counts": {"Box": 0},
        "fields": {"Box_make": ["Int"]},
    }
    for seed in range(16):
        yield walk(entries, root(box), seed, first_index=0, registry=reg)
    for seed in range(12):
        yield walk(entries, root(box), seed, max_depth=3, registry=reg)
    # Remaining-depth control and exact unavailable constructor names.
    for seed in (0, 1, 2, 5, 17):
        yield walk(entries, root(box), seed, max_depth=0, first_index=0, registry=reg)
        yield walk(entries, root(box), seed, registry=reg, first_index=0, skip=policy(unavailable=(empty, make)))
    # At the depth bound ordinary backward application is too deep but
    # a real forward application can close the goal with an in-scope
    # supplied argument; constructor/ordinary close buckets are empty.
    forward_entries = [box_decl, var_entry(make, ab(I, box, n("payload", 714))), var_entry(n("scalar", 717), I)]
    at_bound = root(box)
    at_bound["depth"] = 1
    for seed in range(8):
        yield walk(forward_entries, at_bound, seed, max_depth=1, first_index=0, registry=reg, eager=True)
    # Recursive data spines: a real registered constructor can introduce
    # another hole of the same datatype, or finish at a nullary leaf.
    nat = t("Nat", ident=730)
    nat_entries = [
        ctor_entry(n("Nat", 730)),
        var_entry(n("Nat_zero", 731), nat),
        var_entry(n("Nat_succ", 732), ab(nat, nat, n("prev", 733))),
    ]
    nr = {
        **EMPTY,
        "groups": {"Nat": ["Nat_zero", "Nat_succ"]},
        "parameter_counts": {"Nat": 0},
        "fields": {"Nat_succ": ["Nat"]},
    }
    for seed in range(12):
        yield walk(nat_entries, root(nat), seed, max_depth=3, registry=nr, eager=True)
    # Reuse the same RNG and sampler context over several attempts, even
    # after genuine failed walks. No reset or skipping the failed draws.
    for seed in (0, 7, 17):
        yield walk(nat_entries, root(nat), seed, max_depth=3, registry=nr, eager=True, attempts=6)
    for seed in (1, 7):
        yield walk([], root(I), seed, max_depth=2, attempts=6)
    # Function-typed subgoal: actual source opens a fresh lexical binder
    # and later searches in that child context, with shadowing avoided.
    arrow = ab(I, I, n("local", 723))
    for seed in range(10):
        yield walk([], root(arrow), seed, max_depth=3)
    nested = ab(I, ab(I, I, n("nested", 726)), n("outer", 725))
    for seed in (0, 3, 5, 7):
        yield walk([], root(nested), seed, max_depth=3)
    # Binder hint collides with an existing printed name; the actual
    # opened binder has a distinct printable spelling as well as an ID.
    for seed in (0, 3):
        yield walk([var_entry(n("local", 727), I)], root(arrow), seed, max_depth=3)
    # Actual root ownership gate: a complete synthesized function must
    # consume a linear binder, and must not consume an erased one.
    from aeon.core.multiplicity import M0, M1

    for mult in (M0, M1):
        goal = Y.AbstractionType(n("linear", 740), I, I, multiplicity=mult)
        for seed in range(5):
            yield walk([], root(goal), seed, max_depth=3)
    # The source joint leaf solver can produce a literal, but completed
    # root QTT rejects it if it would drop an obligated parameter.
    x = n("bound", 741)
    goal = Y.AbstractionType(x, I, I, multiplicity=M1)
    p = partial(T.Abstraction(x, T.Hole(H)), [typed(H, ref(I, eq(V, lit(37))), ("body",))], goal)
    yield completions([var_entry(x, I)], p)
    # Source model completion, exact unique typed dependent leaves; also
    # unrefined, no holes, logical domain, and nonleaf cases.
    pair = n("pair", 718)
    pair_ty = ab(I, ab(I, I, n("b", 719)), n("a", 720))
    spine = T.Application(T.Application(T.Var(pair), T.Hole(H)), T.Hole(J))
    e = [var_entry(pair, pair_ty)]
    hh = vr("h", 701)
    for val in (0, 7, -3):
        p = partial(
            spine,
            [
                typed(H, ref(I, eq(V, lit(val))), ("fun", "arg")),
                typed(J, ref(I, eq(V, hh)), ("arg",)),
            ],
            I,
            depth=1,
        )
        yield completions(e, p)
        yield walk(e, p, val, eager=True)
    for ty in (
        ref(I, eq(V, lit(37))),
        ref(B, eq(V, lit(False))),
        ref(SType, eq(V, lit("olá😀"))),
        ref(F, eq(V, lit(0.5))),
    ):
        yield completions([], root(ty))
        yield walk([], root(ty), -7, eager=True)
    for p in (
        root(I),
        root(box),
        partial(T.Literal(1, I), [], I),
        partial(T.Hole(H), [typed(H, ref(I, eq(V, lit(3))), domain=True)], None),
    ):
        yield completions([], p, reg)
    # Actual source-compiled sites. These fixtures exercise real linked
    # constructor signatures and real lexical typing judgments.
    from llvm_cpu_differential import request as source_request

    for source, seed, depth in [
        ("inductive Box | box (x:Int) : Box\ndef f:Box := ?body;", 1, 1),
        ("inductive Box | box (x:Int) : Box\ndef f:Box := ?body;", 3, 1),
        ("inductive Choice | a : Choice | b : Choice\ndef f:Choice := ?body;", 7, 2),
        ("inductive Choice | a : Choice | b : Choice\ndef f:Choice := ?body;", 9, 2),
        ("inductive Nat | zero : Nat | succ (prev:Nat) : Nat\ndef f:Nat := ?body;", 1, 3),
        ("inductive Nat | zero : Nat | succ (prev:Nat) : Nat\ndef f:Nat := ?body;", 3, 3),
        ("inductive Nat | zero : Nat | succ (prev:Nat) : Nat\ndef f:Nat := ?body;", 9, 3),
    ]:
        q = source_request(source)
        q["op"] = "verification_driver"
        q["request"].update(kind="search_source_walk", seed=str(seed), max_depth=depth, eager=False)
        yield q


def eager_corpus():
    # The same public worklist requests with all ordered eager options.
    # No source grammar reimplemented in this oracle.
    selected = 0
    for q in corpus():
        r = q["request"]
        if r["kind"] != "search_lazy_walk":
            continue
        if r.get("first_index") is not None:
            if int(r["seed"]) not in (0, 1, 7):
                continue
        elif r.get("attempts") is None and int(r["seed"]) not in (0, 3, 7):
            continue
        r["prefer_closed"] = bool(selected % 2)
        selected += 1
        yield q

    # Function root is preopened at depth zero (including dependent binders
    # and a colliding outer name), unlike an ordinary abstraction production.
    from aeon.core.multiplicity import M0, M1

    formal = n("preopened", 765)
    for goal in (
        ab(I, I, formal),
        ab(I, ab(I, I, n("inner", 766)), formal),
        ab(I, ref(I, eq(V, vr("preopened", 765))), formal),
        Y.AbstractionType(formal, I, I, multiplicity=M0),
        Y.AbstractionType(formal, I, I, multiplicity=M1),
    ):
        for preference in (None, True, False):
            q = walk([], root(goal), 3, max_depth=2)
            q["request"]["initial_type"] = encode("type", goal)
            q["request"]["prefer_closed"] = preference
            yield q
    # Whole ordered expansion with a real in-scope recursor scrutinee,
    # dependent inputs and the branch-first scalar path.
    box = t("Box", ident=770)
    rec = n("Box_rec", 771)
    entries = [
        ctor_entry(n("Box", 770)),
        var_entry(n("Box_make", 772), ab(I, box, n("payload", 773))),
        var_entry(rec, ab(box, ab(ab(I, I), I, n("handler", 774)), n("scrutinee", 775))),
        var_entry(n("a", 776), box),
        var_entry(n("b", 777), box),
    ]
    reg = {**EMPTY, "groups": {"Box": ["Box_make"]}, "parameter_counts": {"Box": 0}, "fields": {"Box_make": ["Int"]}}
    for goal in (I, ref(I, eq(V, lit(37))), ref(I, lit(False))):
        for prune in (False, True):
            q = walk(entries, root(goal), 0, first_index=0, eager=prune, registry=reg)
            q["request"]["prefer_closed"] = True
            yield q
    from search_abduction_differential import prelude_entries, X, YN, FLAG, v, x, y, flag
    from core_typing_differential import app

    goals = (
        ref(I, flag),
        ref(I, app("&&", app("&&", app(">=", v, x), app(">=", v, y)), app("||", eq(v, x), eq(v, y)))),
    )
    e = prelude_entries() + [var_entry(X, I), var_entry(YN, I), var_entry(FLAG, B)]
    for goal in goals:
        for prune in (False, True):
            q = walk(e, root(goal), 0, first_index=0, eager=prune)
            q["request"]["prefer_closed"] = True
            yield q

    # Preserve the measured recursive context from real compiled source,
    # including eager traversal through its existing linked constructors.
    from llvm_cpu_differential import request as source_request

    for source, depth in (
        ("inductive Choice | a : Choice | b : Choice\ndef f:Choice := ?body;", 2),
        ("inductive Box | box (x:Int) : Box\ndef f:Box := ?body;", 2),
        ("inductive Nat | zero : Nat | succ (prev:Nat) : Nat\ndef f:Nat := ?body;", 3),
        ("def f(n:{v:Int|v>=0}):Int decreasing_by [n] := ?body;", 3),
    ):
        q = source_request(source)
        q["op"] = "verification_driver"
        q["request"].update(kind="search_source_walk", seed="3", max_depth=depth, eager=False, prefer_closed=True)
        yield q

    from search_recursive_differential import corpus as recursive_corpus

    for fold in recursive_corpus():
        if fold["request"]["kind"] != "search_lazy_walk" or int(fold["request"]["seed"]) != 2:
            continue
        fold["request"]["prefer_closed"] = True
        yield fold


def stream(
    entries,
    goal,
    mode="enumerative",
    *,
    depth=1,
    limit=30,
    expansions=8,
    worklist=128,
    attempts=8,
    seed=3,
    registry=None,
    sketch=None,
    site=None,
    zero_budget=False,
    skip=None,
):
    return request(
        "search_candidate_stream",
        entries,
        goal=encode("type", goal),
        mode=mode,
        seed=str(seed),
        max_depth=depth,
        limit=limit,
        max_expansions=expansions,
        max_worklist=worklist,
        max_attempts=attempts,
        zero_budget=zero_budget,
        registry=registry or EMPTY,
        policy=skip or policy(),
        sketch=encode("term", sketch) if sketch is not None else None,
        site=encode("name", site) if site is not None else None,
    )


def stream_corpus():
    from aeon.core.multiplicity import M0, M1

    # Actual iter_candidates emits literal models before terminals and
    # continues from the same incomplete pop. Bounds apply after yields.
    for ty in (I, B, F, SType, ref(I, eq(V, lit(37))), ref(I, lit(False))):
        for expansions, worklist in ((0, 128), (2, 128), (4, 1)):
            q = stream([], ty, expansions=expansions, worklist=worklist, limit=15)
            # At depth one the ordinary conditional admits arbitrary
            # dead-arm values. Different actual SMT model orders can
            # change duplicate elimination, not the pop/expansion order.
            if ty == ref(I, eq(V, lit(37))) and expansions > 0:
                q["stream_model_choice"] = True
            yield q
    for ty in (I, B, F, SType, ref(I, eq(V, lit(37)))):
        yield stream([], ty, zero_budget=True, limit=15)
        for seed in (0, 7):
            yield stream([], ty, mode="random", seed=seed, attempts=5)
    # Source initial_partial opens the full arrow spine without charging
    # depth. Repeated iterator pulls keep the original binder and scopes.
    x = n("x", 810)
    for goal in (
        ab(I, B, x),
        ab(I, I, x),
        Y.AbstractionType(x, I, I, multiplicity=M1),
        Y.AbstractionType(x, I, I, multiplicity=M0),
        ab(I, ref(I, eq(V, vr("x", 810))), x),
    ):
        yield stream([], goal, depth=0, expansions=5, limit=20)
        yield stream([], goal, mode="random", depth=2, attempts=5, limit=8)
    box = t("Box", ident=820)
    make, empty, scalar = n("Box_make", 821), n("Box_empty", 822), n("scalar", 823)
    box_entries = [
        ctor_entry(n("Box", 820)),
        var_entry(make, ab(I, box, n("payload", 824))),
        var_entry(empty, box),
        var_entry(scalar, I),
    ]
    reg = {
        **EMPTY,
        "groups": {"Box": ["Box_make", "Box_empty"]},
        "parameter_counts": {"Box": 0},
        "fields": {"Box_make": ["Int"]},
    }
    for depth in (0, 1, 2):
        yield stream(box_entries, box, depth=depth, registry=reg, limit=15)
        yield stream(box_entries, box, mode="random", depth=depth, registry=reg, attempts=8, limit=10)
    # An arrow argument opens a fresh lexical scope separately for each
    # queued branch; the siblings must never see that branch's binder.
    factory = n("factory", 825)
    e = box_entries + [var_entry(factory, ab(ab(I, I, n("arg", 826)), box))]
    yield stream(e, box, depth=2, registry=reg, expansions=12, limit=25)
    yield stream(e, box, depth=2, registry=reg, expansions=8, limit=5)
    # Actual source QTTValidator in enclosing sketch. The candidate must
    # not duplicate an already-used linear parameter, and a completed
    # candidate cannot erase required usage. A shared hole is replaced
    # at both exact occurrences, not only the first.
    pair = n("pair", 831)
    pair_ty = ab(I, ab(I, I, n("b", 832)), n("a", 833))
    e = [var_entry(x, I), var_entry(pair, pair_ty)]

    def wrap(body, mult):
        return T.Annotation(T.Abstraction(x, body), Y.AbstractionType(x, I, I, multiplicity=mult))

    single = wrap(T.Hole(H), M1)
    duplicate = wrap(T.Application(T.Application(T.Var(pair), T.Var(x)), T.Hole(H)), M1)
    repeated = wrap(T.Application(T.Application(T.Var(pair), T.Hole(H)), T.Hole(H)), M1)
    erased = wrap(T.Hole(H), M0)
    for sketch in (single, duplicate, repeated, erased):
        yield stream(e, I, depth=1, sketch=sketch, site=H, expansions=5, limit=12)
        yield stream(e, I, mode="random", depth=2, sketch=sketch, site=H, attempts=6, limit=8)
    # Joint scalar completion rejected by linked ownership despite a
    # satisfiable refined result. Random must not yield an invalid term.
    yield stream(e, ref(I, eq(V, lit(37))), sketch=single, site=H, depth=1, expansions=1, limit=6)

    # TDSyn iter_input_candidates is not ordinary enumeration: every pop
    # consumes a step, terminal/model children yield before later siblings,
    # only unsolved partials are queued, failed random walks yield None.
    for mode in ("tdsyn", "tdsyn_enumerative", "tdsyn_backward", "tdsyn_random"):
        for ty in (I, B, F, SType, ref(I, lit(False))):
            for depth, expansions, worklist in ((0, 0, 128), (0, 2, 128), (1, 2, 1)):
                yield stream(
                    [], ty, mode=mode, depth=depth, expansions=expansions, worklist=worklist, attempts=4, limit=8
                )
        for goal in (ab(I, B, x), ab(I, I, x), ab(I, ref(I, eq(V, vr("x", 810))), x)):
            yield stream([], goal, mode=mode, depth=0, expansions=2, attempts=4, limit=8)
        for d in (0, 1, 2):
            yield stream(box_entries, box, mode=mode, depth=d, registry=reg, expansions=4, attempts=5, limit=8)
        yield stream(box_entries, box, mode=mode, depth=1, registry=reg, expansions=4, worklist=0, attempts=5, limit=8)
        for sketch in (single, duplicate, repeated, erased):
            yield stream(
                [var_entry(x, I), var_entry(pair, pair_ty)],
                I,
                mode=mode,
                depth=1,
                sketch=sketch,
                site=H,
                expansions=2,
                attempts=3,
                limit=5,
            )

    # A concrete variable mentioned by the result contract enables the
    # source root recursor-priority lane, even without recursion guidance.
    value, formal = n("value", 851), n("scrutinee", 852)
    rec = n("Value_rec", 853)
    entries = [
        var_entry(value, I),
        var_entry(rec, ab(I, ab(ab(I, I), ref(I, eq(V, vr("scrutinee", 852)))), formal)),
    ]
    for mode in ("tdsyn", "tdsyn_backward", "tdsyn_random"):
        for seed in (2, 7):
            yield stream(
                entries,
                ref(I, eq(V, vr("value", 851))),
                mode=mode,
                depth=1,
                expansions=3,
                attempts=4,
                limit=6,
                seed=seed,
            )

    # Each named action creates the actual source list once and starts a
    # fresh bounded TDSyn continuation per replacement. No cross-action dedup.
    av = n("a", 890)
    poly = Y.TypePolymorphism(av, Y.Kind.BASE, ab(Y.TypeVar(av), Y.TypeVar(av)))
    named_entries = [
        var_entry(n("x", 891), B),
        var_entry(n("v", 892), I),
        var_entry(n("id", 893), poly),
        var_entry(n("negate", 894), ab(B, B)),
    ]
    for mode in (
        "backward",
        "backward_lit",
        "backward_close",
        "backward_app",
        "backward_if",
        "forward_close",
        "forward_let_app",
        "forward_let_if",
        "forward_let_tapp",
        "forward_let_abs",
        "forward_let_tabs",
    ):
        for entries, goal in (([], B), (named_entries, B)):
            for depth, pops, limit in ((0, 0, 3), (1, 2, 4), (2, 3, 5)):
                yield stream(entries, goal, mode=mode, depth=depth, expansions=pops, limit=limit)
    for goal in (I, ab(I, I, x), ab(I, B, x), ab(I, ab(B, B), x)):
        for depth in (0, 1, 2):
            yield stream([], goal, mode="backward_abs", depth=depth, expansions=3, limit=6)
    # Conditional continuations need enough pop slots to close all
    # their branch and renewed-goal holes, unlike shallow failure controls.
    for mode in ("backward_if", "forward_let_if"):
        yield stream([], B, mode=mode, depth=1, expansions=64, worklist=256, limit=3)
    # Named application and close over actual constructors; no scalar fallback.
    for mode in (
        "backward_app",
        "backward_close",
        "forward_close",
        "forward_let_app",
        "forward_let_abs",
        "forward_let_tabs",
    ):
        yield stream(box_entries, box, mode=mode, depth=1, expansions=3, limit=6, registry=reg)
    # Exact Python identifier selection, including non-ASCII and operators.
    for name in ("id", "α", "á", "𝒙", "bad.name", "a-b", "$", "+", "⊕"):
        yield stream([var_entry(n(name, 899), poly)], B, mode="forward_let_tapp", depth=1, expansions=2, limit=4)
    for mode in ("backward_close", "forward_close", "backward_if", "forward_let_if"):
        yield stream(
            [var_entry(x, I), var_entry(pair, pair_ty)],
            I,
            mode=mode,
            depth=1,
            sketch=single,
            site=H,
            expansions=2,
            limit=3,
        )

    # Public one-step action: first validated complete, otherwise exactly
    # one partial renamed for further authored steps, not PBT continuation.
    for mode in (
        "backward",
        "backward_abs",
        "backward_lit",
        "backward_close",
        "backward_app",
        "backward_if",
        "forward_close",
        "forward_let_app",
        "forward_let_if",
        "forward_let_tapp",
        "forward_let_abs",
        "forward_let_tabs",
    ):
        for entries, goal in (([], B), (named_entries, B), (named_entries, ab(B, B))):
            yield stream(entries, goal, mode="public:" + mode, depth=0, expansions=0, limit=1)
    for mode in ("public:backward_close", "public:backward_lit", "public:backward_if"):
        yield stream([var_entry(x, I), var_entry(pair, pair_ty)], I, mode=mode, sketch=single, site=H, limit=1)

    # Actual compiled, linked single site; source validator checks the whole
    # replacement, not just the fragment in the focal typing context.
    from llvm_cpu_differential import request as source_request

    for source, action in (
        ("def f:Bool:=?body;", "backward_lit"),
        ("def f:Bool:=?body;", "backward_if"),
        ("def f(x:Int):Int:=?body;", "backward_close"),
        ("def f(1 x:Int):Int:=?body;", "backward_close"),
        ("def f(1 x:Int):Int:=?body;", "backward_lit"),
        ("def f:{v:Int|v=37}:=?body;", "backward_lit"),
        ("inductive Choice | a : Choice | b : Choice\ndef f:Choice:=?body;", "backward_close"),
        ("def f:Bool:=?body;", "forward_let_abs"),
        ("def f:Bool:=?body;", "forward_let_tabs"),
    ):
        q = source_request(source)
        q["op"] = "verification_driver"
        q["request"].update(kind="search_source_one_step", action=action)
        yield q


def joint_stream_corpus():
    from llvm_cpu_differential import request as source_request

    for source, seed, limit in (
        ("def f:{v:Int|v=7} := ?a; def g:{v:Bool|v=true} := ?b;", 0, 3),
        ("def f:{v:Int|v=7} := ?a; def g:{v:Bool|v=true} := ?b;", 7, 3),
        ("inductive Choice | a : Choice | b : Choice\ndef f:Choice := ?left; def g:Choice := ?right;", 7, 4),
        ("inductive Choice | a : Choice | b : Choice\ndef f:Choice := ?left; def g:Choice := ?right;", 3, 4),
        ("def consume(1 x:Int)(1 y:Int):Int := x+y; def pair(1 n:Int):Int := consume ?a ?b;", 1, 3),
        ("def consume(1 x:Int)(1 y:Int):Int := x+y; def pair(1 n:Int):Int := consume ?a ?b;", 7, 3),
        ("def f(0 x:Int):Int := ?a; def g:{v:Int|v=8} := ?b;", 1, 3),
        (
            "class Convert (a:B) (b:B) where convert : (x:a) -> b; "
            "instance : Convert Int Bool where convert x := x>0; "
            "def f [Convert a b] (x:a) : b := ?first; "
            "def g [Convert a b] (y:a) : b := ?second;",
            7,
            3,
        ),
        (
            "class Convert (a:B) (b:B) where convert : (x:a) -> b; "
            "instance : Convert Int Bool where convert x := x>0; "
            "def f [Convert a b] (x:a) : b := ?first; "
            "def g [Convert a b] (y:a) : b := ?second;",
            3,
            3,
        ),
        (
            "class Combine (a:B) (b:B) where combine : (1 x:a) -> (1 y:a) -> b; "
            "def result [Combine a b] (1 x:a) (1 y:a) : b := ?first; "
            "def other [Combine a b] (1 x:a) (1 y:a) : b := ?second;",
            7,
            2,
        ),
        (
            "class Consume (a:B) where consume : (1 x:a) -> Int; "
            "def result [Consume a] (1 x:a) : Int := (?first:Int)+(?second:Int);",
            7,
            8,
        ),
        (
            'linear type Res\ndef use_res (1 r:Res):Int := native "0"; '
            "def f (1 r:Res):Int := (?a : Int) + use_res (?b : Res);",
            7,
            15,
        ),
    ):
        q = source_request(source)
        q["op"] = "verification_driver"
        q["request"].update(
            kind="search_source_joint_random", seed=str(seed), max_depth=5, max_attempts=128, limit=limit
        )
        for class_name in ("Convert", "Combine", "Consume"):
            if f"class {class_name}" in source:
                q["joint_typeclass"] = class_name.lower()
        yield q


def stream_oracle(r, context, skip, name, raw=False):
    from itertools import islice
    from aeon.synthesis.modules.enumerative import iter_candidates
    from aeon.synthesis.modules.random_search import iter_random_candidates
    from aeon.synthesis.qtt import QTTValidator

    goal = decode("type", r["goal"])
    metadata = {name: {"recursion": r["policy"]["recursion"]}}
    check = None
    if r.get("sketch") is not None:
        sketch, site = decode("term", r["sketch"]), decode("name", r["site"])
        check = QTTValidator(
            lambda _: True, lambda candidate: W.substitute_holes_map(sketch, {site: candidate}), context
        ).feasible
    rng = random.Random(int(r["seed"]))
    stats = None
    if r["mode"].startswith("public:"):
        from aeon.synthesis.modules.tdsyn.synthesizer import TDSynOneStepSynthesizer
        from aeon.synthesis.api import SynthesisNotSuccessful
        from aeon.synthesis.uis.api import SilentSynthesisUI
        from aeon.typechecking.typeinfer import check_type
        from aeon.synthesis.identification import get_holes

        def validate(candidate):
            return check_type(context, candidate, goal)

        validator = validate
        if check is not None:
            validator = QTTValidator(
                validate, lambda candidate: W.substitute_holes_map(sketch, {site: candidate}), context
            )
        search = TDSynOneStepSynthesizer(r["mode"].removeprefix("public:"))
        # Supply exact source skip policy, including explicit unavailable names.
        with patch("aeon.synthesis.modules.tdsyn.synthesizer.make_skip_fn", return_value=skip):
            try:
                term = search.synthesize(context, goal, validator, lambda _: [], name, metadata, ui=SilentSynthesisUI())
                result = {"status": "partial" if get_holes(term) else "complete", "term": encode("term", term)}
            except SynthesisNotSuccessful:
                result = {"status": "no_candidate"}
        return normalize({"one_step": result, "random_witness": rng_witness(rng)})
    if r["mode"] == "enumerative":
        from aeon.synthesis.modules import enumerative

        stats = {"expanded": 0, "leaf_queries": 0, "model_rows": 0}
        original_expansions = enumerative.expansions_for_hole
        original_literals = enumerative.literal_completions

        def expansions(*args, **kwargs):
            stats["expanded"] += 1
            return original_expansions(*args, **kwargs)

        def completions(partial):
            stats["leaf_queries"] += 1
            result = original_literals(partial)
            stats["model_rows"] += len(result)
            return result

        it = iter_candidates(
            context,
            goal,
            name,
            metadata,
            max_depth=r["max_depth"],
            budget=0 if r["zero_budget"] else None,
            skip=skip,
            max_expansions=r["max_expansions"],
            max_worklist=r["max_worklist"],
            check_sketch=check,
        )
        with (
            patch.object(enumerative, "expansions_for_hole", expansions),
            patch.object(enumerative, "literal_completions", completions),
        ):
            terms = list(islice(it, r["limit"]))
    elif r["mode"].startswith("tdsyn"):
        mode = "random" if r["mode"] == "tdsyn_random" else "enumerative"
        direction = "backward" if r["mode"] == "tdsyn_backward" else "both"
        search = TDSynSynthesizer(mode, int(r["seed"]), direction=direction)
        rng = search._rng
        initial = S.initial_partial(context, goal, check_sketch=check) if check is not None else None
        it = search.iter_input_candidates(
            context,
            goal,
            skip,
            r["max_depth"],
            max_expansions=r["max_attempts"] if mode == "random" else r["max_expansions"],
            max_worklist=r["max_worklist"],
            initial=initial,
        )
        terms = list(islice(it, r["limit"]))
    elif r["mode"] != "random":
        from dataclasses import replace
        from aeon.synthesis.modules.tdsyn.synthesizer import ONE_STEP_ACTIONS

        search = TDSynSynthesizer("enumerative", int(r["seed"]))
        rng = search._rng
        if r["mode"] == "backward_abs":
            term, hole = W.fresh_hole(goal, context)
            initial = W.PartialAST(term, [hole], 0, check_sketch=check)
        else:
            initial = S.initial_partial(context, goal, check_sketch=check)
            hole = initial.holes[0]

        def named():
            for replacement, holes in ONE_STEP_ACTIONS[r["mode"]](hole, skip):
                partial = W.expand_at_hole(initial, hole, replacement, holes, 1 if holes else 0)
                yield from search.iter_input_candidates(
                    context,
                    goal,
                    skip,
                    r["max_depth"],
                    max_expansions=r["max_expansions"],
                    max_worklist=r["max_worklist"],
                    initial=replace(partial, expected_type=goal, context=context),
                )

        terms = list(islice(named(), r["limit"]))
    else:
        it = iter_random_candidates(
            context, goal, name, metadata, rng, r["max_depth"], max_attempts=r["max_attempts"], check_sketch=check
        )
        terms = list(islice(it, r["limit"]))
    result = {
        "terms": [encode("term", term) if term is not None else None for term in terms],
        "stopped": len(terms) < r["limit"],
        "random_witness": rng_witness(rng),
        "stats": stats,
    }
    return result if raw else normalize(result)


def decode_partial(raw, context):
    return W.PartialAST(
        decode("term", raw["term"]),
        [decode_hole(h, context) for h in raw["holes"]],
        raw["depth"],
        constraints=[decode("liquid", c) for c in raw["constraints"]],
        expected_type=decode("type", raw["expected_type"]) if raw["expected_type"] is not None else None,
        context=context,
    )


def rng_witness(rng):
    # The source stream is not consumed by reporting the witness.
    state = rng.getstate()
    try:
        return str(struct.unpack(">Q", struct.pack(">d", rng.random()))[0])
    finally:
        rng.setstate(state)


def run_walk(p, skip, seed, depth, eager, first_index=None, rng=None, prefer_closed=None):
    if rng is None:
        rng = random.Random(int(seed))
    if prefer_closed is not None:
        if first_index is not None:
            options = S.expansions_for_hole(p, p.holes[first_index], skip, depth, prune=eager)
            return {
                "walk": {"options": [{"partial": encode_partial(option)} for option in options]},
                "random_witness": rng_witness(rng),
            }
        steps = []
        selected_hole = None
        current = p

        def traced_choice(seq):
            nonlocal selected_hole, current
            selected = original_choice(seq)
            if isinstance(selected, W.TypedHole):
                selected_hole = selected
            elif isinstance(selected, W.PartialAST):
                assert selected_hole is not None
                index = next(i for i, h in enumerate(current.holes) if h.name == selected_hole.name)
                steps.append({"index": index, "selection": {"partial": encode_partial(selected)}})
                current = selected
            return selected

        original_choice = rng.choice
        with patch.object(rng, "choice", traced_choice):
            proposal = S.sample_one(p, skip, rng, depth, prefer_closed=prefer_closed, lazy=False)
        outcome = {"status": "stuck"} if proposal is None else {"status": "complete", "term": encode("term", proposal)}
        return {"walk": {"report": {"outcome": outcome, "steps": steps}}, "random_witness": rng_witness(rng)}
    token = C.eager_pruning.set(eager)
    try:
        search = TDSynSynthesizer(mode="random", expansion="lazy")
        if first_index is not None:
            selected = next(search._walk_expansions(p, p.holes[first_index], skip, rng, depth), None)
            return {
                "walk": {"selected": None if selected is None else {"partial": encode_partial(selected)}},
                "random_witness": rng_witness(rng),
            }
        steps = []
        original = TDSynSynthesizer._walk_expansions

        def traced(self, partial, hole, skip, rng, max_depth=None):
            for selected in original(self, partial, hole, skip, rng, max_depth):
                # sample_one consumes only the first yield of each generator.
                index = next(i for i, h in enumerate(partial.holes) if h.name == hole.name)
                steps.append({"index": index, "selection": {"partial": encode_partial(selected)}})
                yield selected

        # Actual source implementation drives the walk, selecting the
        # actual hole, trying complete literal models, and managing depth.
        with patch.object(TDSynSynthesizer, "_walk_expansions", traced):
            proposal = S.sample_one(p, skip, rng, depth, prefer_closed=False, lazy=True)
        outcome = {"status": "stuck"} if proposal is None else {"status": "complete", "term": encode("term", proposal)}
        return {"walk": {"report": {"outcome": outcome, "steps": steps}}, "random_witness": rng_witness(rng)}
    finally:
        C.eager_pruning.reset(token)


def source_oracle(r):
    import os
    from aeon.facade.driver import AeonConfig, AeonDriver
    from aeon.synthesis.uis.api import SilentSynthesisUI
    from aeon.synthesis.identification import incomplete_functions_and_holes, get_holes_info
    from aeon.synthesis.fitness_eval import without_main_placeholder

    old, cwd = fresh_counter.counter, os.getcwd()
    fresh_counter.counter = 0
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
            if r["kind"] == "search_source_one_step":
                from aeon.synthesis.entrypoint import make_validator
                from aeon.synthesis.qtt import QTTValidator
                from aeon.synthesis.modules.tdsyn.synthesizer import TDSynOneStepSynthesizer
                from aeon.synthesis.api import SynthesisNotSuccessful
                from aeon.synthesis.identification import get_holes

                [(fun, [name])] = targets
                goal, local = info[name]

                def replace(candidate):
                    return W.substitute_holes_map(program, {name: candidate})

                validator = QTTValidator(make_validator(context, replace, driver.metadata), replace, context)
                try:
                    term = TDSynOneStepSynthesizer(r["action"]).synthesize(
                        local, goal, validator, lambda _: [], fun, driver.metadata, ui=SilentSynthesisUI()
                    )
                    report = {"status": "partial" if get_holes(term) else "complete", "term": encode("term", term)}
                except SynthesisNotSuccessful:
                    report = {"status": "no_candidate"}
                return normalize(
                    {
                        "site": {
                            "name": encode("name", name),
                            "function": encode("name", fun),
                            "goal": encode("type", goal),
                            "outcome": report,
                        }
                    }
                )
            if r["kind"] == "search_source_joint_random":
                from itertools import islice
                from aeon.synthesis.joint import HoleSpec
                from aeon.synthesis.modules.random_search import RandomSearchSynthesizer
                from aeon.synthesis.qtt import QTTValidator
                from aeon.synthesis.modules import random_search

                from aeon.synthesis.scope import shadow_fitness_helpers, without_excluded_names
                from aeon.synthesis.typeclasses import prepare_typeclass_components
                from aeon.core.substitutions import substitution
                from time import monotonic

                specs = []
                components = {}
                exclude = frozenset(fun for fun, _ in targets)
                prepared_at = monotonic()
                for fun, names in targets:
                    for name in names:
                        goal, local = info[name]
                        scope = without_excluded_names(shadow_fitness_helpers(local, driver.metadata))
                        components[name] = prepare_typeclass_components(
                            scope,
                            goal,
                            exclude=exclude,
                            owner=fun,
                            deadline=prepared_at + 10,
                        )
                remaining = max(0, 10 - (monotonic() - prepared_at))
                for fun, names in targets:
                    for name in names:
                        goal, _ = info[name]
                        local = TDSynSynthesizer().prepare_context(
                            components[name].context, program, fun, driver.metadata
                        )
                        specs.append(HoleSpec(name, fun, goal, local))

                def expand(candidate):
                    return [
                        components[spec.name].expand(term) for spec, term in zip(specs, candidate.terms, strict=True)
                    ]

                def replace(candidate):
                    result = program
                    for spec, term in zip(specs, expand(candidate), strict=True):
                        result = substitution(result, term, spec.name)
                    return result

                products = []
                raw_products = []
                attempts = 0
                position = 0
                original = random_search.iter_random_candidates

                def observe_site(*args, **kwargs):
                    nonlocal attempts, position
                    if position == 0:
                        attempts += 1
                    candidate = next(original(*args, **kwargs), None)
                    if candidate is None:
                        position = 0
                    else:
                        position = (position + 1) % len(specs)
                        yield candidate

                def observe(candidates, *_args, **_kwargs):
                    for candidate in islice(candidates, r["limit"]):
                        raw_products.append([encode("term", term) for term in candidate.terms])
                        products.append([encode("term", term) for term in expand(candidate)])
                    return None

                # Observe the actual candidate iterator inside the real
                # source joint driver, not a reconstruction of its walk.
                with (
                    patch.object(random_search, "drive_candidates", observe),
                    patch.object(random_search, "iter_random_candidates", observe_site),
                ):
                    RandomSearchSynthesizer(int(r["seed"])).synthesize_joint(
                        tuple(specs),
                        QTTValidator(lambda _: True, replace, context),
                        lambda _: [],
                        specs[0].function,
                        driver.metadata,
                        budget=remaining,
                    )
                return normalize({"products": products, "raw_products": raw_products, "attempts": attempts})
            sites = []
            for fun, names in targets:
                for name in names:
                    goal, local = info[name]
                    local = TDSynSynthesizer().prepare_context(local, program, fun, driver.metadata)
                    skip = make_skip_fn(fun, driver.metadata)
                    hole = W.TypedHole(name, goal, local)
                    p = W.PartialAST(T.Hole(name), [hole], 0, expected_type=goal, context=local)
                    result = run_walk(
                        p, skip, r["seed"], r["max_depth"], r["eager"], prefer_closed=r.get("prefer_closed")
                    )
                    result["random_witness"] = int(result["random_witness"])
                    sites.append(
                        {
                            "name": encode("name", name),
                            "function": encode("name", fun),
                            "goal": encode("type", goal),
                            "report": result["walk"]["report"],
                            "random_witness": result["random_witness"],
                        }
                    )
            return normalize({"sites": sites})
    finally:
        os.chdir(cwd)
        fresh_counter.counter = old


def oracle(query, raw_stream=False):
    r = query["request"]
    if r["kind"] in ("search_source_walk", "search_source_joint_random", "search_source_one_step"):
        return source_oracle(r)
    old = fresh_counter.counter
    fresh_counter.counter = 0
    try:
        with CompilationSession().activate():
            clear_component_library_cache()
            reg = r["registry"]
            for name, cs in reg.get("groups", {}).items():
                register_constructors(name, cs, reg.get("parameter_counts", {}).get(name, 0), reg.get("fields", {}))
            for name, ms in reg.get("measures", {}).items():
                register_measures(name, ms, structural=reg.get("structural_measures", {}).get(name, []))
            context = ctx(r["entries"])
            if r["kind"] == "search_literal_completions":
                p = decode_partial(r["partial"], context)
                return normalize({"terms": [encode("term", term) for term in S.literal_completions(p)]})
            pol = r["policy"]
            name = decode("name", pol["target"])
            excluded = {decode("name", name) for name in pol["unavailable"]}
            base = make_skip_fn(name, {name: {"recursion": pol["recursion"]}})

            def skip(name):
                return name in excluded or base(name)

            if r["kind"] == "search_candidate_stream":
                return stream_oracle(r, context, skip, name, raw_stream)
            p = (
                S.initial_partial(context, decode("type", r["initial_type"]))
                if r.get("initial_type") is not None
                else decode_partial(r["partial"], context)
            )
            if r.get("attempts") is not None:
                rng = random.Random(int(r["seed"]))
                reports = [
                    run_walk(
                        p, skip, r["seed"], r["max_depth"], r["eager"], rng=rng, prefer_closed=r.get("prefer_closed")
                    )["walk"]["report"]
                    for _ in range(r["attempts"])
                ]
                return normalize({"walk": {"reports": reports}, "random_witness": rng_witness(rng)})
            return normalize(
                run_walk(
                    p,
                    skip,
                    r["seed"],
                    r["max_depth"],
                    r["eager"],
                    r.get("first_index"),
                    prefer_closed=r.get("prefer_closed"),
                )
            )
    finally:
        fresh_counter.counter = old


def compare(query, native):
    if method := query.get("joint_typeclass"):

        def variable_names(term):
            if isinstance(term, dict):
                if term.get("tag") == "var":
                    yield term["name"]["text"], term["name"]["id"]
                for value in term.values():
                    yield from variable_names(value)
            elif isinstance(term, list):
                for value in term:
                    yield from variable_names(value)

        assert len(native["products"]) == query["request"]["limit"], native
        assert any(n.startswith("_method_") for n, _ in variable_names(native["raw_products"])), native
        assert "_method_" not in repr(native["products"]), native
        for product in native["products"]:
            assert len(product) == 2
            left, right = ([n for n, _ in variable_names(term)] for term in product)
            if method == "consume":
                # Both holes share one linear x: no product consumes it
                # twice, even if raw aliases look like ordinary variables.
                assert (left + right).count("x") == 1 and (left + right).count("consume") == 1, product
            else:
                assert method in left and method in right, product
                assert "_inst1" in left and "_inst2" in right, product
                if method == "combine":
                    assert left.count("x") == left.count("y") == right.count("x") == right.count("y") == 1, product
                else:
                    assert "x" in left and "y" in right, product
    model_choice = bool(query.get("stream_model_choice"))
    raw_expected = oracle(query, raw_stream=model_choice)
    observed, expected = normalize(native), normalize(raw_expected) if model_choice else raw_expected
    if not query.get("stream_model_choice") or "terms" not in observed or "terms" not in expected:
        return observed, expected
    # The source explores a refined conditional whose unused arm admits
    # nonunique models. Retain the actual stream difference explicitly.
    # Require identical FIFO/expansion/solver-row counts, the unique first
    # result, bounded distinct source terms, and independent verification
    # and evaluation of every actual native and source proposal.
    from aeon.backend.evaluator import eval
    from aeon.typechecking.typeinfer import check_type
    from tactic_state_differential import prelude_entries

    r = query["request"]
    goal = decode("type", r["goal"])
    source_terms = [decode("term", t) for t in raw_expected["terms"]]
    native_terms = [decode("term", t) for t in native["terms"]]
    with CompilationSession().activate():
        context = ctx(prelude_entries() + r["entries"])

        def valid(terms):
            return (
                bool(terms)
                and len(terms) <= r["limit"]
                and len(set(terms)) == len(terms)
                and all(not W.locate_holes(t) and check_type(context, t, goal) and eval(t) == 37 for t in terms)
            )

        a, b = valid(native_terms), valid(source_terms)
        assert b, source_terms
    STREAM_MODELS["sequences"] += 1
    STREAM_MODELS["different"] += observed["terms"] != expected["terms"]
    STREAM_MODELS["native_values"] += len(native_terms)
    STREAM_MODELS["source_values"] += len(source_terms)
    return (
        {**observed, "terms": observed["terms"][:1], "all_valid": a},
        {**expected, "terms": expected["terms"][:1], "all_valid": b},
    )


def normalize(value):
    # Production family is native-side observability. Compare actual
    # selected partials and the continuation of the actual RNG stream.
    def strip(v):
        if isinstance(v, dict):
            return {k: strip(x) for k, x in v.items() if k != "family"}
        if isinstance(v, list):
            return [strip(x) for x in v]
        return v

    return normalize_grammar(strip(value))
