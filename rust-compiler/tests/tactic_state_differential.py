"""Partial tactic state, real typed judgments, QTT and script comparisons."""

from aeon.core import terms as T, types as Y
from aeon.core.multiplicity import M0, M1
from aeon.utils.location import SynthesizedLocation, FileLocation
from aeon.utils.name import Name, fresh_counter
from ast_differential import encode, decode
from core_typing_differential import ctx, n, var_entry, type_entry, ctor_entry, ref, lit, app, vr

I, B, F = Y.t_int, Y.t_bool, Y.t_float
X, YN, H, J, A, FN = [n(s, i) for s, i in zip(["x", "y", "h", "j", "a", "f"], range(101, 107), strict=True)]
LOC = SynthesizedLocation("test")
FILE = FileLocation("proof.ae", (2, 1), (2, 6))


def prelude_entries():
    from aeon.elaboration.context import build_typing_context
    from aeon.prelude.prelude import typing_vars
    from aeon.sugar.lowering import lower_to_core_context
    from aeon.typechecking.context import VariableBinder, UninterpretedBinder, TypeConstructorBinder, TypeBinder

    result = []
    for b in lower_to_core_context(build_typing_context(typing_vars)).entries:
        if isinstance(b, TypeConstructorBinder):
            result.append(ctor_entry(b.name, b.args, b.arg_kinds, b.rforalls))
        elif isinstance(b, TypeBinder):
            result.append(type_entry(b.type_name, b.type_kind))
        elif isinstance(b, (VariableBinder, UninterpretedBinder)):
            result.append(var_entry(b.name, b.type, "variable" if isinstance(b, VariableBinder) else "uninterpreted"))
    return result


def req(kind, term, expected, entries=(), **kwargs):
    return dict(
        op="verification_driver",
        request=dict(
            kind=kind, term=encode("term", term), expected=encode("type", expected), entries=list(entries), **kwargs
        ),
    )


def corpus():
    h = T.Hole(H, FILE)
    j = T.Hole(J, LOC)
    ann = T.Annotation(h, I, LOC)
    arrow = Y.AbstractionType(X, I, B)
    int_arrow = Y.AbstractionType(X, I, I)
    linear = Y.AbstractionType(X, I, I, multiplicity=M1)
    erasure = Y.AbstractionType(X, I, Y.AbstractionType(YN, I, I, multiplicity=M1), multiplicity=M0)
    poly = Y.TypePolymorphism(A, Y.Kind.BASE, Y.TypeVar(A))
    poly_arrow = Y.TypePolymorphism(A, Y.Kind.BASE, Y.AbstractionType(X, Y.TypeVar(A), Y.TypeVar(A)))
    prelude = prelude_entries()
    positive = ref(I, app(">", vr("v", 133), lit(0)))
    conj = ref(I, app("&&", app(">", vr("v", 133), lit(0)), app("<", vr("v", 133), lit(10))))
    dep = Y.AbstractionType(X, I, ref(I, app("==", vr("v", 133), vr("x", 101))))
    for t, ty, entries in [
        (h, I, []),
        (ann, B, []),
        (T.Annotation(T.Annotation(h, positive, FILE), B, LOC), I, []),
        (T.Abstraction(YN, h, LOC), dep, []),
        (T.Application(T.Var(FN), h, LOC), B, [var_entry(FN, arrow)]),
        (T.Application(h, j, LOC), B, []),
        (T.If(h, j, h, LOC), I, []),
        (T.Rec(X, I, h, j, loc=FILE), B, []),
        (T.Rec(FN, int_arrow, T.Abstraction(X, T.Var(X)), j, loc=FILE), B, []),
        (T.Rec(X, I, T.Literal(1, I), T.Literal(True, B), decreasing_by=(h,), loc=FILE), B, []),
        (T.TypeApplication(T.Annotation(h, poly), I, LOC), I, []),
        (T.RefinementApplication(h, j, LOC), I, []),
        (T.Abstraction(X, h), I, []),
        (T.Let(X, ann, j), I, []),
        (T.TypeAbstraction(A, Y.Kind.BASE, h), poly, []),
        (T.ImplicitRefinementHole(H), I, []),
    ]:
        for refined in (True, False):
            yield req("tactic_judgments", t, ty, entries, refined=refined)
    # Distinct focal replacement operations preserve locations and unlike
    # ordinary substitution never replace a same-named Var.
    for t in (
        h,
        ann,
        T.Annotation(T.Annotation(h, I, FILE), B, LOC),
        T.Application(h, T.Var(H)),
        T.RefinementApplication(h, h, LOC),
        T.Rec(X, I, h, ann, decreasing_by=(h,), loc=FILE),
        T.Let(X, h, ann),
    ):
        for edit in ({"replacement": encode("term", T.Var(YN, LOC))}, {"expected": encode("type", positive)}):
            yield dict(
                op="verification_driver",
                request=dict(kind="tactic_rewrite", term=encode("term", t), target=encode("name", H), **edit),
            )
    # Actual QTT partial state examples from tactic_qtt_test.py, including
    # nonlocal consumption within the sketch, branch and erased parameters.
    for t, ty, e in [
        (T.Abstraction(X, h), linear, []),
        (T.Abstraction(X, T.Literal(0, I)), linear, []),
        (T.Abstraction(X, T.Var(X)), linear, []),
        (T.Abstraction(X, T.If(T.Literal(True, B), T.Var(X), T.Var(X))), linear, []),
        (T.Abstraction(X, T.If(T.Literal(True, B), T.Var(X), T.Literal(0, I))), linear, []),
        (T.Abstraction(X, T.Abstraction(YN, T.Var(X))), erasure, []),
        (T.Abstraction(X, T.Abstraction(YN, T.Var(YN))), erasure, []),
        (T.Abstraction(X, T.Abstraction(YN, h)), erasure, []),
    ]:
        yield req("tactic_feasible", t, ty, e)
    binary = Y.AbstractionType(X, I, Y.AbstractionType(YN, I, I, multiplicity=M1), multiplicity=M1)
    used = T.Abstraction(X, T.Application(T.Application(T.Var(FN), T.Var(X)), h))
    for step in ("assumption", "apply?"):
        yield req("tactic_step", T.Abstraction(X, T.Abstraction(YN, h)), erasure, target=encode("name", H), step=step)
        yield req("tactic_step", used, linear, [var_entry(FN, binary)], target=encode("name", H), step=step)
    bool_erase = Y.AbstractionType(X, B, Y.AbstractionType(YN, B, I), multiplicity=M0)
    arrow_erase = Y.AbstractionType(X, int_arrow, Y.AbstractionType(YN, int_arrow, I), multiplicity=M0)
    cases = [
        ("constructor", h, linear, []),
        ("constructor", ann, I, [var_entry(FN, int_arrow)]),
        ("constructor", h, I, [var_entry(FN, int_arrow)]),
        ("constructor", T.Abstraction(X, T.Abstraction(YN, h)), arrow_erase, []),
        ("constructor", h, I, [var_entry(FN, binary)]),
        ("constructor", h, I, []),
        ("constructor", h, I, [var_entry(FN, poly_arrow)]),
        ("constructor", h, B, [var_entry(FN, poly_arrow)]),
        (
            "constructor",
            h,
            I,
            [
                var_entry(
                    FN, Y.AbstractionType(X, I, Y.AbstractionType(YN, ref(I, app("==", vr("v", 133), vr("x", 101))), I))
                )
            ],
        ),
        ("constructor", h, I, [var_entry(X, int_arrow), var_entry(YN, int_arrow), var_entry(n("x", 200), int_arrow)]),
        ("constructor", h, I, [var_entry(FN, int_arrow), var_entry(n("f", 200), I, "uninterpreted")]),
        ("constructor", h, I, [var_entry(n("add", 200), int_arrow)]),
        ("constructor", h, dep, []),
        ("inst", h, poly, []),
        ("inst", T.Annotation(h, poly, FILE), poly, prelude),
        ("inst", ann, I, []),
        ("inst", T.If(T.Literal(True, B), T.Annotation(h, poly), j), I, []),
        ("split", T.Annotation(h, conj, FILE), conj, prelude),
        ("split", h, conj, prelude),
        ("split", h, I, []),
        ("split", T.Annotation(T.Annotation(h, conj, FILE), conj, LOC), conj, prelude),
        ("split", h, ref(I, app("&&", app(">", vr("v", 133), lit(0)), app("<", vr("v", 133), lit(10)), ident=33)), []),
        ("by_cases", ann, I, [var_entry(X, B)]),
        ("by_cases", h, I, [var_entry(X, I)]),
        ("by_cases", T.Abstraction(X, T.Abstraction(YN, h)), bool_erase, []),
        ("by_cases", h, I, [var_entry(X, B), var_entry(YN, B)]),
        ("assumption", T.If(T.Var(X), ann, j), I, [var_entry(X, B), var_entry(YN, I)]),
    ]
    for step, t, goal, entries in cases:
        yield req("tactic_step", t, goal, entries, target=encode("name", H), step=step)
    # Component library uses real type-directed polymorphic instantiation,
    # including retained datatype predicates re-elaborated as core arguments.
    from aeon.core.liquid import LiquidPredicate, LiquidVar

    p = n("p", 201)
    u = n("u", 202)
    box = n("Box", 203)
    dict_name = n("Dictionary", 204)
    sort = Y.AbstractionType(u, I, B)
    box_decl = ctor_entry(box, [A], [Y.Kind.BASE], [(p, sort)])
    plain_box = Y.TypeConstructor(box, [I])
    box_p = Y.TypeConstructor(box, [I], refinements=[LiquidPredicate((), LiquidVar(p))])
    eta_box = Y.TypeConstructor(box, [I], refinements=[LiquidPredicate((u,), app("p", LiquidVar(u), ident=201))])
    retained = Y.TypeConstructor(box, [I], refinements=[LiquidPredicate((u,), app(">", LiquidVar(u), lit(0)))])
    retained_true = Y.TypeConstructor(box, [I], refinements=[LiquidPredicate((u,), lit(True))])
    for body, goal in ((box_p, retained), (eta_box, retained), (box_p, retained_true), (box_p, plain_box)):
        sig = Y.RefinementPolymorphism(p, sort, Y.AbstractionType(X, I, body))
        yield req(
            "tactic_step",
            h,
            goal,
            prelude + [box_decl, var_entry(FN, sig)],
            target=encode("name", H),
            step="constructor",
        )
    marked = ctor_entry(dict_name)
    marked["data"]["is_typeclass"] = True
    dict_ty = Y.TypeConstructor(dict_name, [])
    yield req(
        "tactic_step",
        h,
        I,
        [marked, var_entry(FN, Y.AbstractionType(X, dict_ty, I)), var_entry(YN, int_arrow)],
        target=encode("name", H),
        step="constructor",
    )
    box_a = Y.TypeConstructor(box, [Y.TypeVar(A)])
    generic = Y.TypePolymorphism(A, Y.Kind.BASE, Y.AbstractionType(X, Y.TypeVar(A), box_a))
    precise = Y.TypeConstructor(box, [positive])
    yield req(
        "tactic_step",
        h,
        precise,
        prelude + [ctor_entry(box, [A], [Y.Kind.BASE]), var_entry(FN, generic)],
        target=encode("name", H),
        step="constructor",
    )
    # Actual source QTTValidator-style external sketch with a use outside the
    # focal goal. Reusing the linear x is rejected, choosing y is allowed.
    surrounding = T.Annotation(used, linear)
    guard = dict(
        term=encode("term", surrounding), target=encode("name", H), entries=[var_entry(FN, binary), var_entry(YN, I)]
    )
    for step in ("assumption", "apply?"):
        yield req("tactic_step", h, I, [var_entry(X, I)], target=encode("name", H), step=step, guard=guard)
        yield req(
            "tactic_step", h, I, [var_entry(X, I), var_entry(YN, I)], target=encode("name", H), step=step, guard=guard
        )
    # Multi-step explicit engine final check. Single arrow intro and branches
    # produce real candidates rather than hand-written expected tables.
    cases = [
        (int_arrow, [], ["constructor", "assumption"]),
        (linear, [], ["constructor", "assumption"]),
        (erasure, [], ["constructor", "constructor", "assumption"]),
        (linear, [], ["constructor"]),
        (I, [var_entry(FN, int_arrow), var_entry(YN, I)], ["constructor", "assumption"]),
        (I, [var_entry(FN, binary), var_entry(YN, I)], ["constructor", "assumption", "assumption"]),
        (I, [var_entry(X, B), var_entry(YN, I)], ["by_cases", "assumption", "assumption"]),
        (I, [var_entry(X, B), var_entry(YN, I)], ["by_cases", "assumption"]),
        (
            I,
            [var_entry(X, B), var_entry(YN, I), var_entry(FN, int_arrow)],
            ["by_cases", "assumption", "constructor", "assumption"],
        ),
        (poly, [var_entry(YN, I)], ["inst"]),
        (poly, [var_entry(YN, I)], ["inst", "assumption"]),
        (conj, prelude + [var_entry(X, positive)], ["split", "assumption"]),
        (conj, prelude + [var_entry(X, conj)], ["split", "apply?"]),
        (conj, prelude + [var_entry(X, positive)], ["split", "apply?"]),
        (I, [var_entry(FN, poly_arrow), var_entry(YN, I)], ["constructor", "assumption"]),
        (
            I,
            [
                var_entry(FN, Y.RefinementPolymorphism(p, sort, Y.AbstractionType(X, I, B))),
                var_entry(n("g", 205), Y.AbstractionType(X, B, Y.AbstractionType(YN, B, I))),
                var_entry(YN, I),
            ],
            ["constructor", "constructor", "constructor", "assumption", "assumption"],
        ),
    ]
    sig = Y.RefinementPolymorphism(p, sort, Y.AbstractionType(X, I, box_p))
    for goal, local in (
        (retained, [var_entry(FN, sig), var_entry(YN, I)]),
        (retained, [var_entry(FN, sig)]),
        (plain_box, [var_entry(FN, sig), var_entry(YN, I)]),
    ):
        cases.append((goal, prelude + [box_decl] + local, ["constructor", "assumption"]))
    for goal, entries, steps in cases:
        yield dict(
            op="verification_driver",
            request=dict(kind="explicit_tactics", expected=encode("type", goal), entries=entries, steps=steps),
        )


def oracle(r):
    from aeon.synthesis.tactics.holes import (
        collect_hole_judgments,
        replace_focal_hole,
        replace_hole_expected_annotation,
    )
    from aeon.synthesis.tactics.state import TacticState
    from aeon.synthesis.tactics.explicit_synth import TACTIC_REGISTRY, ExplicitTacticSynthesizer
    from aeon.synthesis.uis.api import SilentSynthesisUI
    from aeon.typechecking.context import RefinementBinder, ReflectedBinder
    from aeon.typechecking.typeinfer import check_type

    q = r["request"]
    old = fresh_counter.counter
    fresh_counter.counter = 0
    try:
        if q["kind"] == "tactic_rewrite":
            term = decode("term", q["term"])
            target = decode("name", q["target"])
            new = (
                replace_focal_hole(term, target, decode("term", q["replacement"]))
                if q.get("replacement")
                else replace_hole_expected_annotation(term, target, decode("type", q["expected"]))
            )
            return {"term": encode("term", new)}
        c = ctx(q["entries"])
        goal = decode("type", q["expected"])
        if q["kind"] == "explicit_tactics":
            t = ExplicitTacticSynthesizer(tuple(q["steps"])).synthesize(
                c, goal, lambda t: check_type(c, t, goal), lambda _: [], Name("proof", 1000), {}, ui=SilentSynthesisUI()
            )
            return {"candidate": encode("term", t) if t is not None else None}
        term = decode("term", q["term"])
        state = TacticState(c, term, goal)
        if q["kind"] == "tactic_feasible":
            return {"feasible": state.qtt_feasible()}
        if q["kind"] == "tactic_step":
            if q.get("guard"):
                from aeon.core.substitutions import substitution
                from aeon.synthesis.qtt import QTTValidator

                g = q["guard"]
                whole = decode("term", g["term"])
                target = decode("name", g["target"])
                full = ctx(g["entries"])
                validator = QTTValidator(lambda _: True, lambda t: substitution(whole, t, target), full)
                state.check_sketch = validator.feasible
            out = TACTIC_REGISTRY[q["step"]](state, decode("name", q["target"]))
            return {
                "state": {"term": encode("term", out.term), "goal": encode("type", out.goal)}
                if out is not None
                else None
            }
        js = collect_hole_judgments(c, term, goal, refined_types=q["refined"])

        def pairs(items):
            return [[encode("name", a), encode("type", b)] for a, b in items]

        return {
            "judgments": [
                dict(
                    name=encode("name", n),
                    expected=encode("type", ty),
                    concrete=pairs(scope.concrete_vars()),
                    typevars=[[encode("name", a), encode("kind", b)] for a, b in scope.typevars()],
                    refinements=pairs((b.name, b.type) for b in scope.entries if isinstance(b, RefinementBinder)),
                    reflected=[
                        [
                            encode("name", b.name),
                            encode("type", b.type),
                            encode("names", b.params),
                            encode("liquid", b.body),
                        ]
                        for b in scope.entries
                        if isinstance(b, ReflectedBinder)
                    ],
                )
                for n, (ty, scope) in sorted(js.items(), key=lambda item: (item[0].name, item[0].id))
            ]
        }
    except AssertionError:
        return {"error": "AssertionError"}
    finally:
        fresh_counter.counter = old


def connected_corpus():
    from pathlib import Path
    from module_differential import fixture
    from verification_driver_differential import request

    root = fixture()
    repo = Path(__file__).resolve().parents[2]
    cases = [
        "theorem t (b:Bool) (h:{p:Unit | true}):true := by (by_cases; assumption; assumption);",
        "theorem t (b:Bool) (h:{p:Unit | true}):true := by (by_cases; assumption);",
        "theorem t (h:{p:Unit | true}):true := by (by_cases; assumption; assumption);",
        "theorem t (h:{p:Unit | true}):true && true := by (split; assumption);",
        "theorem t (h:{p:Unit | true}):true && false := by (split; assumption);",
        "theorem t (h:{p:Unit | true}):true := by (split; assumption);",
        "theorem t (h:{p:Unit | true}):true := by (inst; assumption);",
        "def make (h:{p:Unit | true}):{p:Unit | true}:=h; theorem t(h:{p:Unit | true}):true := by (constructor; assumption);",
        "def make (h:{p:Unit | true}):{p:Unit | true}:=h; theorem t(h:{p:Unit | true}):true := by constructor;",
        "theorem t (h:{p:Unit | true}):true := by (constructor; assumption);",
        "theorem t (1 h:{p:Unit | true}) (b:Bool):true := by (by_cases; assumption; assumption);",
        "theorem t (0 h:{p:Unit | true}) (b:Bool):true := by (by_cases; assumption; assumption);",
        "theorem t (b:Bool) (h:{p:Unit | true}):true := by\n  have sub : true := by (by_cases; assumption; assumption)\n  exact sub\n",
    ]
    for source in cases:
        yield request(source, root, repo)
