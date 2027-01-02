"""Actual theorem completion after lowering and binding, then whole checking."""

import ast
from pathlib import Path

from module_differential import fixture
from verification_driver_differential import request


def corpus():
    root = fixture()
    repo = Path(__file__).resolve().parents[2]
    # Source literals from the frozen theorem syntax suite, including
    # positive, negative, explicit goalless, and incompleteness controls.
    src = ast.parse((repo / "tests/theorem_syntax_test.py").read_text())
    names = {
        "test_arithmetic_have_calc_and_exact",
        "test_synthesis_tactic_runs_during_check_only",
        "test_cases_and_rewrite",
        "test_non_decreasing_recursive_theorem_rejected",
        "test_tactic_inside_have_runs_at_compile_time",
        "test_theorem_cannot_depend_on_unfinished_definition",
        "test_namespaced_theorem_must_be_complete",
        "test_layout_comments_and_multiline_expression",
        "test_theorem_statement_cannot_be_synthesized_implicitly",
        "test_calc_missing_start_has_diagnostic",
        "test_polymorphic_theorem",
    }
    for f in src.body:
        if isinstance(f, ast.FunctionDef) and f.name in names:
            call = next(
                n
                for n in ast.walk(f)
                if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "compile_source"
            )
            yield request(ast.literal_eval(call.args[1]), root, repo)
        if isinstance(f, ast.FunctionDef) and f.name == "test_false_proofs_rejected":
            for case in ast.literal_eval(f.decorator_list[0].args[1]):
                yield request(case, root, repo)
        if isinstance(f, ast.FunctionDef) and f.name == "test_list_induction":
            source = ast.literal_eval(f.body[0].value)
            yield request(source, root, repo)
            yield request(source.replace("simp [ih]", "exact ?unfinished"), root, repo)
    for body in ("?todo", "by assumption", "match x with |yes => unit"):
        yield request(
            f"inductive Choice |yes:Choice |no:Choice\ntheorem unfinished (x:Choice):true := {body};", root, repo
        )
    cases = [
        # No own proposition in scope, direct/transitive dependency and
        # refinement-only dependency through original exact identities.
        "theorem circular : false := by exact circular;",
        "theorem good : true := by smt; theorem use : true := by assumption;",
        "theorem false_first : false := by smt; theorem later : true := ?todo;",
        "def incomplete (x:Int):{p:Unit | x=0} := ?pending; def relay (x:Int):{p:Unit | x=0}:=incomplete x; theorem bad : 1=0 := by exact relay 1;",
        "def incomplete (x:Int):Int := ?pending; theorem bad (x:Int):incomplete x = incomplete x := by smt;",
        "def incomplete (x:Int):Int := ?pending; theorem good : true := by smt;",
        "theorem named_hole : true := ?main;",
        "theorem t (x:Int) (h:{p:Unit | x=0}):x=0 := by (assumption; assumption);",
        "theorem t (x:Int) (h:{p:Unit | x=0}):x>=0 := by assumption;",
        "theorem t (x:Int) (h:{p:Unit | x>=0}):x=0 := by assumption;",
        "theorem t (h:{p:Unit | true}):true := by (assumption; nonsense);",
        "theorem t (h:{p:Unit | true}):true := by (assumption; constructor);",
        "theorem t (h:{p:Unit | true}):true := by apply?;",
        "theorem t (0 h:{p:Unit | true}):true := by assumption;",
        "theorem t (1 h:{p:Unit | true}):true := by assumption;",
        "theorem t (1 h:{p:Unit | true}) (1 k:{p:Unit | true}):true := by apply?;",
        "theorem t (x:Int) (h:{p:Unit | x=0}):x>=0 := by apply?;",
        "inductive Nat a |zero:Nat a |succ(n:Nat a):Nat a + structuralRank(n:Nat a):Int\ntheorem reflexive (n:Nat Int):n=n := by\n  induction n with\n  |zero => smt\n  |succ k ih => smt\n",
        "inductive Nat a |zero:Nat a |succ(n:Nat a):Nat a + structuralRank(n:Nat a):Int\ntheorem bad (n:Nat Int):n=n := by\n  induction n with\n  |zero => smt\n  |succ k ih => exact ?unfinished\n",
        "theorem t (h:{p:Unit | true}):true := by\n  have h2 : true := by assumption\n  exact h2\n",
    ]
    for s in cases:
        yield request(s, root, repo)
    # Exact library-prefix handling, only local theorem-bearing units; no
    # dependency linking or claimed full library compilation in this seam.
    for s in (
        "theorem done (h:{p:Unit | true}):true := by assumption;",
        "theorem wrong (n:Int):n=n+1 := by smt;",
        "theorem unfinished : true := ?todo;",
        "def incomplete (x:Int):Int := ?pending; theorem good : true := by smt;",
        "def incomplete (x:Int):Int := ?pending;",
        "def incomplete (x:Int):Int := ?main;",
    ):
        r = request(s, root, repo)
        r["request"]["module"] = "ProofLibrary"
        yield r


def direct_corpus():
    from aeon.core import terms as T, types as Y
    from aeon.core.parser import parse_type
    from aeon.core.multiplicity import M1
    from ast_differential import encode
    from core_typing_differential import n, var_entry, type_entry, ref, lit, app, vr

    x, y, h, h2, a = n("x", 101), n("y", 102), n("h", 103), n("h2", 104), n("a", 105)
    I, B = Y.t_int, Y.t_bool
    ann = T.Annotation(T.Hole(h), I)
    terms = [
        T.Hole(n("main", 800)),
        T.ImplicitRefinementHole(h),
        T.Application(T.Hole(h), T.Hole(h2)),
        T.If(T.Hole(h), T.Hole(h2), T.Hole(h)),
        T.Rec(x, I, T.Hole(h), T.Hole(h2), decreasing_by=(T.Hole(n("metric", 106)),)),
        T.RefinementApplication(T.Hole(h), T.Hole(h2)),
        T.RefinementApplication(T.Hole(h), T.ImplicitRefinementHole(h2)),
        T.TypeAbstraction(a, Y.Kind.BASE, T.TypeApplication(T.Abstraction(x, ann), I)),
    ]
    for t in terms:
        yield dict(op="verification_driver", request=dict(kind="proof_holes", term=encode("term", t)))

    def judgment(term, expected, entries=()):
        return dict(
            op="verification_driver",
            request=dict(
                kind="proof_judgments",
                term=encode("term", term),
                expected=encode("type", expected),
                entries=list(entries),
            ),
        )

    f = n("f", 107)
    arrow = Y.AbstractionType(x, I, B)
    for t, ty, entries in [
        (T.Hole(n("main", 800)), I, []),
        (ann, B, []),
        (T.Abstraction(y, T.Hole(h)), Y.AbstractionType(x, I, ref(I, app("==", vr("v", 133), vr("x", 101)))), []),
        (T.If(T.Hole(h), T.Hole(h2), T.Hole(h)), I, []),
        (T.Application(T.Var(f), T.Hole(h)), B, [var_entry(f, arrow)]),
        (T.Application(T.Hole(h), T.Hole(h2)), B, []),
        (T.Rec(x, I, ann, T.Hole(h2)), B, []),
        (T.Rec(f, arrow, T.Abstraction(y, T.Hole(h)), T.Hole(h2)), B, []),
        (T.Rec(f, Y.AbstractionType(x, I, I), T.Abstraction(y, T.Var(y)), T.Hole(h2)), B, []),
        (T.Rec(x, I, T.Literal(1, I), T.Literal(True, B), decreasing_by=(T.Hole(h),)), B, []),
        (T.TypeApplication(T.Annotation(T.Hole(h), Y.TypePolymorphism(a, Y.Kind.BASE, Y.TypeVar(a))), I), I, []),
        (
            T.TypeAbstraction(a, Y.Kind.BASE, T.Hole(h)),
            Y.TypePolymorphism(n("b", 106), Y.Kind.BASE, Y.TypeVar(n("b", 106))),
            [],
        ),
        (T.RefinementApplication(T.Hole(h), T.ImplicitRefinementHole(h2)), I, []),
        (T.RefinementAbstraction(f, arrow, T.Hole(h)), Y.RefinementPolymorphism(n("p", 108), arrow, I), []),
        (T.Let(x, ann, T.Hole(h2), multiplicity=M1), B, []),
    ]:
        yield judgment(t, ty, entries)

    # Root assumption really synthesizes a candidate. Check both subtyping
    # directions, source concrete-variable order and name exclusion/shadowing.
    pos = ref(I, app(">", vr("v", 133), lit(0)))
    strong = ref(I, app(">", vr("v", 133), lit(5)))
    same = ref(I, app("<", lit(0), vr("v", 133)))
    cases = [
        (I, [], ["assumption"]),
        (I, [var_entry(x, I), var_entry(y, I)], ["assumption"]),
        (I, [var_entry(x, B), var_entry(y, I)], ["assumption"]),
        (I, [var_entry(x, I), var_entry(n("x", 109), B)], ["assumption"]),
        (I, [var_entry(x, I), var_entry(n("x", 109), I)], ["assumption"]),
        (I, [var_entry(n("unit", 109), I)], ["assumption"]),
        (I, [var_entry(n("add", 109), I), var_entry(y, I)], ["assumption"]),
        (I, [var_entry(x, I), var_entry(n("x", 109), B, "refinement")], ["assumption"]),
        (I, [var_entry(x, I, "uninterpreted")], ["assumption"]),
        (pos, [var_entry(x, pos)], ["assumption"]),
        (pos, [var_entry(x, same)], ["assumption"]),
        (pos, [var_entry(x, strong)], ["assumption"]),
        (pos, [var_entry(x, strong), var_entry(y, pos)], ["assumption"]),
        (strong, [var_entry(x, pos)], ["assumption"]),
        (I, [var_entry(x, strong)], ["assumption"]),
        (I, [var_entry(x, I)], ["assumption", "constructor"]),
        (I, [var_entry(x, I)], ["assumption", "unknown"]),
        (I, [var_entry(x, I)], []),
        (Y.TypeVar(a), [type_entry(a, Y.Kind.BASE), var_entry(x, Y.TypeVar(a))], ["assumption"]),
        (parse_type("(x:Int) -> Int"), [var_entry(f, parse_type("(x:Int) -> Int"))], ["assumption"]),
    ]
    from aeon.elaboration.context import build_typing_context
    from aeon.prelude.prelude import typing_vars
    from aeon.sugar.lowering import lower_to_core_context
    from aeon.typechecking.context import VariableBinder, UninterpretedBinder, TypeConstructorBinder, TypeBinder
    from core_typing_differential import ctor_entry

    prelude = []
    for b in lower_to_core_context(build_typing_context(typing_vars)).entries:
        if isinstance(b, TypeConstructorBinder):
            prelude.append(ctor_entry(b.name, b.args, b.arg_kinds, b.rforalls))
        elif isinstance(b, TypeBinder):
            prelude.append(type_entry(b.type_name, b.type_kind))
        elif isinstance(b, (VariableBinder, UninterpretedBinder)):
            prelude.append(var_entry(b.name, b.type, "variable" if isinstance(b, VariableBinder) else "uninterpreted"))
    for goal, entries in [
        (pos, [var_entry(x, pos)]),
        (pos, [var_entry(x, same)]),
        (pos, [var_entry(x, strong)]),
        (pos, [var_entry(x, strong), var_entry(y, pos)]),
        (strong, [var_entry(x, pos)]),
        (I, [var_entry(x, strong)]),
        (I, [var_entry(x, B), var_entry(y, I)]),
    ]:
        for tactic in ("assumption", "apply?"):
            cases.append((goal, prelude + entries, [tactic]))
    for goal, entries, steps in cases:
        yield dict(
            op="verification_driver",
            request=dict(kind="explicit_tactics", expected=encode("type", goal), entries=entries, steps=steps),
        )


def direct_oracle(r):
    from aeon.core.terms import Term
    from aeon.synthesis.identification import get_holes, get_holes_info
    from aeon.synthesis.tactics.explicit_synth import ExplicitTacticSynthesizer
    from aeon.synthesis.uis.api import SilentSynthesisUI
    from aeon.typechecking.context import RefinementBinder, ReflectedBinder
    from aeon.typechecking.typeinfer import check_type
    from aeon.utils.name import Name, fresh_counter
    from ast_differential import encode, decode
    from core_typing_differential import ctx

    q = r["request"]
    old = fresh_counter.counter
    fresh_counter.counter = 0
    try:
        if q["kind"] == "proof_holes":
            return {"holes": [encode("name", n) for n in get_holes(decode("term", q["term"]))]}
        c = ctx(q["entries"])
        ty = decode("type", q["expected"])
        if q["kind"] == "proof_judgments":
            js = get_holes_info(c, decode("term", q["term"]), ty, [], refined_types=True)
            out = []

            def pairs(items):
                return [[encode("name", a), encode("type", b)] for a, b in items]

            for n, (expected, scope) in sorted(js.items(), key=lambda item: (item[0].name, item[0].id)):
                out.append(
                    dict(
                        name=encode("name", n),
                        expected=encode("type", expected),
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
                )
            return {"judgments": out}
        t = ExplicitTacticSynthesizer(tuple(q["steps"])).synthesize(
            c, ty, lambda t: check_type(c, t, ty), lambda _: [], Name("proof", 1000), {}, ui=SilentSynthesisUI()
        )
        return {"candidate": encode("term", t) if isinstance(t, Term) else None}
    finally:
        fresh_counter.counter = old
