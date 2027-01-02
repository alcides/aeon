"""Actual source reflection marker and by-script preparation, not proving."""

import ast
import json
from pathlib import Path
from dataclasses import replace
from aeon.compilation.session import CompilationSession
from aeon.verification.constructor_registry import register_constructors
from aeon.sugar import desugar as D
from aeon.sugar.parser import parse_main_program
from aeon.sugar.bind import bind_program
from aeon.utils.name import fresh_counter
from aeon.errors import AeonError
from lark.exceptions import UnexpectedToken, UnexpectedCharacters, VisitError
from surface_ast_differential import encode
from surface_ops_differential import decode
import surface_ops_differential


def oracle(r):
    req = r["request"]
    old = fresh_counter.counter
    fresh_counter.counter = 0
    session = CompilationSession()
    metadata = {
        decode(n): {"tactic_scripts": {decode(h): tuple(steps) for h, steps in scripts}}
        for n, scripts in req["metadata"]
    }

    def encoded_metadata():
        return [[encode(n), encode(m["tactic_scripts"])] for n, m in metadata.items()]

    def error(e):
        return (
            {"error": type(e).__name__}
            if isinstance(e, AssertionError)
            else {"error": type(e).__name__, "message": str(e)}
        )

    outputs = []
    try:
        with session.activate():
            for k, ctors in req["registry"]["groups"].items():
                register_constructors(
                    k, ctors, req["registry"]["parameter_counts"].get(k, 0), req["registry"]["fields"]
                )
            if req["term"] is not None:
                try:
                    term, scripts = D.lower_by_blocks_in_sterm(decode(req["term"]))
                    return {"term": encode(term), "scripts": encode(scripts), "fresh": str(fresh_counter.counter)}
                except (AssertionError, ValueError) as e:
                    return {"result": error(e), "fresh": str(fresh_counter.counter)}
            try:
                p = parse_main_program(req["source"], filename="test.ae")
                if req["bind"]:
                    p = bind_program(p, [], expand_classes=False)
            except (UnexpectedToken, UnexpectedCharacters, VisitError, AeonError):
                return {"error": "ParseError"}
            except AssertionError:
                return {"error": "AssertionError"}
            for i, body in req["bodies"]:
                p.definitions[i] = replace(p.definitions[i], body=decode(body))
            for phase in req["phases"]:
                try:
                    if phase == "gpu":
                        p = D._inject_gpu_import_if_needed(p)
                    elif phase == "reflect":
                        p = replace(p, definitions=D.reflect_underscore_in_definitions(p.definitions))
                    elif phase == "inline":
                        p = replace(p, definitions=D.inline_refinement_library_predicates(p.definitions))
                    elif phase == "by":
                        defs, metadata = D.lower_by_blocks_in_definitions(p.definitions, metadata)
                        p = replace(p, definitions=defs)
                except (AssertionError, ValueError, TypeError) as e:
                    return {
                        "result": error(e),
                        "metadata": encoded_metadata(),
                        "outputs": outputs,
                        "fresh": str(fresh_counter.counter),
                    }
                outputs.append({"ast": encode(p), "metadata": encoded_metadata(), "fresh": str(fresh_counter.counter)})
            return {"outputs": outputs}
    finally:
        fresh_counter.counter = old


def corpus():
    registry = {
        "groups": {"T": ["T_nil", "T_cons"]},
        "parameter_counts": {"T": 0},
        "fields": {"T_nil": [], "T_cons": ["Int", "T"]},
        "measures": {},
        "structural_measures": {},
    }

    def req(
        source=None,
        *,
        term=None,
        bind=False,
        phases=("gpu", "inline", "reflect", "by"),
        metadata=(),
        reg=registry,
        bodies=(),
    ):
        return {
            "op": "desugar_proofs",
            "request": {
                "source": source,
                "term": term,
                "bind": bind,
                "phases": list(phases),
                "registry": reg,
                "metadata": list(metadata),
                "bodies": list(bodies),
            },
        }

    programs = []
    root = Path(__file__).resolve().parents[2]
    for file in (
        "reflect_underscore_test.py",
        "recursive_reflection_test.py",
        "gpu_module_test.py",
        "theorem_syntax_test.py",
        "proof_combinators_test.py",
    ):
        tree = ast.parse((root / "tests" / file).read_text())
        for n in ast.walk(tree):
            if (
                isinstance(n, ast.Constant)
                and isinstance(n.value, str)
                and ("def " in n.value or "theorem " in n.value)
                and len(n.value) < 10000
            ):
                programs.append(n.value)
    programs += [
        "@gpu def f(x:Int):Int:=x;",
        "open Gpu\n@gpu def f(x:Int):Int:=x;",
        "import Gpu.Math\n@gpu def f(x:Int):Int:=x;",
        "import Math\n@gpu def f(x:Int):Int:=x;",
        "def f(x:Int):{y:Int|_ && _} := x+1;",
        "def f(x:Int):{y:Int|_} := f x;",
        "def f(x:Bool):{y:Bool|_} := f x;",
        "def f:{x:Int|_} := f;",
        "def f(x:Int):{y:Int|_} := let z := x in z;",
        "def f(x:Int):{y:Int|_} := fun y => y;",
        "def f(x:Int):{y:Int|_} := uninterpreted;",
        'def f(x:Int):{y:Int|_} := native_import "math";',
        "def f(x:T):{y:Int|_} := T_rec x 0 (fun h => fun t => h);",
        "def f(x:T):{y:Int|_} := T_rec x;",
        "def f(x:T):{y:Int|_} := T_rec x 0 1;",
        "def f(x:T):{y:Int|_} := T_rec x (fun y => y) 1;",
        "def Refinement_positive(x:Int):Bool := x>0; def f(x:{v:Int|Refinement_positive v}):{r:Int|Refinement_positive r}:=x;",
        "def Refinement_between(a:Int)(b:Int)(x:Int):Bool := a<=x && x<=b; def f(x:{v:Int|Refinement_between 0 1 v}):Int:=x;",
        "def Refinement_p(x:Int):Bool := x>0; def Refinement_q(x:Int):Bool := Refinement_p x; def f(x:{v:Int|Refinement_q v}):Int:=x;",
        "def Refinement_p(x:Int):Bool := x>0; def f(x:Int):Bool:=Refinement_p x;",
        "def Refinement_p(x:Int):Bool:=x>0; def f(x:{v:Int|Refinement_p}):Int:=x;",
        "theorem ok : true := by smt; theorem ok2 : true := by smt;",
        "def f(x:Int):Int := if true then (by smt) else (by smt);",
        "def f(x:Int):Int := let y := (by smt) in y;",
        "def f(x:Int):Int := by simp [];",
        "def f(x:Int):Int := (by smt);",
    ]
    for src in dict.fromkeys(programs):
        for bind in (False, True):
            yield req(src, bind=bind)
        yield req(src, phases=("reflect",))

    # Explicit conflict for a pre-existing generated hole key; no proof is run.
    def n(text, i=-1):
        return {"text": text, "id": str(i)}

    seen = set()
    for r in surface_ops_differential.corpus():
        data = r["request"]
        if data["kind"] != "type_in_term":
            continue
        t = data["value"]
        sig = json.dumps(t, sort_keys=True)
        if sig in seen:
            continue
        seen.add(sig)
        yield req(term=t, phases=("by",))
    loc = {"Synthesized": {"reason": "default"}}

    def by(*steps):
        return {"tag": "SBy", "steps": list(steps), "loc": loc}

    term = {"tag": "SIf", "cond": by("smt"), "then": by("exact x"), "otherwise": by("simp"), "loc": loc}
    yield req(term=term, phases=("by",))
    # Synthetic SBy is intentionally injected after parsing. The current
    # surface grammar often lowers `by smt` eagerly to a unit proof term,
    # so plain source examples do not exercise late tactic metadata.
    yield req("def f:Int:=0;", phases=("by",), bodies=[(0, by("smt"))])
    yield req(
        "def f:Int:=0;", phases=("by",), bodies=[(0, by("smt"))], metadata=[(n("f"), [(n("_by_1", 2), ["different"])])]
    )
    yield req("def f:Int:=0;", phases=("by",), bodies=[(0, by("smt"))], metadata=[(n("f"), [(n("_by_1", 2), ["smt"])])])
    yield req("def f:Int:=0; def g:Int:=1;", phases=("by",), bodies=[(0, term), (1, by("exact proof"))])
    yield req(
        "def f:Int:=0; def g:Int:=1;",
        phases=("by",),
        bodies=[(0, by("smt")), (1, by("exact proof"))],
        metadata=[(n("g"), [(n("_by_3", 4), ["different"])])],
    )
    yield req("def f:Int:=0;", phases=("by",), bind=True, bodies=[(0, term)])
