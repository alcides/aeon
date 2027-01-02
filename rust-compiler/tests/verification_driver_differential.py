"""Whole checked-core boundary. The oracle executes the original actual
check_type_errors (after actual refinement execution and second lowering)
and scans actual source diagnostics, rather than a copied verdict table.
"""

import ast
from pathlib import Path

from aeon.core.types import top
from aeon.errors import LinearityError
from aeon.typechecking.typeinfer import check_type_errors
from aeon.verification.decidability import collect_decidability_warnings
from aeon.verification.false_parameters import collect_false_parameter_warnings
from ast_differential import encode_location
from ownership_differential import diagnostic
from module_differential import fixture


def warning(w):
    return dict(location=encode_location(w.location), construct=w.construct, message=w.message)


def checked(ctx, term, path, strict, output, expected=top):
    ds = list(check_type_errors(ctx, term, expected))
    errors = [
        {"ownership": diagnostic(e)}
        if isinstance(e, LinearityError)
        else {"error": type(e).__name__, "loc": encode_location(e.position())}
        for e in ds
    ]
    false, decidability = [], []
    if not errors:
        false = [warning(w) for w in collect_false_parameter_warnings(term, source_path=path)]
        decidability = [warning(w) for w in collect_decidability_warnings(term, source_path=path)]
        if strict:
            errors.extend(
                {
                    "error": "UndecidableRefinementError",
                    "loc": w["location"],
                    "construct": w["construct"],
                    "message": w["message"],
                }
                for w in decidability
            )
    return dict(
        stage="checked_core",
        accepted=not errors,
        diagnostics=errors,
        false_parameter_warnings=false,
        decidability_warnings=decidability,
        output=output,
        deferred=[],
    )


def protocol_sources(repo):
    """Use the precise source literals and actual files from the 15 frozen
    LiquidJava-style protocol regression tests, no invented source analogue."""
    src = ast.parse((repo / "tests/liquidjava_protocols_test.py").read_text())
    main = next(
        ast.literal_eval(n.value)
        for n in src.body
        if isinstance(n, ast.Assign) and isinstance(n.targets[0], ast.Name) and n.targets[0].id == "MAIN"
    )
    for test in src.body:
        if not isinstance(test, ast.FunctionDef) or not test.name.startswith("test_"):
            continue
        if test.name.endswith("_example_typechecks"):
            example = test.name.removeprefix("test_").removesuffix("_example_typechecks")
            yield (repo / "examples/imports" / f"{example}_example.ae").read_text()
        else:
            expr = next(
                n.value
                for n in test.body
                if isinstance(n, ast.Assign) and isinstance(n.targets[0], ast.Name) and n.targets[0].id == "src"
            )
            assert isinstance(expr, ast.BinOp) and isinstance(expr.right, ast.Name) and expr.right.id == "MAIN"
            yield ast.literal_eval(expr.left) + main


def corpus():
    root = fixture()
    repo = Path(__file__).resolve().parents[2]
    # Frozen protocol programs cover independent whole verification and QTT.
    for source in protocol_sources(repo):
        yield request(source, root, repo)
    main = "\ndef main (_:Int):Unit:=print 0;"
    cases = [
        ("def f(x:Int):{r:Int | r>x}:=x+1;" + main, False),
        ("def f(x:Int):{r:Int | r>x}:=x;" + main, False),
        ("def f(x:Int):{r:Int | r>0 && r<0}:=x;" + main, False),
        ("def f(x:Int):{r:Int | r>0 && r<10}:=0;" + main, False),
        ("def f(x:Int):{r:Int | r>0 || r<0}:=0;" + main, False),
        ("def f(x:Int):{r:Int | r>0 || r<0}:=1;" + main, False),
        ("def f(x:Int):{r:Int | r>0 && r<10}:=11;" + main, False),
        ("def f(x:Int):{r:Int | r>0}:=0; def g(x:Int):{r:Int | r<0}:=1;" + main, False),
        ("def f(x:Int):{r:Int | r>0}:=let 1 y:=x in 0;" + main, False),
        ("def f(x:Int):Int:=let 1 y:=x in 0;" + main, False),
        ("def f(x:Int):Int:=let 1 y:=x in y;" + main, False),
        ("def f(x:{v:Int | false}):{r:Int | r>0}:=0;" + main, False),
        ("def f(x:{v:Int | 1>2}):{r:Int | r>0}:=0;" + main, False),
        ("def f(x:{v:Int | false}):Int:=0;" + main, True),
        ("def f(x:Int):Int:=1/0;" + main, False),
        ("def f(x:Int):Int:=1%x;" + main, False),
        ("def f(x:{v:Int | v!=0}):Int:=1/x;" + main, False),
        ("import List;def f(x:Int):{r:Int | List.all (fun a=>a>0) [1,2,3]}:=x;" + main, False),
        ("import List;def f(x:Int):{r:Int | List.all (fun a=>a>0) [1,0,3]}:=x;" + main, False),
        ("def mul (x:Int) (y:Int) : {v:Int | v = x * y} := x * y;" + main, False),
        ("def mul (x:Int) (y:Int) : {v:Int | v = x * y} := x * y;" + main, True),
        ("def f (x:Int) : {v:Int | v = x * 2} := x * 2;" + main, True),
        ("def f (x:Int) : {v:Int | v = 2 * x} := 2 * x;" + main, False),
        ("def f (x:Int) (y:{v:Int | v != 0}) : {v:Int | v = x / y} := x / y;" + main, True),
        ("def f (x:Int) (y:{v:Int | v != 0}) : {v:Int | v = x % y} := x % y;" + main, True),
        ("def f (x:Int) (y:Int) : {v:Int | v = x * y} := 0;" + main, True),
        ("def f (x:Int) (y:Int) : {v:Int | v = x * y} := let 1 z:=x in x*y;" + main, True),
        ("def f(x:Bool):Bool:=false;" + main, True),
        ("def f(x:Int):Int:=?hole;" + main, True),
        ("def f(x:{v:Int | v>0}):Int:=x; def g:{v:Int | f 0>0}:=0;" + main, False),
        ("def f(x:{v:Int | v>0}):Int:=x; def g:{v:Int | f 0>0}:=0; def h(x:Int):Int:=?hole;" + main, False),
    ]
    for source, strict in cases:
        yield request(source, root, repo, strict)

    # Previously connected Horn/reachability (now run the actual whole
    # diagnostic path after real folding, including source prechecks).
    from smt_prepare_differential import connected_reachability_corpus, connected_horn_corpus

    for r in list(connected_reachability_corpus()) + list(connected_horn_corpus()):
        yield request(r["request"]["source"], root, repo)
    # A thrown core error must stop before an independent linearity error.
    unreachable = next(connected_reachability_corpus())["request"]["source"]
    yield request(unreachable + "\ndef unused (x:Int):Int := let 1 resource:=x in 0;", root, repo)
    yield request("def f(x:{v:Bool | v=false}):Bool:=x;" + main, root, repo, True)


def request(source, root, repo, strict=False):
    return dict(
        op="desugar",
        request=dict(
            source=source,
            cwd=str(root / "project"),
            package=str(repo / "aeon"),
            main_hole=False,
            module=None,
            bind_result=True,
            lower=True,
            check_core=True,
            strict_decidable=strict,
        ),
    )


def oracle(r):
    from aeon.verification.decidability import classify_refinement
    from aeon.utils.name import fresh_counter
    from ast_differential import decode
    from core_typing_differential import ctx

    req = r["request"]
    if req["kind"] == "classify":
        return {"Ok": [warning(w) for w in classify_refinement(decode("liquid", req["refinement"]))]}
    term = decode("term", req["term"])
    path = req.get("source_path")
    if req["kind"] == "scan":
        return {
            "decidability": {"Ok": [warning(w) for w in collect_decidability_warnings(term, source_path=path)]},
            "false_parameters": {"Ok": [warning(w) for w in collect_false_parameter_warnings(term, source_path=path)]},
        }
    old = fresh_counter.counter
    fresh_counter.counter = 0
    try:
        return checked(ctx(req["entries"]), term, path, req["strict"], "", decode("type", req["expected"]))
    finally:
        fresh_counter.counter = old


def direct_corpus():
    from aeon.core import liquid as L, terms as T, types as Y, multiplicity as M
    from aeon.utils.name import Name
    from aeon.utils.location import FileLocation, SynthesizedLocation
    from ast_differential import encode
    from core_typing_differential import var_entry
    import itertools

    loc = FileLocation("test.ae", (1, 4), (1, 8))
    other = FileLocation("other.ae", (1, 4), (1, 8))
    synth = SynthesizedLocation("generated")
    x, y = Name("x", 41), Name("y", 42)
    vx, vy = L.LiquidVar(x), L.LiquidVar(y)
    c = L.LiquidLiteralInt(2)

    def app(op, args, pos=loc, ident=0):
        return L.LiquidApp(Name(op, ident), list(args), loc=pos)

    def req(kind, **fields):
        return {"op": "verification_driver", "request": {"kind": kind, **fields}}

    for op, a, b, pos in itertools.product(
        ("*", "*.", "/", "/.", "%", "%.", "**", "^", "+", "==", "f"), (vx, c), (vy, c), (loc, synth)
    ):
        yield req("classify", refinement=encode("liquid", app(op, [a, b], pos, 23)))
    for op in ("forall", "exists"):
        for args in ([], [vx], [vx, app("*", [vy, vx])]):
            yield req("classify", refinement=encode("liquid", app(op, args)))
    nested = app("*", [vx, app("/", [vy, vx])])
    yield req("classify", refinement=encode("liquid", nested))
    yield req("classify", refinement=encode("liquid", app("*", [L.LiquidHole(), vx])))
    for path in (None, "test.ae", "./test.ae", "other.ae"):
        a = Y.RefinedType(x, Y.t_int, app("*", [vx, vy], loc), loc=loc)
        b = Y.RefinedType(x, Y.t_int, app("*", [vx, vy], other), loc=other)
        false = Y.RefinedType(y, Y.t_int, L.LiquidLiteralBool(False), loc=synth)
        f = Y.AbstractionType(x, false, a, loc=loc)
        # Repeated predicates at same source span; different file same span
        # deduplicates only after path filtering. Synthetic parameter inherits
        # nearest authored term location. Annotation walk ordering differs.
        term = T.Rec(
            Name("f", 44),
            f,
            T.Annotation(T.Literal(0, Y.t_int, loc=other), b, loc=other),
            T.Rec(Name("g", 45), f, T.Literal(0, Y.t_int, loc=loc), T.Literal(0, Y.t_int, loc=loc), loc=loc),
            loc=loc,
        )
        yield req("scan", term=encode("term", term), source_path=path)

    # Real checked-core error classes/locations and ordered aggregate
    # diagnostics, independent of surface elaboration rejecting malformed code.
    i, b = T.Literal(0, Y.t_int, loc=loc), T.Literal(True, Y.t_bool, loc=loc)
    bad = T.Var(Name("missing", 92), loc=other)
    unused = T.Let(x, i, bad, loc=loc, multiplicity=M.M1)
    f = Y.AbstractionType(y, Y.t_int, Y.t_int)
    cases = [
        (i, Y.t_int, []),
        (b, Y.t_int, []),
        (bad, Y.top, []),
        (unused, Y.top, []),
        (T.Application(i, i, loc=other), Y.top, []),
        (T.Application(T.Var(x, loc=loc), b, loc=other), Y.top, [var_entry(x, f)]),
        (i, Y.TypeVar(Name("unknown", 97), loc=other), []),
        (T.Let(x, i, i, loc=other, multiplicity=M.M1), Y.top, []),
        (T.Let(x, i, i, loc=other, multiplicity=M.M1), Y.RefinedType(y, Y.t_int, app(">", [vy, c]), loc=loc), []),
    ]
    for term, expected, entries in cases:
        yield req(
            "check",
            term=encode("term", term),
            expected=encode("type", expected),
            entries=entries,
            source_path=None,
            strict=False,
        )
