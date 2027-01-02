"""Actual source shared-symbol solver problem construction, not a proof."""

from ast_differential import encode, decode
from core_typing_differential import n, var_entry, type_entry, ctor_entry, ctx, ref, app, lit
from aeon.core import terms as T, types as Y, liquid as L
from aeon.utils.name import fresh_counter


def prelude():
    from aeon.elaboration.context import build_typing_context
    from aeon.prelude.prelude import typing_vars
    from aeon.sugar.lowering import lower_to_core_context
    from aeon.typechecking.context import VariableBinder, UninterpretedBinder, TypeConstructorBinder, TypeBinder

    out = []
    for b in lower_to_core_context(build_typing_context(typing_vars)).entries:
        if isinstance(b, TypeConstructorBinder):
            out.append(ctor_entry(b.name, b.args, b.arg_kinds, b.rforalls))
        elif isinstance(b, TypeBinder):
            out.append(type_entry(b.type_name, b.type_kind))
        elif isinstance(b, (VariableBinder, UninterpretedBinder)):
            out.append(var_entry(b.name, b.type, "variable" if isinstance(b, VariableBinder) else "uninterpreted"))
    return out


def corpus():
    I, B = Y.t_int, Y.t_bool
    x, y, v, h, g, f, k = (n(s, 100 + i) for i, s in enumerate(("x", "y", "v", "h", "g", "f", "k")))
    tail = T.Literal(1, I)
    entries = prelude()

    def r(ty, p):
        return ref(ty, p, v)

    def arrow(a, result):
        return Y.AbstractionType(x, a, result)

    def eq(a, b):
        return app("==", a, b)

    def add(a, b):
        return app("+", a, b)

    def lv(name):
        return L.LiquidVar(name)

    def req(program, lexical=True, es=entries, metadata=None):
        return dict(
            op="verification_driver",
            request=dict(
                kind="synthesis_problem",
                term=encode("term", program),
                expected=encode("type", Y.Top()),
                entries=es,
                lexical_only=lexical,
                metadata=metadata or {"functions": [], "core_queue": None},
            ),
        )

    for target in [0, 1, 5, -4, 2**70]:
        yield req(T.Rec(f, r(I, eq(lv(v), lit(target))), T.Hole(h), tail))
    for op in [">", ">=", "<", "<=", "!="]:
        yield req(T.Rec(f, r(I, app(op, lv(v), lit(0))), T.Hole(h), tail))
    for b in [True, False]:
        yield req(T.Rec(f, r(B, eq(lv(v), lit(b))), T.Hole(h), tail))
    for c in [0.125, -0.5]:
        yield req(T.Rec(f, r(Y.t_float, eq(lv(v), lit(c))), T.Hole(h), tail))
    for delta in [0, 1, -1, 7]:
        ty = arrow(I, r(I, eq(lv(v), add(lv(x), lit(delta)))))
        yield req(T.Rec(f, ty, T.Abstraction(y, T.Hole(h)), tail))
        yield req(T.Rec(f, ty, T.Hole(h), tail))
    for lexical in [True, False]:
        yield req(
            T.Rec(
                f,
                r(I, app(">", lv(v), lit(0))),
                T.Hole(h),
                T.Rec(k, r(I, eq(lv(v), add(lv(f), lit(1)))), T.Hole(g), tail),
            ),
            lexical,
        )
        yield req(T.Rec(f, I, T.Literal(7, I), T.Rec(k, r(I, eq(lv(v), lv(f))), T.Hole(g), tail)), lexical)
    yield req(T.Rec(f, r(I, eq(lv(v), lit(5))), T.Hole(h), T.Hole(n("main", 0))))
    yield req(T.Rec(f, Y.t_string, T.Hole(h), tail))
    yield req(T.Rec(f, Y.t_unit, T.Hole(h), tail))
    yield req(T.Let(f, T.Literal(3, I), T.Hole(h)))
    yield req(T.Rec(f, arrow(I, r(I, eq(lv(v), lv(x)))), T.Abstraction(y, T.Hole(h)), tail), False)


def connected_corpus():
    from llvm_cpu_differential import request

    for src in [
        "def x : {v:Int | v > 0} := ?hx; def y : {v:Int | v = x + 1} := ?hy;",
        "def f(x:Int) : {v:Int | v = x + 1} := ?hf; def g(x:Int) : {v:Int | v = f x + 1} := ?hg;",
        "@example(f 0 + g 0 = 3) def f(x:Int):Int := ?hf; def g(x:Int):Int := ?hg;",
        "def n : {v:Int | v = 2} := ?hn; def b(x:Int):{v:Bool | v = (x < 0)} := ?hb;",
        "def n : {v:Int | v = 2} := ?hn; def r : {v:Float | v = 1.5} := ?hr;",
        "def f(x:Int):Int := if ?hc then ?ht else ?he;",
        "def f : (x:Int) -> {v:Int | v = x + 1} := ?hf; def n:{v:Int | v = 2} := ?hn;",
        "def f(x:Int)(y:Int):{v:Int | v = x - y} := ?hf; def n:Int := ?hn;",
        "def x : {v:Int | v > 0 && v < 0} := ?hx; def y:Int := ?hy;",
        "def x:String := ?hx; def y:Int := ?hy;",
        "def f(x:Int):Int := ?hf; def g(x:Int):Int := ?hg; @property(4) def related(x:Int):Bool := f x + g x = x + 7;",
        'def f(x:Int):Int := ?hf; def g(x:Int):Int := ?hg; @property(4) def related(x:Int):Bool := native "True";',
        "def f(x:{v:Int|v>=0}):{v:Int|v>=x}:=?h;",
        "def f(x:Int):Int:=let y:=x+1 in ?h;",
        "def f:Int:=?h; def g:Int:=?h;",
        "def f(x:Int):Int:=?hf; def helper(x:Int):Int:=f x; @example(helper 3=5) def g:Int:=?hg;",
        "def h:Bool:=?hm; def k:Int:=if h then 1 else ?hk;",
        "def f(x:Int):Int:=?hf; def g(x:Int):Int:=if x>0 then f x else 1; @property(4) def related(x:Int):Bool:=g x>=0;",
        "def f(x:Int)(y:{v:Int|v>=x}):{v:Int|v>=y}:=?h;",
    ]:
        q = request(src)
        q["op"] = "verification_driver"
        q["request"]["kind"] = "synthesis_source_problem"
        q["request"]["lexical_only"] = True
        yield q


def oracle(q, compare=None, *, include_driver=False):
    from aeon.synthesis.identification import get_holes_info, incomplete_functions_and_holes, get_holes
    from aeon.synthesis.solver_problem import build_solver_problem
    from aeon.synthesis.joint import HoleSpec
    from aeon.synthesis.fitness_eval import without_main_placeholder
    from types import SimpleNamespace

    r = q["request"]
    old = fresh_counter.counter
    fresh_counter.counter = 0
    import os

    cwd = os.getcwd()
    from contextlib import ExitStack

    session_scope = ExitStack()
    try:
        if r["kind"] == "synthesis_source_problem":
            from aeon.facade.driver import AeonConfig, AeonDriver
            from aeon.synthesis.uis.api import SilentSynthesisUI

            os.chdir(r["cwd"])
            driver = AeonDriver(AeonConfig("none", SilentSynthesisUI(), 0, no_main=True, check_only=True))
            errors = driver.parse(r["path"])
            if errors:
                return {"error": "SourceRejected", "reason": str(errors)}
            # Real driver synthesis runs inside its compilation session.
            # Constructor/measure registries are session-local; comparing
            # against the default empty registry changes the grammar.
            session_scope.enter_context(driver.session.activate())
            c = driver.typing_ctx
            program = without_main_placeholder(driver.core)
            expected = Y.Top()
            metadata = driver.metadata
        else:
            c = ctx(r["entries"])
            program = without_main_placeholder(decode("term", r["term"]))
            expected = decode("type", r["expected"])
            metadata = {}
            for name, entry in r["metadata"]["functions"]:
                record = {}
                if entry.get("property") is not None:
                    record["property"] = True
                if entry.get("examples") is not None:
                    record["examples"] = [
                        SimpleNamespace(function=decode("name", ex["function"])) for ex in entry["examples"]
                    ]
                metadata[decode("name", name)] = record
        targets = incomplete_functions_and_holes(c, program)
        owners = {hole: fun for fun, holes in targets for hole in holes}
        names = tuple(dict.fromkeys(h for _, hs in targets for h in hs))
        if set(names) != set(get_holes(program)):
            return {"error": "SynthesisNotSuccessful"}
        info = get_holes_info(c, program, expected, targets, refined_types=True)
        holes = tuple(HoleSpec(name, owners[name], info[name][0], info[name][1]) for name in names)
        problem = build_solver_problem(c, program, holes, metadata, lexical_only=r["lexical_only"])
        encoded = {
            "problem": {
                "holes": [
                    {
                        "name": encode("name", h.name),
                        "symbol": encode("name", h.symbol),
                        "params": [[encode("name", n), encode("type", t)] for n, t in h.params],
                        "abstractions": encode("names", h.abstractions),
                        "base": encode("type", h.base),
                    }
                    for h in problem.holes
                ],
                "clauses": [
                    {
                        "variables": [[encode("name", n), encode("type", t)] for n, t in cl.variables],
                        "premise": encode("liquid", cl.premise),
                        "conclusion": encode("liquid", cl.conclusion),
                    }
                    for cl in problem.clauses
                ],
            }
        }
        if compare is not None:
            if include_driver:
                return compare(c, program, expected, problem, encoded, driver)
            return compare(c, program, expected, problem, encoded)
        return encoded
    except Exception as e:
        from aeon.synthesis.api import SynthesisNotSuccessful

        if isinstance(e, (SynthesisNotSuccessful, AssertionError, KeyError)):
            return {"error": "SynthesisNotSuccessful", "reason": str(e)}
        raise
    finally:
        session_scope.close()
        os.chdir(cwd)
        fresh_counter.counter = old


def normalized(result):
    """Only clause-bound alpha IDs and shared generated symbols are renamed.
    Preserve all input hole/formal identities, type fields and logical AST.
    Formula nodes are synthetic at this seam, not diagnostic locations.
    """
    if "error" in result:
        return {"error": result["error"]}
    problem = result["problem"]

    def key(name):
        return name["text"], name["id"]

    symbols = {key(h["symbol"]): {"symbol": i, "text": h["symbol"]["text"]} for i, h in enumerate(problem["holes"])}

    def clean(v, renames):
        if isinstance(v, list):
            return [clean(x, renames) for x in v]
        if isinstance(v, dict):
            if set(v) == {"text", "id"}:
                return renames.get(key(v), v)
            return {k: clean(x, renames) for k, x in v.items() if k != "loc"}
        return v

    holes = [clean(h, symbols) for h in problem["holes"]]
    clauses = []
    for clause in problem["clauses"]:
        renames = dict(symbols)
        for i, (name, _) in enumerate(clause["variables"]):
            renames[key(name)] = {"bound": i, "text": name["text"]}
        clauses.append(clean(clause, renames))
    return {"problem": {"holes": holes, "clauses": clauses}}
