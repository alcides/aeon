"""Actual recursive file compilation and linked unit behavior.

The Python oracle runs compile_file and the real linker, not the earlier
metadata test doubles. Every fixture is an actual source file.
"""

import ast
import os
from pathlib import Path
import tempfile

from ast_differential import encode, encode_location
from surface_ast_differential import encode as surface_encode
from verification_driver_differential import warning
from runtime_differential import evaluate
from ownership_differential import diagnostic

REPO = Path(__file__).resolve().parents[2]


def request(
    files,
    path="Main.ae",
    library=False,
    evaluate=False,
    strict=False,
    main_hole=None,
    exact=False,
    overrides=(),
    module_path=None,
):
    root = Path(tempfile.mkdtemp(prefix="aeon-native-units-"))
    for name, text in files.items():
        p = root / name
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)
    return dict(
        op="compilation",
        request=dict(
            cwd=str(root),
            package=str(REPO / "aeon"),
            path=str(root / path),
            library=library,
            evaluate=evaluate,
            strict=strict,
            main_hole=main_hole,
            exact=exact,
            module_path=module_path,
            overrides=[[[str(root / name), text] for name, text in edits.items()] for edits in overrides],
        ),
    )


def corpus():
    # Bound exact interface and canonical module path.
    for source in (
        "def value:Int := 7;",
        "private def secret:Int:=7; def public:Int:=secret;",
        "def shown:Int:=1; def hidden:Int:=2; export (shown);",
        "def inc (n:Int):{r:Int | r=n+1}:=n+1;",
        "def identity (x:a):a:=x;",
        "inductive Public | mk_public:Public export (mk_public);",
        "inductive Counter | zero:Counter + size(value:Counter):Int export (size);",
        "theorem done (h:{p:Unit | true}):true := by assumption;",
        "theorem wrong (n:Int):n=n+1 := by smt;",
        "def unfinished:Int:=?todo;",
        "def nonproof:{v:Int | v>0}:=0;",
    ):
        yield request({"Lib.ae": source}, path="Lib.ae", library=True)
    yield request({"Lib.ae": "def value:Int:=7;"}, path="Lib.ae", library=True, exact=True)
    yield request({"Lib.ae": "def inc(n:Int):{r:Int | r=n+1}:=n+1;"}, path="Lib.ae", library=True, exact=True)
    yield request(
        {"Pkg/Counter.ae": "def inc(n:Int):Int:=n+1;"},
        path="Pkg/Counter.ae",
        library=True,
        module_path="Pkg.Counter",
        exact=True,
    )
    yield request({}, path=str(REPO / "aeon/libraries/Math.ae"), library=True)
    yield request({"Main.ae": "import Math; def main(u:Int):Float:=Math.PI;"}, evaluate=True)
    # Main imports are inlined exactly once. Exercise the independently
    # compiled dependency interfaces and actual linked runtime core.
    counter = "def inc(n:Int):Int:=n+1;"
    for directive, qual in (
        ("import Counter;", "Counter."),
        ("import Counter as C;", "C."),
        ("open Counter;", ""),
        ("import Counter (inc);", ""),
    ):
        yield request(
            {"Counter.ae": counter, "Main.ae": directive + f"def main(u:Int):Int:={qual}inc 41;"}, evaluate=True
        )
    yield request(
        {"Counter.ae": counter, "Main.ae": "import Counter; def main(u:Int):Int:=Counter.inc 41;"},
        evaluate=True,
        exact=True,
    )
    # Dotted module and actual library-to-library linking.
    yield request(
        {"Data/Counter.ae": counter, "Main.ae": "import Data.Counter; def main(u:Int):Int:=Data.Counter.inc 41;"},
        evaluate=True,
    )
    yield request(
        {"A.ae": "def value:Int:=41;", "B.ae": "import A; def value:Int:=A.value+1;"},
        path="B.ae",
        library=True,
        evaluate=True,
    )
    # Reexport the original binder, not a fabricated implementation.
    yield request({"A.ae": "def value:Int:=41;", "B.ae": "import A; export A (value);"}, path="B.ae", library=True)
    yield request(
        {
            "A.ae": "def value:Int:=41;",
            "B.ae": "import A; export A (value);",
            "Main.ae": "import B; def main(u:Int):Int:=B.value+1;",
        },
        evaluate=True,
    )
    # Actual source export filtering and constructor/measure publication.
    yield request(
        {
            "Interface.ae": "inductive Hidden | mk_hidden:Hidden def shown:Int:=1; export (shown);",
            "Main.ae": "import Interface; def main(u:Int):Int:=Interface.mk_hidden;",
        }
    )
    yield request(
        {
            "Interface.ae": "inductive Public | mk_public:Public export (mk_public);",
            "Main.ae": "import Interface; def main(u:Int):Int:=if Interface.mk_public=Interface.mk_public then 0 else 1;",
        },
        evaluate=True,
    )
    yield request(
        {
            "Interface.ae": "inductive Counter | zero:Counter + size(value:Counter):Int export (size);",
            "Main.ae": "import Interface; def keep(x:{v:Counter | Interface.size v>=0}):Counter:=x;",
        }
    )
    yield request(
        {
            "A.ae": "inductive Public | mk_public:Public export (mk_public);",
            "B.ae": "import A; export A (mk_public);",
            "Main.ae": "import B; def main(u:Int):Int:=if B.mk_public=B.mk_public then 0 else 1;",
        },
        evaluate=True,
    )
    yield request(
        {
            "Left.ae": "def shared:Int:=1;",
            "Right.ae": "def shared:Int:=2;",
            "Main.ae": "open Left; open Right; def main(u:Int):Int:=shared;",
        }
    )
    yield request(
        {
            "Left.ae": "def shared:Int:=1;",
            "Right.ae": "def shared:Int:=2;",
            "Main.ae": "open Left; open Right; def main(u:Int):Int:=Left.shared+Right.shared;",
        },
        evaluate=True,
    )
    # Source ordinary libraries are not separately typechecked. Their
    # bodies must actually be checked in the main program.
    yield request({"Bad.ae": "def wrong:{v:Int | v>0}:=0;", "Main.ae": "import Bad; def main(u:Int):Int:=Bad.wrong;"})
    yield request({"Bad.ae": "def wrong:Int:=true;", "Main.ae": "import Bad; def main(u:Int):Int:=Bad.wrong;"})
    yield request({"Bad.ae": "def wrong:Int:=?missing;", "Main.ae": "import Bad; def main(u:Int):Int:=Bad.wrong;"})
    yield request({"Main.ae": "import Unknown; import Missing; def main(u:Int):Int:=0;"})
    yield request(
        {
            "A.ae": "def bad:Int:=true;",
            "B.ae": "def missing:Int:=?hole;",
            "Main.ae": "import A; import B; def main(u:Int):Int:=0;",
        }
    )
    yield request(
        {
            "A.ae": "def bad:Int:=true;",
            "B.ae": "def missing:Int:=?hole;",
            "Main.ae": "import B; import A; def main(u:Int):Int:=0;",
        }
    )
    # Diamond, using the exact frozen source regression fixture and both
    # input orders. Source inlining must preserve provider before consumers.
    shared = """inductive Shared | mk (value:Int) : Shared
    def value(s:Shared):Int := match s with | Shared.mk n => n;
    def twice(n:Int):Int := n * 2;"""
    consumer = """import Shared; def identity(s:Shared):Shared := s;
    def value(s:Shared):Int := Shared.twice (Shared.value (identity s));"""
    other = "import Shared; def increment(n:Int):Int := Shared.twice n + 1;"
    libs = {"Shared.ae": shared, "Consumer.ae": consumer, "Other.ae": other}
    yield request(libs, path="Consumer.ae", library=True)
    for imports in (
        "import Consumer; import Shared; import Other;",
        "import Other; import Shared; import Consumer;",
        "import Consumer; import Other;",
    ):
        yield request(
            {**libs, "Main.ae": imports + "def main(args:Int):Int:=Consumer.value (Shared.mk 20) + Other.increment 1;"},
            evaluate=True,
        )
    yield request(
        {**libs, "Final.ae": "import Consumer; import Other; def combined:Int:=Other.increment 1;"},
        path="Final.ae",
        library=True,
    )
    # A real theorem library importing a provider, verified with its
    # actual bodies rather than untrusted manifest signatures.
    yield request(
        {"A.ae": "def inc(n:Int):{r:Int | r=n+1}:=n+1;", "B.ae": "import A; theorem lemma(n:Int):A.inc n>n:=by smt;"},
        path="B.ae",
        library=True,
    )
    # Actual input snapshots invalidate even transitive dependencies.
    for transitive in (False, True):
        fs = {"A.ae": "def value:Int:=1;", "B.ae": "import A; def keep:Int:=A.value;"}
        path = "B.ae"
        if transitive:
            path = "C.ae"
            fs[path] = "import B; def keep:Int:=B.keep;"
        yield request(
            fs,
            path=path,
            library=True,
            overrides=[{"A.ae": "def value:Int:=2;"}, {"A.ae": "def value:Bool:=true;"}, {"A.ae": "def value:Int:=3;"}],
        )
    # Existing real standard-library path and induction fixture.
    yield request({"Main.ae": "import List; def main(u:Int):Int:=List.length [1,2,3];"}, evaluate=True)
    src = ast.parse((REPO / "tests/theorem_syntax_test.py").read_text())
    f = next(n for n in src.body if isinstance(n, ast.FunctionDef) and n.name == "test_list_induction")
    induction = ast.literal_eval(f.body[0].value)
    yield request({"Main.ae": induction})
    yield request({"Main.ae": induction.replace("simp [ih]", "exact ?unfinished")})
    yield request({"Main.ae": "def multiply(x:Int)(y:Int):{r:Int | r=x*y}:=x*y;"}, strict=True)
    yield request({"Main.ae": "def main(u:Int):Int:=?answer;"})
    yield request({"Main.ae": "def f(x:{v:Int | v>0}):Int:=x; def g:{v:Int | f 0>0}:=0;"})
    yield request({"Main.ae": "def main(u:Int):Int:=1/0;"})
    yield request({"Main.ae": "def main(u:Int):Int:=let 1 x:=u in 0;"})
    # Actual source libraries, plus full DENSER and Array checking (not
    # their unavailable accelerated/native execution backends).
    for module in ("Array", "Copy", "Testing", "String", "Refinement", "Num", "Denser"):
        yield request({}, path=str(REPO / f"aeon/libraries/{module}.ae"), library=True)
    for task in ("mnist", "cifar10", "smoke"):
        yield request({}, path=str(REPO / f"examples/benchmarks/denser/{task}.ae"), main_hole=False)
    yield request(
        {
            "Main.ae": "import Array; def main(_:Int):Int:=let 1 arr:=#[5,9] in let n:=Array.length arr in n+(Array.consume Array.sum) arr;"
        }
    )
    yield request({"Main.ae": "import Array; def main(_:Int):Int:=let 1 arr:=#[5,9] in Array.length arr;"})
    for name in ("normal_below_7_good", "normal_below_7_bad"):
        yield request({}, path=str(REPO / f"examples/probabilistic/{name}.ae"), main_hole=False)


def artifact_corpus():
    """Real on-disk warm unit replays, with exact source/native comparison.

    The native probe first compiles cold, creates a new compiler session,
    requires a real hit and compares the full result with the cold output.
    The separate source oracle still runs the original source compiler.
    """
    fixtures = [
        request({"Lib.ae": "def value:Int:=7;"}, path="Lib.ae", library=True, exact=True),
        request({"Lib.ae": "def inc(n:Int):{r:Int | r=n+1}:=n+1;"}, path="Lib.ae", library=True, exact=True),
        request({"Lib.ae": "def identity(x:a):a:=x;"}, path="Lib.ae", library=True),
        request({"Lib.ae": "private def secret:Int:=7; def public:Int:=secret;"}, path="Lib.ae", library=True),
        request({"Lib.ae": "def shown:Int:=1; def hidden:Int:=2; export (shown);"}, path="Lib.ae", library=True),
        request({"Lib.ae": "inductive Public | mk_public:Public export (mk_public);"}, path="Lib.ae", library=True),
        request(
            {"Lib.ae": "inductive Counter | zero:Counter + size(value:Counter):Int export (size);"},
            path="Lib.ae",
            library=True,
        ),
        request(
            {"Pkg/Counter.ae": "def inc(n:Int):Int:=n+1;"},
            path="Pkg/Counter.ae",
            library=True,
            module_path="Pkg.Counter",
            exact=True,
        ),
        request(
            {
                "Counter.ae": "def inc(n:Int):Int:=n+1;",
                "Main.ae": "import Counter; def main(u:Int):Int:=Counter.inc 41;",
            },
            evaluate=True,
            exact=True,
        ),
        request(
            {"A.ae": "def value:Int:=41;", "B.ae": "import A; def value:Int:=A.value+1;"},
            path="B.ae",
            library=True,
            evaluate=True,
        ),
        request(
            {
                "A.ae": "def value:Int:=41;",
                "B.ae": "import A; export A (value);",
                "Main.ae": "import B; def main(u:Int):Int:=B.value+1;",
            },
            evaluate=True,
        ),
        request({"A.ae": "def bad:{v:Int | v>0}:=0;", "Main.ae": "import A; def main(u:Int):Int:=A.bad;"}),
    ]
    fixtures = [(fixture, 2 if i in (9, 10) else 1) for i, fixture in enumerate(fixtures)]
    fixtures.extend(
        [
            (
                request(
                    {
                        "A.ae": "def value:Int:=40;",
                        "B.ae": "import A; def value:Int:=A.value+1;",
                        "C.ae": "import B; def value:Int:=B.value+1;",
                    },
                    path="C.ae",
                    library=True,
                    evaluate=True,
                ),
                3,
            ),
            (
                request(
                    {
                        "Shared.ae": "def twice(x:Int):Int:=x+x;",
                        "Left.ae": "import Shared; def lhs:Int:=Shared.twice 10;",
                        "Right.ae": "import Shared; def rhs:Int:=Shared.twice 11;",
                        "Main.ae": "import Left; import Right; def main(u:Int):Int:=Left.lhs+Right.rhs;",
                    },
                    evaluate=True,
                ),
                3,
            ),
            (request({"Main.ae": "import List; def main(u:Int):Int:=List.length [1,2,3];"}, evaluate=True), 1),
        ]
    )
    for fixture, minimum_hits in fixtures:
        q = fixture["request"]
        q["artifact_dir"] = str(Path(q["cwd"]) / "private-native-cache")
        q["minimum_artifact_hits"] = minimum_hits
        yield fixture


def core_metadata_corpus():
    def marked(files, **kw):
        fixture = request(files, **kw)
        fixture["request"]["metadata"] = True
        return fixture

    for header in (
        "",
        "@after_typecheck",
        "@after_typecheck(foo:=true)",
        "@llvm",
        "@llvm(true,false)",
        "@llvm(llvm:=false,cache:=true)",
        '@doc("function")\n@llvm(cache:=true)\n@after_typecheck',
        "@llvm(debug:=true)\n@llvm",
        "@gpu",
        '@gpu(target:="cuda",debug:=true,block_size:=128,thread_count:=32)',
        '@gpu("cpu",2,3,4,5)\n@llvm(debug:=true)',
    ):
        yield marked({"Main.ae": f"{header}\ndef f(x:Int):Int:=x+1; def main(u:Int):Int:=f u;"})
    yield marked({"Main.ae": "@after_typecheck(1)\ndef f(x:Int):Int:=x+1; def main(u:Int):Int:=f u;"})
    yield marked({"Main.ae": "@after_typecheck(1)\ndef f(x:Int):{r:Int | r>x}:=x; def main(u:Int):Int:=f u;"})
    yield marked({"Main.ae": '@doc("bad")\n@llvm\ndef f(x:Int):{r:Int | r>x}:=x; def main(u:Int):Int:=f u;'})
    for source in (
        "@llvm\ndef f(x:Int):Int:=x+1;",
        '@doc("function")\n@after_typecheck\ndef f(x:Int):Int:=x+1;',
        "@after_typecheck(1)\ndef f(x:Int):Int:=x+1;",
    ):
        yield marked({"Lib.ae": source}, path="Lib.ae", library=True)
        for directive, qual in (("import Lib;", "Lib."), ("import Lib as L;", "L."), ("open Lib;", "")):
            yield marked({"Lib.ae": source, "Main.ae": f"{directive} def main(u:Int):Int:={qual}f u;"})
    yield marked({"Main.ae": "@llvm\ndef f(x:Int)(y:Int):{r:Int | r=x*y}:=x*y;"}, strict=True, main_hole=False)
    yield marked({"Main.ae": "@after_typecheck\ndef f(x:Int):Int:=?hole;"}, main_hole=False)


def compile_output_corpus():
    def marked(files, **kw):
        fixture = request(files, **kw)
        fixture["request"]["compile_output"] = True
        return fixture

    effect = "def effect:{v:Unit | print 7=unit}:=unit; def value:Int:=41;"
    more = "import A; def effectB:{v:Unit | print 8=unit}:=unit; def value:Int:=A.value+1;"
    other = "def effectC:{v:Unit | print 9=unit}:=unit; def value:Int:=1;"
    yield marked({"A.ae": effect}, path="A.ae", library=True)
    yield marked({"A.ae": effect, "B.ae": more}, path="B.ae", library=True)
    yield marked({"A.ae": effect, "B.ae": more, "Main.ae": "import B; def main(u:Int):Int:=B.value;"})
    yield marked(
        {"A.ae": effect, "C.ae": other, "Main.ae": "import A; import C; def main(u:Int):Int:=A.value+C.value;"}
    )
    yield marked(
        {"A.ae": effect, "C.ae": other, "Main.ae": "import C; import A; def main(u:Int):Int:=A.value+C.value;"}
    )
    yield marked(
        {"A.ae": effect, "B.ae": more, "Main.ae": "import B; def main(u:Int):Int:=B.value;"}, overrides=[{}, {}]
    )
    yield marked(
        {"A.ae": effect, "Main.ae": "import A; @after_typecheck(1)\ndef f(x:Int):Int:=x; def main(u:Int):Int:=f u;"}
    )
    yield marked(
        {
            "Main.ae": effect
            + " def f(x:{x:Int | x>0}):Int:=x; def bad:{p:Unit | f 0>0}:=unit; def main(u:Int):Int:=?hole;"
        }
    )
    yield marked({"Main.ae": effect + " def main(u:Int):Int:=0;"})


def spine(t, exact=False):
    from aeon.core.terms import Rec

    names = []
    while isinstance(t, Rec):
        names.append(encode("name", t.var_name) if exact else t.var_name.name)
        t = t.body
    return names


def oracle(r):
    from aeon.compilation.compile import compile_file, _link_compiled_unit, dependency_units_for
    from aeon.compilation.session import CompilationSession
    from aeon.synthesis.identification import get_holes
    from aeon.errors import LinearityError
    from aeon.verification.decidability import collect_decidability_warnings
    from aeon.verification.false_parameters import collect_false_parameter_warnings

    q = r["request"]
    from aeon.utils.name import fresh_counter

    old_counter = fresh_counter.counter
    fresh_counter.counter = 0
    old = os.getcwd()
    os.chdir(q["cwd"])
    session = CompilationSession()

    def source(unit):
        return {"path": unit.source_path, "hash": unit.source_hash}

    def exports(unit, exact=False):
        return [
            [n, encode("name", e.internal_name), encode("type", e.core_type), surface_encode(e.sugar_type)]
            if exact
            else [n, e.internal_name.name]
            for n, e in unit.exports.items()
        ]

    def error(e):
        if isinstance(e, LinearityError):
            return {"ownership": diagnostic(e)}
        return {"error": type(e).__name__, "loc": encode_location(e.position())}

    def compile_one():
        from decorator_differential import metadata_wire
        from contextlib import redirect_stdout, nullcontext
        import io

        captured = io.StringIO()
        context = redirect_stdout(captured) if q.get("compile_output") else nullcontext()
        try:
            with context:
                unit, errors = compile_file(
                    q["path"],
                    is_main=not q["library"],
                    is_main_hole=q["main_hole"],
                    write_cache=False,
                    module_path=q.get("module_path"),
                )
        except AssertionError as e:
            if (q.get("metadata") or q.get("compile_output")) and str(e) == "after_typecheck expects no arguments":
                result = {"accepted": False, "errors": [{"error": "AssertionError", "loc": None}], "deferred": []}
                if q.get("compile_output"):
                    result["compile_output"] = captured.getvalue()
                return result
            raise
        snapshot = {}
        if q.get("compile_output"):
            snapshot["compile_output"] = captured.getvalue()
        if q.get("metadata"):
            snapshot.update(
                source_metadata=metadata_wire(unit.source_metadata), unit_metadata=metadata_wire(unit.metadata)
            )
        if errors:
            result = {"accepted": False, "errors": [error(e) for e in errors], "deferred": []}
            if q.get("metadata") and unit.source_metadata:
                # Match the source driver's diagnostic/tooling seam, where
                # metadata is recomputed for the invalid main core.
                try:
                    snapshot["linked_metadata"] = metadata_wire(_link_compiled_unit(unit, is_main=not q["library"])[2])
                except AssertionError as e:
                    snapshot["linked_metadata"] = {"error": "AssertionError", "message": str(e)}
                result.update(snapshot)
            if q.get("compile_output"):
                result["compile_output"] = captured.getvalue()
            return result
        core, ctx, meta, trust = _link_compiled_unit(unit, is_main=not q["library"])
        if q.get("metadata"):
            snapshot["linked_metadata"] = metadata_wire(meta)
        false, dec = [], []
        if not q["library"]:
            false = [warning(w) for w in collect_false_parameter_warnings(core, source_path=q["path"])]
            dec = [warning(w) for w in collect_decidability_warnings(core, source_path=q["path"])]
            if q["strict"] and dec:
                return {
                    "accepted": False,
                    "errors": [
                        {
                            "error": "UndecidableRefinementError",
                            "loc": x["location"],
                            "construct": x["construct"],
                            "message": x["message"],
                        }
                        for x in dec
                    ],
                    "deferred": [],
                    **snapshot,
                }
        deps = dependency_units_for(unit)
        return dict(
            accepted=True,
            module=unit.module_path,
            source=source(unit),
            exports=exports(unit, q["exact"]),
            dependencies=unit.dependencies,
            dependency_sources=[[n, {"path": p, "hash": h}] for n, (p, h) in unit.dependency_sources.items()],
            dependency_order=[d.module_path for d in deps],
            cached=[[d.module_path, source(d), exports(d), spine(d.core_spine)] for d in deps],
            spine=spine(unit.core_spine, q["exact"]),
            linked_spine=spine(core, q["exact"]),
            holes=[n.name for n in get_holes(unit.core_spine)],
            false_parameter_warnings=false,
            decidability_warnings=dec,
            runtime=evaluate(core) if q["evaluate"] else None,
            **snapshot,
        )

    try:
        with session.activate():
            first = compile_one()
            if not q["overrides"]:
                return first
            results = [first]
            for edits in q["overrides"]:
                for path, text in edits:
                    session.source_overrides[path] = text
                results.append(compile_one())
            return {"results": results}
    finally:
        os.chdir(old)
        fresh_counter.counter = old_counter


def link_corpus():
    from aeon.core import terms as T, types as Y
    from aeon.core.multiplicity import M1
    from aeon.utils.location import FileLocation
    from aeon.utils.name import Name
    from core_typing_differential import var_entry, type_entry, ctor_entry, n

    x = Name("x", 1)
    other = Name("x", 2)
    y = Name("y", 3)
    z = Name("z", 4)
    loc = FileLocation("module.ae", (2, 1), (2, 9))
    v = T.Var(other, loc)
    leaf = T.Literal(1, Y.t_int, loc)
    outer = T.Rec(
        x,
        Y.t_int,
        leaf,
        T.Rec(y, Y.t_int, v, leaf, loc=loc),
        decreasing_by=(v,),
        loc=loc,
        multiplicity=M1,
        mutual_group_id=17,
        companions=(T.MutualCompanion(y, Y.t_int, (v,), (other,), v),),
    )
    for local in (
        v,
        T.Abstraction(other, v, loc),
        T.Let(other, v, T.Application(v, T.Var(y, loc), loc), loc=loc, multiplicity=M1),
        T.Rec(z, Y.t_int, v, T.Var(z, loc), decreasing_by=(v,), loc=loc),
        T.RefinementApplication(T.TypeApplication(v, Y.t_int, loc), v, loc),
        T.Annotation(T.If(T.Literal(True, Y.t_bool, loc), v, T.Var(y, loc), loc), Y.t_int, loc),
        T.TypeAbstraction(z, Y.Kind.BASE, v, loc),
    ):
        for reconcile in (False, True):
            yield dict(
                op="module_link",
                request=dict(
                    kind="spines",
                    spines=[encode("term", outer), encode("term", leaf)],
                    local=encode("term", local),
                    reconcile=reconcile,
                ),
            )
    p = n("P", 9)
    a = n("a", 10)
    entries = [
        [var_entry(x, Y.t_int), var_entry(y, Y.t_bool), ctor_entry(p, [a], [Y.Kind.BASE]), type_entry(a, Y.Kind.BASE)],
        [
            var_entry(x, Y.t_int),
            var_entry(x, Y.t_bool),
            var_entry(y, Y.t_bool, "uninterpreted"),
            ctor_entry(p, [a], [Y.Kind.BASE]),
        ],
        [var_entry(x, Y.t_int), var_entry(other, Y.t_int), type_entry(a, Y.Kind.STAR), var_entry(z, Y.t_int)],
    ]
    for contexts, filter_names in (
        ([], None),
        ([entries[0]], None),
        (entries, None),
        (entries[::-1], None),
        (entries, [x, y]),
        (entries, [x, a]),
        (entries, [other]),
    ):
        yield dict(
            op="module_link",
            request=dict(
                kind="contexts",
                contexts=contexts,
                filter=None if filter_names is None else [encode("name", n) for n in filter_names],
            ),
        )


def link_oracle(r):
    from aeon.compilation.link import graft_spine, reconcile_linked_names, merge_typing_contexts, link_typing_context
    from ast_differential import decode
    from core_typing_differential import ctx
    from lowering_differential import ctx_wire
    from types import SimpleNamespace

    q = r["request"]
    if q["kind"] == "spines":
        t = decode("term", q["local"])
        for outer in reversed(q["spines"]):
            t = graft_spine(decode("term", outer), t)
        if q["reconcile"]:
            t = reconcile_linked_names(t)
        return {"term": encode("term", t)}
    contexts = [ctx(e) for e in q["contexts"]]
    if q["filter"] is None:
        merged = merge_typing_contexts(contexts)
    else:
        local = contexts.pop()
        exports = {str(i): SimpleNamespace(internal_name=decode("name", n)) for i, n in enumerate(q["filter"])}
        deps = [SimpleNamespace(typing_ctx=c, exports=exports, trusted_names=frozenset()) for c in contexts]
        merged = link_typing_context(deps, local, frozenset())
    return {"entries": ctx_wire(merged)}
