"""Source decorator dispatch/metadata, typed goals and display-only printing.

The reference is the actual decorators and printer. No fitness evaluator,
core hook, generated native expression or proof is executed by these tests.
"""

import ast
import json
from pathlib import Path
import os
import tempfile
from dataclasses import replace
from aeon.compilation.session import CompilationSession
from aeon.verification.constructor_registry import register_constructors
from aeon.decorators import collect_core_decorator_queue, apply_core_decorators_phase
from aeon.decorators.api import CORE_DECORATOR_QUEUE_META_KEY
from aeon.sugar import desugar as D
from aeon.sugar.parser import parse_main_program, mk_parser
from aeon.sugar.bind import bind_program
from aeon.utils.name import fresh_counter
from aeon.utils.pprint import pretty_print_sterm, pretty_print_stype
from aeon.errors import AeonError
from lark.exceptions import UnexpectedToken, UnexpectedCharacters, VisitError
from surface_ast_differential import encode, literal
from surface_ops_differential import decode
import surface_ops_differential


def ground(value, constructors=False):
    if isinstance(value, tuple):
        if constructors:
            return {
                "kind": "constructor",
                "value": {"tag": value[0], "arguments": [ground(v, True) for v in value[1:]]},
            }
        return {"kind": "list", "value": [literal(v) for v in value]}
    return {"kind": "scalar", "value": literal(value)}


def metadata_wire(md):
    functions = []
    queue = None
    for n, m in md.items():
        if n == CORE_DECORATOR_QUEUE_META_KEY:
            queue = encode(m)
            continue
        obj = {}
        for k, v in m.items():
            if k == "goals":
                obj[k] = [
                    {
                        "minimize": g.minimize,
                        "length": g.length if isinstance(g.length, bool) else str(g.length),
                        "function": encode(g.function),
                        "kind": g.kind,
                    }
                    for g in v
                ]
            elif k == "examples":
                obj[k] = [{"function": encode(e.function), "text": e.text} for e in v]
            elif k == "bounded_cnf":
                obj[k] = str(v)
            elif k == "property":
                obj[k] = {"samples": None if v["samples"] is None else literal(v["samples"])}
            elif k in {
                "llvm",
                "llvm_debug",
                "llvm_cache",
                "gpu",
                "gpu_device",
                "gpu_debug",
                "gpu_cache",
                "gpu_block_size",
                "gpu_thread_count",
            }:
                obj[k] = literal(v)
            elif k == "training_data":
                obj[k] = [[literal(x) for x in row] for row in v]
            elif k in ("io_examples", "constructor_io_examples"):
                c = k == "constructor_io_examples"
                obj[k] = [[[ground(x, c) for x in inputs], ground(out, c)] for inputs, out in v]
            elif k == "csv_examples":
                obj[k] = [[[literal(x) for x in inputs], literal(out)] for inputs, out in v]
            else:
                obj[k] = encode(v)
        functions.append([encode(n), obj])
    return {"functions": functions, "core_queue": queue}


def oracle(r):
    req = r["request"]
    old = fresh_counter.counter
    fresh_counter.counter = 0
    session = CompilationSession()
    try:
        with session.activate():
            if req["kind"] in ("print_term", "print_type"):
                domain = "expression" if req["kind"] == "print_term" else "type"
                try:
                    t = (
                        mk_parser(domain, filename="test.ae")(req["source"])
                        if req["source"] is not None
                        else decode(req["term" if domain == "expression" else "ty"])
                    )
                except (UnexpectedToken, UnexpectedCharacters, VisitError, AeonError):
                    return {"error": "ParseError"}
                return {
                    "text": pretty_print_sterm(t, top_level=req["top_level"])
                    if domain == "expression"
                    else pretty_print_stype(t),
                    "fresh": str(fresh_counter.counter),
                }
            for k, ctors in req["registry"]["groups"].items():
                register_constructors(
                    k, ctors, req["registry"]["parameter_counts"].get(k, 0), req["registry"]["fields"]
                )
            try:
                p = parse_main_program(req["source"], filename="test.ae")
                if req["bind"]:
                    p = bind_program(p, [], expand_classes=False)
            except (UnexpectedToken, UnexpectedCharacters, VisitError, AeonError):
                return {"error": "ParseError"}
            except AssertionError:
                return {"error": "AssertionError"}
            for i, t in req.get("bodies", []):
                p.definitions[i] = replace(p.definitions[i], body=decode(t))
            md = {}
            outputs = []
            cwd = os.getcwd()
            with tempfile.TemporaryDirectory() as tmp:
                try:
                    os.chdir(tmp)
                    for n, s in req["files"].items():
                        Path(n).write_bytes(s.encode())
                    for phase in req["phases"]:
                        try:
                            if phase == "apply":
                                defs, md = D.apply_decorators_in_definitions(p.definitions)
                            elif phase == "by":
                                defs, md = D.lower_by_blocks_in_definitions(p.definitions, md)
                            elif phase == "queue":
                                defs, md = collect_core_decorator_queue(p.definitions, md)
                            elif phase == "core":
                                # These registered hooks are pure metadata.
                                # The actual full compiler cases separately
                                # exercise post-typechecking invocation.
                                defs = p.definitions
                                md = apply_core_decorators_phase(None, None, md)
                            else:
                                raise AssertionError(phase)
                        except (UnexpectedToken, UnexpectedCharacters, VisitError) as e:
                            return {
                                "result": {"category": type(e).__name__, "message": "", "loc": None},
                                "fresh": str(fresh_counter.counter),
                                "outputs": outputs,
                            }
                        except Exception as e:
                            err = {
                                "category": type(e).__name__,
                                "message": str(e),
                                "loc": encode(e.position()) if isinstance(e, AeonError) else None,
                            }
                            return {"result": err, "fresh": str(fresh_counter.counter), "outputs": outputs}
                        p = replace(p, definitions=defs)
                        outputs.append(
                            {"ast": encode(p), "metadata": metadata_wire(md), "fresh": str(fresh_counter.counter)}
                        )
                finally:
                    os.chdir(cwd)
            return {"outputs": outputs}
    finally:
        fresh_counter.counter = old


def corpus():
    registry = {
        "groups": {"T": ["T_nil", "T_cons"], "List": ["List_nil", "List_cons"]},
        "parameter_counts": {"T": 0, "List": 1},
        "fields": {"T_nil": [], "T_cons": ["Int", "T"], "List_nil": [], "List_cons": ["#0", "List"]},
        "measures": {},
        "structural_measures": {},
    }

    def req(source, bind=False, phases=("apply", "by", "queue"), files=None, bodies=()):
        return {
            "op": "decorators",
            "request": {
                "kind": "decorators",
                "source": source,
                "bind": bind,
                "phases": list(phases),
                "registry": registry,
                "files": files or {},
                "bodies": list(bodies),
            },
        }

    programs = []
    root = Path(__file__).resolve().parents[2]
    for file in (
        "csv_decorators_test.py",
        "decorator_incremental_test.py",
        "decorator_phase_test.py",
        "doc_decorator_test.py",
        "documentation_linear_test.py",
        "example_decorator_test.py",
        "example_io_extraction_test.py",
        "minimize_decorator_test.py",
        "optimization_decorators_test.py",
        "property_fitness_test.py",
    ):
        tree = ast.parse((root / "tests" / file).read_text())
        for n in ast.walk(tree):
            if (
                isinstance(n, ast.Constant)
                and isinstance(n.value, str)
                and "def " in n.value
                and "@" in n.value
                and len(n.value) < 10000
                and "@csv_file" not in n.value
            ):
                programs.append(n.value)
    funcs = [
        "minimize",
        "maximize",
        "minimize_int",
        "maximize_int",
        "minimize_float",
        "maximize_float",
        "minimize_cputime",
        "minimize_energy",
        "allow_recursion",
        "error_fitness",
        "doc",
        "property",
        "example",
        "minimize_size",
        "cluster",
        "require",
        "bounded_cnf",
        "multi_minimize_int",
        "multi_minimize_float",
        "after_typecheck",
        "llvm",
        "gpu",
        "exa",
        "not_a_decorator",
    ]
    for d in funcs:
        for arg in ("", "(1)", "(true)", '("hello")', "(f 2 = 4)", "(f 2, 2)"):
            programs.append(f"@{d}{arg}\ndef f(x:Int):Int:=?h;")
    programs.extend(
        [
            '@doc("a")\n@doc("b")\n@property(7)\ndef f(x:Int):Int:=x;',
            "@bounded_cnf(1)\n@bounded_cnf(2)\ndef f:Int:=0;",
            "@bounded_cnf(-1)\ndef f:Int:=0;",
            "@bounded_cnf(123456789012345678901234567890)\ndef f:Int:=0;",
            "@example(f 1 = 2)\n@example(f 2 = 4)\n@minimize_int((f 3-6)*(f 3-6))\n@maximize_float(0-((f 4-8)*(f 4-8)))\n@after_typecheck\n@llvm\n@gpu\n@exa\ndef f(x:Int):Int:=?h;",
            "@example(T_cons 1 T_nil = f 1)\n@example(f T_cons = T_nil)\ndef f(x:T):T:=?h;",
            "@example(f (T_cons 1 T_nil) = T_nil)\ndef f(x:T):T:=?h;",
            "@example(f [1,2,3] = 3)\n@example(0 = f [])\ndef f(x:List Int):Int:=?h;",
            '@example(f "a" = "b")\n@example(f true = false)\ndef f(x:String):String:=?h;',
            "@example(f (if true then 1 else 2) = 1)\ndef f(x:Int):Int:=?h;",
            "@example((fun x => f x) 1 = 3)\ndef f(x:Int):Int:=?h;",
            "@example((f 1 : Int) = 4)\ndef f(x:Int):Int:=?h;",
            "@example(f 1 < 3)\n@example(f (fun x => 2) = 4)\ndef f(x:Int):Int:=?h;",
            "@example(Library_f 1 = 2)\ndef f(x:Int):Int:=?h;",
            "@example(f = 42)\ndef f:Int:=?h;",
            "@example(f 4 = 7)\n@require(f 5 > 10)\n@minimize_size\n@cluster(f 1)\ndef f(x:Int):Int:=?h;",
            "mutual @example(f 1 = 2) def f(n:Int):Int:=g n; @example(g 1 = 2) def g(n:Int):Int:=f n; end",
            "@example(f 1 = 2)\ndef f(x:Int):Int:=?h; @example(g 1 = 2)\ndef g(x:Int):Int:=?h;",
            "@example(f 1234567890123456789012345678901234567890 = 1)\ndef f(x:Int):Int:=?h;",
            "@example(f 1.0 = 2.5)\n@minimize_float((f 2.5 - 4.1)*(f 2.5 - 4.1))\ndef f(x:Float):Float:=?h;",
            "@multi_minimize_float(f 1, 0)\ndef f:Int:=?h;",
            "@multi_minimize_int(f 1,-1)\ndef f:Int:=?h;",
        ]
    )
    for s in dict.fromkeys(programs):
        for bind in (False, True):
            yield req(s, bind)
    # Real file I/O and inline CSV share source implementation but file open
    # uses universal newlines. Invalid typed data stays an actual error.
    for types, data in [
        (("Int", "Int"), "1,2\n3,4"),
        (("Float", "Float"), "1.0,2.1\n3.2,4.0"),
        (("String", "String"), '"a,b","c""d"\n"",z'),
        (("String", "Bool"), "x,true\ny,FALSE"),
        (("Bool", "String"), "True,yes\n false ,no"),
        (("Int", "Float"), " 1_000 ,1.2e+3\n2,3.4"),
        (("Int", "Int"), "١٢,３"),
        (("String", "String"), '"a\nb",c\n"\r",d'),
        (("String", "String"), "a,b\r\nc,d"),
        (("String", "String"), "a,b\rc,d"),
        (("String", "String"), '"a"junk,b'),
        (("String", "String"), 'a,"unterminated'),
        (("Int", "Int"), "1"),
        (("Int", "Int"), "1,x"),
        (("Float", "Float"), "1,inf"),
        (("Bool", "Bool"), "yes,true"),
        (("Int", "Int"), "\n\n"),
        (("List Int", "Int"), "1,2"),
        (("String", "String"), ",\n\n, "),
        (("Int", "Int"), "1,2,3"),
        (("Int", "Int"), "1,2\\n3,4"),
        (("Int", "Int"), "+12,-4"),
        (("Int", "Int"), "1__2,3"),
        (("Float", "Float"), "4_2.1_0,-0.0"),
        (("Int", "Int"), "9999999999999999999999999999999,3"),
    ]:
        sig = f"def f(x:{types[0]}):{types[1]}:=?h;"
        for bind in (False, True):
            yield req('@csv_file("fixture.csv")\n' + sig, bind, files={"fixture.csv": data})
            # Parser's string escaping is itself part of the source contract.
            yield req("@csv_data(" + json.dumps(data, ensure_ascii=False) + ")\n" + sig, bind)
    yield req('@csv_file("missing.csv")\ndef f(x:Int):Int:=?h;')
    yield req(
        '@doc("hi")\n@llvm\ndef f:Int:=0;',
        phases=("apply", "by", "queue", "queue"),
        bodies=[(0, {"tag": "SBy", "steps": ["smt"], "loc": {"Synthesized": {"reason": "default"}}})],
    )
    # Width, precedence, typed AST and source-printing specimens.
    for domain, strings in [
        (
            "expression",
            [
                "f 1 = 2",
                "(fun x => x+1) 3",
                "if true then 1 else 2",
                "if c then f x else g y",
                "f (-1)",
                "f (1+2)",
                "f (g x)",
                "(x : Int)",
                "fun x => 1",
                "let x:=3 in x",
                "let x:=3 in 4",
                "match t with | .mk a b => a",
                "f [1,2,3]",
                "by smt",
                "f[ Int ] 2",
                'f "é😀" = "hello"',
                "f " + "(g " * 20 + "1" + ")" * 20,
                " + ".join(str(i) for i in range(60)),
            ],
        ),
        (
            "type",
            [
                "Int",
                "List Int",
                "forall a:B, (x:a)->a",
                "(borrow x:Int)->{v:Int | v>x}",
                "forall <p:Int -> Bool>, Int<p>",
                "List (Pair Int Bool)",
                "{v:Int | " + " && ".join(f"v > {i}" for i in range(25)) + "}",
            ],
        ),
    ]:
        for s in strings:
            if domain == "type":
                yield {"op": "decorators", "request": {"kind": "print_type", "source": s, "ty": None}}
            else:
                for top in (False, True):
                    yield {
                        "op": "decorators",
                        "request": {"kind": "print_term", "source": s, "term": None, "top_level": top},
                    }
    seen = set()
    for r in surface_ops_differential.corpus():
        data = r["request"]
        if data["kind"] not in ("analyze", "type_in_term"):
            continue
        t = data["value"]
        signature = json.dumps(t, sort_keys=True)
        if signature in seen:
            continue
        seen.add(signature)
        # SInduction's dataclass repr and bound-recursors resugaring remain
        # outside this display slice. Explicit None let values are retained.
        if t["tag"] == "SInduction":
            continue
        if data["kind"] == "analyze":
            yield {"op": "decorators", "request": {"kind": "print_type", "source": None, "ty": t}}
        else:
            for top in (False, True):
                yield {
                    "op": "decorators",
                    "request": {"kind": "print_term", "source": None, "term": t, "top_level": top},
                }


def core_corpus():
    registry = {"groups": {}, "parameter_counts": {}, "fields": {}, "measures": {}, "structural_measures": {}}
    fixtures = [
        "",
        "@after_typecheck",
        "@after_typecheck(foo:=true)",
        "@after_typecheck(1)",
        "@llvm",
        "@llvm(true)",
        "@llvm(true,false)",
        "@llvm(false,true,1,2)",
        "@llvm(1,2.5)",
        '@llvm("debug",cache:="cache",debug:=false)',
        "@llvm(x,cache:=2+3)",
        "@llvm(unknown:=true,llvm:=false)",
        "@llvm(llvm_debug:=3,llvm_cache:=4,debug:=5)",
        "@llvm(debug:=true)\n@llvm",
        "@gpu",
        '@gpu("cuda",true,true,256,128)',
        '@gpu("metal",false,false,18446744073709551616,-1)',
        '@gpu(target:="metal",device:="cuda",debug:=true,cache:=false,block_size:=128,thread_count:=64)',
        '@gpu(gpu:=false,gpu_device:="cpu",gpu_debug:=7,gpu_cache:=0,gpu_block_size:=0,gpu_thread_count:=2.5)',
        "@gpu(x,foo:=1,block_size:=x,cache:=1+2)",
        '@gpu(target:="cpu",unknown:=false)\n@gpu',
        '@doc("retained")\n@llvm(debug:=true)\n@gpu(cache:=true)\n@after_typecheck',
        "@gpu\n@llvm\n@after_typecheck",
    ]
    for header in fixtures:
        for bind in (False, True):
            yield dict(
                op="decorators",
                request=dict(
                    kind="decorators",
                    source=f"{header}\ndef f(x:Int):Int:=x+1;",
                    bind=bind,
                    phases=["apply", "by", "queue", "core", "core"],
                    registry=registry,
                    files={},
                    bodies=[],
                ),
            )
    # Multiple functions and exact-key metadata; unrelated sugar metadata
    # must survive the ordered queue.
    for source in (
        '@doc("f")\n@llvm(debug:=true)\ndef f(x:Int):Int:=x; @gpu\ndef g(x:Int):Int:=x;',
        "@llvm(debug:=true)\ndef f(x:Int):Int:=x; @llvm(cache:=true)\ndef g(x:Int):Int:=x;",
    ):
        yield dict(
            op="decorators",
            request=dict(
                kind="decorators",
                source=source,
                bind=True,
                phases=["apply", "queue", "core"],
                registry=registry,
                files={},
                bodies=[],
            ),
        )
