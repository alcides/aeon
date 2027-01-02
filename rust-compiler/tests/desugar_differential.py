"""Connected desugaring against the actual reference phase, not its subpasses.

Both implementations parse, expand induction, prebind, and desugar. Import
fixtures are real files with the same path on both sides. Supplied module
interfaces are metadata test doubles, never independently checked units.
"""

from copy import deepcopy
from dataclasses import fields
from pathlib import Path
from unittest.mock import patch
import os

import aeon
from aeon.compilation.session import CompilationSession
from aeon.compilation.proofs import check_theorem_statements
from aeon.errors import AeonError, ModuleNotFoundAeonError, NameResolutionError
from aeon.sugar import desugar as D
from aeon.sugar.bind import bind, bind_program
from aeon.sugar.induction import expand_induction
from aeon.sugar.instance_registry import InstanceRegistry
from aeon.sugar.parser import parse_main_program, mk_parser
from aeon.utils.name import fresh_counter
from aeon.verification.constructor_registry import ConstructorRegistry
from lark.exceptions import UnexpectedToken, UnexpectedCharacters, VisitError
from surface_ast_differential import encode
from surface_ops_differential import decode
from decorator_differential import metadata_wire
from desugar_types_differential import encode_context
from interfaces_differential import load_units
from module_differential import fixture, parse_error
import desugar_helpers_differential
import typeclass_differential
import decorator_differential
import interfaces_differential
import elaborate_term_differential
import lowering_differential


def oracle(r):
    req = r["request"]
    old_counter = fresh_counter.counter
    old_cwd = os.getcwd()
    fresh_counter.counter = 0
    session = CompilationSession()
    extra = {}
    try:
        os.chdir(req["cwd"])
        with (
            session.activate(),
            patch.object(aeon, "__file__", str(Path(req["package"]) / "__init__.py")),
            patch.dict(os.environ, {"AEONPATH": ""}),
        ):
            units = load_units(req.get("units", []))
            filename = str(Path.cwd() / "Main.ae")
            ty = mk_parser("type", filename=filename)
            extra = {decode(n): ty(t) for n, t in req.get("extra_vars", [])}
            try:
                p = parse_main_program(req["source"], filename=filename)
                check_theorem_statements(p)
                p = expand_induction(p, [d for u in units.values() for d in u.inductive_decls])
                p = bind_program(p, [], expand_classes=False)
                d = D.desugar(p, req["main_hole"], extra, compiled_imports=units, module_export_name=req["module"])
                before = {
                    "program": encode(d.program),
                    "context": encode_context(d.elabcontext),
                    "metadata": metadata_wire(d.metadata),
                    "constructor_to_type": encode(d.constructor_to_type),
                    "constructor_defs": encode(d.constructor_defs),
                    "inductive_decls": encode(d.inductive_decls),
                    "local_inductive_decls": encode(d.local_inductive_decls),
                }
                ctx, term = bind(d.elabcontext, d.program) if req.get("bind_result", False) else (None, None)
                result = {
                    "desugared": before,
                    "bound_program": encode(term),
                    "bound_context": encode_context(ctx) if ctx is not None else None,
                }
                if req.get("lower"):
                    result = lowering_differential.connected(
                        ctx,
                        term,
                        req.get("wellformed", False),
                        req.get("subtyping", False),
                        req.get("check_bodies", False),
                        req.get("check_recursive", False),
                        req.get("check_linearity", False),
                        req.get("check_entailment", False),
                        req.get("check_smt", False),
                        req.get("check_horn", False),
                        req.get("check_reachability", False),
                        req.get("check_preconditions", False),
                        str(Path(req["cwd"]) / "Main.ae"),
                        req.get("evaluate_core", False),
                        req.get("execute_refinements", False),
                        req.get("check_core", False),
                        req.get("strict_decidable", False),
                        {d.name.name for d in p.definitions if d.is_theorem},
                        d.metadata,
                        req["module"],
                    )
                elif req.get("elaborate"):
                    result = elaborate_term_differential.connected(ctx, term, req.get("complete_elaboration", False))
            except ModuleNotFoundAeonError as e:
                result = {
                    "error": "ModuleNotFoundAeonError",
                    "message": str(e),
                    "loc": encode(e.position()),
                    "containers": [str(p) for p in e.possible_containers],
                }
            except NameResolutionError as e:
                result = {"error": "NameResolutionError", "message": str(e), "loc": encode(e.position())}
            except (UnexpectedToken, UnexpectedCharacters, VisitError) as e:
                result = parse_error(e)
            except AeonError as e:
                if type(e).__name__ in ("TypeClassError", "ProofElaborationError"):
                    result = parse_error(e)
                else:
                    result = {"error": type(e).__name__, "message": str(e), "loc": encode(e.position())}
            except (TypeError, ValueError, KeyError) as e:
                result = {"error": type(e).__name__, "message": str(e)}
            except AssertionError:
                result = {"error": "AssertionError"}
            except FileNotFoundError as e:
                result = {"error": type(e).__name__, "message": str(e), "loc": None}
            registry = session.state(ConstructorRegistry)
            cls = session.state(InstanceRegistry)
            return {
                "result": result,
                "fresh": None
                if req.get("check_smt")
                or req.get("check_horn")
                or req.get("check_reachability")
                or req.get("check_preconditions")
                or req.get("execute_refinements")
                or req.get("check_core")
                else str(fresh_counter.counter),
                "registry": {f.name: deepcopy(getattr(registry, f.name)) for f in fields(registry)},
                "typeclasses": {
                    "classes": {k: encode(v) for k, v in cls.classes.items()},
                    "instances": {k: encode(v) for k, v in cls.instances.items()},
                },
                "extra_vars": encode(extra),
            }
    finally:
        os.chdir(old_cwd)
        fresh_counter.counter = old_counter


def corpus():
    root = fixture()
    project = root / "project"
    package = root / "installed/aeon"
    (project / "data.csv").write_text("1,2\n3,4\n")
    (project / "bad.csv").write_text("1,2,3\n")
    (project / "Gpu.ae").write_text("def gpuPrim(x:Int):Int:=x;")

    # Keep real-library fixtures small enough for a source-phase comparison.
    def req(source, *, main_hole=True, module=None, units=(), extra=(), bind_result=True):
        return {
            "op": "desugar",
            "request": {
                "source": source,
                "cwd": str(project),
                "package": str(package),
                "main_hole": main_hole,
                "module": module,
                "units": list(units),
                "extra_vars": list(extra),
                "bind_result": bind_result,
            },
        }

    def n(text, ident=-1):
        return {"text": text, "id": str(ident)}

    programs = [
        "",
        "def main(x:Int):Int:=x+1;",
        "def f(x:Int):{v:Int | v>x}:=x+1;",
        "def f(x:Int):{v:Int | _}:=x+1;",
        'def f(x:Int):{v:Int | _}:=native "lambda x: x";',
        "def f(x:Int):{v:Int | _}:=f x;",
        "def f(x:Int):{v:Int | _}:=if x==0 then 1 else f (x-1);",
        "def f(x:Int):{v:Int | p v}:=x;",
        "def f(x:Int):Int:=x; def g(y:Int):{v:Int | v==f y}:=f y;",
        "type T a; def f(t:T):T:=t;",
        "type T; type T a; def f(t:T):T:=t;",
        "def f(x:a):a:=x;",
        "def f(x:Int):Int:=uninterpreted;",
        "namespace A\ndef f(x:Int):Int:=x; def g(x:Int):Int:=f x;\nend A\ndef main(x:Int):Int:=A.g x;",
        "def T.method(x:Int):Int:=x; def f(x:Int):Int:=T.method x;",
        "inductive T | mk (x:Int):T\nopen T; def f(t:T):Int:=match t with | mk x => x;",
        "inductive T | mk(x:Int):T\n def f(t:T):Int:=match t with | T.mk x => x;",
        "inductive T | mk:T\n @example (.mk) (.mk)\ndef f(x:T):T:=x;",
        '@doc("inc")\ndef f(x:Int):Int:=x+1;',
        "@gpu\ndef f(x:Int):Int:=gpuPrim x;",
        "@unknown\ndef f:Int:=1;",
        '@csv_file("data.csv")\ndef f(x:Int):Int:=?hole;',
        '@csv_file("bad.csv")\ndef f(x:Int):Int:=?hole;',
        '@csv_file("missing.csv")\ndef f(x:Int):Int:=?hole;',
        '@csv_data("1,2\\n3,4")\ndef f(x:Int):Int:=?hole;',
        "def f:Int:=;",
        "theorem unspecified : ?statement := by smt;",
        "theorem finished : true := by smt;",
        "theorem unfinished : true := ?todo;",
        "theorem bad (x:{v:Int | ?predicate}) : true := by smt;",
        "import Missing; def f:Int:=1;",
    ]
    for source in programs:
        yield req(source)
        if not source.startswith("import Missing"):
            yield (
                req(source, main_hole=False, module="Local", bind_result=False)
                if "@gpu" not in source
                else req(source, bind_result=False)
            )
    for source in [
        "import Shared; def f(s:Shared):Int:=Shared.value s;",
        "open Shared; def f(s:Shared):Int:=value s;",
        "import Shared as S; def f(s:Shared):Int:=S.value s;",
        "import Shared (value); def f(s:Shared):Int:=value s;",
        "import Consumer; import Other; def f(x:Int):Int:=Other.increment x;",
        "import Other; import Shared; import Consumer; def f(s:Shared):Shared:=Consumer.identity s;",
        "open ConflictA; open ConflictB; def g:Int:=f;",
        "import Exported; def f:Int:=Exported.f;",
        "import BadScope; def g:Int:=1;",
        "import Native; import Other; def f:Int:=Native.f;",
        "import Bad; def f:Int:=1;",
        "import Shared; def f(s:Shared):Int:=Shared.unknown s;",
        "import Shared; def f(s:Shared):Int:=match s with | Shared.mk x => x;",
        "import Shared; instance : Eq Int where eq x y := x==y; def f(x:Int):Bool:=eq x x;",
    ]:
        yield req(source)
        yield req(source, bind_result=False)

    # Real reference test sources across spine construction, matching,
    # dependent arguments and typeclasses. Deduplicate original source bytes.
    samples = list(
        dict.fromkeys(
            [r["request"]["source"] for r in desugar_helpers_differential.corpus()]
            + [r["source"] for r in typeclass_differential.corpus() if "source" in r]
            + [
                r["request"]["source"]
                for r in decorator_differential.corpus()
                if r["request"]["kind"] == "decorators" and not r["request"]["files"] and not r["request"].get("bodies")
            ]
        )
    )
    for source in samples:
        # This fixture intentionally contains only the named import modules.
        # Other library dependencies are tested separately, not silently faked.
        if len(source) < 4000 and not any(w in source for w in ("import ", "open ", "@gpu", "@csv")):
            yield req(source)
    for extra in (
        [(n("external", 50), "(x:Int)->Int")],
        [(n("+", 0), "Bool"), (n("external", 51), "Int"), (n("+", 9), "Int")],
    ):
        yield req("def f(x:Int):Int:=external x;", extra=extra)

    unit_specs = next(interfaces_differential.corpus())["request"]["units"]
    for source in (
        "import Shared; def f(s:Shared):Int:=Shared.twice 2;",
        "open Shared; def f(x:Int):Int:=twice x;",
        "import Consumer; import Other; def f(x:Int):Int:=Other.value x;",
        "import Shared as S; def f:Int:=S.twice 2;",
        "import Shared; def f(s:Shared):Int:=match s with | Shared.mk x => x;",
        "import Shared; instance : Eq Int where eq x y := true; def f(x:Int):Bool:=eq x x;",
        "import Consumer; def f(x:Int):Bool:=eq x x;",
        "import Math.Basic as M; def f:Int:=M.value;",
        "import Other; inductive T | one:T\n def f(t:T):Int:=match t with | T.one => 1;",
    ):
        for u in (unit_specs, list(reversed(unit_specs))):
            yield req(source, module="Local", units=u)

    # Actual checked-in library source, not a reconstruction of its exports.
    # Run source desugar only; no dependency compilation or native evaluation.
    real_package = Path(__file__).resolve().parents[2] / "aeon"
    for source in (
        "import Refinement; def identity(x:{v:Int | Refinement.non_negative v}):{v:Int | Refinement.non_negative v}:=x;",
        "open Refinement; def identity(x:{v:Int | non_negative v}):{v:Int | non_negative v}:=x;",
        "import Copy; def identity(x:Int):Int:=x;",
        "import List; def length(xs:List Int):Int:=List.length xs;",
        "import List; import Either; def identity(xs:List Int):List Int:=xs;",
        "import Math; def twice(x:Int):Int:=Math.abs x + Math.abs x;",
    ):
        r = req(source)
        r["request"]["package"] = str(real_package)
        yield r
