"""Source resolution against real, read-only-once-created temporary fixtures.

The Rust and Python sides access the same fixture paths, not one another's
results. Overrides and parse caches are compilation-local on each side.
"""

from pathlib import Path
from copy import deepcopy
from dataclasses import fields
from tempfile import TemporaryDirectory
from unittest.mock import patch
from types import SimpleNamespace
import os
import random

import aeon
from aeon.compilation import resolve
from aeon.compilation.session import CompilationSession, CompilationOptions
from aeon.compilation.compile import _file_imports
from aeon.compilation.link import collect_dependency_units
from aeon.sugar.desugar import collect_imported_typeclasses, handle_imports
from aeon.verification.constructor_registry import ConstructorRegistry
from aeon.sugar.parser import parse_main_program
from aeon.sugar.program import ImportAe
from aeon.utils.name import fresh_counter
from aeon.errors import AeonError, ModuleNotFoundAeonError, NameResolutionError
from aeon.utils.location import FileLocation
from lark.exceptions import UnexpectedCharacters, UnexpectedToken, VisitError
from surface_ast_differential import encode
from surface_ops_differential import decode

_fixture = None


def fixture():
    global _fixture
    if _fixture is not None:
        return Path(_fixture.name)
    _fixture = TemporaryDirectory(prefix="aeon-native-resolve-")
    root = Path(_fixture.name)
    for d in (
        "project/libraries",
        "installed/aeon/libraries",
        "extra space",
        "second/libraries",
        "second/aeon",
        "empty/aeon",
        "project/Nested",
        "project/sub",
        "project/quote'path",
    ):
        (root / d).mkdir(parents=True, exist_ok=True)
    files = {
        "project/Shared.ae": "inductive Shared | mk (value:Int) : Shared\ndef value(s:Shared):Int := match s with | Shared.mk n => n;\nclass Eq (a:B) where eq:(x:a)->(y:a)->Bool;",
        "project/Consumer.ae": "import Shared; def identity(s:Shared):Shared := s; instance : Eq Int where eq x y := true;",
        "project/Other.ae": "import Shared; def increment(n:Int):Int := n + 1;",
        "project/Exported.ae": "import Shared;\ninductive T | mk:T\nprivate def hidden:Int:=1; def f:Int:=hidden; def g:Int:=2;\nexport (f,mk); export Shared (value);",
        "project/ConflictA.ae": "def f:Int:=1;",
        "project/ConflictB.ae": "def f:Int:=2;",
        "project/BadScope.ae": "import Shared; def x:Int:=Shared.not_found;",
        "project/Native.ae": 'def load:Unit:=native_import "math"; def f:Int:=1;',
        "project/Shadow.ae": "def selected:Int:=1;",
        "project/libraries/Shadow.ae": "def selected:Int:=2;",
        "installed/aeon/libraries/Shadow.ae": "def selected:Int:=3;",
        "extra space/Shadow.ae": "def selected:Int:=4;",
        "project/libraries/OnlyLocalLibrary.ae": "def library:Int:=10;",
        "installed/aeon/libraries/OnlyPackaged.ae": "def packaged:Int:=20;",
        "extra space/OnlyExtra.ae": "def extra:Int:=30;",
        "second/libraries/Fallback.ae": "def fallback:Int:=40;",
        "project/Nested/Leaf.ae": "def leaf:Int:=50;",
        "project/Bad.ae": "def broken:Int := ;",
        "project/BrokenSemantic.ae": "def f:Int:= calc (_ = x := by smt);",
        "project/Lines.ae": "def f:Int:=1;\r\ndef g:Int:=2;\rdef h:Int:=3;\n",
        "project/sub/Target.ae": "def target:Int:=4;",
        "installed/aeon/libraries/Inner.ae": "def internal:Int:=11;",
        "project/CycleA.ae": "import CycleB; class A (a:B) where f:a;",
        "project/CycleB.ae": "import CycleA; class B (a:B) where f:a;",
    }
    for p, s in files.items():
        (root / p).write_bytes(s.encode())
    (root / "project/BadUtf.ae").write_bytes(b"\xff")
    (root / "project/Directory.ae").mkdir()
    links = {
        "project/Alias.ae": "Shared.ae",
        "project/BrokenAlias.ae": "VirtualTarget.ae",
        "project/DupLibraries": "libraries",
        "project/NestedAlias": "Nested",
        "project/LoopA.ae": "LoopB.ae",
        "project/LoopB.ae": "LoopA.ae",
        "installed/aeon/libraries/Escape.ae": "../../../project/Shadow.ae",
        "installed/aeon/libraries/Within.ae": "Inner.ae",
    }
    for p, target in links.items():
        (root / p).symlink_to(target)
    return root


def parse_error(e):
    if isinstance(e, (UnexpectedToken, UnexpectedCharacters)):
        tok = getattr(e, "token", None)
        expected = e.expected if isinstance(e, UnexpectedToken) else e.allowed
        diag = e.aeon_diagnostic
        return {
            "syntax": {
                "error": {
                    "category": type(e).__name__,
                    "line": e.line,
                    "column": e.column,
                    "offset": e.pos_in_stream,
                    "token": str(tok) if tok is not None else None,
                    "token_type": tok.type if tok is not None else None,
                    "expected": sorted(expected),
                },
                "diagnostic": {
                    "message": diag.message,
                    "location": encode(diag.location),
                    "source_line": diag.source_line,
                },
                "rendered": diag.render(),
            }
        }
    if isinstance(e, VisitError):
        return {
            "semantic": {"category": "VisitError", "cause": type(e.orig_exc).__name__, "message": None, "loc": None}
        }
    if isinstance(e, AeonError):
        return {
            "semantic": {"category": type(e).__name__, "cause": None, "message": str(e), "loc": encode(e.position())}
        }
    raise e


def oracle(req):
    if req["op"] == "dependency_order":
        cache = {k: SimpleNamespace(module_path=k, dependencies=v) for k, v in req["dependencies"].items()}
        return [v.module_path for v in collect_dependency_units(SimpleNamespace(dependencies=req["roots"]), cache)]
    r = req["request"]
    old = os.getcwd()
    old_counter = fresh_counter.counter
    fresh_counter.counter = 0
    out = []
    parsed = []
    options = CompilationOptions(package_only_imports=r["package_only"])
    session = CompilationSession(options)
    try:
        os.chdir(r["cwd"])
        with (
            patch.object(aeon, "__file__", str(Path(r["package"]) / "__init__.py")),
            patch.dict(os.environ, {"AEONPATH": r["aeonpath"]}),
        ):
            for op in r["steps"]:
                kind = op["kind"]
                if kind == "new_session":
                    session = CompilationSession(options)
                with session.activate():
                    try:
                        if kind == "roots":
                            result = {"roots": [str(p) for p in resolve.import_search_containers()]}
                        elif kind == "resolve":
                            result = {"path": resolve.resolve_module_source(op["module"])}
                        elif kind == "read":
                            result = {"source": session.read_source(op["path"])}
                        elif kind == "parse":
                            i = op["import"]
                            imp = ImportAe(
                                i["module_path"], i["selected_names"], i["is_open"], i["alias"], decode(i["loc"])
                            )
                            p = resolve.resolve_import(imp)
                            identity = next((i for i, v in enumerate(parsed) if p is v), len(parsed))
                            if identity == len(parsed):
                                parsed.append(p)
                            result = {"ast": encode(p), "identity": identity}
                        elif kind == "overlay":
                            path = str(Path(op["path"]).resolve())
                            if op["source"] is None:
                                session.source_overrides.pop(path, None)
                            else:
                                session.source_overrides[path] = op["source"]
                            result = {"overlay": True}
                        elif kind == "clear":
                            resolve.clear_import_cache()
                            result = {"clear": True}
                        elif kind == "new_session":
                            result = {"new_session": True}
                        elif kind == "inline":
                            p = parse_main_program(op["source"], filename=str(Path.cwd() / "Main.ae"))
                            seen = {}
                            try:
                                defs, tds, inds, q, u = handle_imports(
                                    _file_imports(p), p.definitions, p.type_decls, seen
                                )
                                result = {
                                    "definitions": encode(defs),
                                    "type_decls": encode(tds),
                                    "inductives": encode(inds),
                                    "qualified": encode(q),
                                    "unqualified": encode(u),
                                }
                            except NameResolutionError as e:
                                result = {
                                    "error": "NameResolutionError",
                                    "message": str(e),
                                    "loc": encode(e.position()),
                                }
                            except ModuleNotFoundAeonError as e:
                                result = {
                                    "error": "ModuleNotFoundAeonError",
                                    "message": str(e),
                                    "loc": encode(e.position()),
                                    "containers": [str(p) for p in e.possible_containers],
                                }
                            except (UnexpectedToken, UnexpectedCharacters, VisitError, AeonError) as e:
                                result = parse_error(e)
                            except (TypeError, ValueError, KeyError) as e:
                                result = {"error": type(e).__name__, "message": str(e)}
                            except AssertionError:
                                result = {"error": "AssertionError"}
                            result["seen"] = {k: encode(v) for k, v in seen.items()}
                            registry = session.state(ConstructorRegistry)
                            result["registry"] = {f.name: deepcopy(getattr(registry, f.name)) for f in fields(registry)}
                        elif kind in ("collect", "file_imports"):
                            p = parse_main_program(op["source"], filename=str(Path.cwd() / "Main.ae"))
                            if kind == "collect":
                                classes, instances = collect_imported_typeclasses(
                                    p.imports, {d.name.name for d in p.inductive_decls}
                                )
                                result = {"classes": encode(classes), "instances": encode(instances)}
                            else:
                                result = {"imports": encode(_file_imports(p))}
                        else:
                            raise AssertionError(kind)
                    except ModuleNotFoundAeonError as e:
                        result = {
                            "error": "ModuleNotFoundAeonError",
                            "message": str(e),
                            "loc": encode(e.position()),
                            "containers": [str(p) for p in e.possible_containers],
                        }
                    except UnicodeDecodeError:
                        result = {"error": "UnicodeDecodeError", "path": None}
                    except OSError as e:
                        result = {"error": type(e).__name__, "path": e.filename}
                    except ValueError as e:
                        result = {"error": "ValueError", "message": str(e)}
                    except RuntimeError as e:
                        if "Symlink loop" not in str(e):
                            raise
                        result = {"error": "RuntimeError"}
                    except (UnexpectedToken, UnexpectedCharacters, VisitError, AeonError) as e:
                        result = parse_error(e)
                    out.append(
                        {
                            "result": result,
                            "fresh": str(fresh_counter.counter),
                            "source_paths": sorted(session.source_paths),
                            "parsed_paths": sorted(resolve._import_cache),
                        }
                    )
    finally:
        os.chdir(old)
        fresh_counter.counter = old_counter
    return out


def corpus():
    root = fixture()
    cwd = root / "project"
    package = root / "installed/aeon"
    extra = root / "extra space"

    def step(kind, **kwargs):
        return {"kind": kind, **kwargs}

    def q(module):
        return step("resolve", module=module)

    def parse(module):
        return step(
            "parse",
            **{
                "import": {
                    "module_path": module,
                    "selected_names": [],
                    "is_open": False,
                    "alias": None,
                    "loc": encode(FileLocation(str(cwd / "Main.ae"), (1, 1), (1, 10))),
                }
            },
        )

    def overlay(path, source):
        return step("overlay", path=path, source=source)

    def req(steps, pkg=package, aeonpath="", strict=False):
        return {
            "op": "source_session",
            "request": {
                "cwd": str(cwd),
                "package": str(pkg),
                "aeonpath": str(aeonpath),
                "package_only": strict,
                "steps": steps,
            },
        }

    yield req(
        [
            step("roots"),
            q("Shadow"),
            q("OnlyLocalLibrary"),
            q("OnlyPackaged"),
            q("OnlyExtra"),
            q("Missing"),
            q("Nested.Leaf"),
            q("NestedAlias.Leaf"),
            parse("Missing"),
        ],
        aeonpath=os.pathsep.join([str(extra), "libraries", "DupLibraries", "", str(cwd), ".", "quote'path"]),
    )
    yield req(
        [
            parse("Shared"),
            parse("Alias"),
            overlay("Shared.ae", "def changed:Int:=99;"),
            parse("Alias"),
            step("clear"),
            parse("Alias"),
            overlay("Shared.ae", None),
            parse("Shared"),
            step("new_session"),
            parse("Shared"),
            parse("Alias"),
        ]
    )
    yield req(
        [
            q("Virtual"),
            overlay("Virtual.ae", "def patched:Int:=7;"),
            q("Virtual"),
            parse("Virtual"),
            overlay("Virtual.ae", None),
            parse("Virtual"),
            overlay("VirtualTarget.ae", "def fromAlias:Int:=8;"),
            parse("BrokenAlias"),
            parse("VirtualTarget"),
            step("clear"),
            parse("BrokenAlias"),
        ]
    )
    yield req(
        [
            step("read", path="Lines.ae"),
            parse("Lines"),
            step("read", path="BadUtf.ae"),
            parse("BadUtf"),
            step("read", path="Directory.ae"),
            parse("Directory"),
            step("read", path="doesnotexist"),
            parse("Bad"),
            parse("Bad"),
            overlay("Bad.ae", "def nowValid:Int:=1;"),
            parse("Bad"),
            parse("BrokenSemantic"),
        ]
    )
    yield req(
        [
            step("roots"),
            q("Shadow"),
            q("OnlyLocalLibrary"),
            q("OnlyExtra"),
            q("OnlyPackaged"),
            parse("Within"),
            q("Escape"),
            parse("Escape"),
            q("Missing"),
            parse("Missing"),
        ],
        aeonpath=extra,
        strict=True,
    )
    yield req(
        [overlay(str(package / "libraries" / "Virtual.ae"), "def x:Int:=1;"), q("Virtual"), parse("Virtual")],
        strict=True,
    )
    yield req([step("roots"), q("Fallback"), parse("Fallback")], pkg=root / "second/aeon")
    yield req([step("roots"), q("Shadow"), q("Missing")], pkg=root / "empty/aeon")
    yield req([step("roots"), q("Shadow"), parse("Missing")], pkg=root / "empty/aeon", strict=True)
    yield req([q("LoopA"), q("LoopB"), parse("LoopA")])
    for imports in (
        "import Consumer; import Other;",
        "import Other; import Shared; import Consumer;",
        "import Consumer; import Shared; import Other;",
        "import CycleA;",
        "import Missing; import Shared;",
        "open Shared; import Other; inductive Shared | mk : Shared",
    ):
        src = imports + "\ndef main:Int:=1;"
        yield req(
            [
                step("file_imports", source=src),
                step("collect", source=src),
                step("collect", source=src),
                step("new_session"),
                step("collect", source=src),
            ]
        )
    for source in (
        "import Consumer; import Other; def main:Int:=1;",
        "import Other; import Shared; import Consumer; def main:Int:=1;",
        "import Shared as S; import Shared as S2; open Shared; def main:Int:=1;",
        "import Nested.Leaf; import NestedAlias.Leaf; def main:Int:=1;",
        "open ConflictA; open ConflictB; def main:Int:=f;",
        "import Exported; def main:Int:=1;",
        "import Native; def main:Int:=1;",
        "import Missing; def main:Int:=1;",
        "import Bad; def main:Int:=1;",
        "import BadScope; def main:Int:=1;",
        "import CycleA; def main:Int:=1;",
        "open Shared; import Other; inductive Shared | mk : Shared\ndef main:Int:=1;",
    ):
        yield req(
            [
                step("inline", source=source),
                step("inline", source=source),
                step("clear"),
                step("inline", source=source),
                step("new_session"),
                step("inline", source=source),
            ]
        )
    for seed in range(90):
        rng = random.Random(seed)
        modules = [
            "Shadow",
            "OnlyLocalLibrary",
            "OnlyPackaged",
            "OnlyExtra",
            "Nested.Leaf",
            "Missing",
            "Alias",
            "Shared",
            "Virtual",
            "Bad",
            "LoopA",
        ]
        ops = [step("roots")]
        for _ in range(12):
            k = rng.randrange(5)
            mod = rng.choice(modules)
            if k == 0:
                ops.append(q(mod))
            elif k == 1:
                ops.append(parse(mod))
            elif k == 2:
                ops.append(
                    overlay(
                        mod.replace(".", "/") + ".ae", "def override:Int:=42;" if rng.choice([True, False]) else None
                    )
                )
            elif k == 3:
                ops.append(step("clear"))
            else:
                ops.append(step("new_session"))
        yield req(ops, aeonpath=extra)
    diamond = {"Shared": [], "Consumer": ["Shared"], "Other": ["Shared"]}
    for roots in (
        ["Consumer", "Shared", "Other"],
        ["Other", "Shared", "Consumer"],
        ["Consumer", "Other"],
        ["NotFound", "Other", "Other"],
    ):
        yield {"op": "dependency_order", "roots": roots, "dependencies": diamond}
    for seed in range(180):
        rng = random.Random(seed)
        names = [str(i) for i in range(12)]
        deps = {n: rng.choices(names + ["Missing"], k=rng.randrange(5)) for n in names if rng.randrange(4)}
        yield {"op": "dependency_order", "roots": rng.choices(names, k=rng.randrange(8)), "dependencies": deps}
