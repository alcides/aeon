"""Compare complete native and reference semantic ASTs on actual program text.

The wire format records all dataclass fields, not just pretty-printed text.
Every request resets the reference fresh counter, and reports the next ID
after the parse to expose hidden order/allocation differences.
"""

from dataclasses import fields, is_dataclass
import ast
from pathlib import Path
import random
import struct

from aeon.core.types import Kind, ArrowKind
from aeon.core.multiplicity import Multiplicity
from aeon.errors import AeonError
from aeon.sugar.parser import parse_main_program, mk_parser
from aeon.sugar.program import STerm, SLiteral
from aeon.sugar.stypes import SType
from aeon.utils.location import FileLocation, SynthesizedLocation
from aeon.utils.name import Name, fresh_counter
from lark.exceptions import UnexpectedCharacters, UnexpectedToken, VisitError
import surface_differential


def literal(x):
    if x is None:
        return {"tag": "unit"}
    if isinstance(x, bool):
        return {"tag": "bool", "value": x}
    if isinstance(x, int):
        return {"tag": "int", "value": str(x)}
    if isinstance(x, float):
        return {"tag": "float", "value": struct.unpack(">Q", struct.pack(">d", x))[0]}
    if isinstance(x, str):
        return {"tag": "string", "value": x}
    raise AssertionError(type(x))


def encode(x):
    if x is None:
        return None
    if isinstance(x, Name):
        return {"text": x.name, "id": str(x.id)}
    if isinstance(x, FileLocation):
        a, b = x.start, x.end
        return {
            "File": {"file": x.file, "start": {"line": a[0], "column": a[1]}, "end": {"line": b[0], "column": b[1]}}
        }
    if isinstance(x, SynthesizedLocation):
        return {"Synthesized": {"reason": x.reason}}
    if isinstance(x, Kind):
        return "Base" if x == Kind.BASE else "Star"
    if isinstance(x, ArrowKind):
        return {"Arrow": [encode(x.domain), encode(x.codomain)]}
    if isinstance(x, Multiplicity):
        return {"0": "Zero", "1": "One", "ω": "Omega", "n": "Polymorphic", "borrow": "Borrow"}[str(x)]
    if isinstance(x, dict):
        return [[encode(k), encode(v)] for k, v in x.items()]
    if isinstance(x, (tuple, list)):
        return [encode(v) for v in x]
    if is_dataclass(x):
        result = {}
        if isinstance(x, (STerm, SType)):
            result["tag"] = type(x).__name__
        for f in fields(x):
            v = getattr(x, f.name)
            if isinstance(x, SLiteral) and f.name == "value":
                result[f.name] = literal(v)
            elif f.name == "mutual_group_id" and v is not None:
                result[f.name] = str(v)
            else:
                result[f.name] = encode(v)
        return result
    if isinstance(x, (str, bool, int)):
        return x
    raise AssertionError(f"Unrecognized value {type(x)}")


def binding_aliases(obj, before, after):
    groups = {}

    def walk(v, path):
        if isinstance(v, Name):
            if before < v.id <= after:
                groups.setdefault(id(v), []).append(path)
        elif isinstance(v, dict):
            for i, (k, item) in enumerate(v.items()):
                walk(k, f"{path}/{i}/0")
                walk(item, f"{path}/{i}/1")
        elif isinstance(v, (list, tuple)):
            for i, item in enumerate(v):
                walk(item, f"{path}/{i}")
        elif is_dataclass(v):
            for f in fields(v):
                walk(getattr(v, f.name), f"{path}/{f.name}")

    walk(obj, "")
    return sorted(sorted(paths) for paths in groups.values())


def oracle(r):
    old = fresh_counter.counter
    fresh_counter.counter = 0
    try:
        try:
            domain = r.get("domain", "program")
            p = (
                parse_main_program(r["source"], "test.ae")
                if domain == "program"
                else mk_parser(domain, filename="test.ae")(r["source"])
            )
            if r.get("expand_classes", False):
                from aeon.sugar.bind import bind_program
                from aeon.sugar.typeclasses import expand_typeclasses
                from aeon.sugar.instance_registry import _classes, _instances, clear_instance_registry
                from aeon.errors import TypeClassError

                clear_instance_registry()
                before = fresh_counter.counter
                incoming = [(text, Name(n["text"], int(n["id"]))) for text, n in r.get("incoming", [])]
                try:
                    p = bind_program(p, incoming) if r.get("bind", False) else expand_typeclasses(p)
                    result = {"ast": encode(p)}
                    if r.get("bind", False):
                        result["aliases"] = binding_aliases(p, before, fresh_counter.counter)
                except TypeClassError as e:
                    result = {
                        "semantic": {
                            "category": "TypeClassError",
                            "cause": None,
                            "message": str(e),
                            "loc": encode(e.position()),
                        }
                    }
                except AssertionError:
                    result = {"binding_error": "AssertionError"}
                result["registry"] = {
                    "classes": {k: encode(v) for k, v in _classes.items()},
                    "instances": {k: encode(v) for k, v in _instances.items()},
                }
                result["fresh"] = str(fresh_counter.counter)
                clear_instance_registry()
                return result
            if r.get("bind", False):
                before = fresh_counter.counter
                from aeon.sugar.bind import bind_program, bind_sterm, bind_stype

                incoming = [(text, Name(n["text"], int(n["id"]))) for text, n in r.get("incoming", [])]
                try:
                    p = (
                        bind_program(p, incoming, expand_classes=False)
                        if domain == "program"
                        else (bind_sterm if domain == "expression" else bind_stype)(p, incoming)
                    )
                except AssertionError:
                    return {"binding_error": "AssertionError", "fresh": str(fresh_counter.counter)}
            result = {"ast": encode(p)}
            if r.get("bind", False):
                result["aliases"] = binding_aliases(p, before, fresh_counter.counter)
        except (UnexpectedCharacters, UnexpectedToken) as exc:
            tok = getattr(exc, "token", None)
            expected = exc.expected if isinstance(exc, UnexpectedToken) else exc.allowed
            diag = exc.aeon_diagnostic
            return {
                "syntax": {
                    "error": {
                        "category": type(exc).__name__,
                        "line": exc.line,
                        "column": exc.column,
                        "offset": exc.pos_in_stream,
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
        except VisitError as e:
            result = {
                "semantic": {"category": "VisitError", "cause": type(e.orig_exc).__name__, "message": None, "loc": None}
            }
        except AeonError as e:
            result = {
                "semantic": {
                    "category": type(e).__name__,
                    "cause": None,
                    "message": str(e),
                    "loc": encode(e.position()),
                }
            }
        result["fresh"] = str(fresh_counter.counter)
        return result
    finally:
        fresh_counter.counter = old


def corpus():
    # Feed the exact same program inputs as the CST seam. Syntax rejection is
    # tested again at the actual compiler AST entrypoint, separately counted.
    programs = [r["source"] for r in surface_differential.corpus() if r["op"] == "parse_surface"]
    programs += [
        "def f: Int<p> := 0; def g: Set<p> := ?h; def k: a<p> := ?z;",
        "def f: ((x:Int) -> Int) <| Bool := ?x",
        "def f: ({x:Int | true}) {| p |} := ?x",
        "def f:Int:= by simp []; def g:Int:= by (rw []; exact unit);",
        "theorem f(x:Int): x = x := calc (x = x := by smt; _ = x := by smt)",
        "theorem f(x:Int): x = x := calc (x = x := by smt; y = x := by smt)",
        "theorem f(x:Int): x = x := calc (_ = x := by smt)",
        "theorem f(x:Int): x = x := calc (x = x := by smt; (x : Int) = x := by smt)",
        "theorem f(x:Int): x = x := calc (x = (x : Int) := by smt; (x : Bool) = x := by smt)",
        "theorem f(x:Int): x = x := by\n  have t : x = x := by smt\n  exact t\n",
        "def f:Int:= fun (x:Int) => x; def g:Int:= fun (y:Int) => y;",
        "def f:Int := let (A.B.C x y) := v in x; def g:Int:= match v with | A.B.C x => x;",
        "def f:Int := match v with | .mk a => a; def g:Int:= .Ctor;",
        "def f:Int := (1 + 2) *\n  3;",
        "def f:Int:= -1; def g:Int := - 1.0; def h:Int := -0.0;",
        "def f:Int := Λ a:(B -> *) => fun x => x;",
        "def f:Int := Λ <p:Int -> Bool> => f {| p |};",
        "private axiom f:forall a:B, forall <p:a -> Bool>, (1 x:a) -> {y:a | p y};",
        "def f [C Int] (borrow x:Int) (n y:Int | y>0) : Int := x;",
        "namespace A namespace B private def f:Int:=1; end type T a; class C (a:B) where f:a; end",
        "import Foo.Bar as B (x, y); open Foo; export (f,g); export B (x);",
        "mutual def f (x:Int): Int := g x; def g (x:Int): Int := f x; end",
        "inductive T a forall <p:a -> Bool> | mk (x:a|p x) : T a + size (x:T a) : Int",
        "class Eq (a:B) where eq:(x:a)->(y:a)->Bool := fun x => fun y => true; "
        "instance named [Eq a] : Eq (List a) where eq x y := true;",
        "@label(x:=1, x:=2, 3) private def f:Int:=1;",
        'def f:String := "\\N{LATIN SMALL LETTER A}\\123\\x41\\U0001f600";',
        'def f:String := "\\x0";',
        "def f:Int := 1e309;",
        "def f:Int := " + "9" * 4301,
    ]
    for n in [0, 1, 2, 3, 5, 15, 16, 17, 31, 32, 33, 63, 64, 65, 98]:
        programs.append("def f:Array Int := #[" + ",".join(map(str, range(n))) + "];")
    for s in dict.fromkeys(programs):
        yield {"op": "parse_surface_ast", "source": s}

    # Independently configured expression and type start rules, no wrapping in
    # a dummy definition. Reuse real literal test calls and deliberate errors.
    direct = {
        "expression": [
            "",
            " ",
            "# comment",
            "1 +",
            "(1 + 2) *\n  3",
            "f 1.toString",
            "f .Ctor",
            "(f x).m",
            "1 + 2 * 3",
            "1 - 2 - 3",
            "x <| y <| z",
            "x |> f |> g",
            "fun (x:Int) => x",
            "let n x:=1 in x",
            "let borrow x:=1 in x",
            "let (.Pair a b) := p in a",
            "match x with | A.C a => a",
            "Λ <p:Int -> Bool> => f {| p |}",
            "by simp []",
            "by (rw []; exact unit)",
            "calc (_ = x := by smt)",
            "calc (x = y := by smt; _ = z := by smt)",
            "[1,2,3]",
            "#[]",
            "#[1,2,3]",
            "truehood",
            "1e10",
            ".5",
            "1.",
            "1.toString",
            '"é😀" +;',
            '"\\x0"',
            "1 + \t@",
            "by\n  exact unit\n",
            "by\n  have t : x = x := by smt\n  exact t",
            "x : Int := 2; x",
            "let x := 1",
        ],
        "type": [
            "",
            "Int",
            "Set",
            "Set Int",
            "Set Bool",
            "Set <| Bool",
            "Bool |> Set",
            "List (List Int)",
            "forall a:B, (x:a) -> a",
            "forall <p:Int -> Int -> Bool>, Int",
            "{x:Int|x>0}",
            "Int<p>",
            "Set<p>",
            "List Int {| p |}",
            "(0 x:Int)->Int",
            "(1 x:Int | x>0)->Int",
            "(n x:Int) -> Int",
            "(borrow x:File) -> File",
            "(x:Int) → Int",
            "((x:Int)->Int) <| Bool",
            "({x:Int|true}) {| p |}",
            "(Int",
            "forall a:",
            "{x:Int|",
            "Int<p",
            "Int |> ;",
            "😀",
        ],
    }
    root = Path(__file__).resolve().parents[2]
    for path in sorted((root / "tests").rglob("*.py")):
        tree = ast.parse(path.read_text(encoding="utf-8"))
        aliases = {}
        for node in ast.walk(tree):
            if isinstance(node, ast.ImportFrom) and node.module == "aeon.sugar.parser":
                for alias in node.names:
                    if alias.name in ("parse_expression", "parse_type"):
                        aliases[alias.asname or alias.name] = alias.name.removeprefix("parse_")
        for node in ast.walk(tree):
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in aliases and node.args:
                arg = node.args[0]
                if isinstance(arg, ast.Constant) and isinstance(arg.value, str):
                    direct[aliases[node.func.id]].append(arg.value)
    rng = random.Random(748)
    words = [
        "Int",
        "Set",
        "a",
        "1",
        "true",
        ".ctor",
        "f",
        "fun",
        "=",
        "!",
        "(",
        ")",
        "->",
        "=>",
        "<|",
        "|>",
        "{|",
        "|}",
        "|",
        ":",
        "forall",
        "by",
        "😀",
    ]
    for domain, sources in direct.items():
        sources.extend(" ".join(rng.choices(words, k=rng.randrange(1, 13))) for _ in range(150))
        for source in dict.fromkeys(sources):
            yield {"op": "parse_surface_ast", "source": source, "domain": domain}
