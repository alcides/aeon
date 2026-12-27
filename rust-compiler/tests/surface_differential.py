"""Independent source comparison at the full program syntax (pre-AST) seam."""

from pathlib import Path
import random

from lark import Token, Tree
from lark.exceptions import UnexpectedCharacters, UnexpectedToken
from aeon.sugar.parser import _get_cached_parser, parse_main_program
from aeon.sugar.proof_layout import proof_layout

ROOT = Path(__file__).resolve().parents[2]


def entries(tree):
    result = []
    stack = [tree]
    while stack:
        node = stack.pop()
        if isinstance(node, Token):
            span = [[node.line, node.column, node.start_pos], [node.end_line, node.end_column, node.end_pos]]
            entry = {
                "kind": "token",
                "name": node.type,
                "text": str(node),
                "child_count": 0,
                "span": span,
                "container": span,
            }
        elif isinstance(node, Tree):
            meta = node.meta
            span = (
                None
                if meta.empty
                else [[meta.line, meta.column, meta.start_pos], [meta.end_line, meta.end_column, meta.end_pos]]
            )
            container = (
                None
                if meta.empty
                else [
                    [meta.container_line, meta.container_column, meta.container_start_pos],
                    [meta.container_end_line, meta.container_end_column, meta.container_end_pos],
                ]
            )
            entry = {
                "kind": "rule",
                "name": str(node.data),
                "child_count": len(node.children),
                "span": span,
                "container": container,
            }
            stack.extend(reversed(node.children))
        else:
            assert node is None
            entry = {"kind": "missing", "child_count": 0, "span": None, "container": None}
        result.append(entry)
    return result


def oracle(r):
    source = proof_layout(r["source"])
    if r["op"] == "proof_layout":
        return {"value": source}
    try:
        tree = _get_cached_parser("program").parse(source)
        return {"value": entries(tree)}
    except (UnexpectedCharacters, UnexpectedToken) as exc:
        token = getattr(exc, "token", None)
        expected = exc.expected if isinstance(exc, UnexpectedToken) else exc.allowed
        try:
            parse_main_program(r["source"], "test.ae")
        except (UnexpectedCharacters, UnexpectedToken) as attached:
            diagnostic = attached.aeon_diagnostic
        else:
            raise AssertionError("Raw and public parser disagreed")
        start, end = diagnostic.location.start, diagnostic.location.end
        return {
            "diagnostic": {
                "message": diagnostic.message,
                "location": {
                    "File": {
                        "file": "test.ae",
                        "start": {"line": start[0], "column": start[1]},
                        "end": {"line": end[0], "column": end[1]},
                    }
                },
                "source_line": diagnostic.source_line,
            },
            "rendered": diagnostic.render(),
            "error": {
                "category": type(exc).__name__,
                "line": exc.line,
                "column": exc.column,
                "offset": exc.pos_in_stream,
                "token": str(token) if token is not None else None,
                "token_type": token.type if token is not None else None,
                "expected": sorted(expected),
            },
        }


def corpus():
    programs = [
        "",
        "# comment",
        "import foo.bar as foo; open foo.bar; export (f);",
        "import foo.bar (foo,bar); namespace M\n private def f:Int := 1;\nend",
        "type Int; linear type File; type F a; inductive Option a | none : Option a | some (x:a) : Option a",
        "class Eq (a:B) where eq:(x:a)->(y:a)->Bool; instance : Eq Int where eq x y := x = y;",
        "mutual def f (x:Int):Int := g x; def g (x:Int):Int := f x; end",
        "axiom foo : forall a:B, (x:a)->a;",
        "theorem foo (x:Int): x = x := by smt",
        "theorem foo (x:Int): x = x := by\n  have t : x = x := by smt\n  exact t\n",
        "theorem foo (x:Int): x = x := by simp []",
        "theorem foo (n:Int): true := by\n  induction n with\n  | Z =>\n    smt\n  | S k =>\n    exact unit\n",
        "def foo:Int:=calc (1 = 1 := by smt; _ = 1 := by smt);",
        "@foo(x := 1, 2) def f (1 x:Int) [Eq Int] : Int decreasing_by [x] := x",
        "def f: forall <p:Int -> Bool>, {x:Int | p x} := ?h",
        "def f: List Int {| fun x => x > 0 |} := .nil;",
        'def f:String := "é😀" +;',
        "def f:Int:=\n\n",
        "def f:Int := 1 + # comment\n\n",
        "def f:Int:= #[1,2,3].size;",
        "def f:Int := ?",
        "def f:Int:=\x1c# test\n 1",
        "def f:Int := @",
        "def f:Int := 1.toString.",
        "import .a",
        "def f:Int := 1 > 2 > 3",
        "def f:{x:Int | x > 0} := ;",
        "namespace M def f:Int:=1",
        "def f:Int := .5e2",
        "def f:Int := f 1.toString",
        "def f:Int := f .Ctor",
    ]
    expressions = [
        "(1 + 2) *\n  3",
        "1 - 2 - 3",
        "1 / 2 / 3",
        "a || b && c",
        "f 1.toString",
        "f .Ctor",
        "(f x).m",
        "1.a.b",
        "f{Int}.m",
        "[1,2].size",
        "M.f",
        "falsehood",
        "true_1",
        "true",
        "1.",
        "1.e3",
        "1.e3foo",
        "1.a",
        "1.5.a",
        "-1.0",
        "1e+9",
        "1e-",
        "f +2.5",
        "f ?x.m",
        "f ## comment\n 1",
        "let n x:=1 in x",
        "let n:=1 in n",
        "let borrow x:=1 in x",
        "let (.mk a b) := e in a",
        "match x with | .mk a => a",
        "fun x ↦ x ≤ 2",
        "f <| g |> h",
        "Λ <p:Int -> Bool> => ?x",
        "(≠)",
        "(==)",
        "($)",
        "[]",
        "#[]",
        "#[1,2]",
        "[1,2,]",
        '""',
        '"\\"#x"',
        '"#"',
        '"é😀"',
        "1 +",
        "if x then y",
        "x {Int",
        "1 + )",
        "(",
        "}#",
        "λ",
        "\t1 @",
    ]
    programs.extend(f"def f:Int := {expr};" for expr in expressions)
    types = [
        "Set",
        "Set Bool",
        "Set <| Bool",
        "Bool |> Set",
        "Pair (List Int) Bool",
        "forall a:B, (x:a) → a",
        "(0 x:Int)->Int",
        "(n x:Int | x>0)->Int",
        "(borrow x:File) -> File",
        "{x:Int|x > 0}",
        "Int<p>",
        "List Int {| p |}",
        "forall <p: Int -> Int -> Bool>, Int",
        "(Int) (Bool)",
        "{x:Int|x >}",
    ]
    programs.extend(f"def f:{ty}:= ?f;" for ty in types)
    programs.extend(
        f"def f:Int:= 1 + {c}"
        for c in ["\ue000", "\u0378", "\u200b", "\x00", "\x7f", "\u00a0", "\u202f", "\ufffe", "\U0010ffff"]
    )
    rng = random.Random(747)
    tokens = [
        "def",
        "Int",
        "1",
        "true",
        "falsehood",
        "foo",
        ".mk",
        ".5",
        ":",
        ":=",
        ";",
        "(",
        ")",
        "[",
        "]",
        "{|",
        "|}",
        "|",
        "where",
        "=>",
        "→",
        "by",
        "match",
        "end",
        "+",
        "?",
        "# c\n",
        "\t",
        "😀",
    ]
    programs.extend("def f:Int := " + " ".join(rng.choices(tokens, k=rng.randrange(1, 15))) for _ in range(300))
    # Deterministic breadth across actual example directories, without the
    # several thousand near-duplicate generated/benchmark inputs dominating.
    groups = {}
    for path in sorted((ROOT / "examples").rglob("*.ae")):
        groups.setdefault(path.parent, []).append(path)
    for paths in groups.values():
        for path in rng.sample(paths, min(5, len(paths))):
            if path.stat().st_size <= 12000:
                programs.append(path.read_text(encoding="utf-8"))
    for source in dict.fromkeys(programs):
        yield {"op": "parse_surface", "source": source}
    for source in programs[:32] + [
        'def x:String := "#" # comment\r\n',
        "\r\nby\r\n\tsmt\r\n",
        "by\n\n  # comment\n  simp\n  exact x\n",
        "by\n  cases x with\n  | C =>\n     smt\n",
        "noby\n  x",
        "\u2003by\n\tcalc\n  x",
        "by\u2028  smt\u2029",
        "\u0345by\n  smt",
        "éby\n  smt",
        'by\n  "a\\"#x" # comment\n    #[1,2]\n',
        "by\n  x with\n  | C =>\n    smt\n",
    ]:
        yield {"op": "proof_layout", "source": source}
