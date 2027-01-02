"""Compare independent native source parsing with the actual Lark core parser.

Neither parser receives the other's AST. Compare field-wise wire output and
raw syntax failure category, token kind/text, expected terminals and scalar
coordinates, including the reference parser's historical EOF position.
"""

import ast
from pathlib import Path
import itertools
import random
from lark.exceptions import UnexpectedCharacters, UnexpectedToken, VisitError
from aeon.core.parser import parse_term, parse_type
from ast_differential import encode
from core_parser_corpus import TERMS, TYPES, INVALID_TERMS, INVALID_TYPES


def oracle(r):
    domain = r["domain"]
    try:
        ast = (parse_term if domain == "term" else parse_type)(r["source"])
        if r.get("bind", False):
            from aeon.core.bind import bind_term, bind_type
            from aeon.utils.name import Name, fresh_counter

            old = fresh_counter.counter
            fresh_counter.counter = 0
            try:
                incoming = [(text, Name(n["text"], int(n["id"]))) for text, n in r.get("incoming", [])]
                try:
                    bound = (bind_term if domain == "term" else bind_type)(ast, incoming)
                    return {"ast": encode(domain, bound), "fresh": str(fresh_counter.counter)}
                except AssertionError:
                    return {"binding_error": "AssertionError", "fresh": str(fresh_counter.counter)}
            finally:
                fresh_counter.counter = old
        return {"ast": encode(domain, ast)}
    except (UnexpectedCharacters, UnexpectedToken) as exc:
        token = getattr(exc, "token", None)
        expected = exc.expected if isinstance(exc, UnexpectedToken) else exc.allowed
        return {
            "error": {
                "category": type(exc).__name__,
                "line": exc.line,
                "column": exc.column,
                "offset": exc.pos_in_stream,
                "token": str(token) if token is not None else None,
                "token_type": token.type if token is not None else None,
                "expected": sorted(expected),
            }
        }
    except VisitError:
        return {
            "error": {
                "category": "VisitError",
                "line": None,
                "column": None,
                "offset": None,
                "token": None,
                "token_type": None,
                "expected": [],
            }
        }


def corpus():
    def request(domain, source):
        return {"op": "parse_core", "domain": domain, "source": source}

    for domain, valid, invalid in [("term", TERMS, INVALID_TERMS), ("type", TYPES, INVALID_TYPES)]:
        for source in valid + invalid:
            yield request(domain, source)
        # EOF positions, scanner priorities, and whitespace/comment behavior.
        for source in invalid + valid[:10]:
            yield request(domain, source + "\n\n")
            yield request(domain, "\t# comment\n" + source)
    terms = [
        "truex",
        "falsefoo",
        "letx",
        "f +1.0",
        "f -1.0",
        "f -1",
        "1+2.0",
        "1 - 2.0",
        "1+2",
        "-1.0",
        "- 1.0",
        "-(1 + 2)",
        "1e309",
        ".5",
        "1.",
        "+1.0",
        "1e+",
        "f x[Int]",
        "(f x)[Int]",
        "(==)",
        "(=>)",
        "(?)",
        "(:)",
        "(f)",
        "Λ a:B => f",
        "aβ",
        "é",
        "😀",
        '"é😀" +',
        '"\\x41\\123\\U0001f600"',
        '"\\q"',
        '"\\x0"',
        '"unterminated\\"',
        '"abc\\\\"',
        '"a\\"b"',
        '"a\rb"',
        "\u001c# line\n1",
        "\u001c1",
        "# comment +\n1",
        "f where x",
        "f // x",
        "fun if => if",
        "let true = 1 in true",
    ]
    types = [
        "Pair Int Bool String",
        "F A B C D",
        "F (A B) C",
        "(f:A B) -> (x:C) -> D",
        "Int Bool",
        "{x:Int | fun y => y}",
        "{x:Int | ?h}",
        "{x:Int | if true then 1 else 2}",
        "{x:Int | let y = 2 in x > y}",
        "{x:Int | (fun y => y > x) 2}",
        "{x:Int | (Λ a:B => fun y => y)[Int] x == x}",
        "{x:Int|f[Int] x}",
        "{x:Int | (x : Int) == 1}",
        "{x:Int | (if true then f else g) x}",
        "{x:Int | let f : Int = 1 in f > 0}",
        "{x:Int | x + 1}",
        "{x:Int where x}",
        "{x:Int wherex}",
        "forall a:(B -> *) -> B, F a",
        "forall a:*, (x:a) -> a",
        "forall a: B, a",
        "forallx",
        "{x:(a:Int) -> Int | true}",
    ]
    for domain, sources in [("term", terms), ("type", types)]:
        for source in sources:
            yield request(domain, source)
    operators = ["+", "-", "*", "/", "%", "==", "!=", "<", "<=", ">", ">=", "&&", "||", "-->"]
    for op1, op2 in itertools.product(operators, repeat=2):
        yield request("term", f"1 {op1} 2 {op2} 3")
        yield request("term", f"(1 {op1} 2) {op2} 3")
    rng = random.Random(747)
    atoms = ["0", "1", "x", "false", "?h", "1.5", '"Olá"', "(f x)"]
    for _ in range(160):
        source = rng.choice(atoms)
        for _ in range(rng.randrange(1, 5)):
            source = f"({source} {rng.choice(operators)} {rng.choice(atoms)})"
        yield request("term", source)
    # Malformed combinations independently rejected or accepted by the oracle.
    for tok in [
        "+",
        "-",
        "*",
        "/",
        "%",
        "==",
        "!=",
        "&&",
        "||",
        "-->",
        "<",
        ">",
        "=",
        ";",
        ":",
        "[",
        "]",
        "(",
        ")",
        "{",
        "}",
        "@",
        "é",
        "😀",
    ]:
        yield request("term", f"1 {tok}")
        yield request("type", f"{{x:Int | x {tok}}}")

    for source in [
        r'"\N{LATIN SMALL LETTER A}"',
        r'"\N{GREEK SMALL LETTER ALPHA}"',
        r'"\N{LF}"',
        r'"\N{LINE FEED}"',
        r'"\N{latin small letter a}"',
        r'"\N{NO SUCH NAME}"',
        r'"\U00110000"',
        r'"\N"',
        r'"\N{HANGUL SYLLABLE GA}"',
        r'"\N{CJK UNIFIED IDEOGRAPH-4E00}"',
    ]:
        yield request("term", source)

    # Reuse actual constant source strings in the existing tests importing the
    # core parser explicitly. Do not execute those tests here and do not count
    # calls to the distinct surface parser.
    root = Path(__file__).resolve().parents[2]
    seen = set()
    for path in sorted((root / "tests").rglob("*.py")):
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        names = {
            alias.asname or alias.name: alias.name
            for entry in ast.walk(tree)
            if isinstance(entry, ast.ImportFrom) and entry.module == "aeon.core.parser"
            for alias in entry.names
            if alias.name in ("parse_term", "parse_type")
        }
        for entry in ast.walk(tree):
            if (
                isinstance(entry, ast.Call)
                and isinstance(entry.func, ast.Name)
                and entry.func.id in names
                and entry.args
                and isinstance(entry.args[0], ast.Constant)
                and isinstance(entry.args[0].value, str)
            ):
                domain = names[entry.func.id].removeprefix("parse_")
                source = entry.args[0].value
                if (domain, source) not in seen:
                    seen.add((domain, source))
                    yield request(domain, source)
    # Token-level malformed and valid fuzz. Random whitespace and concatenated
    # keywords exercise contextual fallback and exact rejection, not just ASTs.
    noise = random.Random(301747)
    lexemes = [
        "x",
        "a",
        "true",
        "false",
        "truex",
        "where",
        "wherefoo",
        "let",
        "fun",
        "if",
        "then",
        "else",
        "in",
        "forall",
        "B",
        "Int",
        "Bool",
        "Λ",
        "?",
        "0",
        "12",
        "-1.0",
        "+2.0",
        "1e2",
        ".4",
        "1.",
        "+",
        "-",
        "*",
        "/",
        "%",
        "<",
        ">",
        "<=",
        ">=",
        "==",
        "!=",
        "-->",
        "->",
        "=>",
        "=",
        ":",
        ",",
        ";",
        "|",
        "||",
        "&&",
        "!",
        "(",
        ")",
        "[",
        "]",
        "{",
        "}",
        "(+)",
        '"a"',
        '"é😀"',
        '"\\x41"',
        '"unterminated',
        "é",
        "😀",
        "# hi\n",
        "\t",
        "\n",
    ]
    for _ in range(600):
        source = "".join(
            noise.choice(lexemes) + noise.choice(["", " ", " ", "\t", "\n"]) for _ in range(noise.randrange(1, 12))
        )
        yield request(noise.choice(["term", "type"]), source)
