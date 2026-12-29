"""Actual core interpreter results, captured stdout and runtime exception classes.

The reference executes the real frozen evaluator. No generic native Python
snippets are in the direct corpus except the exact generated ADT ABI fixtures.
Connected tests run elaboration/lowering/binding + evaluation, not acceptance
by the full compiler driver (preconditions, contracts and LLVM are separate).
"""

import contextlib
import io
import itertools
import json
import random

from aeon.backend.evaluator import eval as source_eval, EvaluationContext
from aeon.core import terms as T, types as Y, multiplicity as M
from aeon.prelude.prelude import evaluation_vars
from aeon.utils.name import Name
from ast_differential import encode, decode, encode_literal


def wire(value):
    if isinstance(value, tuple):
        return {"tag": "tuple", "value": [wire(x) for x in value]}
    if isinstance(value, set):
        return {
            "tag": "set",
            "value": sorted(
                (wire(x) for x in value),
                key=lambda x: json.dumps(x, separators=(",", ":"), sort_keys=True, ensure_ascii=False),
            ),
        }
    if isinstance(value, list):
        return {"tag": "array", "value": [wire(x) for x in value]}
    if callable(value):
        return {"tag": "callable"}
    return encode_literal(value)


def evaluate(term, trace=False):
    out = io.StringIO()
    sink = [] if trace else None
    with contextlib.redirect_stdout(out):
        try:
            result = {
                "value": wire(
                    source_eval(
                        term,
                        EvaluationContext(
                            evaluation_vars, reject_holes=True, trace=sink, trace_stack=[] if trace else None
                        ),
                    )
                )
            }
        except Exception as e:
            result = {"error": type(e).__name__}
    return {
        "stage": "runtime",
        "result": result,
        "output": out.getvalue(),
        "trace": None
        if sink is None
        else [
            [encode("name", name), [wire(a) for a in args], wire(value), parent] for name, args, value, parent in sink
        ],
    }


def oracle(request):
    return evaluate(decode("term", request["request"]["term"]), request["request"].get("trace", False))


def v(n, i=0):
    return T.Var(Name(n, i))


def lit(x):
    return T.Literal(x, Y.t_int)


def app(f, *xs):
    if isinstance(f, str):
        f = v(f)
    for x in xs:
        f = T.Application(f, x)
    return f


def lam(n, body, i=0):
    return T.Abstraction(Name(n, i), body)


def let(n, x, body, i=0, m=M.MOmega):
    return T.Let(Name(n, i), x, body, multiplicity=m)


def rec(n, x, body, i=0, m=M.MOmega, gid=None):
    return T.Rec(Name(n, i), Y.t_int, x, body, multiplicity=m, mutual_group_id=gid)


def request(t, registry=None, trace=False):
    return {
        "op": "runtime",
        "request": {"term": encode("term", t), "trace": trace, **({"registry": registry} if registry else {})},
    }


def corpus():
    # Native compile-time provider: actual imported math module and
    # source constants, no arbitrary Python native expression evaluation.
    for constant in ("pi", "e", "tau", "inf"):
        yield request(rec("math", app("native_import", lit("math")), app("native", lit("math." + constant))))
    yield request(rec("alias", app("native_import", lit("math")), app("native", lit("math.pi"))))
    yield request(rec("functools", app("native_import", lit("functools")), app("==", v("functools"), v("functools"))))
    yield request(rec("x", lit(42), app("native", lit("x"))))
    # Arithmetic and comparison exercise actual arbitrary integers, signed
    # floor division, floats and mixed numeric comparisons independent of SMT.
    numbers = [-7, -3, -1, 0, 1, 2, 7, 2**53 + 1, 2**80, -0.0, -2.5, 0.1, 0.2, 2.0, True, False]
    rng = random.Random(29)
    for op in ["+", "-", "*", "/", "%", "==", "!=", "<", "<=", ">", ">="]:
        for a, b in itertools.chain(
            itertools.product([-7, 0, 7, -0.0], [-3, 0, 3, 0.2]),
            ((rng.choice(numbers), rng.choice(numbers)) for _ in range(25)),
        ):
            yield request(app(op, lit(a), lit(b)))
    for a in [0, -1, 2**80, 2**1024, True, -0.0]:
        yield request(app("toFloat", lit(a)))
    for x in [None, False, 0, -0.0, "", [], "é😀", [0], 1]:
        yield request(T.If(lit(x), lit("yes"), lit("no")))
        yield request(app("!", lit(x)))
        for op in ["&&", "||", "-->"]:
            yield request(app(op, lit(x), lit("right")))
    for a, b in [("é😀", "Ω"), ([], []), ([1, True], [1, 1]), ([0.0], [-0.0]), ([1, [2]], [1, [3]]), ("A", "a")]:
        for op in ["+", "==", "!=", "<", "<=", ">", ">="]:
            yield request(app(op, lit(a), lit(b)))
    for x in [[1, 2, 3], "é😀z", []]:
        for i in [-5, -3, -1, 0, 2, 3, True, 0.5]:
            yield request(app("__index__", lit(x), lit(i)))
    for x in [1, True, 0.5, "é😀", [], [1]]:
        yield request(app("Set_sng", lit(x)))
    for op in ["Set_cup", "Set_cap", "Set_dif", "Set_sub"]:
        for a, b in [(1, 2), (1, 1), ("é", "e"), (-2, -3), (-0.0, 0.0), (0.0, -0.0), (True, 1), (1, True)]:
            yield request(app(op, app("Set_sng", lit(a)), app("Set_sng", lit(b))))
    for a, b in [(-0.0, 0.0), (True, 1)]:
        x = app("Set_sng", lit(a))
        y = app("Set_sng", lit(b))
        large = app("Set_cup", y, app("Set_sng", lit(7)))
        yield request(app("Set_cap", x, large))
        yield request(app("Set_cap", large, x))
    for a, b in [(1, 1), (True, 1), (0.0, False), (1, 2), ("é", "é"), ([], 1)]:
        yield request(app("Set_mem", lit(a), app("Set_sng", lit(b))))
    for fixed in [
        v("missing", 8),
        T.Hole(Name("unfinished", 0)),
        T.ImplicitRefinementHole(Name("implicit", 0)),
        app(lit(1), lit(2)),
        app("native", lit(1)),
        let("x", lit(3), let("x", lit(4), v("x", 1), 2), 1),
        let("x", lit(3), let("x", lit(4), v("x")), 0),
        let("x", lit(3), let("f", lam("u", v("x")), let("x", lit(4), app("f", lit(0))))),
        let("x", T.Hole(Name("ignored", 0)), v("x"), m=M.M0),
        rec("x", T.Hole(Name("ignored", 0)), v("x"), m=M.M0),
        app("&&", lit(False), app("/", lit(1), lit(0))),
        T.If(lit(True), lit(8), T.Hole(Name("ignored", 0))),
        T.Annotation(lit(8), Y.t_int),
        T.TypeApplication(T.TypeAbstraction(Name("a", 0), Y.Kind.BASE, lit(7)), Y.t_int),
        T.RefinementApplication(lit(7), T.ImplicitRefinementHole(Name("p", 0))),
        app("$", lam("a", app("+", v("a"), lit(1))), lit(11)),
        let("printed", app("print", lit("é😀")), app("+", v("printed"), lit(3))),
        app("print", lit([1, True, None, "é😀"])),
        app("print", lit("one\ntwo\r\nthree")),
        let("printed", app("print", lit("before")), app("/", lit(1), lit(0))),
    ]:
        yield request(fixed)
    factorial = lam(
        "n", T.If(app("==", v("n"), lit(0)), lit(1), app("*", v("n"), app("fact", app("-", v("n"), lit(1)))))
    )
    for n in range(9):
        yield request(rec("fact", factorial, app("fact", lit(n))), trace=True)
        yield request(rec("fact", T.TypeAbstraction(Name("a", 0), Y.Kind.BASE, factorial), app("fact", lit(n))))
    # Non-lambda recursive initializer: closure captures the mutable cell;
    # invoking it after the patch reads its own final binding.
    yield request(
        rec(
            "self",
            T.Annotation(
                lam("n", T.If(app("==", v("n"), lit(0)), lit(7), app("self", app("-", v("n"), lit(1))))), Y.t_int
            ),
            app("self", lit(4)),
        )
    )
    for n in range(9):
        even = lam("n", T.If(app("==", v("n"), lit(0)), lit(True), app("odd", app("-", v("n"), lit(1)))))
        odd = lam("n", T.If(app("==", v("n"), lit(0)), lit(False), app("even", app("-", v("n"), lit(1)))))
        yield request(rec("even", even, rec("odd", odd, app("even", lit(n)), gid=1), gid=1), trace=True)
    # First-argument records for curried calls, separate top-level siblings and failed calls.
    yield request(
        rec(
            "f",
            lam("x", lam("y", app("+", v("x"), v("y")))),
            let("a", app("f", lit(1), lit(2)), app("f", v("a"), lit(4))),
        ),
        trace=True,
    )
    yield request(rec("f", lam("x", app("/", lit(1), v("x"))), app("f", lit(0))), trace=True)
    # Registry-checked generated constructor and recursor source, including
    # zero-arity case and field handlers (actual original Python eval).
    reg = {
        "groups": {"D": ["D_nil", "D_one", "D_pair"]},
        "fields": {"D_nil": [], "D_one": ["Int"], "D_pair": ["Int", "Int"]},
        "parameter_counts": {},
        "measures": {},
        "structural_measures": {},
    }
    expr = "(case_nil if this[0] == 'D_nil' else (case_one(this[1]) if this[0] == 'D_one' else (case_pair(this[1])(this[2]) if this[0] == 'D_pair' else (_ for _ in ()).throw(Exception('Invalid constructor')))))"
    constructors = [
        app("native", lit("('D_nil', )")),
        let("x", lit(6), app("native", lit("('D_one', x)"))),
        let("x", lit(6), let("y", lit(3), app("native", lit("('D_pair', x, y)")))),
    ]
    for ctor in constructors:
        yield request(ctor, reg)
        yield request(
            let(
                "this",
                ctor,
                let(
                    "case_nil",
                    lit(0),
                    let(
                        "case_one",
                        lam("a", v("a")),
                        let("case_pair", lam("a", lam("b", app("+", v("a"), v("b")))), app("native", lit(expr))),
                    ),
                ),
            ),
            reg,
        )
    yield request(let("x", lit(3), let("x", lit(5), app("native", lit("('D_one', x)")), i=2), i=1), reg)


def connected_corpus():
    from pathlib import Path
    from module_differential import fixture
    import ast

    package = Path(__file__).resolve().parents[2] / "aeon"
    root = fixture()
    sources = [
        "def main(u:Int):Int:=let x:=2 in x+3;",
        "def gcd(n:Int)(z:Int):Int:=if z=0 then n else gcd z (n%z); def main(u:Int):Int:=gcd 15 5;",
        'def identity(x:a):a:=x; def main(u:Int):String:=identity "é😀";',
        "def main(u:Int):Int:=let x:=print 7 in 5;",
        "def main(u:Int):Int:=if true then 7 else 1/0;",
        "import List; def main(u:Int):Int:=List.length [1,2,3];",
        "import List; def main(u:Int):Int:=List.sum (List.map (fun x=>x+1) [1,2,3]);",
        "import List; def main(u:Int):Bool:=List.all (fun x=>x>0) [1,2,3];",
        "import List; def main(u:Int):Bool:=List.all (fun x=>x>0) [1,0,3];",
        "import List; def main(u:Int):(List Int):=List.reversed [1,2,3];",
        "open Copy; def main(u:Int):Int:=duplicate 5;",
    ]
    tree = ast.parse((package.parent / "tests/mutual_recursion_test.py").read_text())
    for item in ast.walk(tree):
        if (
            isinstance(item, ast.Constant)
            and isinstance(item.value, str)
            and item.value.lstrip().startswith("mutual\n")
        ):
            if "def main" in item.value:
                sources.append(item.value)
            elif "def even" in item.value:
                sources.extend(item.value + f"def main(x:Int):Bool:=even {n};" for n in [0, 7, 10])
    # Frozen ordinary, default and overridden dictionary methods from source.
    tree = ast.parse((package.parent / "tests/typeclass_test.py").read_text())
    for item in tree.body:
        if isinstance(item, ast.FunctionDef) and item.name in (
            "test_default_method_used",
            "test_default_method_false_branch",
            "test_default_method_overridden",
        ):
            for node in ast.walk(item):
                if isinstance(node, ast.Constant) and isinstance(node.value, str) and "class Eq" in node.value:
                    sources.append(node.value)
    higher = ast.parse((package.parent / "tests/typeclass_higher_kinds_test.py").read_text())
    functor = next(
        ast.literal_eval(n.value)
        for n in higher.body
        if isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id == "FUNCTOR" for t in n.targets)
    )
    sources.append(functor + "def main(args:Int):Bool:=match fmap (fun x=>x>2) (Box.box 4) with | box v=>v;")
    for src in sources:
        yield {
            "op": "desugar",
            "request": {
                "source": src,
                "cwd": str(root / "project"),
                "package": str(package),
                "main_hole": True,
                "module": None,
                "bind_result": True,
                "lower": True,
                "evaluate_core": True,
            },
        }


def array_corpus():
    """Exact source Array.ae runtime ABI, including mutation and callbacks.

    Use the original evaluator on the actual native snippets. These direct
    cases complement the checked-source normal CLI cases.
    """

    def native(text):
        return app("native", lit(text))

    def bindings(values, term):
        for name, value in reversed(values):
            term = let(name, value, term)
        return term

    yield request(native("[]"))
    yield request(native("None"))
    for count in (1, 2, 4, 8, 16, 32):
        names = [f"x{i}" for i in range(count)]
        yield request(bindings([(n, lit(i)) for i, n in enumerate(names)], native(f"[{', '.join(names)}]")))
    for n in (-2, 0, 1, 4, 32):
        yield request(bindings([("n", lit(n)), ("v", lit("é😀"))], native("[v] * n")))
    for xs in ([], [1], [1, 2, 3], [2**90, -(2**89), 2], [True, False, 2]):
        for expr in ("len(arr)", "sum(arr)", "arr[::-1]", "arr[0]"):
            yield request(let("arr", lit(xs), native(expr)))
        for i in (-5, -1, 0, 2, 7):
            for expr in ("arr[i]", "(arr[i], arr)", "(arr.__setitem__(i, x), arr)[1]"):
                yield request(bindings([("arr", lit(xs)), ("i", lit(i)), ("x", lit(999))], native(expr)))
    # Array.copy keeps the first half's buffer identity, but the second
    # storage is independent. A direct untyped fixture intentionally uses
    # an alias to distinguish a real mutation from copy-on-write.
    for i, x in [(0, 100), (-1, 200)]:
        yield request(
            bindings(
                [
                    ("arr", lit([3, 5, 7])),
                    ("alias", v("arr")),
                    ("pr", native("(arr, list(arr))")),
                    ("i", lit(i)),
                    ("x", lit(x)),
                    ("updated", native("(arr.__setitem__(i, x), arr)[1]")),
                ],
                let("printed", app("print", v("alias")), v("pr")),
            )
        )
    yield request(
        bindings(
            [("arr", lit([5, 9])), ("i", lit(1)), ("g", native("(arr[i], arr)"))],
            let("p", app("print", native("g[0]")), native("g[1]")),
        )
    )
    for expr in ("pr[0]", "pr[1]"):
        yield request(bindings([("arr", lit([3, 7])), ("pr", native("(arr, list(arr))"))], native(expr)))
    # Source exact tuple wrappers feed both values through curried callbacks.
    for xs in ([], [1, 2, 3], [0, -3, 5]):
        for expr, callback in (
            ("list(map(f, arr))", lam("x", app("+", v("x"), lit(1)))),
            ("list(filter(f, arr))", lam("x", app(">", v("x"), lit(1)))),
            ("sum(1 for x in arr if f(x))", lam("x", app(">", v("x"), lit(1)))),
            ("[f(i)(x) for i, x in enumerate(arr)]", lam("i", lam("x", app("+", v("i"), v("x"))))),
        ):
            yield request(bindings([("arr", lit(xs)), ("f", callback)], native(expr)))
        # Observable callback order, and a non-associative right fold.
        yield request(
            bindings(
                [("arr", lit(xs)), ("f", lam("x", let("p", app("print", v("x")), app("+", v("x"), lit(1)))))],
                native("list(map(f, arr))"),
            )
        )
        yield request(
            rec(
                "alias",
                app("native_import", lit("functools")),
                bindings(
                    [("arr", lit(xs)), ("z", lit(0)), ("f", lam("x", lam("a", app("-", v("x"), v("a")))))],
                    native("functools.reduce(lambda acc, curr: f(curr)(acc), reversed(arr), z)"),
                ),
            )
        )
    for xs, ys in [([], []), ([1], [2]), ([1, 2, 3], [7, 9]), ([1.5, 2.5], [2.0, -1.0])]:
        for expr in ("xs + ys", "[f(x)(y) for x, y in zip(xs, ys)]", "[a + b for a, b in zip(xs, ys)]"):
            yield request(
                bindings(
                    [("xs", lit(xs)), ("ys", lit(ys)), ("f", lam("x", lam("y", app("-", v("x"), v("y")))))],
                    native(expr),
                )
            )
    for xs in ([], [0.0], [-0.0], [1.0, 2.0, 3.0], [1e16, 1.0, -1e16], [1e308, 1e308], [float("inf"), -1.0]):
        yield request(let("arr", lit(xs), native("(sum(arr) / len(arr)) if len(arr) else 0.0")))
        yield request(bindings([("arr", lit(xs)), ("k", lit(-2.0))], native("[k * x for x in arr]")))
    yield request(bindings([("arr", lit([3, 5])), ("observe", lam("arr", native("len(arr)")))], native("observe(arr)")))
    yield request(
        bindings(
            [
                ("arr", lit([1, 2])),
                ("i", lit(1)),
                ("token", native("(arr[i], arr)")),
                ("consume", lam("x", lam("arr", app("+", v("x"), native("len(arr)"))))),
            ],
            native("consume(token[0])(token[1])"),
        )
    )
    yield request(
        bindings(
            [
                ("arr", lit([1, 2])),
                ("token", native("(arr, list(arr))")),
                ("consume", lam("arr", lam("other", native("len(arr)")))),
            ],
            native("consume(token[0])(token[1])"),
        )
    )
