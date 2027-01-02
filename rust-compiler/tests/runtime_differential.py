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
from ast_differential import encode, decode, encode_literal, encode_location


def wire(value):
    from aeon.bindings.ndarray import BorrowedBuffer, ManagedArray, NDArray, ReadOnlyBuffer

    if isinstance(value, NDArray):
        if not value._owned:
            return {"tag": "ndarray_consumed"}
        result = {"tag": "ndarray", "shape": list(value.shape), "value": [wire(x) for x in value._read_data()]}
        if isinstance(value._storage.host, ManagedArray):
            result["managed"] = True
        return result
    if isinstance(value, BorrowedBuffer):
        if value._borrowed_storage is None:
            return {"tag": "borrowed_expired"}
        return {"tag": "borrowed_buffer", "value": [wire(x) for x in value]}
    if isinstance(value, ReadOnlyBuffer):
        return {"tag": "readonly_buffer", "value": [wire(x) for x in value]}
    if isinstance(value, ManagedArray):
        return {"tag": "managed_array", "value": [wire(x) for x in value]}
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


def evaluate(term, trace=False, contracts=None):
    out = io.StringIO()
    sink = [] if trace else None
    state = None
    if contracts is not None:
        from aeon.backend.contracts import ContractState, build_runtime_liquid_env, collect_top_level_fn_types

        state = ContractState(
            {n: Y.t_int for n in contracts}, build_runtime_liquid_env(evaluation_vars), collect_top_level_fn_types(term)
        )
    with contextlib.redirect_stdout(out):
        try:
            result = {
                "value": wire(
                    source_eval(
                        term,
                        EvaluationContext(
                            evaluation_vars,
                            reject_holes=True,
                            trace=sink,
                            trace_stack=[] if trace else None,
                            contract_state=state,
                        ),
                    )
                )
            }
        except Exception as e:
            result = {"error": type(e).__name__}
            if type(e).__name__ == "ContractViolationError":
                result["contract"] = {
                    "blame": e.blame,
                    "binding": e.binding,
                    "predicate": encode("liquid", e.predicate),
                    "location": encode_location(e.loc),
                }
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
    r = request["request"]
    contracts = [decode("name", n) for n in r["contracts"]] if "contracts" in r else None
    return evaluate(decode("term", r["term"]), r.get("trace", False), contracts)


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


def scalar_native_corpus():
    """Independent source oracle for bounded host-scalar expressions."""

    def native(text):
        return app("native", lit(text))

    for text in [
        "-1",
        "+0",
        "-0.0",
        "True",
        "False",
        "None",
        "'é😀'",
        "1 + 2",
        "0 / -2",
        "7 // -3",
        "7 % -3",
        "2 ** 80",
        "1/0",
        "(-1) / 3",
        "5.0 / 2",
        "1208925819614629174706176 / 1208925819614629174706177",
        "1 < 2 < 3",
        "2 < 1 < 3",
        "not 5",
        "0 and (1/0)",
        "7 or (1/0)",
        "1 if 2 else (1/0)",
    ]:
        yield request(native(text))
    for a in [-7, 0, 7, 2**80, 2.5, -0.0]:
        for b in [-3, 0, 3]:
            for op in ["+", "-", "*", "/", "%", "<", "=="]:
                yield request(let("a", lit(a), let("b", lit(b), native(f"a {op} b"))))
    for n in [-1, 0, 7]:
        yield request(let("f", lam("x", app("+", v("x"), lit(1))), native(f"f({n})")))
        yield request(let("f", lam("x", lam("y", app("-", v("x"), v("y")))), native(f"f({n})(2)")))
    yield request(let("f", lam("x", let("p", app("print", v("x")), v("x"))), native("f(1) < f(2) < f(3)")))


def contract_runtime_corpus():
    """Direct typed core requests with real source ContractState."""
    from aeon.core.parser import parse_type

    def native(text):
        return app("native", lit(text))

    def rfun(name, ty, value, body, i=0):
        return T.Rec(Name(name, i), parse_type(ty), value, body)

    def req(t, uninterpreted=(), trace=False):
        r = request(t, trace=trace)
        r["request"]["contracts"] = [encode("name", n) for n in uninterpreted]
        return r

    for n in [-2, 0, 2]:
        yield req(rfun("f", "(x:{v:Int | v>0})->Int", lam("x", v("x")), app("f", lit(n))))
        yield req(rfun("f", "(x:Int)->{v:Int | v>x}", lam("x", native("x + 1")), app("f", lit(n))))
        yield req(rfun("f", "(x:Int)->{v:Int | v>x}", lam("x", v("x")), app("f", lit(n))))
        yield req(T.Annotation(lit(n), parse_type("{v:Int | v>0}")))
        yield req(rfun("value", "{v:Int | v>0}", lit(n), v("value")))
    for x, y in [(0, 1), (10, 5), (-3, -2)]:
        yield req(
            rfun("f", "(x:Int)->(y:{v:Int | v>x})->{r:Int | r>x}", lam("x", lam("y", v("y"))), app("f", lit(x), lit(y)))
        )
        yield req(
            rfun("f", "(x:Int)->(y:Int)->{r:Int | r>x+y}", lam("x", lam("y", native("x+y"))), app("f", lit(x), lit(y)))
        )
    # Separate partial applications capture different dependent binders.
    continuation = let("out", app("print", app("low", lit(5))), app("high", lit(5)))
    continuation = let("high", app("f", lit(10)), continuation)
    continuation = let("low", app("f", lit(1)), continuation)
    yield req(rfun("f", "(x:Int)->(y:{v:Int | v>x})->{r:Int | r>x}", lam("x", lam("y", v("y"))), continuation))
    for n in [-1, 1]:
        callback = lam("x", v("x"))
        yield req(rfun("use", "(f:((x:{v:Int | v>0})->Int))->Int", lam("f", native(f"f({n})")), app("use", callback)))
        yield req(
            rfun("use", "(f:((x:Int)->{v:Int | v>0}))->Int", lam("f", app("f", lit(1))), app("use", lam("x", lit(n))))
        )
        callback = lam("x", lam("y", app("+", app("+", v("x"), v("y")), lit(n))))
        yield req(
            rfun(
                "use",
                "(f:((x:Int)->(y:Int)->{v:Int | v>x+y}))->Int",
                lam("f", app("f", lit(2), lit(3))),
                app("use", callback),
            )
        )
    # Higher-order callback accepting a callback: blame flips twice.
    for n in [-1, 1]:
        callback = lam("g", app("g", lit(n)))
        body = lam("f", app("f", lam("x", v("x"))))
        yield req(rfun("use", "(f:((g:((x:{v:Int | v>0})->Int))->Int))->Int", body, app("use", callback)))
    # A resolved lexical predicate takes precedence over later runtime
    # registrations; source name identity must be respected.
    yield req(
        rfun(
            "p",
            "(x:Int)->Bool",
            lam("x", app(">", v("x"), lit(0))),
            rfun(
                "f",
                "(x:Int)->{v:Int | p v}",
                lam("x", lit(-1)),
                rfun("p", "(x:Int)->Bool", lam("x", lit(True)), app("f", lit(1)), i=2),
            ),
        )
    )
    yield req(rfun("f", "(x:Int)->{v:Int | p v}", lam("x", v("x")), app("f", lit(-1))), [Name("p", 0)])
    yield req(rfun("f", "(x:Int)->{v:Int | unknown v}", lam("x", v("x")), app("f", lit(-1))))
    yield req(rfun("f", "(x:Int)->{v:Int | v / 0 > 0}", lam("x", v("x")), app("f", lit(-1))))
    yield req(rfun("f", "(x:Float)->{v:Float | v / 2.0 > 0.0}", lam("x", v("x")), app("f", lit(-1.0))))
    # A recursive native call must tie the knot over the *wrapped* callee.
    yield req(rfun("f", "(x:{v:Int | v>=0})->Int", lam("x", native("f(-1)")), app("f", lit(1))), trace=True)


def ndarray_corpus():
    """Exact NDArray.ae host expressions evaluated by the frozen evaluator.
    Deliberately raw cases exercise errors beyond checked linear source.
    """

    def native(text):
        return app("native", lit(text))

    def bindings(values, term):
        for name, value in reversed(values):
            term = let(name, value, term)
        return term

    def full(names):
        return native(f"__import__('aeon.bindings.ndarray', fromlist=['full']).full(({names}), value)")

    bridge = native("__import__('aeon.bindings.ndarray', fromlist=['from_array']).from_array(arr)")
    # Exact range-backed constructor used by the bundled filter and reduction examples.
    # Avoid enormous Python allocations when characterizing invalid input.
    for n in (0, 1, 17, -1, True, 1.5, "3"):
        yield request(
            let(
                "n",
                lit(n),
                native("__import__('aeon.bindings.ndarray', fromlist=['NDArray']).NDArray(list(range(n)), (n,))"),
            )
        )
    for names, shapes in [
        (["n"], [(0,), (1,), (5,), (-1,), (True,), (2**31,), (2**90,), (1.5,)]),
        (["rows", "cols"], [(2, 3), (0, 3), (3, 0), (2**30, 4), (True, 1)]),
        (["depth", "rows", "cols"], [(2, 2, 3), (2, 0, 3), (0, 2**31 - 1, 2**31 - 1), (2**30, 2**30, 16)]),
    ]:
        for shape in shapes:
            code = full(", ".join(names) + ("," if len(names) == 1 else ""))
            for val in (7, -0.0, False):
                yield request(bindings([(n, lit(d)) for n, d in zip(names, shape)] + [("value", lit(val))], code))
    for xs in ([], [1, 2, 3], [1, 2, 3, 4], ["é", "😀"]):
        yield request(
            bindings([("original", lit(xs)), ("arr", v("original")), ("arr", bridge)], native("arr.to_array()"))
        )
        yield request(
            bindings([("arr", lit(xs)), ("arr", bridge), ("old", v("arr")), ("arr", native("arr.to_1d()"))], v("old"))
        )
        yield request(
            bindings(
                [
                    ("arr", lit(xs)),
                    ("arr", bridge),
                    ("old", v("arr")),
                    ("arr", native("arr.to_1d()")),
                    ("arr", v("old")),
                ],
                native("arr.elements"),
            )
        )
    for rows, cols in [(2, 2), (1, 4), (4, 1), (0, 4), (2, 3), (True, 4), (2**31, 0)]:
        yield request(
            bindings(
                [
                    ("arr", lit([0, 1, 2, 3])),
                    ("arr", bridge),
                    ("rows", lit(rows)),
                    ("cols", lit(cols)),
                    ("arr", native("arr.from_1d2(rows, cols)")),
                ],
                native("arr.to_1d()"),
            )
        )
    for row, col in [(0, 0), (1, 2), (-1, 0), (0, -1), (2, 0), (0, 3), (False, 0), (0, 2**80)]:
        for expr in ("arr.get(row, col)", "arr.set(row, col, value)"):
            yield request(
                bindings(
                    [
                        ("rows", lit(2)),
                        ("cols", lit(3)),
                        ("value", lit(7)),
                        ("arr", full("rows, cols")),
                        ("row", lit(row)),
                        ("col", lit(col)),
                        ("value", lit(42)),
                    ],
                    native(expr),
                )
            )
    for axis in [-1, 0, 1, 2, 3, True, 2**80]:
        yield request(
            bindings(
                [
                    ("depth", lit(1)),
                    ("rows", lit(2)),
                    ("cols", lit(3)),
                    ("value", lit(7)),
                    ("arr", full("depth, rows, cols")),
                    ("axis", lit(axis)),
                ],
                native("arr.dimension(axis)"),
            )
        )
    # Alias witnesses: source list gets mutated across reshape and to_array.
    yield request(
        bindings(
            [
                ("original", lit([1, 2, 3, 4])),
                ("arr", v("original")),
                ("arr", bridge),
                ("rows", lit(2)),
                ("cols", lit(2)),
                ("arr", native("arr.from_1d2(rows, cols)")),
                ("row", lit(1)),
                ("col", lit(0)),
                ("value", lit(42)),
                ("arr", native("arr.set(row, col, value)")),
                ("arr", native("arr.to_1d()")),
                ("arr", native("arr.to_array()")),
                ("i", lit(0)),
                ("x", lit(99)),
                ("result", native("(arr.__setitem__(i, x), arr)[1]")),
            ],
            v("original"),
        )
    )
    for xs in ([], [1, 2, 3], [0, -3, 5], [0.0, -0.0]):
        for expr, callback in (
            ("arr.map(f)", lam("x", app("+", v("x"), lit(1)))),
            ("arr.filter(f)", lam("x", app(">", v("x"), lit(1)))),
            ("arr.reduce(f, z)", lam("a", lam("x", app("-", v("a"), v("x"))))),
            ("arr.scan(f, z)", lam("a", lam("x", app("-", v("a"), v("x"))))),
            ("arr.scan(f, z, exclusive=True)", lam("a", lam("x", app("-", v("a"), v("x"))))),
            ("arr.map(f)", lam("x", app("/", lit(1), lit(0)))),
        ):
            yield request(bindings([("arr", lit(xs)), ("arr", bridge), ("f", callback), ("z", lit(10))], native(expr)))
        for ys in (xs, [4, 5]):
            yield request(
                bindings(
                    [
                        ("arr", lit(ys)),
                        ("other", bridge),
                        ("arr", lit(xs)),
                        ("arr", bridge),
                        ("f", lam("x", lam("y", app("-", v("x"), v("y"))))),
                    ],
                    native("arr.zipWith(other, f)"),
                )
            )
    for steps in (0, 1, 2, 3, -1, True, 2**31):
        # Actual callback reads the expiring view and writes into its destination.
        callback = lam(
            "step",
            lam(
                "xs",
                lam(
                    "arr",
                    bindings(
                        [("i", lit(0)), ("value", app("+", native("xs[i]"), lit(1)))], native("arr.set(i, value)")
                    ),
                ),
            ),
        )
        yield request(
            bindings(
                [("arr", lit([1, 5])), ("arr", bridge), ("steps", lit(steps)), ("value", lit(0)), ("f", callback)],
                native("arr.iterate(steps, value, f)"),
            )
        )
    for callback in (
        lam("step", lam("xs", lam("arr", v("xs")))),
        lam("step", lam("xs", lam("arr", app("/", lit(1), lit(0))))),
    ):
        yield request(
            bindings(
                [("arr", lit([1, 2])), ("arr", bridge), ("steps", lit(1)), ("value", lit(0)), ("f", callback)],
                native("arr.iterate(steps, value, f)"),
            )
        )
    for value in (0, -0.0, 3, "text"):
        yield request(
            bindings([("arr", lit([0, 0])), ("arr", bridge), ("value", lit(value))], native("arr.fill(value)"))
        )
    yield request(
        bindings(
            [("arr", lit([1])), ("arr", bridge), ("old", v("arr")), ("discarded", native("arr.discard()"))], v("old")
        )
    )
    yield request(
        bindings([("arr", lit([1])), ("arr", bridge), ("discarded", native("arr.discard()"))], native("arr.discard()"))
    )
    for rows, cols in [(0, 3), (3, 0), (2, 3), (1, 4)]:
        callback = lam(
            "row_index", lam("arr", let("value", app("+", v("row_index"), lit(2)), native("arr.fill(value)")))
        )
        yield request(
            bindings(
                [
                    ("rows", lit(rows)),
                    ("cols", lit(cols)),
                    ("value", lit(7)),
                    ("arr", full("rows, cols")),
                    ("f", callback),
                ],
                native("arr.map_rows(f)"),
            )
        )
    for callback in (lam("i", lam("arr", native("arr.to_1d()"))), lam("i", lam("arr", lit(0)))):
        yield request(
            bindings(
                [("rows", lit(2)), ("cols", lit(3)), ("value", lit(7)), ("arr", full("rows, cols")), ("f", callback)],
                native("arr.map_rows(f)"),
            )
        )
    for escaped_use in (native("xs[i]"), T.If(v("xs"), lit(1), lit(0))):
        callback = lam(
            "step",
            lam(
                "xs",
                lam(
                    "arr", bindings([("i", lit(0)), ("value", lam("dummy", escaped_use))], native("arr.set(i, value)"))
                ),
            ),
        )
        yield request(
            bindings(
                [
                    ("arr", lit([1])),
                    ("arr", bridge),
                    ("steps", lit(1)),
                    ("value", lit(0)),
                    ("f", callback),
                    ("arr", native("arr.iterate(steps, value, f)")),
                    ("i", lit(0)),
                    ("escaped", native("arr.get(i)")),
                ],
                app("escaped", lit(0)),
            )
        )


def managed_ndarray_corpus():
    """Actual source reduce_axis, snapshot and list-compatible ManagedArray
    behavior. No generic host Python program execution is added.
    """
    import math

    def native(text):
        return app("native", lit(text))

    def bindings(values, term):
        for name, value in reversed(values):
            term = let(name, value, term)
        return term

    bridge = native("__import__('aeon.bindings.ndarray', fromlist=['from_array']).from_array(arr)")

    def shape_bind(shape, data):
        values = [("arr", lit(data)), ("arr", bridge)]
        if len(shape) == 2:
            values += [("rows", lit(shape[0])), ("cols", lit(shape[1])), ("arr", native("arr.from_1d2(rows, cols)"))]
        if len(shape) == 3:
            values += [
                ("depth", lit(shape[0])),
                ("rows", lit(shape[1])),
                ("cols", lit(shape[2])),
                ("arr", native("arr.from_1d3(depth, rows, cols)")),
            ]
        return values

    fold = lam("acc", lam("x", app("-", v("acc"), v("x"))))
    for shape in [(0,), (1,), (4,), (2, 3), (3, 2), (0, 3), (3, 0), (2, 3, 4), (2, 0, 3), (0, 2, 3), (2, 3, 0)]:
        data = list(range(1, math.prod(shape) + 1))
        for axis in list(range(len(shape))) + [-1, len(shape), True, 2**80]:
            base = shape_bind(shape, data) + [("axis", lit(axis)), ("f", fold), ("z", lit(7))]
            yield request(bindings(base, native("arr.reduce_axis(axis, f, z)")))
        for axis in range(len(shape)):
            base = shape_bind(shape, data) + [
                ("axis", lit(axis)),
                ("f", fold),
                ("z", lit(7)),
                ("arr", native("arr.reduce_axis(axis, f, z)")),
                ("arr", native("arr.to_1d()")),
            ]
            yield request(bindings(base, native("arr.to_array()")))

    # A rank-two actual reduction returns a fresh managed list [1,2,3].
    def managed():
        return shape_bind((1, 3), [1, 2, 3]) + [
            ("axis", lit(0)),
            ("f", lam("acc", lam("x", app("+", v("acc"), v("x"))))),
            ("z", lit(0)),
            ("arr", native("arr.reduce_axis(axis, f, z)")),
            ("arr", native("arr.to_1d()")),
            ("arr", native("arr.to_array()")),
        ]

    for expr in (
        "arr[::-1]",
        "(arr, list(arr))",
        "len(arr)",
        "arr[0]",
        "sum(arr)",
        "arr[i]",
        "(arr[i], arr)",
        "(arr.__setitem__(i, x), arr)[1]",
        "list(map(f, arr))",
        "list(filter(f, arr))",
    ):
        base = managed() + [("i", lit(-1)), ("x", lit(42)), ("f", lam("x", app("+", v("x"), lit(1))))]
        yield request(bindings(base, native(expr)))
    for i in [-5, -1, 0, 3, True]:
        yield request(bindings(managed() + [("i", lit(i)), ("x", lit(9))], native("(arr.__setitem__(i, x), arr)[1]")))
    for reverse in (False, True):
        base = managed() + [("xs", lit([99]) if reverse else v("arr")), ("ys", v("arr") if reverse else lit([99]))]
        yield request(bindings(base, native("xs + ys")))
        yield request(bindings(base, app("+", v("xs"), v("ys"))))
    for other in ([1, 2, 3], [1, 2, 4], [], [True, 2, 3]):
        for op in ("==", "!=", "<", ">", "<=", ">="):
            yield request(bindings(managed(), app(op, v("arr"), lit(other))))
    # Managed list mutation through an original alias is visible in the
    # consuming bridge; snapshot creates a persistent view of the same host.
    for make in (managed(), [("arr", lit([1, 2, 3]))]):
        yield request(
            bindings(
                make
                + [
                    ("alias", v("arr")),
                    ("arr", bridge),
                    ("arr", native("arr.to_1d()")),
                    ("arr", native("arr.to_array()")),
                    ("i", lit(0)),
                    ("x", lit(99)),
                    ("unused", native("(arr.__setitem__(i, x), arr)[1]")),
                ],
                v("alias"),
            )
        )
        base = make + [("alias", v("arr")), ("arr", bridge), ("owner", v("arr")), ("xs", native("arr.snapshot()"))]
        yield request(bindings(base, v("xs")))
        yield request(bindings(base, v("owner")))
        for i in (-4, -1, 0, 2, 3, False, 1.5):
            yield request(bindings(base + [("i", lit(i))], native("xs[i]")))
        for other in ([1, 2, 3], [1, 2, 4], [], "abc", 9):
            yield request(bindings(base, app("==", v("xs"), lit(other))))
            yield request(bindings(base, app("==", lit(other), v("xs"))))
        yield request(
            bindings(
                base
                + [
                    ("arr", v("alias")),
                    ("i", lit(1)),
                    ("x", lit(99)),
                    ("ignored", native("(arr.__setitem__(i, x), arr)[1]")),
                ],
                v("xs"),
            )
        )
        yield request(bindings(base, app("print", v("xs"))))
        yield request(bindings(base + [("arr", v("owner"))], native("arr.snapshot()")))
    # Reduction callback order, original alias retained in raw host API.
    for axis in (0, 1):
        callback = lam("acc", lam("x", let("ignored", app("print", v("x")), app("-", v("acc"), v("x")))))
        yield request(
            bindings(
                shape_bind((2, 3), [1, 2, 3, 4, 5, 6]) + [("axis", lit(axis)), ("f", callback), ("z", lit(0))],
                native("arr.reduce_axis(axis, f, z)"),
            )
        )
    yield request(
        bindings(
            shape_bind((2, 3), [1, 2, 3, 4, 5, 6])
            + [("axis", lit(0)), ("f", lam("acc", lam("x", app("/", lit(1), lit(0))))), ("z", lit(0))],
            native("arr.reduce_axis(axis, f, z)"),
        )
    )
    # map_rows must preserve managed slice subtype in its callback and
    # continue using the same parent managed list.
    cb = lam("row_index", lam("arr", let("value", app("+", v("row_index"), lit(7)), native("arr.fill(value)"))))
    yield request(
        bindings(
            shape_bind((2, 3), [1, 2, 3, 4, 5, 6])
            + [("axis", lit(1)), ("f", fold), ("z", lit(0)), ("arr", native("arr.reduce_axis(axis, f, z)")), ("f", cb)],
            native("arr.map_rows(f)"),
        )
    )
