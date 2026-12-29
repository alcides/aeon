"""Actual source refinement range helper and checked LLVM CPU hint parity.

Range wire preserves arbitrary source integer literals, exact binder identity
and source operator-name behavior. For actual files the oracle compiles and
runs the original LLVM backend; IR evidence is read from the generated
module and, when requested, the source optimizer's actual transformed IR.
No source executions deliberately violate LLVM assumptions.
"""

from itertools import product

from aeon.core.liquid import LiquidApp, LiquidLiteralBool, LiquidLiteralFloat, LiquidLiteralInt, LiquidVar
from aeon.llvm.refinements import integer_range
from aeon.utils.name import Name

from ast_differential import decode, encode
from llvm_cpu_differential import arg, request


def range_request(predicate, binder, bits):
    return {
        "op": "llvm_range",
        "predicate": encode("liquid", predicate),
        "binder": encode("name", binder),
        "bits": bits,
    }


def range_oracle(r):
    bounds = integer_range(decode("liquid", r["predicate"]), decode("name", r["binder"]), r["bits"])
    return None if bounds is None else [str(x) for x in bounds]


def range_corpus():
    v, shadow = Name("v", 7), Name("v", 8)
    x, other = LiquidVar(v), LiquidVar(shadow)

    def app(op, *args, identity=0):
        return LiquidApp(Name(op, identity), list(args))

    def pair(op, n, reverse=False, var=x, identity=0):
        values = [var, LiquidLiteralInt(n)]
        return app(op, *(values[::-1] if reverse else values), identity=identity)

    for bits in (8, 16, 32, 64):
        lo, hi = -(1 << (bits - 1)), 1 << (bits - 1)
        for op, n, reverse in product(
            ("==", "!=", "<", "<=", ">", ">="),
            (lo - 1, lo, lo + 1, -7, -1, 0, 1, 7, hi - 2, hi - 1, hi, hi + 1, 1 << 130, -(1 << 130)),
            (False, True),
        ):
            yield range_request(pair(op, n, reverse), v, bits)
        for lower, upper in product((lo, -7, 0, 4, hi - 1), (-1, 0, 4, 7, hi - 1)):
            yield range_request(app("&&", pair(">=", lower), pair("<=", upper)), v, bits)
            yield range_request(app("&&", pair(">=", lower), pair("<", upper, True)), v, bits)
        for predicate in (
            pair(">=", 0, var=other),
            pair(">=", 0, identity=99),
            app("&&", pair(">=", 0), pair("<=", 5), pair("!=", 3)),
            app("||", pair(">=", 0), pair("<=", 5)),
            app("!", pair(">=", 0)),
            app("==", x, other),
            app(">=", x, LiquidLiteralFloat(0.0)),
            LiquidLiteralBool(True),
            app("&&", pair(">=", 0), app(">=", app("*", x, x), LiquidLiteralInt(0))),
            app("&&", pair(">=", 0), pair("<", 0)),
            app("&&", pair(">=", lo - 1), pair("<=", hi)),
            app("&&", pair("==", hi - 1), pair(">=", 0)),
        ):
            yield range_request(predicate, v, bits)


def checked_corpus():
    # A shift is a positive control on actual optimized IR in both engines.
    # The source optimizer produces i32; native generated code uses i64
    # intermediates, so compare the presence rather than exact IR spelling.
    for n in (0, 1, 2, 17, 100, 2147483647):
        yield request(
            f"@llvm\ndef halve(x:{{v:Int | v>=0}}):Int:=x/2; def main(u:Int):Int:=halve {n};",
            hints=True,
            shift=True,
        )
    for n in (0, 1, 99):
        yield request(
            f"@llvm\ndef f(x:{{v:Int | v>=0 && v<100}}):Int:=((x+1):{{v:Int | v>0}}); def main(u:Int):Int:=f {n};",
            hints=True,
        )
        yield request(
            f"@llvm\ndef f(x:{{v:Int | 0<=v && v<100}}):Int:=let t:=x+1 in t/2; def main(u:Int):Int:=f {n};",
            hints=True,
            shift=True,
        )
    for n in (0, 1, 2147483646, 2147483647):
        yield request(
            f"@llvm\ndef f(x:{{v:Int | v>=0}}):Int:=((x+1):{{v:Int | v>0}}); def main(u:Int):Int:=f {n};",
            hints=True,
        )
        yield request(
            f"@llvm\ndef f(x:{{v:Int | v>=0}}):Int:=x/2; @llvm\ndef g(x:Int):Int:=x+1; def main(u:Int):Int:=f {n};",
            hints=True,
        )
    for n in (-17, -1, 0, 1, 17, 2147483647):
        yield request(
            f"@llvm\ndef f(x:Int):Int:=if x>=0 then ((x):{{v:Int | v>=0}}) else x; def main(u:Int):Int:=f {arg(n)};",
            hints=True,
        )
        yield request(
            f"@llvm\ndef f(x:Int):{{r:Int | r>=0 && r<=1}}:=if x>0 then 1 else 0; "
            f"@llvm\ndef g(x:Int):Int:=(f x)/2; def main(u:Int):Int:=g {arg(n)};",
            call_range=True,
        )
    for a, b in ((0, 0), (4, 17), (-17, -7), (-5, 0), (17, 17)):
        yield request(
            f"@llvm\ndef f(a:Int)(b:{{v:Int | v>=a}}):Int:=b/2; def main(u:Int):Int:=f {arg(a)} {arg(b)};",
            hints=True,
        )
    cases = (
        ("@llvm\ndef f(x:{v:Int | v*v>=0}):Int:=x; def main(u:Int):Int:=f 17;", False),
        ("@llvm\ndef f(x:{v:Int | v>=2147483648}):Int:=x; def main(u:Int):Int:=f 2147483648;", False),
        ("@llvm\ndef f(x:{v:Int | v>0 || v*v>=0}):Int:=x; def main(u:Int):Int:=f 17;", False),
        ("@llvm\ndef f(x:{v:Int | v>=0 && v*v>=0}):Int:=x/2; def main(u:Int):Int:=f 17;", True),
        ("@llvm\ndef f(x:{v:Float | v>=0.0}):Float:=x; def main(u:Int):Float:=f 0.5;", False),
        ("@llvm\ndef f(x:{v:Int | v>=0}):Int:=let y:{v:Int | v>=0}:=x in y/2; def main(u:Int):Int:=f 17;", True),
        (
            "@llvm\ndef f(x:{v:Int | v>=0 && v<100}):{r:Int | r>=0 && r<=100}:=x+1; "
            "@llvm\ndef g(x:{v:Int | v>=0 && v<100}):Int:=(f x)/2; def main(u:Int):Int:=g 99;",
            False,  # native conservatively does not assume this callee return range
        ),
        (
            "@llvm\ndef f(x:Int):{r:Int | r>=0 && r<=1}:=if x+1>x then 1 else (0-1); "
            "@llvm\ndef g(x:Int):Int:=f x; def main(u:Int):Int:=g 2147483647;",
            False,
        ),
    )
    for source, shift in cases:
        yield request(source, hints=True, shift=shift)
    for n in (0, 1, 7, 8, 99, 2147483647):
        yield request(
            f"@llvm\ndef f(x:{{v:Int | v>=0}}):Int:=x%8; def main(u:Int):Int:=f {n};",
            hints=True,
        )
    for n in (-17, -1, 0):
        yield request(
            f"@llvm\ndef f(x:{{v:Int | v<=0}}):Int:=x/2; def main(u:Int):Int:=f {arg(n)};",
            hints=True,
            shift=True,
        )
    for a, b in ((0, 0), (1, 99), (100, 100)):
        yield request(
            f"@llvm\ndef f(x:{{v:Int | v>=0 && v<=100}})(y:{{v:Int | v>=0 && v<=100}}):Int:=((x*y):{{v:Int | v>=0}}); "
            f"def main(u:Int):Int:=f {a} {b};",
            hints=True,
        )
    for a, b in ((0, 0), (65536, 65536), (2147483647, 2)):
        yield request(
            f"@llvm\ndef f(x:{{v:Int | v>=0}})(y:{{v:Int | v>=0}}):Int:=((x*y):{{v:Int | v>=0}}); "
            f"def main(u:Int):Int:=f {a} {b};",
            hints=True,
        )
    # A typed scalar let is a core Rec, not an ABI narrowing boundary.
    for n in (0, 17, 2147483647):
        yield request(
            f"@llvm\ndef f(x:{{v:Int | v>=0}}):Int:=let y:{{v:Int | v>0}}:=x+1 in y/2; def main(u:Int):Int:=f {n};",
            hints=True,
        )
    # Overflow gate must cover an otherwise useful call result attribute.
    for n in (-1, 0, 2147483647):
        yield request(
            f"@llvm\ndef f(x:Int):{{r:Int | r>=0 && r<=1}}:=if x+1>x then 1 else (0-1); "
            f"@llvm\ndef g(x:Int):Int:=f x; def main(u:Int):Int:=g {arg(n)};",
            hints=True,
            call_range=True,
        )
