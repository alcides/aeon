"""Actual source LLVM CPU versus actual native LLVM CPU over checked files.

The independent oracle calls the source AeonDriver and original llvmlite
MCJIT executor. Count real host-boundary execute invocations and require
a live source engine, rather than accepting an interpreter fallback.
The native probe operates on the same .ae files, its own compiler and
actual LLVM 19 machine code.
"""

import contextlib
import io
import os
from pathlib import Path
import tempfile

from runtime_differential import wire

REPO = Path(__file__).resolve().parents[2]


def request(source, *, contracts=False, files=None, hints=False, shift=False, call_range=False):
    root = Path(tempfile.mkdtemp(prefix="aeon-native-llvm-"))
    path = root / "Main.ae"
    path.write_text(source)
    for name, text in (files or {}).items():
        (root / name).write_text(text)
    return {
        "op": "llvm_cpu",
        "request": {
            "cwd": str(root),
            "package": str(REPO / "aeon"),
            "path": str(path),
            "contracts": contracts,
            "hints": hints,
            "shift": shift,
            "call_range": call_range,
        },
    }


def arg(n):
    return str(n) if n >= 0 else f"(0-{abs(n)})"


def float_arg(n):
    return str(n) if n >= 0 else f"(0.0 - {abs(n)})"


def corpus():
    # Genuine machine-width distinctions from the interpreter.
    sources = [
        "@llvm\ndef inc(x:Int):Int:=x+1; def main(u:Int):Int:=inc 2147483647;",
        "@llvm\ndef identity(x:Int):Int:=x; def main(u:Int):Int:=identity 4294967297;",
        "@llvm\ndef identity(x:Int):Int:=x; def main(u:Int):Int:=identity (0-4294967297);",
        "@llvm\ndef f(x:Int):Int:=2147483648; def main(u:Int):Int:=f 1;",
        "@llvm\ndef half(x:Int):Int:=let t:=x+1 in t/2; def main(u:Int):Int:=half 2147483647;",
        "@llvm\ndef half(x:Int):Int:=let t:=if x>0 then x+1 else 0 in t/2; def main(u:Int):Int:=half 2147483647;",
        "@llvm\ndef id(x:Int):Int:=x; @llvm\ndef f(x:Int):Int:=id (x+1)/2; def main(u:Int):Int:=f 2147483647;",
        "@llvm\ndef result:Int:=42; def main(u:Int):Int:=result;",
        "@llvm\ndef add(x:Int)(y:Int):Int:=x+y; def main(u:Int):Int:=let f:=add 30 in f 12;",
        "@llvm\ndef branch(x:Int):Int:=if x<0 then 0-x else x; def main(u:Int):Int:=branch (0-42);",
        "@llvm\ndef branch(x:Int):Int:=if x<0 then 0-x else x; def main(u:Int):Int:=branch 19;",
        "@llvm\ndef f(x:Int):Int:=if x>0 then (if x>3 then x+7 else 5) else x-1; def main(u:Int):Int:=f 4;",
        "@llvm\ndef f(x:Int):Int:=x+1; @llvm\ndef g(x:Int):Int:=f (x*2); def main(u:Int):Int:=g 10;",
        "@llvm\ndef sum(n:{v:Int | v>=0}):Int:=if n=0 then 0 else n+(sum (n-1)); def main(u:Int):Int:=sum 10;",
        "@llvm\ndef sum(n:{v:Int | v>=0}):Int:=if n=0 then 0 else n+(sum (n-1)); def main(u:Int):Int:=sum 0;",
        "@llvm\ndef main(u:Int):Int:=u+1;",
        "@llvm\ndef both(b:Bool)(c:Bool):Bool:=b&&c; def main(u:Int):Bool:=both true false;",
        "@llvm\ndef either(b:Bool)(c:Bool):Bool:=b||c; def main(u:Int):Bool:=either false true;",
        "@llvm\ndef neg(b:Bool):Bool:=!b; def main(u:Int):Bool:=neg true;",
        "@llvm\ndef f(x:Int):Int:=x+1; def main(u:Int):Unit:=let p:=print (f 2) in print (f 4);",
    ]
    for src in sources:
        yield request(src)
    # Characterize all signed integer operations with deliberate boundary cases.
    for op in ("+", "-", "*", "/", "%", "=", "!=", "<", "<=", ">", ">="):
        pairs = (
            [(-7, 3), (7, -3), (-7, -3), (2147483647, 2)] if op in ("/", "%") else [(-7, 3), (7, -3), (2147483647, 2)]
        )
        for x, y in pairs:
            param = "{v:Int | v!=0}" if op in ("/", "%") else "Int"
            ret = "Bool" if op in ("=", "!=", "<", "<=", ">", ">=") else "Int"
            yield request(
                f"@llvm\ndef compute(x:Int)(y:{param}):{ret}:=x {op} y; def main(u:Int):{ret}:=compute {arg(x)} {arg(y)};"
            )
    for op in ("+", "-", "*", "/", "=", "!=", "<", "<=", ">", ">="):
        for x, y in [(0.1, 0.2), (-0.7, 0.3)]:
            param = "{v:Float | v!=0.0}" if op == "/" else "Float"
            ret = "Bool" if op in ("=", "!=", "<", "<=", ">", ">=") else "Float"
            yield request(
                f"@llvm\ndef compute(x:Float)(y:{param}):{ret}:=x {op} y; def main(u:Int):{ret}:=compute {float_arg(x)} {float_arg(y)};"
            )
    yield request("@llvm\ndef inc(x:Float):Float:=x + 0.1; def main(u:Int):Float:=inc 0.2;")
    yield request(
        "import Counter; def main(u:Int):Int:=Counter.inc 41;",
        files={"Counter.ae": "@llvm\ndef inc(n:Int):Int:=n+1;"},
    )
    yield request("@llvm\ndef f(x:{v:Int | v>0}):{r:Int | r=x}:=x; def main(u:Int):Int:=f 5;", contracts=True)
    yield request(
        '@llvm\ndef positive(x:{v:Int | v>0}):Int:=x; def main(u:Int):Int:=positive (native "-1");', contracts=True
    )

    yield from ordinary_scalar_helper_corpus()


def ordinary_scalar_helper_corpus():
    for body, ret, formal, actual in [
        ("((fun n => n/2) : (n:Int) -> Int) (bias+1)", "Int", "Int", "2147483647"),
        ("let helper : (n:Int) -> Int := fun n => n/2 in helper (bias+1)", "Int", "Int", "2147483647"),
        ("((fun n => n+1) : (n:Int) -> Int) bias", "Int", "Int", "2147483647"),
        ("let helper : (n:Int) -> Int := fun n => n+1 in helper bias", "Int", "Int", "2147483647"),
        ("((fun n => fun m => n/m) : (n:Int) -> (m:{v:Int|v!=0}) -> Int) (bias+1) 3", "Int", "Int", "2147483647"),
        ("((fun n => n + 0.125) : (n:Float) -> Float) (bias + 1.0)", "Float", "Float", "16777216.0"),
        ("let helper : (n:Bool) -> Bool := fun n => !n in helper bias", "Bool", "Bool", "true"),
        ("((fun n => fun m => n-m) : (n:Int) -> (m:Int) -> Int) (bias+1) (bias-1)", "Int", "Int", "2147483647"),
        (
            "let helper : (n:Int) -> (m:Int) -> Int := fun n => fun m => n-m in helper (bias+1) (bias-1)",
            "Int",
            "Int",
            "2147483647",
        ),
        ("((fun n => if n>0 then n+1 else n-1) : (n:Int) -> Int) (bias+1)", "Int", "Int", "2147483647"),
        (
            "let helper : (n:Float) -> Float := fun n => n - 16777216.0 in helper (bias + 1.0)",
            "Float",
            "Float",
            "16777216.0",
        ),
        ("((fun n => !n) : (n:Bool) -> Bool) bias", "Bool", "Bool", "true"),
    ]:
        yield request(f"@llvm\ndef run(bias:{formal}):{ret}:={body}; def main(u:Int):{ret}:=run {actual};")


def oracle(q):
    from aeon.facade.driver import AeonConfig, AeonDriver
    from aeon.synthesis.uis.api import SilentSynthesisUI
    from aeon.errors import ContractViolationError

    r = q["request"]
    out = io.StringIO()
    cwd = os.getcwd()
    try:
        os.chdir(r["cwd"])
        driver = AeonDriver(AeonConfig("none", SilentSynthesisUI(), 0, contracts=r["contracts"]))
        with contextlib.redirect_stdout(out):
            errors = driver.parse(r["path"])
            assert not errors, (Path(r["path"]).read_text(), errors)
            pipeline = driver.evaluation_ctx.pipeline
            executor = pipeline.backends["cpu"].executor
            actual = executor.execute
            calls = 0

            def counted(*args, **kwargs):
                nonlocal calls
                calls += 1
                return actual(*args, **kwargs)

            executor.execute = counted
            try:
                value = driver.run()
                result = {"value": wire(value)}
            except ContractViolationError as e:
                result = {"error": "ContractViolationError", "binding": e.binding, "blame": e.blame}
            assert calls == 0 or executor._engine is not None, "Source silently fell back without an actual LLVM engine"
            compiled = calls > 0 and executor._engine is not None
        answer = {"accepted": True, "compiled": compiled, "calls": calls, "result": result, "output": out.getvalue()}
        if r.get("hints") or r.get("shift") or r.get("call_range"):
            ir = pipeline.llvm_ir_by_backend["cpu"]
            if r.get("hints"):
                answer["refinement_hints"] = "llvm.assume" in ir
            if r.get("call_range"):
                answer["call_range"] = "!range" in ir
            if r.get("shift"):
                import llvmlite.binding as llvm
                from aeon.llvm.optimization import optimize_module

                module = llvm.parse_assembly(ir)
                tm = llvm.Target.from_default_triple().create_target_machine()
                optimize_module(module, tm)
                optimized = str(module)
                answer["logical_shift"] = "lshr i32" in optimized or "lshr i64" in optimized
        return answer
    finally:
        os.chdir(cwd)
