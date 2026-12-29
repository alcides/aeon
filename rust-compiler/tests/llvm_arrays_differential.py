"""Checked source Array CPU LLVM vs real native machine code.

The CPU reference stages ordinary Python lists without writing them back,
and returns new lists for pointer results using its historical last-Int
extent convention. ManagedArray is a distinct source representation;
we do not count raw ManagedArray or unsafe pointer cases as parity.
"""

from llvm_cpu_differential import request, arg, float_arg


def corpus():
    pre = "open Array\n"
    for typ, values in [
        ("Int", "#[1,2,3]"),
        ("Int", "#[2147483648,4294967297]"),
        ("Int", "(Array.mk_empty{Int} unit)"),
        ("Float", "#[0.1,0.2,0.3]"),
        ("Float", "(Array.mk_empty{Float} unit)"),
    ]:
        yield request(
            pre + f"@llvm\ndef id(1 arr:(Array {typ})):(Array {typ}):=arr; def main(u:Int):(Array {typ}):=id {values};"
        )
    for typ, values, replacements in [
        ("Int", "#[1,2,3,4]", [(0, "7"), (1, "42"), (3, "9"), (2, "2147483648")]),
        ("Float", "#[1.0,2.0,3.0,4.0]", [(0, "0.1"), (1, "0.2"), (3, "0.4")]),
    ]:
        for index, value in replacements:
            yield request(
                pre + f"@llvm\ndef change(1 arr:{{r:(Array {typ})|size r>{index}}}):"
                f"{{r:(Array {typ})|size r=size arr}}:=Array.set arr {index} {value}; "
                f"def main(u:Int):(Array {typ}):=change {values};"
            )
    # Source ordinary-list return has the prefix extent from the last Int
    # parameter, NOT the input extent, and does NOT preserve list identity.
    # This is deliberately not the GPU ManagedArray contract.
    for index in (0, 1, 2, 3):
        yield request(
            pre + "@llvm\ndef change(1 arr:(Array Int))"
            "(i:{n:Int|n>=0 && n<Array.size arr}):{r:(Array Int)|size r=size arr}:=Array.set arr i 42; "
            f"def main(u:Int):(Array Int):=change #[1,2,3,4] {index};"
        )
    yield request(
        pre + "@llvm\ndef change(1 arr:{r:(Array Int)|size r>1}):{r:(Array Int)|size r=size arr}:=Array.set arr 1 42; "
        "def main(u:Int):Int:=let 1 a:=change #[1,2,3] in Array.take a 1;"
    )
    yield request(
        pre + "@llvm\ndef change(1 arr:{r:(Array Int)|size r>1}):{r:(Array Int)|size r=size arr}:=Array.set arr 1 42; "
        "@llvm\ndef twice(1 arr:{r:(Array Int)|size r>1}):{r:(Array Int)|size r=size arr}:=Array.set (change arr) 0 17; "
        "def main(u:Int):(Array Int):=twice #[1,2,3,4];"
    )
    for b in ("true", "false"):
        yield request(
            pre + "@llvm\ndef change(1 arr:{r:(Array Int)|size r>1})(b:Bool):"
            "{r:(Array Int)|size r=size arr}:=if b then Array.set arr 1 42 else Array.set arr 0 17; "
            f"def main(u:Int):(Array Int):=change #[1,2,3,4] {b};"
        )

    pre += "open ArrayKernels\n"
    for op, initial, values in [
        ("+", 0, [1, 2, 3, 4]),
        ("+", 7, []),
        ("-", 100, [1, 2, 3, 4]),
        ("-", -7, []),
        ("*", 1, [2, 3, 4]),
        ("+", 0, [2147483647, 1]),
        ("+", -2, [-7, 3, -9]),
    ]:
        data = "#[" + ",".join(map(str, values)) + "]" if values else "(Array.mk_empty{Int} unit)"
        yield request(
            pre + f"@llvm\ndef fold(acc:Int)(curr:Int):Int:=acc{op}curr; "
            "@llvm\ndef sum_n(1 arr:(Array Int))(n:{k:Int|k=Array.size arr}):"
            f"Int:=reduce_n_int fold {arg(initial)} arr n; "
            f"def main(u:Int):Int:=sum_n {data} {len(values)};"
        )
    for threshold, values in [(10, [5, 15, 8, 25, 3]), (10, []), (0, [-1, 0, 1, 2]), (3, [0, 1, 2])]:
        data = "#[" + ",".join(map(str, values)) + "]" if values else "(Array.mk_empty{Int} unit)"
        yield request(
            pre + f"@llvm\ndef pred(x:Int):Bool:=x>{arg(threshold)}; "
            "@llvm\ndef c(1 arr:(Array Int))(n:{k:Int|k=Array.size arr}):Int:=count_n_int pred arr n; "
            f"def main(u:Int):Int:=c {data} {len(values)};"
        )
    for initial, values in [(0.1, [0.1, 0.2, 0.3]), (0.25, []), (-0.5, [-0.5, 0.1, 0.3])]:
        data = "#[" + ",".join(map(str, values)) + "]" if values else "(Array.mk_empty{Float} unit)"
        yield request(
            pre + "@llvm\ndef fold(acc:Float)(curr:Float):Float:=acc+curr; "
            "@llvm\ndef sum_n(1 arr:(Array Float))(n:{k:Int|k=Array.size arr}):"
            f"Float:=reduce_n_float fold {float_arg(initial)} arr n; "
            f"def main(u:Int):Float:=sum_n {data} {len(values)};"
        )

    # Actual fresh allocation: ordinary staging must not turn map into
    # an in-place mutation. These are checked source programs exercising
    # real LLVM engines, not the native interpreter's list primitives.
    for typ, fn, expression, values in [
        ("Int", "map_n_int", "x+1", [1, 2, 3]),
        ("Int", "map_n_int", "x+1", [2147483647, 0, -1]),
        ("Int", "map_n_int", "x", []),
        ("Int", "map_n_int", "x*2", [-3, 0, 7]),
        ("Int", "map_n_int", "0-x", [0, -1, 3]),
        ("Float", "map_n_float", "x + 0.1", [0.1, 0.2, 0.3]),
        ("Float", "map_n_float", "x * 2.0", [-0.5, 0.0, 0.7]),
        ("Float", "map_n_float", "x", []),
    ]:
        data = "#[" + ",".join(map(str, values)) + "]" if values else f"(Array.mk_empty{{{typ}}} unit)"
        yield request(
            pre + f"@llvm\ndef cb(x:{typ}):{typ}:={expression}; "
            f"@llvm\ndef mapped(1 arr:(Array {typ}))(n:{{k:Int|k=Array.size arr}}):"
            f"{{r:(Array {typ})|size r=n}}:={fn} cb arr n; "
            f"def main(u:Int):(Array {typ}):=mapped {data} {len(values)};"
        )
    for op, xs, ys in [
        ("+", [1, 2, 3], [10, 20, 30]),
        ("-", [1, 2, 3], [10, -20, 30]),
        ("*", [1, -2, 3], [10, 20, -30]),
        ("+", [2147483647, 0], [1, -1]),
        ("+", [], []),
    ]:
        left = "#[" + ",".join(map(str, xs)) + "]" if xs else "(Array.mk_empty{Int} unit)"
        right = "#[" + ",".join(map(str, ys)) + "]" if ys else "(Array.mk_empty{Int} unit)"
        yield request(
            pre + f"@llvm\ndef cb(x:Int)(y:Int):Int:=x{op}y; "
            "@llvm\ndef zipped(1 xs:(Array Int))(1 ys:{r:(Array Int)|size r=size xs})(n:{k:Int|k=size xs}):"
            "{r:(Array Int)|size r=n}:=zipWith_n_int cb xs ys n; "
            f"def main(u:Int):(Array Int):=zipped {left} {right} {len(xs)};"
        )
    # Distinct output allocations compose inside the same machine call,
    # including via a selected function boundary and empty allocation.
    base = (
        pre + "@llvm\ndef inc(x:Int):Int:=x+1; "
        "@llvm\ndef mapped(1 arr:(Array Int))(n:{k:Int|k=Array.size arr}):"
        "{r:(Array Int)|size r=n}:=map_n_int inc arr n; "
    )
    for data, n in [("#[1,2,3]", 3), ("(Array.mk_empty{Int} unit)", 0), ("#[2147483647,0]", 2)]:
        yield request(
            base + "@llvm\ndef twice(1 arr:(Array Int))(n:{k:Int|k=Array.size arr}):"
            "{r:(Array Int)|size r=n}:=mapped (mapped arr n) n; "
            f"def main(u:Int):(Array Int):=twice {data} {n};"
        )
    for flag in ("true", "false"):
        yield request(
            base + "@llvm\ndef choose(1 arr:(Array Int))(n:{k:Int|k=Array.size arr})(b:Bool):"
            "{r:(Array Int)|size r=n}:=if b then mapped arr n else arr; "
            f"def main(u:Int):(Array Int):=choose #[1,2,3] 3 {flag};"
        )
    yield request(
        base + "@llvm\ndef add(a:Int)(b:Int):Int:=a+b; "
        "@llvm\ndef total(1 arr:(Array Int))(n:{k:Int|k=Array.size arr}):"
        "Int:=reduce_n_int add 0 (mapped arr n) n; def main(u:Int):Int:=total #[1,2,3] 3;"
    )
