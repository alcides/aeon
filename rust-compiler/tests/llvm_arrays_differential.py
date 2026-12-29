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
