"""Actual CPU NDArray machine calls with Python absent from native PATH."""

import argparse
import json
import os
from pathlib import Path
import subprocess

from llvm_cpu_differential import oracle
from llvm_ndarray_differential import corpus


def reference_raw_witness():
    """Descriptor result and per-argument host publication, not inference."""
    import llvmlite.binding as llvm
    from aeon.bindings.ndarray import full
    from aeon.core.parser import parse_term
    from aeon.llvm.cpu.converter import CPULLVMIRGenerator
    from aeon.llvm.cpu.executor import CPULLVMExecutionEngine
    from aeon.llvm.cpu.lowerer import CPULLVMLowerer
    from aeon.llvm.llvm_ast import LLVMInt, LLVMNDArrayType, LLVMFunctionType
    from aeon.utils.name import Name

    one = LLVMNDArrayType(LLVMInt, 1)
    executor = CPULLVMExecutionEngine()

    def execute(body, args):
        f = CPULLVMLowerer().lower(parse_term(body), expected_type=LLVMFunctionType([one] * len(args), LLVMInt))
        f.name = Name("nd_witness", 0)
        code = CPULLVMIRGenerator().generate_ir([f])
        llvm.parse_assembly(code).verify()
        return executor.execute(code, "nd_witness", args, [one] * len(args), LLVMInt)

    a, b = full((4,), 0), full((1,), 7)
    try:
        execute("fun a => fun b => let tmp = NDArray_fill a 42 in NDArray_get1 b 3", [a, b])
    except IndexError:
        assert a.data == [42] * 4 and b.data == [7]
    else:
        raise AssertionError("Wrong result for out-of-bounds descriptor")
    # Data is written back, but a scalar result does not transfer the
    # input owner to the new descriptor shape.
    assert execute("fun a => NDArray_count (NDArray_from_1d2 a 2 2)", [a]) == 4
    assert a.shape == (4,)
    assert executor._engine is not None


def reference_nested_rows_witness():
    """Reference private nested subdescriptors retain their parent offset."""
    import llvmlite.binding as llvm
    from aeon.bindings.ndarray import full
    from aeon.core.parser import parse_term
    from aeon.llvm.cpu.converter import CPULLVMIRGenerator
    from aeon.llvm.cpu.executor import CPULLVMExecutionEngine
    from aeon.llvm.cpu.lowerer import CPULLVMLowerer
    from aeon.llvm.llvm_ast import LLVMInt, LLVMNDArrayType, LLVMFunctionType
    from aeon.utils.name import Name

    two = LLVMNDArrayType(LLVMInt, 2)
    a = full((4, 3), 0)
    body = (
        "fun m => NDArray_map_rows m (fun i => fun row => NDArray_to_1d "
        "(NDArray_map_rows (NDArray_from_1d2 row 1 3) "
        "(fun j => fun sub => NDArray_fill sub (i + j + 20))))"
    )
    f = CPULLVMLowerer().lower(parse_term(body), expected_type=LLVMFunctionType([two], two))
    f.name = Name("nd_witness", 0)
    code = CPULLVMIRGenerator().generate_ir([f])
    llvm.parse_assembly(code).verify()
    executor = CPULLVMExecutionEngine()
    result = executor.execute(code, "nd_witness", [a], [two], two)
    assert result is a and a.data == [20, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 23]
    assert executor._engine is not None


def reference_filter_owner_witness():
    """The direct filter wrapper publishes packed length after writeback."""
    import llvmlite.binding as llvm
    from aeon.bindings.ndarray import NDArray, ManagedArray
    from aeon.core.parser import parse_term
    from aeon.llvm.cpu.converter import CPULLVMIRGenerator
    from aeon.llvm.cpu.executor import CPULLVMExecutionEngine
    from aeon.llvm.cpu.lowerer import CPULLVMLowerer
    from aeon.llvm.llvm_ast import LLVMInt, LLVMNDArrayType, LLVMFunctionType
    from aeon.utils.name import Name

    two, one = LLVMNDArrayType(LLVMInt, 2), LLVMNDArrayType(LLVMInt, 1)
    types = [two, LLVMInt, LLVMInt]
    f = CPULLVMLowerer().lower(
        parse_term("fun a => fun bound => fun unrelated => NDArray_filter a (fun x => x > bound)"),
        expected_type=LLVMFunctionType(types, one),
    )
    f.name = Name("nd_witness", 0)
    generator = CPULLVMIRGenerator()
    code = generator.generate_ir([f])
    llvm.parse_assembly(code).verify()
    executor = CPULLVMExecutionEngine()
    launch = generator.filter_launches["nd_witness"]
    for cutoff, expected, version in [(2, [4, 6, 3, 7], 2), (-10, [4, 1, 6, 3, 2, 7], 1), (10, [], 1)]:
        host = ManagedArray([4, 1, 6, 3, 2, 7])
        a = NDArray(host, (2, 3))
        before = a._storage.version
        args = [a, cutoff, 999]
        result = executor.execute(
            code, "nd_witness", args, types, one, filter_input=(launch.array_index, launch.count(args))
        )
        assert result is a and a._storage.host is host
        assert list(host) == expected and a.shape == (len(expected),) and a._storage.version - before == version
    host = ManagedArray([])
    a = NDArray(host, (0, 5))
    before = a._storage.version
    args = [a, 0, 999]
    result = executor.execute(
        code, "nd_witness", args, types, one, filter_input=(launch.array_index, launch.count(args))
    )
    assert result is a and a.shape == (0,) and a._storage.version - before == 1
    assert executor._engine is not None


def main():
    from loguru import logger

    logger.disable("aeon")
    parser = argparse.ArgumentParser()
    parser.add_argument("--probe", required=True, type=Path)
    args = parser.parse_args()
    requests = list(corpus())
    requests[0]["request"]["engine_details"] = True
    proc = subprocess.run(
        [str(args.probe.resolve())],
        input="".join(json.dumps(q) + "\n" for q in requests),
        capture_output=True,
        encoding="utf-8",
        env={**os.environ, "PATH": "/nonexistent"},
        check=True,
        timeout=600,
    )
    lines = proc.stdout.splitlines()
    assert len(lines) == len(requests), (len(lines), len(requests), proc.stderr)
    for q, line in zip(requests, lines, strict=True):
        actual = json.loads(line)
        if q["request"].get("engine_details"):
            version = actual.pop("engine_version")
            assert version.startswith("19.1."), version
        expected = oracle(q)
        assert actual == expected and actual["compiled"], (Path(q["request"]["path"]).read_text(), actual, expected)
    reference_raw_witness()
    reference_nested_rows_witness()
    reference_filter_owner_witness()
    print(
        f"Native LLVM NDArray CPU: {len(requests)} actual checked-source machine comparisons, zero mismatches; LLVM {version}"
    )
    print(
        "Separate reference raw descriptor ordering, scalar reshape, nested rows and filter owner/version witnesses; native counterparts exercised in Rust tests."
    )


if __name__ == "__main__":
    main()
