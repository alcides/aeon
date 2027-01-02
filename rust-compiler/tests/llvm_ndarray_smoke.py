"""Actual CPU NDArray machine calls with Python absent from native PATH."""

import argparse
import itertools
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


def reference_elementwise_owner_witness():
    """Direct plans allocate/reuse through the real reference CPU stage."""
    from aeon.bindings.ndarray import NDArray, ManagedArray
    from aeon.llvm.core import Backend
    from aeon.llvm.cpu.converter import CPULLVMIRGenerator
    from aeon.llvm.cpu.executor import CPULLVMExecutionEngine
    from aeon.llvm.cpu.lowerer import CPULLVMLowerer
    from aeon.llvm.llvm_ast import LLVMInt, LLVMBool, LLVMNDArrayType
    from aeon.core.parser import parse_term
    from aeon.llvm.array_plan import build_plans
    from aeon.llvm.llvm_ast import LLVMFunctionType
    from aeon.llvm.pipeline import MultiBackendPipeline
    from aeon.utils.name import Name
    import llvmlite.binding as llvm

    def compile_plan(backend, body, types, result, helpers=()):
        # Exercise the actual source planner and CPU execution engine;
        # avoid importing the repository's non-installed tests package.
        backend.generator = CPULLVMIRGenerator()
        node = backend.lowerer.lower(
            parse_term(body),
            expected_type=LLVMFunctionType(types, result),
            type_env={h.name: h.type for h in helpers},
            env={h.name: h for h in helpers},
        )
        node.name = Name("native_plan_witness", 0)
        definitions, plans = build_plans([*helpers, node])
        code = backend.generator.generate_ir(definitions)
        llvm.parse_assembly(code).verify()
        pipeline = MultiBackendPipeline()
        pipeline.backends["cpu"] = backend
        pipeline.llvm_ir_by_backend["cpu"] = code
        plan = plans[node.name]

        def invoke(function, arguments, _operation, _destination):
            return pipeline._invoke_compiled(
                "cpu", function.name, arguments, function.arg_types, function.type.return_type
            )

        return lambda *args: plan.run(args, invoke), code, plan

    backend = Backend(CPULLVMExecutionEngine(), CPULLVMIRGenerator(), CPULLVMLowerer())
    two = LLVMNDArrayType(LLVMInt, 2)
    boolean = LLVMNDArrayType(LLVMBool, 2)
    run, _, plan = compile_plan(backend, "fun bias => fun a => NDArray_map a (fun x => x+bias)", [LLVMInt, two], two)
    assert len(plan.steps) == 1
    for shape, values in [((2, 3), [1, 2, 3, 4, 5, 6]), ((0, 7), []), ((5, 0), [])]:
        host = ManagedArray(values.copy())
        a = NDArray(host, shape)
        version = a._storage.version
        result = run(10, a)
        assert result is a and a._storage.host is host
        assert list(host) == [v + 10 for v in values]
        assert a._storage.version - version == int(bool(values))
    run, _, plan = compile_plan(
        backend,
        "fun b => fun a => fun bias => NDArray_zipWith a b (fun x => fun y => (x+bias)-y)",
        [two, two, LLVMInt],
        two,
    )
    assert len(plan.steps) == 1
    a = NDArray(ManagedArray([1, 2, 3, 4, 5, 6]), (2, 3))
    b = NDArray(ManagedArray([3] * 6), (2, 3))
    assert run(b, a, 11) is a and list(a.data) == [9, 10, 11, 12, 13, 14] and list(b.data) == [3] * 6
    try:
        run(NDArray([3] * 6, (3, 2)), a, 0)
    except ValueError:
        pass
    else:
        raise AssertionError("Mismatched shape accepted")
    run, _, _ = compile_plan(backend, "fun a => NDArray_map a (fun x => x>2)", [two], boolean)
    a = NDArray([4, 1, 6, 2, 7, 0], (2, 3))
    result = run(a)
    assert result is not a and isinstance(result._storage.host, ManagedArray)
    assert list(result.data) == [True, False, True, False, True, False]
    assert list(a.data) == [4, 1, 6, 2, 7, 0]
    # Fused pipelines execute one real source stage, not two interpreter
    # maps. The final type decides owner reuse; no intermediate array
    # survives, but its scalar width must be preserved.
    run, _, plan = compile_plan(
        backend,
        "fun b => fun a => fun bias => let c = NDArray_zipWith a b (fun x => fun y => x-y) in "
        "let d = NDArray_map c (fun x => x*2) in NDArray_map d (fun x => x+bias)",
        [two, two, LLVMInt],
        two,
    )
    assert len(plan.steps) == 1
    execute = backend.executor.execute
    calls = 0

    def counted(*args, **kwargs):
        nonlocal calls
        calls += 1
        return execute(*args, **kwargs)

    backend.executor.execute = counted
    for shape, values in [((2, 3), [1, 2, 3, 4, 5, 6]), ((0, 7), [])]:
        host = ManagedArray(values.copy())
        a, b = NDArray(host, shape), NDArray([3] * len(values), shape)
        version, before = a._storage.version, calls
        assert run(b, a, 11) is a
        assert calls == before + 1 and a._storage.version - version == int(bool(values))
        assert list(host) == [2 * (v - 3) + 11 for v in values] and list(b.data) == [3] * len(values)
    run, _, plan = compile_plan(
        backend, "fun a => NDArray_map (NDArray_map a (fun x => x>2)) (fun b => !b)", [two], boolean
    )
    assert len(plan.steps) == 1
    a = NDArray([4, 1, 6, 2, 7, 0], (2, 3))
    before = calls
    result = run(a)
    assert calls == before + 1 and result is not a and isinstance(result._storage.host, ManagedArray)
    assert list(a.data) == [4, 1, 6, 2, 7, 0] and list(result.data) == [False, True, False, True, False, True]
    from aeon.llvm.llvm_ast import LLVMFloat

    floats = LLVMNDArrayType(LLVMFloat, 1)
    run, _, plan = compile_plan(
        backend,
        "fun a => NDArray_map (NDArray_map a (fun x => x + 1.0)) (fun x => x - 16777216.0)",
        [floats],
        floats,
    )
    assert len(plan.steps) == 1
    a = NDArray([16777216.0] * 257, (257,))
    before = calls
    assert run(a) is a and calls == before + 1 and list(a.data) == [0.0] * 257
    # A genuinely non-fused pipeline: the seed expression is a separate
    # scalar launch and the filter compacts the actual preceding owner.
    one = LLVMNDArrayType(LLVMInt, 1)
    run, _, plan = compile_plan(
        backend,
        "fun a => fun cutoff => let b = NDArray_scan (NDArray_map a (fun x => x+3)) "
        "(fun x => fun y => x+y) (6+1) in NDArray_filter b (fun x => x>cutoff)",
        [two, LLVMInt],
        one,
    )
    assert len(plan.steps) == 4
    a = NDArray(ManagedArray([1, 2, 3, 4, 5, 6]), (2, 3))
    before, version = calls, a._storage.version
    result = run(a, 16)
    assert result is a and a.shape == (4,) and list(a.data) == [22, 29, 37, 46]
    assert calls == before + 4 and a._storage.version - version == 4
    run, _, plan = compile_plan(
        backend,
        "fun a => fun axis => NDArray_reduce_axis (NDArray_map a (fun x => x+3)) axis (fun x => fun y => x+y) 1",
        [two, LLVMInt],
        two,
    )
    assert len(plan.steps) == 2
    a = NDArray(ManagedArray([2] * 6), (2, 3))
    before = calls
    try:
        run(a, 2)
    except IndexError:
        # The earlier map ran and was published before axis validation;
        # the invalid reduction never invokes the machine.
        assert calls == before + 1 and list(a.data) == [5] * 6
    else:
        raise AssertionError("Invalid downstream host axis accepted")
    # Fused inner stage followed by a real scan; no intermediate owner.
    run, _, plan = compile_plan(
        backend,
        "fun a => let b = NDArray_map a (fun x => x+1) in "
        "NDArray_scan (NDArray_map b (fun x => x*2)) (fun x => fun y => x+y) 0",
        [one],
        one,
    )
    assert len(plan.steps) == 2
    a = NDArray(ManagedArray([1, 2, 3, 4]), (4,))
    before, version = calls, a._storage.version
    assert run(a) is a and list(a.data) == [4, 10, 18, 28]
    assert calls == before + 2 and a._storage.version - version == 2
    # The source normalizer substitutes independent array lets into
    # dependency order, not declaration order.
    run, _, plan = compile_plan(
        backend,
        "fun a => fun b => let left = NDArray_scan a (fun x => fun y => x+y) 1 in "
        "let right = NDArray_scan b (fun x => fun y => x+y) 1 in "
        "NDArray_zipWith right left (fun x => fun y => x+y)",
        [one, one],
        one,
    )
    assert len(plan.steps) == 3
    a, b = NDArray(ManagedArray([2] * 3), (3,)), NDArray(ManagedArray([3] * 3), (3,))
    before = calls
    assert run(a, b) is b and calls == before + 3
    assert list(a.data) == [3, 5, 7] and list(b.data) == [7, 12, 17]
    a, b = NDArray(ManagedArray([2] * 3), (3,)), NDArray(ManagedArray([3] * 2), (2,))
    before = calls
    try:
        run(a, b)
    except ValueError:
        assert calls == before + 2 and list(a.data) == [3, 5, 7] and list(b.data) == [4, 7]
    else:
        raise AssertionError("Mismatched downstream zip shape accepted")
    run, _, plan = compile_plan(
        backend,
        "fun a => fun b => fun dim => let left = NDArray_map a (fun x => x+10) in "
        "let right = NDArray_reduce_axis b dim (fun x => fun y => x+y) 1 in "
        "NDArray_zipWith right left (fun x => fun y => x+y)",
        [one, one, LLVMInt],
        one,
    )
    assert len(plan.steps) == 3
    a, b = NDArray(ManagedArray([2] * 3), (3,)), NDArray(ManagedArray([3] * 3), (3,))
    before = calls
    try:
        run(a, b, 1)
    except IndexError:
        # The right dependency fails before the lexically first let.
        assert calls == before and list(a.data) == [2] * 3 and list(b.data) == [3] * 3
    else:
        raise AssertionError("Invalid first dependency axis accepted")
    # Native branch plans compile both arms but launch only the taken one.
    run, _, plan = compile_plan(
        backend,
        "fun a => fun dim => fun choose => NDArray_scan "
        "(if choose then NDArray_map (NDArray_map a (fun x => x+1)) (fun x => x*2) "
        "else NDArray_reduce_axis a dim (fun x => fun y => x+y) 1) (fun x => fun y => x+y) 0",
        [two, LLVMInt, LLVMBool],
        two,
    )
    from aeon.llvm.array_plan import Branch

    assert len(plan.steps) == 2 and isinstance(plan.steps[0], Branch)
    assert len(plan.steps[0].yes) == len(plan.steps[0].no) == 1
    a = NDArray(ManagedArray([1, 2, 3, 4, 5, 6]), (2, 3))
    before, version = calls, a._storage.version
    assert run(a, 99, True) is a and calls == before + 2
    assert list(a.data) == [4, 10, 18, 28, 40, 54] and a._storage.version - version == 2
    a = NDArray(ManagedArray([1, 2, 3, 4, 5, 6]), (2, 3))
    before = calls
    try:
        run(a, 99, False)
    except IndexError:
        assert calls == before and list(a.data) == [1, 2, 3, 4, 5, 6]
    else:
        raise AssertionError("Invalid selected branch axis accepted")
    before = calls
    result = run(a, 1, False)
    assert result is not a and result.shape == (2, 1) and list(result.data) == [7, 23]
    assert calls == before + 2 and list(a.data) == [1, 2, 3, 4, 5, 6]
    run, _, plan = compile_plan(
        backend,
        "fun a => fun choose => if choose > 0 then (if true then NDArray_map a (fun x => x+10) else a) else a",
        [one, LLVMInt],
        one,
    )
    a = NDArray(ManagedArray([2] * 3), (3,))
    before = calls
    assert run(a, 0) is a and calls == before + 1 and list(a.data) == [2] * 3
    before = calls
    assert run(a, 1) is a and calls == before + 2 and list(a.data) == [12] * 3
    run, _, plan = compile_plan(
        backend,
        "fun a => fun choose => if choose then NDArray_map a (fun x => x+10) else a",
        [one, LLVMBool],
        one,
    )
    a = NDArray(ManagedArray([2] * 3), (3,))
    before = calls
    assert run(a, False) is a and calls == before and list(a.data) == [2] * 3
    assert run(a, True) is a and calls == before + 1 and list(a.data) == [12] * 3
    # Exact selected helper is substituted before fusion and branching.
    helper = backend.lowerer.lower(
        parse_term("fun a => fun bias => NDArray_map a (fun x => x+bias)"),
        expected_type=LLVMFunctionType([one, LLVMInt], one),
    )
    helper.name = Name("helper", 0)
    run, _, plan = compile_plan(backend, "fun a => helper a 3", [one], one, [helper])
    assert len(plan.steps) == 1
    a = NDArray(ManagedArray([2] * 4), (4,))
    before, version = calls, a._storage.version
    assert run(a) is a and list(a.data) == [5] * 4
    assert calls == before + 1 and a._storage.version - version == 1
    run, _, plan = compile_plan(
        backend,
        "fun a => fun choose => NDArray_scan (if choose then "
        "NDArray_map (helper a 3) (fun x => x*2) else a) (fun x => fun y => x+y) 0",
        [one, LLVMBool],
        one,
        [helper],
    )
    assert len(plan.steps) == 2 and isinstance(plan.steps[0], Branch)
    assert len(plan.steps[0].yes) == 1 and not plan.steps[0].no
    for choose, expected, launches in [(True, [8, 18, 30, 44], 2), (False, [1, 3, 6, 10], 1)]:
        a = NDArray(ManagedArray([1, 2, 3, 4]), (4,))
        before, version = calls, a._storage.version
        assert run(a, choose) is a and list(a.data) == expected
        assert calls == before + launches and a._storage.version - version == launches
    # Substitution of computed scalar actuals takes place at their
    # use sites, not via a narrowing ordinary helper argument.
    helper = backend.lowerer.lower(
        parse_term("fun a => fun bias => NDArray_map a (fun x => x+bias/2)"),
        expected_type=LLVMFunctionType([one, LLVMInt], one),
    )
    helper.name = Name("helper", 0)
    run, _, plan = compile_plan(backend, "fun a => fun bias => helper a (bias+1)", [one, LLVMInt], one, [helper])
    assert len(plan.steps) == 1
    a = NDArray(ManagedArray([1, 2, 3, 4]), (4,))
    before, version = calls, a._storage.version
    assert run(a, 2147483647) is a
    assert list(a.data) == [1073741825, 1073741826, 1073741827, 1073741828]
    assert calls == before + 1 and a._storage.version - version == 1
    helper = backend.lowerer.lower(
        parse_term("fun a => fun bias => NDArray_scan a (fun x => fun y => x+y) bias"),
        expected_type=LLVMFunctionType([one, LLVMInt], one),
    )
    helper.name = Name("helper", 0)
    run, _, plan = compile_plan(backend, "fun a => fun bias => helper a (bias+1)", [one, LLVMInt], one, [helper])
    assert len(plan.steps) == 2  # scalar seed, scan
    a = NDArray(ManagedArray([1, 2, 3, 4]), (4,))
    before, version = calls, a._storage.version
    assert run(a, 4) is a and list(a.data) == [6, 8, 11, 15]
    assert calls == before + 2 and a._storage.version - version == 1
    helper = backend.lowerer.lower(
        parse_term("fun a => fun dim => NDArray_reduce_axis a dim (fun x => fun y => x+y) 1"),
        expected_type=LLVMFunctionType([two, LLVMInt], two),
    )
    helper.name = Name("helper", 0)
    run, _, plan = compile_plan(backend, "fun a => fun dim => helper a (dim+1)", [two, LLVMInt], two, [helper])
    assert len(plan.steps) == 2  # scalar axis, then reduction
    a = NDArray(ManagedArray([1, 2, 3, 4, 5, 6]), (2, 3))
    before, version = calls, a._storage.version
    try:
        run(a, 1)
    except IndexError:
        assert calls == before + 1 and list(a.data) == [1, 2, 3, 4, 5, 6]
        assert a._storage.version == version
    else:
        raise AssertionError("Invalid computed helper axis accepted")
    before = calls
    result = run(a, 0)
    assert result is not a and result.shape == (2, 1) and list(result.data) == [7, 16]
    assert calls == before + 2 and a._storage.version == version
    # Typed function-valued local Rec eliminates the LLVMFunction
    # value before array planning; its capture stays in the callback.
    local = (
        "let helper : (arr:(NDArray (Int) (Rank1))) -> (NDArray (Int) (Rank1)) = "
        "fun arr => NDArray_map arr (fun x => x+bias) in "
    )
    run, _, plan = compile_plan(
        backend,
        "fun a => fun bias => " + local + "NDArray_map (helper a) (fun x => x*2)",
        [one, LLVMInt],
        one,
    )
    assert len(plan.steps) == 1
    a = NDArray(ManagedArray([1, 2, 3, 4]), (4,))
    before, version = calls, a._storage.version
    assert run(a, 3) is a and list(a.data) == [8, 10, 12, 14]
    assert calls == before + 1 and a._storage.version - version == 1
    run, _, plan = compile_plan(
        backend,
        "fun a => fun bias => " + local + "let tmp = helper a in helper tmp",
        [one, LLVMInt],
        one,
    )
    assert len(plan.steps) == 1
    a = NDArray(ManagedArray([1, 2, 3, 4]), (4,))
    before, version = calls, a._storage.version
    assert run(a, 3) is a and list(a.data) == [7, 8, 9, 10]
    assert calls == before + 1 and a._storage.version - version == 1
    from aeon.llvm.core import LLVMBackendError

    try:
        compile_plan(backend, "fun a => fun bias => " + local + "helper (helper a)", [one, LLVMInt], one)
    except LLVMBackendError as e:
        assert "Recursive array pipelines" in str(e)
    else:
        raise AssertionError("Source nested direct same-helper call unexpectedly accepted")
    # Shared scalar lets stage computed RHS once and return the source
    # logical width before callback use. A literal/slot creates no stage.
    run, _, plan = compile_plan(
        backend,
        "fun a => fun bias => let seed = bias+1 in NDArray_map a (fun x => x+seed/2)",
        [one, LLVMInt],
        one,
    )
    assert len(plan.steps) == 2
    a = NDArray(ManagedArray([1, 2, 3, 4]), (4,))
    before, version = calls, a._storage.version
    assert run(a, 2147483647) is a
    assert list(a.data) == [-1073741823, -1073741822, -1073741821, -1073741820]
    assert calls == before + 2 and a._storage.version - version == 1
    for body, launches in [
        ("let seed = bias+1 in if gate then NDArray_map a (fun x => x+seed) else a", 1),
        ("if gate then let seed = bias+1 in NDArray_map a (fun x => x+seed) else a", 0),
    ]:
        run, _, _ = compile_plan(backend, "fun a => fun bias => fun gate => " + body, [one, LLVMInt, LLVMBool], one)
        a = NDArray(ManagedArray([1, 2, 3, 4]), (4,))
        before, version = calls, a._storage.version
        assert run(a, 7, False) is a and list(a.data) == [1, 2, 3, 4]
        assert calls == before + launches and a._storage.version == version
    run, _, plan = compile_plan(
        backend,
        "fun a => fun dim => let seed = dim+1 in NDArray_reduce_axis "
        "(NDArray_map a (fun x => x+3)) seed (fun x => fun y => x+y) 1",
        [two, LLVMInt],
        two,
    )
    assert len(plan.steps) == 3
    a = NDArray(ManagedArray([1, 2, 3, 4, 5, 6]), (2, 3))
    before, version = calls, a._storage.version
    try:
        run(a, 1)
    except IndexError:
        assert calls == before + 2 and list(a.data) == [4, 5, 6, 7, 8, 9]
        assert a._storage.version - version == 1
    else:
        raise AssertionError("Invalid shared scalar axis accepted")
    # Scalar-result host plans borrow a retained owner and consume it
    # through a real (void) discard launch. The actual CPU discard is
    # a no-op on the descriptor, not interpreter deallocation.
    from aeon.llvm.llvm_ast import LLVMVoid

    run, _, plan = compile_plan(
        backend,
        "fun a => fun bias => let b = NDArray_map a (fun x => x+bias) in "
        "let n = NDArray_reduce b (fun acc => fun x => acc+x) 0 in "
        "let ignored = NDArray_discard b in n",
        [one, LLVMInt],
        LLVMInt,
    )
    assert len(plan.steps) == 3
    a = NDArray(ManagedArray([1, 2, 3, 4]), (4,))
    host = a._storage.host
    before, version = calls, a._storage.version
    assert run(a, 7) == 38 and list(a.data) == [8, 9, 10, 11]
    assert a._storage.host is host and a._storage.version - version == 1 and calls == before + 3

    run, _, plan = compile_plan(
        backend,
        "fun a => let b = NDArray_filter (NDArray_map a (fun x => x+3)) (fun x => x>5) in "
        "let n = NDArray_reduce b (fun acc => fun x => acc+x) 0 in "
        "let ignored = NDArray_discard b in n",
        [one],
        LLVMInt,
    )
    assert len(plan.steps) == 4
    a = NDArray(ManagedArray([1, 2, 3, 4]), (4,))
    host = a._storage.host
    before, version = calls, a._storage.version
    assert run(a) == 13 and list(a.data) == [6, 7] and a.shape == (2,)
    assert a._storage.host is host and a._storage.version - version == 3 and calls == before + 4

    for result, body, expected in [
        (LLVMVoid, "NDArray_discard (NDArray_map a (fun x => x+3))", None),
        (LLVMInt, "let ignored = NDArray_discard (NDArray_map a (fun x => x+3)) in 42", 42),
    ]:
        run, _, plan = compile_plan(backend, "fun a => " + body, [one], result)
        assert len(plan.steps) == 2
        a = NDArray(ManagedArray([1, 2, 3, 4]), (4,))
        before, version = calls, a._storage.version
        assert run(a) == expected and list(a.data) == [4, 5, 6, 7]
        assert a._storage.version - version == 1 and calls == before + 2

    run, _, plan = compile_plan(
        backend,
        "fun a => fun dim => NDArray_reduce (NDArray_reduce_axis "
        "(NDArray_map a (fun x => x+3)) (dim+1) (fun x => fun y => x+y) 0) "
        "(fun acc => fun x => acc+x) 0",
        [two, LLVMInt],
        LLVMInt,
    )
    assert len(plan.steps) == 4
    a = NDArray(ManagedArray([1, 2, 3, 4, 5, 6]), (2, 3))
    before, version = calls, a._storage.version
    try:
        run(a, 1)
    except IndexError:
        assert calls == before + 2 and list(a.data) == [4, 5, 6, 7, 8, 9]
        assert a._storage.version - version == 1
    else:
        raise AssertionError("Invalid nested reduction axis accepted")

    # Nested scalar LLVMCall arguments are lowered left-to-right. The
    # pure computed sibling keeps one machine stage, with its own width.
    reduction = "(NDArray_reduce (NDArray_map a (fun x => x+3)) (fun acc => fun x => acc+x) 0)"
    for body, offset, expected, launches in [
        (f"(bias+1)/2 + {reduction}", 2147483647, 1073741846, 4),
        (f"if {reduction}>bias then 2147483648 else 7", 7, 2147483648, 3),
        (f"if {reduction}>bias then 2147483648 else 7", 99, 7, 3),
        (f"(if {reduction}>bias then bias+1 else bias-1)*2", 7, 16, 5),
        (f"(if {reduction}>bias then bias+1 else bias-1)*2", 99, 196, 5),
    ]:
        run, _, _ = compile_plan(backend, "fun a => fun bias => " + body, [one, LLVMInt], LLVMInt)
        a = NDArray(ManagedArray([1, 2, 3, 4]), (4,))
        before, version = calls, a._storage.version
        assert run(a, offset) == expected
        assert calls == before + launches and list(a.data) == [4, 5, 6, 7]
        assert a._storage.version - version == 1

    # Lower both immediate operands in source order. A failure in the
    # right operand must not undo the already-published left map.
    left = "(NDArray_reduce (NDArray_map a (fun x => x+3)) (fun acc => fun x => acc+x) 0)"
    right = "(NDArray_reduce (NDArray_reduce_axis b dim (fun acc => fun x => acc+x) 0) (fun acc => fun x => acc+x) 0)"
    for body, launches, cells in [(f"{left}+{right}", 2, [4, 5, 6, 7]), (f"{right}+{left}", 0, [1, 2, 3, 4])]:
        run, _, _ = compile_plan(backend, "fun a => fun b => fun dim => " + body, [one, one, LLVMInt], LLVMInt)
        a = NDArray(ManagedArray([1, 2, 3, 4]), (4,))
        b = NDArray(ManagedArray([5, 6]), (2,))
        before = calls
        try:
            run(a, b, 1)
        except IndexError:
            assert calls == before + launches and list(a.data) == cells and list(b.data) == [5, 6]
        else:
            raise AssertionError("Invalid nested operand axis accepted")

    # Concrete anonymous function annotations and scalar/Unit results
    # are lowered by the reference planner, not by an interpreter.
    one_type = "(NDArray (Int) (Rank1))"
    mapper = "NDArray_map arr (fun x => x+bias)"
    folded = f"NDArray_reduce ({mapper}) (fun acc => fun x => acc+x) 0"
    for body, result_ty, expected, launches in [
        (f"NDArray_map ((fun arr => {mapper} : (arr:{one_type}) -> {one_type}) a) (fun x => x*2)", one, None, 1),
        (f"(fun arr => {folded} : (arr:{one_type}) -> Int) a", LLVMInt, 38, 2),
        (f"let helper : (arr:{one_type}) -> Int = fun arr => {folded} in helper a + bias", LLVMInt, 45, 3),
        (
            f"let helper : (arr:{one_type}) -> Unit = fun arr => NDArray_discard ({mapper}) in helper a",
            LLVMVoid,
            None,
            2,
        ),
    ]:
        run, _, _ = compile_plan(backend, "fun a => fun bias => " + body, [one, LLVMInt], result_ty)
        a = NDArray(ManagedArray([1, 2, 3, 4]), (4,))
        before, version = calls, a._storage.version
        actual = run(a, 7)
        if result_ty == one:
            assert actual is a and list(a.data) == [16, 18, 20, 22]
        else:
            assert actual == expected and list(a.data) == [8, 9, 10, 11]
        assert calls == before + launches and a._storage.version - version == 1

    backend.executor.execute = execute
    # Inclusive and exclusive scans each reuse the original owner.
    for exclusive in (False, True):
        op = "scan_exclusive" if exclusive else "scan"
        run, _, plan = compile_plan(
            backend, f"fun seed => fun a => NDArray_{op} a (fun x => fun y => x-y) seed", [LLVMInt, two], two
        )
        assert len(plan.steps) == 1
        for shape, values in [((2, 3), [1, 2, 3, 4, 5, 6]), ((5, 0), [])]:
            host = ManagedArray(values.copy())
            a = NDArray(host, shape)
            version = a._storage.version
            expected, acc = [], 100
            for value in values:
                before = acc
                acc -= value
                expected.append(before if exclusive else acc)
            result = run(100, a)
            assert result is a and a._storage.host is host
            assert list(host) == expected
            assert a._storage.version - version == int(bool(values))
    # Axis reduction always allocates a fresh owner, even axis length 1.
    run, _, plan = compile_plan(
        backend,
        "fun seed => fun axis => fun a => NDArray_reduce_axis a axis (fun x => fun y => x-y) seed",
        [LLVMInt, LLVMInt, two],
        two,
    )
    assert len(plan.steps) == 1
    for shape, values in [((2, 3), [1, 2, 3, 4, 5, 6]), ((0, 3), []), ((3, 0), []), ((1, 3), [1, 2, 3])]:
        a = NDArray(ManagedArray(values.copy()), shape)
        for axis in (0, 1):
            expected = NDArray(values.copy(), shape).reduce_axis(axis, lambda x: lambda y: x - y, 100)
            result = run(100, axis, a)
            assert result is not a and isinstance(result._storage.host, ManagedArray)
            assert result.shape == expected.shape and list(result.data) == list(expected.data)
            assert list(a.data) == values
        for invalid in (-1, 2, 2**32, False, 0.0):
            try:
                run(100, invalid, a)
            except IndexError:
                pass
            else:
                raise AssertionError("Invalid host axis accepted")
    assert backend.executor._engine is not None


def reference_ordinary_call_witness():
    """Unplanned direct reduction uses a true nested machine call ABI."""
    import llvmlite.binding as llvm
    from aeon.bindings.ndarray import NDArray, ManagedArray
    from aeon.core.parser import parse_term
    from aeon.llvm.array_plan import build_plans
    from aeon.llvm.cpu.converter import CPULLVMIRGenerator
    from aeon.llvm.cpu.executor import CPULLVMExecutionEngine
    from aeon.llvm.cpu.lowerer import CPULLVMLowerer
    from aeon.llvm.llvm_ast import LLVMInt, LLVMNDArrayType, LLVMFunctionType
    from aeon.utils.name import Name

    one = LLVMNDArrayType(LLVMInt, 1)
    raw_one = "(NDArray (Int) (Rank1))"
    fold = "NDArray_reduce arr (fun acc => fun x => acc+x+n/2) 0"
    for body in [
        f"(fun n => fun arr => {fold} : (n:Int) -> (arr:{raw_one}) -> Int) (bias+1) a",
        f"let helper : (n:Int) -> (arr:{raw_one}) -> Int = fun n => fun arr => {fold} in helper (bias+1) a",
    ]:
        node = CPULLVMLowerer().lower(
            parse_term("fun a => fun bias => " + body),
            expected_type=LLVMFunctionType([one, LLVMInt], LLVMInt),
        )
        node.name = Name("ordinary_witness", 0)
        definitions, plans = build_plans([node])
        assert not plans, "Source should emit the original ordinary function"
        code = CPULLVMIRGenerator().generate_ir(definitions)
        llvm.parse_assembly(code).verify()
        host = ManagedArray([1, 2, 3])
        a = NDArray(host, (3,))
        version = a._storage.version
        executor = CPULLVMExecutionEngine()
        assert executor.execute(code, "ordinary_witness", [a, 2147483647], [one, LLVMInt], LLVMInt) == 1073741830
        assert list(a.data) == [1, 2, 3] and a._storage.host is host
        assert a._storage.version == version and executor._engine is not None


def compare_batch(probe, batch):
    from loguru import logger

    logger.disable("aeon")
    proc = subprocess.run(
        [str(probe)],
        input="".join(json.dumps(q) + "\n" for q in batch),
        capture_output=True,
        encoding="utf-8",
        env={**os.environ, "PATH": "/nonexistent"},
        check=True,
        timeout=180,  # transport only; no per-program budget change
    )
    lines = proc.stdout.splitlines()
    assert len(lines) == len(batch), (len(lines), len(batch), proc.stderr)
    version = None
    for q, line in zip(batch, lines, strict=True):
        actual = json.loads(line)
        if q["request"].get("engine_details"):
            version = actual.pop("engine_version")
            assert version.startswith("19.1."), version
        expected = oracle(q)
        assert actual == expected and actual["compiled"], (Path(q["request"]["path"]).read_text(), actual, expected)
    return len(batch), version


def main():
    from loguru import logger
    from concurrent.futures import ProcessPoolExecutor
    from multiprocessing import get_context

    logger.disable("aeon")
    parser = argparse.ArgumentParser()
    parser.add_argument("--probe", required=True, type=Path)
    parser.add_argument("--jobs", type=int, default=1, choices=range(1, 5))
    parser.add_argument("--batch-size", type=int, default=64, choices=(16, 32, 64))
    args = parser.parse_args()
    requests = list(corpus())
    requests[0]["request"]["engine_details"] = True
    batches = list(itertools.batched(requests, args.batch_size))
    # No concurrent fixture reuse: every comparison keeps the native PATH
    # absent, the independent actual source oracle and the same deadlines.
    directories = [q["request"]["cwd"] for q in requests]
    count, version = 0, None

    def record(report):
        nonlocal count, version
        n, v = report
        count += n
        if v is not None:
            version = v
        print(f"Compared {count} of {len(requests)} NDArray machine calls", flush=True)

    if args.jobs == 1 or len(directories) != len(set(directories)):
        for batch in batches:
            record(compare_batch(args.probe.resolve(), batch))
    else:
        with ProcessPoolExecutor(max_workers=args.jobs, mp_context=get_context("spawn")) as workers:
            futures = [workers.submit(compare_batch, args.probe.resolve(), batch) for batch in batches]
            for future in futures:
                record(future.result())
    assert count == len(requests) and version is not None
    reference_raw_witness()
    reference_nested_rows_witness()
    reference_filter_owner_witness()
    reference_elementwise_owner_witness()
    reference_ordinary_call_witness()
    print(
        f"Native LLVM NDArray CPU: {len(requests)} actual checked-source machine comparisons, zero mismatches; LLVM {version}"
    )
    print(
        "Separate reference raw descriptor ordering, scalar reshape, nested rows, filter, fusion, multi-stage, prefix and axis destination-plan owner/version witnesses; native counterparts exercised in Rust tests."
    )


if __name__ == "__main__":
    main()
