"""Run both actual LLVM CPU backends for ordinary Array staging and loops."""

import argparse
import json
import os
from pathlib import Path
import subprocess

from llvm_arrays_differential import corpus
from llvm_cpu_differential import oracle, request


def main():
    from loguru import logger

    logger.disable("aeon")
    parser = argparse.ArgumentParser()
    parser.add_argument("--probe", required=True, type=Path)
    args = parser.parse_args()
    requests = list(corpus())
    requests[0]["request"]["engine_details"] = True
    # Characterize the upstream Copy-evidence lowering gap separately:
    # the native backend can erase this static evidence and actually load
    # an element, whereas this frozen source compilation fails. Do not
    # include this case in the zero-mismatch parity denominator.
    get_case = request(
        "open Array\n@llvm\ndef read(borrow arr:(Array Int))(i:{n:Int|n>=0 && n<Array.size arr}):"
        "Int:=Array.get arr i; def main(u:Int):Int:=let 1 a:=#[1,2,3] in "
        "let t:=read a 2 in let _:=Array.dispose a in t;"
    )
    all_requests = [*requests, get_case]
    proc = subprocess.run(
        [str(args.probe.resolve())],
        input="".join(json.dumps(q) + "\n" for q in all_requests),
        capture_output=True,
        encoding="utf-8",
        env={**os.environ, "PATH": "/nonexistent"},
        check=True,
        timeout=600,
    )
    lines = proc.stdout.splitlines()
    assert len(lines) == len(all_requests), (len(lines), len(all_requests), proc.stderr)
    for q, line in zip(requests, lines[:-1], strict=True):
        actual = json.loads(line)
        if q["request"].get("engine_details"):
            version = actual.pop("engine_version")
            assert version.startswith("19.1."), version
        expected = oracle(q)
        assert actual == expected, (Path(q["request"]["path"]).read_text(), actual, expected)
    get_result = json.loads(lines[-1])
    assert get_result == {
        "accepted": True,
        "compiled": True,
        "calls": 1,
        "result": {"value": {"tag": "int", "value": "3"}},
        "output": "",
    }, get_result
    try:
        oracle(get_case)
    except Exception as exc:
        assert type(exc).__name__ == "LLVMIRGenerationError" and "Array_get" in str(exc), exc
    else:
        raise AssertionError("Reference Array.get lowering changed; update the explicit parity contract.")
    characterize_source_storage()
    # The branch controls above compare the full source ArrayPlan:
    # actual selected filter stage when true, zero machine calls when
    # false. Count these separately from actual machine successes.
    machine_count = sum(1 for line in lines[:-1] if json.loads(line)["compiled"])
    assert machine_count == len(requests) - 2
    print(
        f"Native LLVM Array CPU: {len(requests)} checked source comparisons ({machine_count} actual machine, 2 host-only branch controls), zero mismatches; LLVM {version}"
    )
    print(
        "Separate controls: native get versus known source generation failure; reference ordinary-list copy vs ManagedArray write-back/identity/version and snapshot isolation; fresh map/zip storage; direct-filter ownership, raw prefix/length and nested fresh storage; conditional host-plan ownership"
    )


def characterize_source_storage():
    from aeon.facade.driver import AeonConfig, AeonDriver
    from aeon.synthesis.uis.api import SilentSynthesisUI
    from aeon.bindings.ndarray import ManagedArray, from_array

    driver = AeonDriver(AeonConfig("none", SilentSynthesisUI(), 0, no_main=True))
    assert not driver.parse(
        aeon_code=(
            "open Array\n@llvm\ndef change(1 arr:{r:(Array Int)|size r>1}):"
            "{r:(Array Int)|size r=size arr}:=Array.set arr 1 42; def main(u:Int):Int:=0;"
        )
    )
    pipeline = driver.evaluation_ctx.pipeline
    name = next(n for n in pipeline.function_targets if n.name == "change")
    plain = [1, 2, 3]
    copied = pipeline.invoke(name, [plain])
    assert plain == [1, 2, 3] and copied == [1, 42, 3] and copied is not plain
    managed = ManagedArray([1, 2, 3])
    updated = pipeline.invoke(name, [managed])
    assert updated is managed and list(managed) == [1, 42, 3]
    assert managed._storage.version == 1
    assert pipeline.invoke(name, [managed]) is managed
    assert managed._storage.version == 1
    assert pipeline.backends["cpu"].executor._engine is not None

    driver = AeonDriver(AeonConfig("none", SilentSynthesisUI(), 0, no_main=True))
    assert not driver.parse(
        aeon_code=(
            "open Array\nopen ArrayKernels\n@llvm\ndef add(a:Int)(b:Int):Int:=a+b; "
            "@llvm\ndef write_scalar(1 arr:(Array Int))(n:{k:Int|k=size arr && k>0}):Int:="
            "reduce_n_int add 0 (Array.set arr 0 99) n; def main(u:Int):Int:=0;"
        )
    )
    pipeline = driver.evaluation_ctx.pipeline
    name = next(n for n in pipeline.function_targets if n.name == "write_scalar")
    managed = ManagedArray([1, 2, 3])
    assert pipeline.invoke(name, [managed, 3]) == 104
    assert managed == [99, 2, 3] and managed._storage.version == 1
    view_host = ManagedArray([1, 2, 3])
    view = from_array(view_host).snapshot()
    assert pipeline.invoke(name, [view, 3]) == 104
    assert list(view_host) == [1, 2, 3] and view_host._storage.version == 0
    assert pipeline.backends["cpu"].executor._engine is not None

    # Actual allocating source kernels must return different ordinary
    # storage. In particular, do not mistake map for an in-place filter.
    driver = AeonDriver(AeonConfig("none", SilentSynthesisUI(), 0, no_main=True))
    assert not driver.parse(
        aeon_code=(
            "open Array\nopen ArrayKernels\n@llvm\ndef inc(x:Int):Int:=x+1; "
            "@llvm\ndef sub(x:Int)(y:Int):Int:=x-y; "
            "@llvm\ndef mapped(1 arr:(Array Int))(n:{k:Int|k=Array.size arr}):"
            "{r:(Array Int)|size r=n}:=map_n_int inc arr n; "
            "@llvm\ndef zipped(1 xs:(Array Int))(1 ys:{r:(Array Int)|size r=size xs})(n:{k:Int|k=size xs}):"
            "{r:(Array Int)|size r=n}:=zipWith_n_int sub xs ys n; "
            "def main(u:Int):Int:=0;"
        )
    )
    pipeline = driver.evaluation_ctx.pipeline
    mapped_name = next(n for n in pipeline.function_targets if n.name == "mapped")
    zipped_name = next(n for n in pipeline.function_targets if n.name == "zipped")
    xs, ys = [1, 2, 3], [10, 20, 30]
    mapped = pipeline.invoke(mapped_name, [xs, 3])
    zipped = pipeline.invoke(zipped_name, [xs, ys, 3])
    assert mapped == [2, 3, 4] and mapped is not xs
    assert zipped == [-9, -18, -27] and zipped is not xs and zipped is not ys
    assert xs == [1, 2, 3] and ys == [10, 20, 30]
    assert pipeline.backends["cpu"].executor._engine is not None

    # Source direct selected filter differs from map and from nested
    # machine calls. Verify ownership and exact original host count.
    driver = AeonDriver(AeonConfig("none", SilentSynthesisUI(), 0, no_main=True))
    assert not driver.parse(
        aeon_code=(
            "open Array\nopen ArrayKernels\n@llvm\ndef pos(x:Int):Bool:=x>0; "
            "@llvm\ndef posf(x:Float):Bool:=x > 0.0; "
            "@llvm\ndef filtered(1 arr:(Array Int))(n:{k:Int|k=size arr}):(Array Int):=filter_n_int pos arr n; "
            "@llvm\ndef filteredf(1 arr:(Array Float))(n:{k:Int|k=size arr}):(Array Float):=filter_n_float posf arr n; "
            "@llvm\ndef nested(1 arr:(Array Int))(n:{k:Int|k=size arr})(extent:Int):(Array Int):=filtered arr n; "
            "@llvm\ndef chosen(1 arr:(Array Int))(n:{k:Int|k=size arr})(extent:Int)(b:Bool):"
            "(Array Int):=if b then filter_n_int pos arr n else arr; "
            "def main(u:Int):Int:=0;"
        )
    )
    pipeline = driver.evaluation_ctx.pipeline
    selected = next(n for n in pipeline.function_targets if n.name == "filtered")
    selected_f = next(n for n in pipeline.function_targets if n.name == "filteredf")
    nested = next(n for n in pipeline.function_targets if n.name == "nested")
    managed = ManagedArray([5, -2, 3, 7])
    assert pipeline.invoke(selected, [managed, 3]) is managed
    assert managed == [5, 3] and managed._storage.version == 2
    assert pipeline.invoke(selected, [managed, 2]) is managed
    assert managed._storage.version == 3
    for data, n, expected in [
        ([5, -2, 3, 7], 3, [5, 3]),
        ([1, 2], 2, [1, 2]),
        ([-1, -2], 2, []),
        ([], 0, []),
    ]:
        result = pipeline.invoke(selected, [data, n])
        assert result is data and data == expected
    for invalid in [-1, 5, True, 4294967296]:
        data = [5, -2, 3, 7]
        try:
            pipeline.invoke(selected, [data, invalid])
        except ValueError as exc:
            assert "Filter length must be a non-negative Int within the input array" in str(exc)
            assert data == [5, -2, 3, 7]
        else:
            raise AssertionError(("source accepted invalid filter count", invalid))
    data = [-0.5, 0.5, 1.0, 3.0]
    result = pipeline.invoke(selected_f, [data, 3])
    assert result is data and data == [0.5, 1.0]
    data = [-1, 2, 3, -4]
    result = pipeline.invoke(nested, [data, 4, 2])
    assert result == [2, 3] and result is not data and data == [-1, 2, 3, -4]
    # The source ArrayPlan branch selects a direct owning filter stage
    # or returns the same existing owner, with no machine call for the
    # untouched arm. The unrelated last Int is not the selected length.
    chosen = next(n for n in pipeline.function_targets if n.name == "chosen")
    executor = pipeline.backends["cpu"].executor
    actual = executor.execute
    calls = 0

    def counted(*args, **kwargs):
        nonlocal calls
        calls += 1
        return actual(*args, **kwargs)

    executor.execute = counted
    data = [-1, 2, 3, -4]
    result = pipeline.invoke(chosen, [data, 4, 1, False])
    assert result is data and data == [-1, 2, 3, -4] and calls == 0
    result = pipeline.invoke(chosen, [data, 4, 1, True])
    assert result is data and data == [2, 3] and calls == 1
    assert pipeline.backends["cpu"].executor._engine is not None


if __name__ == "__main__":
    main()
