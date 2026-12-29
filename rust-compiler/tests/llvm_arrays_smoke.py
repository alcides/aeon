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
    print(f"Native LLVM Array CPU: {len(requests)} real checked source comparisons, zero mismatches; LLVM {version}")
    print(
        "Separate controls: native get versus known source generation failure; reference ordinary-list copy vs ManagedArray write-back/identity; fresh map/zip storage"
    )


def characterize_source_storage():
    from aeon.facade.driver import AeonConfig, AeonDriver
    from aeon.synthesis.uis.api import SilentSynthesisUI
    from aeon.bindings.ndarray import ManagedArray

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


if __name__ == "__main__":
    main()
