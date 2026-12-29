"""Independent actual LLVM CPU parity, native process has no Python on PATH."""

import argparse
import json
import os
from pathlib import Path
import subprocess

from llvm_cpu_differential import corpus, oracle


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
        timeout=240,
    )
    lines = proc.stdout.splitlines()
    assert len(lines) == len(requests)
    version = None
    for q, line in zip(requests, lines, strict=True):
        actual = json.loads(line)
        if q["request"].get("engine_details"):
            version = actual.pop("engine_version")
            assert version.startswith("19.1."), version
        expected = oracle(q)
        assert actual == expected, (Path(q["request"]["path"]).read_text(), actual, expected)
    import llvmlite.binding as llvm

    print(
        f"Native LLVM CPU: {len(requests)} actual checked source comparisons, zero mismatches; machine-code LLVM {version} vs reference LLVM {llvm.llvm_version_info}"
    )


if __name__ == "__main__":
    main()
