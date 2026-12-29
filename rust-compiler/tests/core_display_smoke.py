"""Native metadata/display seam with actual source comparisons.

The probe is a standalone native process without Python on PATH. The source
oracle separately exercises actual source helpers and actual source compiler
file entrypoints, including core metadata after errors. No native request
delegates to Python.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess

from compilation_differential import core_metadata_corpus, compile_output_corpus, oracle as compile_oracle
from decorator_differential import core_corpus, oracle as decorator_oracle
from vc_display_differential import corpus as display_corpus, oracle as display_oracle


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--probe", required=True, type=Path)
    args = parser.parse_args()
    groups = [
        (list(core_corpus()), decorator_oracle),
        (list(core_metadata_corpus()), compile_oracle),
        (list(display_corpus()), display_oracle),
        (list(compile_output_corpus()), compile_oracle),
    ]
    count = 0
    for requests, oracle in groups:
        proc = subprocess.run(
            [str(args.probe.resolve())],
            input="".join(json.dumps(q) + "\n" for q in requests),
            capture_output=True,
            encoding="utf-8",
            env={**os.environ, "PATH": "/nonexistent"},
            check=True,
            timeout=240,
        )
        lines = proc.stdout.rstrip("\n").split("\n")
        assert len(requests) == len(lines)
        for q, line in zip(requests, lines, strict=True):
            actual = json.loads(line)
            expected = oracle(q)
            assert actual == expected, (q, actual, expected)
            count += 1
    print(f"Native core metadata/display smoke: {count} independent comparisons, zero mismatches")


if __name__ == "__main__":
    main()
