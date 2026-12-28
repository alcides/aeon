"""Run connected source programs with no Python executable on the native PATH.

The fixture builder is development-only; the executed compiler seam is the
statically linked native process. The differential suite separately invokes
the independent Python compiler on these same sources.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess

from smt_prepare_differential import connected_horn_corpus


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--probe", required=True, type=Path)
    args = parser.parse_args()
    cases = list(connected_horn_corpus())
    result = subprocess.run(
        [str(args.probe.resolve())],
        input="".join(json.dumps(r) + "\n" for r in cases),
        capture_output=True,
        encoding="utf-8",
        env={**os.environ, "PATH": "/nonexistent"},
        check=True,
        timeout=120,
    )
    statuses = [json.loads(line)["result"] for line in result.stdout.splitlines()]
    expected = [
        {"stage": "native_horn", "status": status}
        for status in ("valid", "invalid", "valid", "valid", "invalid", "valid", "invalid")
    ]
    assert statuses == expected, statuses
    print("Native Horn smoke: 7 connected programs, 4 valid, 3 invalid")


if __name__ == "__main__":
    main()
