"""PATH-absent synthesis typeclass universe/matching/evidence differential."""

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import subprocess

from loguru import logger

import synthesis_typeclasses_differential as fixture


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--probe", required=True, type=Path)
    args = parser.parse_args()
    logger.disable("aeon")
    requests = list(fixture.corpus())
    proc = subprocess.run(
        [str(args.probe.resolve())],
        input="".join(json.dumps(q) + "\n" for q in requests),
        capture_output=True,
        encoding="utf-8",
        env={**os.environ, "PATH": "/nonexistent"},
        timeout=180,
        check=True,
    )
    lines = proc.stdout.splitlines()
    assert len(lines) == len(requests)
    counts = Counter()
    for q, line in zip(requests, lines, strict=True):
        expected = fixture.oracle(q)
        actual = json.loads(line)
        assert actual == expected, (q, actual, expected)
        counts[q["request"]["kind"]] += 1
        if q["request"]["kind"] == "synthesis_scope":
            counts["scope_entries"] += len(actual["prepared"])
            counts["original_scope_entries"] += len(actual["original"])
        counts["aliases"] += len(actual.get("definitions", []))
        counts["expansions"] += len(actual.get("expanded", []))
        counts["simplified"] += len(actual.get("simplified", []))
        for term in actual.get("terms", []):
            counts["resolved" if term is not None else "unresolved"] += 1
    assert (
        counts["resolved"]
        and counts["unresolved"]
        and counts["aliases"]
        and counts["expansions"]
        and counts["simplified"]
    )
    print(f"Native synthesis typeclasses: {len(requests)} requests, {dict(counts)}; zero mismatches")


if __name__ == "__main__":
    main()
