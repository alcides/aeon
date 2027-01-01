"""Validate the actual Contata scalar refiner with Python absent from native PATH."""

import argparse
import collections
import json
import os
from pathlib import Path
import subprocess

from contata_refinement_differential import CORE_CHOICES, compare, corpus, fact, request, trace_row
from aeon.utils.name import Name


def run(binary, requests):
    p = subprocess.run(
        [str(binary)],
        input="".join(json.dumps(r) + "\n" for r in requests),
        capture_output=True,
        encoding="utf-8",
        check=True,
        timeout=120,
        env={**os.environ, "PATH": "/nonexistent"},
    )
    rows = [json.loads(line) for line in p.stdout.splitlines()]
    assert len(rows) == len(requests), (len(rows), len(requests))
    return rows


def verify(binary):
    cases = list(corpus())
    counts = collections.Counter()
    for r, actual in zip(cases, run(binary, cases), strict=True):
        a, b = compare(r, actual)
        assert a == b, (r, a, b)
        counts[r["request"]["kind"]] += 1
    f = Name("f", 1)
    g = Name("g", 2)
    base = dict(
        spec=[fact(f, (0,), True)],
        observed=[fact(g, (0,), False)],
        symbolic=[],
        members=["g"],
        relational=[],
        timeout_ms=1000,
        detail=True,
    )
    guards = [
        (request("solve", **{**base, "timeout_ms": 0}), ("error", "timeout")),
        (request("solve", **{**base, "rlimit": 1}), ("status", "unknown")),
        (
            request("accumulate", traces=[[trace_row(f, (0,), False, 8)]]),
            ("error", "invalid"),
        ),
        (
            request("solve", **{**base, "observed": [fact(g, (0,), float("nan"))]}),
            ("error", "unsupported"),
        ),
        (
            request("solve", **{**base, "observed": [fact(f, ("bad",), False)]}),
            ("error", "unsupported"),
        ),
    ]
    for (r, (key, kind)), actual in zip(guards, run(binary, [r for r, _ in guards]), strict=True):
        v = actual.get(key)
        assert (v.get("kind") if isinstance(v, dict) else v) == kind, (r, actual)
        assert not actual.get("obligations", []), actual
        counts["native_guard"] += 1
    print(f"Native Contata: {dict(counts)}, independently checked source core choices: {CORE_CHOICES}; zero mismatches")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--probe", type=Path, required=True)
    verify(parser.parse_args().probe.resolve())
