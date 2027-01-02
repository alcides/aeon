"""Actual source runtime specification comparison with no Python in native PATH."""

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import subprocess

from loguru import logger

import synthesis_runtime_differential as fixture


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--probe", required=True, type=Path)
    args = parser.parse_args()
    logger.disable("aeon")
    direct = list(fixture.corpus())
    search = list(fixture.search_corpus())
    requests = direct + search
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
    statuses, search_statuses, property_statuses = Counter(), Counter(), Counter()
    property_cases = 0
    for q, line in zip(requests, lines, strict=True):
        native = json.loads(line)
        if q.get("runtime_search"):
            actual, expected = fixture.compare_search(q, native)
            search_statuses.update(c["status"] for c in actual.get("runtime", []))
            candidates = actual.get("runtime", [])
        else:
            actual, expected = fixture.compare(q, native)
            statuses[actual.get("status", "construction_rejected")] += 1
            candidates = [actual]
        for candidate in candidates:
            if "property_runtime" not in candidate:
                continue
            props = candidate["property_runtime"]
            property_statuses[props["status"]] += 1
            property_cases += sum(len(c["trials"]) for c in props["properties"])
        assert actual == expected, (q, actual, expected, native)
    assert statuses["rejected"] and statuses["passed"] and statuses["error"] and statuses["skipped"]
    assert search_statuses["rejected"] and search_statuses["passed"] and search_statuses["error"]
    from property_sampling_differential import MODEL_CHOICES

    print(f"Nonunique solver-choice evidence: {dict(MODEL_CHOICES)}")
    print(f"Native sampled property runtime: {property_cases} actual trials, {dict(property_statuses)}")
    print(f"Native scalar runtime specifications: {len(direct)} actual source candidate checks, {dict(statuses)}")
    print(
        f"Native solver-selected runtime checks: {len(search)} search queries, {sum(search_statuses.values())} candidates, {dict(search_statuses)}; zero mismatches"
    )


if __name__ == "__main__":
    main()
