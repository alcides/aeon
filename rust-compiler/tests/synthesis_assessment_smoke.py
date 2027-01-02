"""PATH-absent actual source constructor, assessment, size and search differential."""

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import subprocess
from loguru import logger
import synthesis_assessment_differential as fixture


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
    counts, events = Counter(), Counter()
    for q, line in zip(requests, lines, strict=True):
        native = json.loads(line)
        observed, expected = fixture.compare(q, native)
        assert observed == expected, (q, observed, expected)
        kind = q["request"]["kind"]
        if kind == "full_eager" and q["request"].get("random"):
            kind = "full_random_lazy" if q["request"].get("lazy") else "full_random_eager"
        elif kind in ("full_eager", "source_full_eager") and q["request"].get("lazy"):
            if not q["request"].get("random"):
                kind = kind.replace("eager", "lazy_enumerative")
        counts[kind] += 1
        if "full" in native:
            report = native["full"]["report"]
            counts["guided_pops"] += native["full"]["stats"]["guided_pops"]
            counts["suspended"] += native["full"]["stats"]["suspended"]
            counts["random_attempts"] += native["full"]["stats"]["random_attempts"]
            counts["full_search_" + native["full"]["end"]] += 1
        elif "report" in native:
            report = native["report"]
        else:
            report = {}
        if kind in ("source_joint", "source_joint_random", "source_single_search"):
            events.update("joint_invalid" if e["score_bits"] is None else "joint_valid" for e in report["events"])
        else:
            events.update(e["status"] for e in report.get("events", []))
    assert counts["guided_pops"] > 0
    assert counts["random_attempts"] > 0
    print(
        f"Native synthesis assessment/search: {len(requests)} requests, {dict(counts)}, {dict(events)}; zero mismatches"
    )


if __name__ == "__main__":
    main()
