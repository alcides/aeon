"""Actual source lazy walk differentials without Python in the native PATH."""

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import subprocess
from loguru import logger

import search_walk_differential as fixture


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--probe", required=True, type=Path)
    args = parser.parse_args()
    logger.disable("aeon")
    requests = (
        list(fixture.corpus())
        + list(fixture.eager_corpus())
        + list(fixture.stream_corpus())
        + list(fixture.joint_stream_corpus())
    )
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
    counts, families, named_terms = Counter(), Counter(), Counter()
    for q, line in zip(requests, lines, strict=True):
        actual = json.loads(line)
        observed, expected = fixture.compare(q, actual)
        assert observed == expected, (q, observed, expected)
        kind = q["request"]["kind"]
        if kind == "search_candidate_stream":
            if "one_step" in actual:
                counts["public_one_step_" + actual["one_step"]["status"]] += 1
                continue
            counts[q["request"]["mode"] + "_streams"] += 1
            terms = sum(term is not None for term in actual["terms"])
            counts["candidate_stream_terms"] += terms
            if q["request"]["mode"].startswith(("backward", "forward")):
                named_terms[q["request"]["mode"]] += terms
            counts["candidate_stream_failed_walks"] += sum(term is None for term in actual["terms"])
            counts["stream_stopped"] += actual["stopped"]
            continue
        if kind == "search_source_one_step":
            counts["linked_one_step_" + actual["site"]["outcome"]["status"]] += 1
            continue
        if kind == "search_source_joint_random":
            counts["joint_streams"] += 1
            counts["joint_products"] += len(actual["products"])
            counts["joint_attempts"] += actual["attempts"]
            if q.get("joint_typeclass"):
                counts["joint_typeclass_streams"] += 1
                counts["joint_typeclass_products"] += len(actual["products"])
            continue
        if "terms" in actual:
            counts["leaf_queries"] += 1
            counts["leaf_completions"] += len(actual["terms"])
            continue
        if "sites" in actual:
            counts["source_sites"] += len(actual["sites"])
            reports = [site["report"] for site in actual["sites"]]
        elif "report" in actual["walk"]:
            reports = [actual["walk"]["report"]]
        elif "reports" in actual["walk"]:
            reports = actual["walk"]["reports"]
        elif "options" in actual["walk"]:
            counts["eager_expansion_lists"] += 1
            families.update(option["family"] for option in actual["walk"]["options"])
            continue
        else:
            counts["first_expansions"] += 1
            selection = actual["walk"]["selected"]
            families[selection["family"] if selection else "no_selection"] += 1
            continue
        for report in reports:
            counts[report["outcome"]["status"]] += 1
            counts["walk_steps"] += len(report["steps"])
            families.update(step["selection"]["family"] for step in report["steps"])
    print(
        f"Native source lazy/eager walks and candidate streams: {len(requests)} comparisons, {dict(counts)}, {dict(families)}; zero mismatches"
    )
    assert all(named_terms.values()), named_terms
    print(f"Named action continuation terms: {dict(named_terms)}")
    print(f"Nonunique stream model choices: {dict(fixture.STREAM_MODELS)}")


if __name__ == "__main__":
    main()
