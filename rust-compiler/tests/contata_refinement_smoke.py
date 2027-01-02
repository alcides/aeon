"""Validate the actual Contata scalar refiner with Python absent from native PATH."""

import argparse
import collections
import json
import os
from pathlib import Path
import subprocess

from contata_refinement_differential import (
    CORE_CHOICES,
    cata_search_case,
    compare,
    corpus,
    fact,
    joint_case,
    request,
    trace_row,
    space_case,
)
from aeon.utils.name import Name


def run(binary, requests):
    p = subprocess.run(
        [str(binary)],
        input="".join(json.dumps(r) + "\n" for r in requests),
        capture_output=True,
        encoding="utf-8",
        check=True,
        timeout=240,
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
        if "adapter_budget_ms" in r["request"]:
            counts["member_adapter"] += 1
            counts["actual_evaluated_rows"] += len(actual["evaluated_examples"])
            counts["actual_property_rows"] += len(actual["property_examples"])
        else:
            kind = r["request"]["kind"]
            if kind == "owner_search" and r["request"].get("public"):
                kind = "public_owner_search"
            counts[kind] += 1
            if kind == "version_space":
                counts["space_candidates"] += len(actual["bodies"])
                counts["space_recursive"] += sum(row[2] for row in actual["bodies"])
                counts["space_nested_ifs"] += sum(row[0].count("(if ") > 1 for row in actual["bodies"])
                counts["space_list_scaffold"] += sum("nil" in row[0] for row in actual["bodies"])
                counts[f"space_{actual['end']}"] += 1
            if kind == "cata_denote":
                for _, values in actual["bodies"]:
                    counts["cata_denotations"] += len(values)
                    for v in values:
                        counts[f"cata_{v['error']}" if isinstance(v, dict) else "cata_valid"] += 1
            if kind == "cata_bind":
                counts["cata_bound_stream_terms"] += len(actual["bodies"])
                counts["cata_bound_terms"] += sum(term is not None for _, term in actual["bodies"])
                counts["cata_unbound_terms"] += sum(term is None for _, term in actual["bodies"])
            if kind == "cata_bound_group":
                counts["cata_group_bound"] += actual.get("bodies") is not None
                counts["cata_group_accepted"] += actual.get("accepted") is True
                counts["cata_group_rejected"] += actual.get("accepted") is False
            if kind == "cata_search":
                counts["cata_selected_groups"] += actual.get("bodies") is not None
                counts["cata_callback_trials"] += len(actual["candidates"])
                counts["cata_emitted_bodies"] += len(actual["accepted"])
                counts["cata_search_sort_error"] += actual.get("error") == "sort_error"
            if kind == "owner_rounds" and any(rows != actual["calls"][0][2] for rows in actual["refinement_rows"]):
                counts["rounds_with_rows"] += 1
            if (
                kind in ("owner_search", "public_owner_search")
                and not actual["accepted"]
                and all(v for _, v in actual["filled"])
            ):
                counts[f"rejected_genuine_{kind}"] += 1
    assert counts["owner_rounds"] == 11 and counts["owner_search"] == 8 and counts["public_owner_search"] == 8
    assert counts["rounds_with_rows"] > 0 and counts["rejected_genuine_owner_search"] == 2
    assert counts["rejected_genuine_public_owner_search"] == 2
    assert counts["member_adapter"] == 19 and counts["actual_evaluated_rows"] > 0 and counts["actual_property_rows"] > 0
    assert counts["version_space"] == 83 and counts["space_candidates"] == 6556
    assert counts["space_recursive"] == 6111 and counts["space_nested_ifs"] == 2532
    assert counts["space_list_scaffold"] == 2247 and counts["space_exhausted"] == 81 and counts["space_prefix"] == 2
    assert counts["cata_denote"] == 24 and counts["cata_search"] == 28
    assert counts["cata_denotations"] == 18333
    assert (
        counts["cata_valid"] == 6584 and counts["cata_unsupported_shape"] == 11465 and counts["cata_sort_error"] == 284
    )
    assert counts["cata_selected_groups"] == 19 and counts["cata_callback_trials"] > counts["cata_emitted_bodies"]
    assert counts["cata_search_sort_error"] == 1
    assert counts["cata_bind"] == 16 and counts["cata_bound_group"] == 10
    assert counts["cata_bound_stream_terms"] == 1560
    assert counts["cata_bound_terms"] == 1493 and counts["cata_unbound_terms"] == 67
    assert counts["cata_group_bound"] == 7 and counts["cata_group_accepted"] == 5
    assert counts["cata_group_rejected"] == 2
    scalar = [("f", "Int", "Int")]
    cata_guards = [
        (cata_search_case(scalar, [("f", 0, 0)], timeout=0), "timeout"),
        (cata_search_case(scalar, [("f", 0, 0)], depth=5), "resource_limit"),
        (cata_search_case([("f", "List", "Int")], []), "unsupported_signature"),
        (cata_search_case([("head", "Int", "Int")], []), "invalid_members"),
        (cata_search_case(scalar + scalar, []), "invalid_members"),
        (cata_search_case(scalar, [("g", 0, 0)]), "invalid_examples"),
    ]
    for actual, (_, reason) in zip(run(binary, [r for r, _ in cata_guards]), cata_guards, strict=True):
        assert actual["error"] == reason, actual
        assert not actual.get("accepted") and not actual.get("candidates") and not actual.get("bodies"), actual
        counts["native_guard"] += 1
    guard_cases = [
        (space_case([("f", "List", "Int")], "Int", []), "unsupported_signature"),
        (space_case([], "Int", []), "invalid_members"),
        (space_case([("f", "Int", "Int")], "Int", [], depth=5), "resource_limit"),
        (space_case([("f", "Int", "Int")], "Int", [0], timeout=0), "timeout"),
    ]
    for actual, (r, reason) in zip(run(binary, [r for r, _ in guard_cases]), guard_cases, strict=True):
        assert actual["error"] == reason, (r, actual)
        if reason == "timeout":
            assert [v[0] for v in actual["bodies"]] == ["x", "0", "1"]
        else:
            assert not actual.get("bodies"), actual
        counts["native_guard"] += 1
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
    too_many = joint_case("@property(1025) def p(b:Bool):Bool:=true;")
    zero_time = joint_case("@property(2) def p(b:Bool):Bool:=true;")
    zero_time["request"]["timeout_ms"] = 0
    for actual, expected in zip(run(binary, [too_many, zero_time]), ["resource_limit", "timeout"], strict=True):
        assert actual["end"]["status"] == expected, actual
        assert not actual.get("properties"), actual
        counts["native_guard"] += 1
    print(f"Native Contata: {dict(counts)}, independently checked source core choices: {CORE_CHOICES}; zero mismatches")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--probe", type=Path, required=True)
    verify(parser.parse_args().probe.resolve())
