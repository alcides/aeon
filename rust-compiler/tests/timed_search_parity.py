"""Two independent validations of the existing finite search fixtures.

The ordinary aggregate remains unchanged. This harness reports, separately,
the original wall-budget behavior and finite-work semantics of the affected
search paths. The latter uses an explicit probe-only safety ceiling (not a
new production budget), retains the actual eight-arm/64-sample limits, exact
seed/depth/typed production order, and the original source oracle. A safety
ceiling hit is inconclusive, never a successful semantic comparison.
"""

import argparse
from collections import Counter
import itertools
import json
import os
from pathlib import Path
import subprocess
from time import monotonic
from unittest.mock import patch

from loguru import logger

from aeon.compilation.session import CompilationSession
from aeon.core.substitutions import liquefy
from aeon.core.terms import Literal
from aeon.core.types import t_bool
from aeon.synthesis.modules.synquid import abduction as source_abduction
from aeon.synthesis.modules.synquid.constraints import ConstraintState
from aeon.synthesis.modules.synquid.solver import Status
from aeon.synthesis.pbt.generators import TypeSampler
from aeon.synthesis.modules.tdsyn import actions
from aeon.typechecking.typeinfer import check_type
from ast_differential import decode
from core_typing_differential import ctx
from search_worklist_differential import decode_hole
import property_sampling_differential as property_sampling
import search_abduction_differential as abduction
import search_walk_differential as walk


def requests():
    # Keep every case of these existing corpora, including explicit resource
    # refusals, unsatisfiable scalar domains, and both eager/lazy max walks.
    yield from itertools.chain(
        property_sampling.scalar_corpus(), walk.corpus(), walk.eager_corpus(), abduction.corpus()
    )


def compare(q, native):
    kind = q["request"]["kind"]
    if kind == "property_samples":
        return property_sampling.compare_scalar(q, native)
    if kind in ("search_abduction", "search_abduced_branches"):
        return abduction.normalize(native), abduction.oracle(q)
    return walk.compare(q, native)


def observed_status(result):
    if not isinstance(result, dict):
        return "unexpected_shape"
    for key in ("status", "error", "abduction"):
        if key in result:
            value = result[key]
            if isinstance(value, dict):
                return value.get("status", "error")
            return str(value)
    if "branches" in result:
        return "branch" if result["branches"] else "no_branch"
    if "walk" in result:
        w = result["walk"]
        if "report" in w:
            return w["report"]["outcome"]["status"]
        if "selected" in w:
            return "selected" if w["selected"] is not None else "no_selection"
        return "options"
    if "sites" in result:
        return "sites"
    return "returned"


def check_native_branches(q, native):
    # A branch is only a partial proposal. Independently validate the
    # actual Boolean guard and the actual then-arm under its assumption
    # using the source checker; the open else is not a completed program.
    if q["request"]["kind"] != "search_abduced_branches":
        return 0
    with CompilationSession().activate():
        context = ctx(q["request"]["entries"])
        hole = decode_hole(q["request"]["hole"], context)
        count = 0
        for branch in native.get("branches", []):
            term = decode("term", branch["replacement"])
            from aeon.core.terms import If

            assert isinstance(term, If)
            assert check_type(context, term.cond, t_bool)
            condition = liquefy(term.cond)
            assert condition is not None
            child = ConstraintState(context).assume(condition).context
            assert check_type(child, term.then, hole.expected_type), branch
            count += 1
        return count


def check_native_samples(q, native):
    if q["request"]["kind"] != "property_samples":
        return 0
    r = q["request"]
    with CompilationSession().activate():
        context = ctx(r.get("entries", []))
        ty = decode("type", r["ty"])
        if q.get("empty_domain"):
            # This actual fixture's refinement is false. Independently
            # prove its scoped input domain empty, not merely a failed
            # sample attempt. Both generators must have actually refused.
            assert native["status"] == "unsupported"
            assert ConstraintState(context).assume(ty.refinement).inhabited() == Status.VALID
        if native["status"] != "ready":
            return 0
        samples = [decode("term", t) for t in native["samples"]]
        assert len(samples) == r["count"]
        assert all(isinstance(t, Literal) and check_type(context, t, ty) for t in samples)
        return len(samples)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--probe", type=Path, required=True)
    parser.add_argument("--mode", choices=("semantic", "wall"), required=True)
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args()
    logger.disable("aeon")
    semantic = args.mode == "semantic"
    cases = list(requests())
    counters = Counter()
    statuses = Counter()
    original_abduce = source_abduction.abduce
    original_inhabited = ConstraintState.inhabited
    original_sample = TypeSampler.sample
    # The source branch cap is the real original value unless running the
    # explicit finite-work oracle. In both modes the original code and RNG
    # actually run; no source branch is supplied by the Rust result.
    source_cap = 20 if semantic else actions._ABDUCTION_SECONDS
    with args.report.open("w", encoding="utf-8") as report:
        report.write(
            json.dumps(
                {
                    "mode": args.mode,
                    "cases": len(cases),
                    "source_branch_cap_seconds": source_cap,
                    "native_scalar_cap_ms": 60000 if semantic else 1000,
                    "native_walk_cap_ms": 60000 if semantic else 5000,
                }
            )
            + "\n"
        )
        for index, q in enumerate(cases):
            kind = q["request"]["kind"]
            started = monotonic()
            proc = subprocess.run(
                [str(args.probe.resolve()), "--parity-" + args.mode],
                input=json.dumps(q) + "\n",
                capture_output=True,
                text=True,
                env={**os.environ, "PATH": "/nonexistent"},
                timeout=180,
                check=True,
            )
            native_seconds = monotonic() - started
            envelope = json.loads(proc.stdout)
            native, native_events = envelope["result"], envelope["budget_events"]
            source_events = []

            def observed_abduce(state, branch, goal, **kwargs):
                before = monotonic()
                remaining = state.deadline - before
                result = original_abduce(state, branch, goal, **kwargs)
                source_events.append(
                    {
                        "event": "abduction_attempt",
                        "status": result.status.value,
                        "elapsed_ms": (monotonic() - before) * 1000,
                        "remaining_ms": remaining * 1000,
                        "deadline_exhausted": monotonic() >= state.deadline,
                    }
                )
                return result

            def observed_inhabited(state, *args, **kwargs):
                before = monotonic()
                result = original_inhabited(state, *args, **kwargs)
                source_events.append(
                    {
                        "event": "inhabited",
                        "status": result.value,
                        "elapsed_ms": (monotonic() - before) * 1000,
                        "deadline_exhausted": monotonic() >= state.deadline,
                    }
                )
                return result

            def observed_sample(sampler, *args, **kwargs):
                try:
                    return original_sample(sampler, *args, **kwargs)
                except RuntimeError as err:
                    source_events.append(
                        {
                            "event": "sampling_refusal",
                            "status": "unsupported",
                            "reason": str(err),
                            "deadline_exhausted": False,
                        }
                    )
                    raise

            source_oracle_seconds = 0.0
            oracle_module, oracle_name = (
                (property_sampling, "scalar_oracle")
                if kind == "property_samples"
                else (abduction, "oracle")
                if kind in ("search_abduction", "search_abduced_branches")
                else (walk, "oracle")
            )
            original_oracle = getattr(oracle_module, oracle_name)

            def observed_oracle(*args, **kwargs):
                nonlocal source_oracle_seconds
                before = monotonic()
                try:
                    return original_oracle(*args, **kwargs)
                finally:
                    source_oracle_seconds += monotonic() - before

            started = monotonic()
            with (
                patch.object(oracle_module, oracle_name, observed_oracle),
                patch.object(actions, "_ABDUCTION_SECONDS", source_cap),
                patch.object(source_abduction, "abduce", observed_abduce),
                patch.object(ConstraintState, "inhabited", observed_inhabited),
                patch.object(TypeSampler, "sample", observed_sample),
            ):
                actual, expected = compare(q, native)
            source_compare_seconds = monotonic() - started
            mismatch = actual != expected
            # Explicit direct-abduction max_checks refusals retain their
            # exact original status; no UNKNOWN is a successful proof.
            explicit_check_limit = kind == "search_abduction" and q["request"].get("max_checks") is not None
            deadline_or_unknown = (
                any(e["status"] in ("timeout", "unknown") for e in native_events)
                or any(
                    e["deadline_exhausted"] or (e["status"] in ("timeout", "unknown") and not explicit_check_limit)
                    for e in source_events
                )
                or any(
                    status == "timeout" or (status == "unknown" and not explicit_check_limit)
                    for status in (observed_status(actual), observed_status(expected))
                )
            )
            # Transport/whole-reference elapsed time also catches otherwise
            # unreported safety expiry; record wall uncertainty separately.
            inconclusive = semantic and (deadline_or_unknown or native_seconds >= 60 or source_oracle_seconds >= 60)
            counters["implicit_deadline_or_unknown"] += deadline_or_unknown
            check_started = monotonic()
            counts = check_native_branches(q, native) if semantic and not mismatch and not inconclusive else 0
            checked_samples = check_native_samples(q, native) if semantic and not mismatch and not inconclusive else 0
            independent_check_seconds = monotonic() - check_started
            inconclusive |= semantic and independent_check_seconds >= 60
            counters["source_checked_native_samples"] += checked_samples
            counters["requests"] += 1
            counters["mismatches"] += mismatch
            counters["inconclusive"] += inconclusive
            counters["source_checked_native_arms"] += counts
            statuses[(kind, observed_status(expected), observed_status(actual))] += 1
            record = {
                "index": index,
                "kind": kind,
                "native_seconds": native_seconds,
                "native_request_ms": envelope["elapsed_ms"],
                "source_oracle_seconds": source_oracle_seconds,
                "source_compare_seconds": source_compare_seconds,
                "independent_check_seconds": independent_check_seconds,
                "fixture_settings": {
                    key: q["request"][key]
                    for key in (
                        "seed",
                        "count",
                        "eager",
                        "first_index",
                        "prefer_closed",
                        "max_depth",
                        "max_checks",
                        "timeout_ms",
                    )
                    if key in q["request"]
                },
                "source_status": observed_status(expected),
                "native_status": observed_status(actual),
                "source_events": source_events,
                "native_events": native_events,
                "mismatch": mismatch,
                "inconclusive": inconclusive,
                "implicit_deadline_or_unknown": deadline_or_unknown,
                "source_checked_native_arms": counts,
                "source_checked_native_samples": checked_samples,
                "native_refusal": native if kind == "property_samples" and native.get("status") != "ready" else None,
            }
            if mismatch or inconclusive:
                record.update(request=q, expected=expected, actual=actual)
                print(json.dumps(record, ensure_ascii=False), flush=True)
            report.write(json.dumps(record, ensure_ascii=False) + "\n")
            report.flush()
        summary = {"counts": dict(counters), "status_pairs": [[list(k), v] for k, v in statuses.items()]}
        report.write(json.dumps(summary) + "\n")
        print(json.dumps(summary), flush=True)
    return int(bool(counters["mismatches"] or counters["inconclusive"]))


if __name__ == "__main__":
    raise SystemExit(main())
