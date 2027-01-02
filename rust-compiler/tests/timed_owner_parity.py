"""Independent owner-round semantic and actual original-budget evidence.

The entire owner_search corpus (diagnostic and public variants) always
runs with its original three group rounds and seeded real backends.
The finite-round semantic case uses an explicit test-only safety allowance
for the actual member searches; the real wall gate retains 6000 ms and
the source's one-second per-member allocation. Independently validate the
actual native returned terms in the actual source whole-program gate.
No mapping is invented from the result's acceptance flag.
"""

import argparse
from collections import Counter
import contextlib
import io
import json
import os
from pathlib import Path
import subprocess
from time import monotonic
from unittest.mock import patch

from loguru import logger

from aeon.facade.driver import AeonConfig, AeonDriver
from aeon.synthesis import entrypoint
from aeon.synthesis.identification import incomplete_functions_and_holes
from aeon.synthesis.modules.contata import cosynthesis as source
from aeon.synthesis.modules.tdsyn import actions
from aeon.synthesis.uis.api import SilentSynthesisUI
from ast_differential import decode
import contata_refinement_differential as fixture


def cases():
    yield from fixture.owner_search_corpus()
    for q in fixture.owner_search_corpus():
        q["request"]["public"] = True
        yield q


def source_check_native(r, terms):
    from aeon.utils.name import fresh_counter

    # Compile an independent fresh source instance, just as the standalone
    # native session does. An unrelated earlier source oracle can otherwise
    # shift the source's free parameter/hole IDs before this check. Reset
    # only the test's compilation allocator, not any source search result.
    # Require exact source hole IDs, and never rename a candidate variable.
    saved = fresh_counter.counter
    try:
        fresh_counter.counter = 0
        d = AeonDriver(
            AeonConfig(no_main=True, synthesizer=r["backend"], synthesis_budget=10, synthesis_ui=SilentSynthesisUI())
        )
        assert not d.parse(aeon_code=Path(r["path"]).read_text(), filename=r["path"])
        with d.session.activate(), contextlib.redirect_stdout(io.StringIO()):
            targets = incomplete_functions_and_holes(d.typing_ctx, d.core)
            holes = {hole for _, names in targets for hole in names}
            decoded_holes = [decode("name", h) for h, _ in terms]
            assert len(decoded_holes) == len(set(decoded_holes)) and set(decoded_holes) == holes, (decoded_holes, holes)
            fills = {decode("name", h): decode("term", t) for h, t in terms if t is not None}
            if set(fills) != holes:
                return None
            return source._joint_accepts(d.typing_ctx, d.evaluation_ctx, d.core, fills, d.metadata, d.constructor_names)
    finally:
        fresh_counter.counter = saved


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--probe", type=Path, required=True)
    parser.add_argument("--mode", choices=("semantic", "wall"), required=True)
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args()
    logger.disable("aeon")
    semantic = args.mode == "semantic"
    counters = Counter()
    original = entrypoint._synthesize_one
    with args.report.open("w", encoding="utf-8") as output:
        for index, q in enumerate(cases()):
            r = q["request"]
            original_budget = r["budget_ms"]
            if semantic:
                assert original_budget == 6000
                # Three rounds, two owners: 5 seconds safety allowance each.
                # This is explicitly separate from the real one-second gate.
                r["budget_ms"] = 30000
            r["detail"] = True
            started = monotonic()
            proc = subprocess.run(
                [str(args.probe.resolve()), "--parity-" + args.mode],
                input=json.dumps(q) + "\n",
                capture_output=True,
                text=True,
                check=True,
                timeout=180,
                env={**os.environ, "PATH": "/nonexistent"},
            )
            native_seconds = monotonic() - started
            envelope = json.loads(proc.stdout)
            native = envelope["result"]
            terms = native.pop("terms", [])
            round_reports = native.pop("round_reports", [])
            events = []

            def observed(*a, **kw):
                before = monotonic()
                budget = a[9]
                event = {"owner": a[3].name, "hole": a[4].name, "budget_s": budget}
                try:
                    result = original(*a, **kw)
                    event["status"] = "returned" if result is not None else "no_candidate"
                    return result
                except Exception as err:
                    event.update(status="exception", exception=type(err).__name__, reason=str(err))
                    raise
                finally:
                    event["elapsed_s"] = monotonic() - before
                    events.append(event)

            started = monotonic()
            with (
                patch.object(entrypoint, "_synthesize_one", observed),
                patch.object(actions, "_ABDUCTION_SECONDS", 20 if semantic else actions._ABDUCTION_SECONDS),
            ):
                try:
                    expected = fixture.oracle(q)
                except Exception as err:
                    expected = {"oracle_exception": type(err).__name__, "reason": str(err)}
            source_seconds = monotonic() - started
            mismatch = native != expected
            checked = None
            if terms and all(t is not None for _, t in terms):
                checked = source_check_native(r, terms)
            # A complete candidate must satisfy the exact same independent
            # whole-program gate even if backend scheduling choices differ.
            # An explicit rejected full mapping is not accepted.
            invalid_gate = checked is not None and checked != native.get("accepted")
            source_failure = any(e["status"] != "returned" for e in events)
            incomplete = source_failure or not terms or checked is None or native_seconds >= 60 or source_seconds >= 60
            inconclusive = semantic and (
                incomplete or any(e["status"] in ("timeout", "unknown") for e in envelope["budget_events"])
            )
            counters["requests"] += 1
            counters["mismatches"] += mismatch
            counters["inconclusive"] += inconclusive
            counters["gate_disagreements"] += invalid_gate
            counters["source_checked_native_mappings"] += checked is not None
            record = {
                "index": index,
                "mode": args.mode,
                "backend": r["backend"],
                "public": r.get("public", False),
                "original_budget_ms": original_budget,
                "actual_budget_ms": r["budget_ms"],
                "native_request_ms": envelope["elapsed_ms"],
                "native_seconds": native_seconds,
                "source_seconds": source_seconds,
                "source_member_events": events,
                "source_checked_native_gate": checked,
                "native": native,
                "expected": expected,
                "native_budget_events": envelope["budget_events"],
                "mismatch": mismatch,
                "inconclusive": inconclusive,
                "gate_disagreement": invalid_gate,
            }
            if mismatch or invalid_gate or inconclusive:
                record.update(terms=terms, round_reports=round_reports)
                print(json.dumps(record), flush=True)
            output.write(json.dumps(record) + "\n")
            output.flush()
        output.write(json.dumps({"counts": dict(counters)}) + "\n")
    print(json.dumps({"counts": dict(counters)}), flush=True)
    return int(bool(counters["mismatches"] or counters["inconclusive"] or counters["gate_disagreements"]))


if __name__ == "__main__":
    raise SystemExit(main())
