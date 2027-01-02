"""Run independent Python and Rust implementations of migrated leaf units.

Every request is evaluated by the original Python modules, never by a copied
expected-results table; a Rust error or unsupported request is a mismatch.
"""

import argparse
import itertools
import json
from pathlib import Path
import random
import subprocess
import sys

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO))

from aeon.core import multiplicity as m  # noqa: E402
from aeon.core.types import ArrowKind, Kind, constructor_kind, kind_compatible, kind_to_source  # noqa: E402
from aeon.utils.location import FileLocation, SynthesizedLocation  # noqa: E402
from aeon.utils.name import FreshCounter, Name  # noqa: E402
from aeon.utils.persistent import PersistentMap, PersistentSequence  # noqa: E402
from aeon.utils.superscripts import subscript, superscript  # noqa: E402
import ast_differential  # noqa: E402
import parser_differential  # noqa: E402
import surface_differential  # noqa: E402
import surface_ast_differential  # noqa: E402
import binding_differential  # noqa: E402
import context_differential  # noqa: E402
import typeclass_differential  # noqa: E402
import surface_ops_differential  # noqa: E402
import module_differential  # noqa: E402
import name_resolution_differential  # noqa: E402
import interfaces_differential  # noqa: E402
import inductive_differential  # noqa: E402
import desugar_helpers_differential  # noqa: E402
import desugar_types_differential  # noqa: E402
import desugar_proofs_differential  # noqa: E402
import decorator_differential  # noqa: E402
import provider_differential  # noqa: E402
import desugar_differential  # noqa: E402
import inference_differential  # noqa: E402
import elaborate_term_differential  # noqa: E402
import lowering_differential  # noqa: E402
import core_typing_differential  # noqa: E402
import subtyping_differential  # noqa: E402
import ownership_differential  # noqa: E402
import smt_prepare_differential  # noqa: E402
import runtime_differential  # noqa: E402
import llvm_cpu_differential  # noqa: E402
import llvm_arrays_differential  # noqa: E402
import llvm_ndarray_differential  # noqa: E402
import llvm_refinements_differential  # noqa: E402
import refinement_exec_differential  # noqa: E402
import verification_driver_differential  # noqa: E402
import theorem_completion_differential  # noqa: E402
import synthesis_problem_differential  # noqa: E402
import joint_smt_differential  # noqa: E402
import joint_witness_differential  # noqa: E402
import synthesis_runtime_differential  # noqa: E402
import bounded_cnf_differential  # noqa: E402
import property_sampling_differential  # noqa: E402
import search_worklist_differential  # noqa: E402
import search_components_differential  # noqa: E402
import synthesis_typeclasses_differential  # noqa: E402
import search_walk_differential  # noqa: E402
import synthesis_assessment_differential  # noqa: E402
import search_recursive_differential  # noqa: E402
import search_guards_differential  # noqa: E402
import search_weakest_differential  # noqa: E402
import search_abduction_differential  # noqa: E402
import tactic_state_differential  # noqa: E402
import literal_models_differential  # noqa: E402
import compilation_differential  # noqa: E402
import contata_refinement_differential  # noqa: E402
import vc_display_differential  # noqa: E402


def kind(value):
    if value == "base":
        return Kind.BASE
    if value == "star":
        return Kind.STAR
    a, b = value["arrow"]
    return ArrowKind(kind(a), kind(b))


def oracle(r):
    op = r["op"]
    if op == "contata_refinement":
        return contata_refinement_differential.oracle(r)
    if op == "vc_display":
        return vc_display_differential.oracle(r)
    if op == "module_link":
        return compilation_differential.link_oracle(r)
    if op == "compilation":
        return compilation_differential.oracle(r)
    if op == "assessment":
        return synthesis_assessment_differential.oracle(r)
    if op == "verification_driver":
        if r["request"]["kind"] in synthesis_typeclasses_differential.KINDS:
            return synthesis_typeclasses_differential.oracle(r)
        if r["request"]["kind"] in ("synthesis_problem", "synthesis_source_problem"):
            return synthesis_problem_differential.oracle(r)
        if r["request"]["kind"] in ("literal_models", "literal_satisfies", "literal_feasible"):
            return literal_models_differential.oracle(r)
        if r["request"]["kind"] in ("search_library", "search_productions", "search_source_constructors"):
            return search_components_differential.oracle(r)
        if r["request"]["kind"] in (
            "search_lazy_walk",
            "search_literal_completions",
            "search_source_walk",
            "search_candidate_stream",
            "search_source_joint_random",
            "search_source_one_step",
        ):
            return search_walk_differential.oracle(r)
        if r["request"]["kind"] in ("search_recursive_fold", "search_recursive_context", "search_recursive_source"):
            return search_recursive_differential.oracle(r)
        if r["request"]["kind"] in ("search_guard_terms", "search_guard_vocabulary"):
            return search_guards_differential.oracle(r)
        if r["request"]["kind"] == "search_weakest":
            return search_weakest_differential.oracle(r)
        if r["request"]["kind"] in ("search_abduction", "search_abduced_branches"):
            return search_abduction_differential.oracle(r)
        if r["request"]["kind"].startswith("search_"):
            return search_worklist_differential.oracle(r)
        if r["request"]["kind"].startswith("tactic_"):
            return tactic_state_differential.oracle(r)
        if r["request"]["kind"] in ("proof_holes", "proof_judgments", "explicit_tactics"):
            return theorem_completion_differential.direct_oracle(r)
        return verification_driver_differential.oracle(r)
    if op == "refinement_exec":
        return refinement_exec_differential.oracle(r)
    if op == "llvm_cpu":
        return llvm_cpu_differential.oracle(r)
    if op == "llvm_range":
        return llvm_refinements_differential.range_oracle(r)
    if op == "runtime":
        return runtime_differential.oracle(r)
    if op == "provider_hoist":
        return provider_differential.oracle(r)
    if op == "decorators":
        return decorator_differential.oracle(r)
    if op == "desugar_proofs":
        return desugar_proofs_differential.oracle(r)
    if op == "smt_prepare":
        return smt_prepare_differential.oracle(r)
    if op == "ownership":
        return ownership_differential.oracle(r)
    if op == "subtyping":
        return subtyping_differential.oracle(r)
    if op == "core_typing":
        return core_typing_differential.oracle(r)
    if op == "lowering":
        return lowering_differential.oracle(r)
    if op == "elaborate_term":
        return elaborate_term_differential.oracle(r)
    if op == "inference":
        return inference_differential.oracle(r)
    if op == "desugar":
        return desugar_differential.oracle(r)
    if op == "desugar_types":
        return desugar_types_differential.oracle(r)
    if op == "desugar_helpers":
        return desugar_helpers_differential.oracle(r)
    if op == "inductive_pipeline":
        return inductive_differential.oracle(r)
    if op == "import_interfaces":
        return interfaces_differential.oracle(r)
    if op == "resolve_names":
        return name_resolution_differential.oracle(r)
    if op in ("source_session", "dependency_order"):
        return module_differential.oracle(r)
    if op == "surface_ops":
        return surface_ops_differential.oracle(r)
    if op == "bind_context":
        return context_differential.bind_oracle(r)
    if op == "binding_context":
        return context_differential.oracle(r)
    if op == "parse_surface_ast":
        return surface_ast_differential.oracle(r)
    if op in ("parse_surface", "proof_layout"):
        return surface_differential.oracle(r)
    if op == "parse_core":
        return parser_differential.oracle(r)
    if op == "ast":
        return ast_differential.oracle(r)
    if op in ("add", "mul", "parse"):
        try:
            if op == "parse":
                value = m.from_token(r["token"])
            else:
                value = getattr(m, op)(m.from_token(r["a"]), m.from_token(r["b"]))
            return {"value": str(value)}
        except ValueError as exc:
            return {"error": "ValueError", "kind": "borrow" if str(exc).startswith("Borrowing") else "token"}
    if op == "scripts":
        return {"super": superscript(r["text"]), "sub": subscript(r["text"])}
    if op == "name":
        a, b = Name(r["text"], int(r["id"])), Name(r["other_text"], int(r["other_id"]))
        return {"str": str(a), "pretty": a.pretty(), "eq": a == b, "lt": a < b}
    if op == "kind":
        a, b = kind(r["actual"]), kind(r["expected"])
        return {
            "render": str(a),
            "source": kind_to_source(a),
            "compatible": kind_compatible(a, b),
            "constructor": kind_to_source(constructor_kind([kind(p) for p in r["parameters"]])),
        }
    if op == "fresh":
        counter = FreshCounter()
        return [str(counter.fresh()) for _ in range(r["count"])]
    if op in ("file_location", "synthesized_location"):
        loc = (
            FileLocation(r["file"], tuple(r["start"]), tuple(r["end"]))
            if op == "file_location"
            else SynthesizedLocation(r["reason"])
        )
        return {"start": list(loc.get_start()), "end": list(loc.get_end())}
    if op == "seq":
        original = seq = PersistentSequence(r["initial"])
        for v in r["updates"]:
            seq = seq.append(v)
        return {"before": list(original), "after": list(seq), "len": len(seq)}
    if op == "map":
        original = updated = PersistentMap(dict(r["initial"]))
        for k, v in r["updates"]:
            updated = updated.set(k, v)

        def state(x):
            return {"items": [[k, x[k]] for k in x], "len": len(x), "queries": [x.get(k) for k in r["queries"]]}

        return {"before": state(original), "after": state(updated)}
    raise AssertionError(f"Unknown test request {op}")


def corpus():
    tokens = ["0", "1", "omega", "ω", "n", "borrow"]
    for token in tokens + ["", "2", "Omega", "∞", " 1", "borrow ", "借", "\n", "'", "\0"]:
        yield {"op": "parse", "token": token}
    for a, b in itertools.product(tokens, repeat=2):
        for op in ("add", "mul"):
            yield {"op": op, "a": a, "b": b}
    texts = ["", "αé🙂", "z9a B_QqY(+)=-", "\n\t", "  nome\u00a0", "\u001cx\u001f", "\u2003x\u202f", "\u200bx"]
    for text in texts + [chr(i) for i in range(128)]:
        yield {"op": "scripts", "text": text}
    ids = [-1, 0, 1, 21, -2, 2**63, 2**100, -(2**100)]
    for text, i, j in itertools.product(texts, ids, ids):
        yield {"op": "name", "text": text, "id": str(i), "other_text": text, "other_id": str(j)}
        yield {"op": "name", "text": text, "id": str(i), "other_text": text + "x", "other_id": str(j)}
    basics = ["base", "star"]
    kinds = basics + [{"arrow": [a, b]} for a, b in itertools.product(basics, repeat=2)]
    kinds += [{"arrow": [a, b]} for a, b in itertools.product(kinds, basics)]
    for a, b in itertools.product(kinds, repeat=2):
        yield {"op": "kind", "actual": a, "expected": b, "parameters": [a, b]}
    yield {"op": "kind", "actual": "base", "expected": "star", "parameters": []}
    for count in (0, 1, 31, 32, 33, 1000):
        yield {"op": "fresh", "count": count}
    for line, col in itertools.product((0, 1, 50), (0, 1, 80)):
        yield {"op": "file_location", "file": "é/example.ae", "start": [line, col], "end": [line + 1, col + 2]}
    yield {"op": "synthesized_location", "reason": "generated proof"}
    rng = random.Random(746)
    for size, updates in itertools.product((0, 1, 31, 32, 33, 63, 64, 65, 100), (0, 1, 32, 67)):
        yield {"op": "seq", "initial": list(range(size)), "updates": [rng.randrange(-100, 100) for _ in range(updates)]}
        yield {
            "op": "map",
            "initial": [[str(i), i] for i in range(size)],
            "updates": [[str(rng.randrange(150)), rng.randrange(-100, 100)] for _ in range(updates)],
            "queries": ["0", "30", "32", "64", "100", "149", "absent"],
        }
    yield {
        "op": "map",
        "initial": [["a", 1], ["b", 2], ["a", 3]],
        "updates": [["b", 4], ["é", 5]],
        "queries": ["a", "b", "é", "c"],
    }


def outcome_counts(value):
    """Report concrete observable statuses without changing comparison."""
    from collections import Counter

    statuses = Counter()

    pending = [value]
    while pending:
        node = pending.pop()
        if isinstance(node, dict):
            for key, child in node.items():
                if key in ("status", "verdict", "accepted", "error") and isinstance(child, (str, bool)):
                    statuses[f"{key}:{child}"] += 1
                elif isinstance(child, (dict, list)):
                    pending.append(child)
        elif isinstance(node, list):
            pending.extend(child for child in node if isinstance(child, (dict, list)))
    return dict(statuses)


def compare_batch(probe, batch, wall_report=None, base_index=0):
    from time import monotonic

    proc = subprocess.run(
        [str(probe)] + (["--parity-wall"] if wall_report is not None else []),
        input="".join(json.dumps(r) + "\n" for r in batch),
        capture_output=True,
        encoding="utf-8",
        check=True,
        timeout=180,  # transport only, not a per-program solver limit
    )
    lines = proc.stdout.rstrip("\n").split("\n")
    if len(lines) != len(batch):
        raise AssertionError(f"Probe returned {len(lines)} responses for {len(batch)} requests")
    mismatches = 0
    details = []
    for offset, (request, line) in enumerate(zip(batch, lines, strict=True)):
        result = json.loads(line)
        if wall_report is not None:
            wall_envelope = result
            result = wall_envelope["result"]
            raw_outcomes = outcome_counts(result)
            source_started = monotonic()
        if request["op"] == "contata_refinement":
            result, expected = contata_refinement_differential.compare(request, result)
        elif request.get("runtime_search"):
            result, expected = synthesis_runtime_differential.compare_search(request, result)
        elif (
            request["op"] == "verification_driver"
            and request["request"]["kind"] == "synthesis_source_problem"
            and "candidate" in request["request"]
        ):
            result, expected = synthesis_runtime_differential.compare(request, result)
        elif request["op"] == "assessment":
            result, expected = synthesis_assessment_differential.compare(request, result)
        elif request["op"] == "verification_driver" and request["request"].get("joint_models") is not None:
            result, expected = joint_smt_differential.compare(request, result)
        elif request["op"] == "verification_driver" and request["request"]["kind"] in ("cnf_normalize", "cnf_program"):
            result = bounded_cnf_differential.normalize(result)
            expected = bounded_cnf_differential.oracle(request)
        elif request["op"] == "verification_driver" and request["request"]["kind"] in (
            "search_library",
            "search_productions",
            "search_source_constructors",
        ):
            result = search_components_differential.normalize(result)
            expected = search_components_differential.oracle(request)
        elif request["op"] == "verification_driver" and request["request"]["kind"] in (
            "search_lazy_walk",
            "search_literal_completions",
            "search_source_walk",
            "search_candidate_stream",
            "search_source_joint_random",
            "search_source_one_step",
        ):
            result, expected = search_walk_differential.compare(request, result)
        elif request["op"] == "verification_driver" and request["request"]["kind"] in (
            "search_recursive_fold",
            "search_recursive_context",
            "search_recursive_source",
        ):
            result = search_recursive_differential.normalize(result)
            expected = search_recursive_differential.oracle(request)
        elif request["op"] == "verification_driver" and request["request"]["kind"] in (
            "search_guard_terms",
            "search_guard_vocabulary",
        ):
            result = search_guards_differential.normalize(result)
            expected = search_guards_differential.oracle(request)
        elif request["op"] == "verification_driver" and request["request"]["kind"] == "search_weakest":
            result = search_weakest_differential.normalize(result)
            expected = search_weakest_differential.oracle(request)
        elif request["op"] == "verification_driver" and request["request"]["kind"] in (
            "search_abduction",
            "search_abduced_branches",
        ):
            result = search_abduction_differential.normalize(result)
            expected = search_abduction_differential.oracle(request)
        elif request["op"] == "verification_driver" and request["request"]["kind"].startswith("search_"):
            result = search_worklist_differential.normalize(result)
            expected = search_worklist_differential.oracle(request)
        elif request["op"] == "verification_driver" and request["request"]["kind"] == "property_source_plan":
            result, expected = property_sampling_differential.compare_adt(request, result)
        elif request["op"] == "verification_driver" and request["request"]["kind"] == "property_samples":
            result, expected = property_sampling_differential.compare_scalar(request, result)
        elif request["op"] == "verification_driver" and request["request"]["kind"] == "joint_witness":
            result = joint_witness_differential.normalize(result)
            expected = joint_witness_differential.oracle(request)
        else:
            expected = oracle(request)
        if (
            request["op"] == "verification_driver"
            and request["request"].get("joint_models") is None
            and "candidate" not in request["request"]
            and request["request"]["kind"]
            in (
                "synthesis_problem",
                "synthesis_source_problem",
            )
        ):
            result = synthesis_problem_differential.normalized(result)
            expected = synthesis_problem_differential.normalized(expected)
        if wall_report is not None:
            source_comparison_ms = (monotonic() - source_started) * 1000
            req = request.get("request", {})
            wall_report.write(
                json.dumps(
                    {
                        "index": base_index + offset,
                        "op": request["op"],
                        "kind": req.get("kind") if isinstance(req, dict) else None,
                        "native_request_ms": wall_envelope["elapsed_ms"],
                        "source_and_comparison_ms": source_comparison_ms,
                        "native_outcomes": outcome_counts(result),
                        "source_outcomes": outcome_counts(expected),
                        "raw_native_outcomes": raw_outcomes,
                        "native_budget_events": wall_envelope["budget_events"],
                        "mismatch": result != expected,
                    },
                    ensure_ascii=False,
                )
                + "\n"
            )
        if result != expected:
            mismatches += 1
            if len(details) < 10:
                details.append((offset, request, expected, result))
    if wall_report is not None:
        wall_report.flush()
    return len(batch), mismatches, details


def compare_batches(probe, requests, llvm_jobs, llvm_batch_size=64, wall_report=None):
    """Bounded parallelism only for isolated LLVM checked-file batches.

    Other corpus families keep their original process/order. The LLVM
    fixture builder gives each request a dedicated temporary directory;
    independent source and native executions use that same fixture.
    Never co-run overlapping directories or skip a row. Optionally shrink
    only isolated LLVM transport batches on contended workers, retaining
    the per-transport deadline and every per-program limit.
    """
    from collections import deque
    from concurrent.futures import ProcessPoolExecutor
    from multiprocessing import get_context

    count = 0
    mismatches = 0
    pending = deque()
    active = set()

    def report(result):
        nonlocal count, mismatches
        n, failures, details = result
        for offset, q, expected, actual in details[: max(0, 10 - mismatches)]:
            print(json.dumps((count + offset, q, expected, actual), ensure_ascii=False), flush=True)
        mismatches += failures
        count += n
        if count % 10240 == 0:
            print(f"Compared {count} requests so far", flush=True)

    def drain_one():
        future, dirs = pending.popleft()
        report(future.result())
        active.difference_update(dirs)

    def transport_batches():
        for batch in itertools.batched(requests, 64):
            dirs = {r["request"]["cwd"] for r in batch if r["op"] == "llvm_cpu"}
            if len(dirs) == len(batch):
                yield from itertools.batched(batch, llvm_batch_size)
            else:
                yield batch

    if llvm_jobs == 1:
        for batch in transport_batches():
            report(compare_batch(probe, batch, wall_report, count))
    else:
        with ProcessPoolExecutor(max_workers=llvm_jobs, mp_context=get_context("spawn")) as workers:
            for batch in transport_batches():
                dirs = {r["request"]["cwd"] for r in batch if r["op"] == "llvm_cpu"}
                if len(dirs) == len(batch):
                    while pending and (len(pending) >= llvm_jobs or dirs & active):
                        drain_one()
                    pending.append((workers.submit(compare_batch, probe, batch), dirs))
                    active.update(dirs)
                else:
                    while pending:
                        drain_one()
                    report(compare_batch(probe, batch))
            while pending:
                drain_one()
    print(
        f"Native stream model choices (independent source validation): {dict(search_walk_differential.STREAM_MODELS)}"
    )
    print(f"Native Contata source core choices: {contata_refinement_differential.CORE_CHOICES}")
    print(f"Native differential: {count} requests, {mismatches} mismatches")
    return bool(mismatches)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--probe", type=Path, required=True)
    parser.add_argument(
        "--llvm-jobs",
        type=int,
        choices=range(1, 5),
        default=1,
        help="Parallel isolated LLVM fixture batches; all other requests stay sequential.",
    )
    parser.add_argument(
        "--llvm-batch-size",
        type=int,
        choices=(16, 32, 64),
        default=64,
        help="Transport size for isolated LLVM batches only; no per-case deadline changes.",
    )
    parser.add_argument(
        "--wall-report",
        type=Path,
        help="Optional per-request telemetry from the original-budget parity probe; requires serial execution.",
    )
    args = parser.parse_args()
    if args.wall_report and args.llvm_jobs != 1:
        parser.error("--wall-report requires --llvm-jobs 1 so request indices stay serial")
    # Bound transport and retained oracle data as the corpus grows. Each
    # request remains independently characterized; adjacent requests still
    # exercise a shared native probe process within each batch. No per-case
    # solver deadline or corpus membership changes.
    requests = itertools.chain(
        corpus(),
        ast_differential.corpus(),
        ast_differential.array_corpus(),
        parser_differential.corpus(),
        surface_differential.corpus(),
        surface_ast_differential.corpus(),
        binding_differential.corpus(),
        context_differential.corpus(),
        context_differential.bind_corpus(),
        typeclass_differential.corpus(),
        surface_ops_differential.corpus(),
        module_differential.corpus(),
        name_resolution_differential.corpus(),
        interfaces_differential.corpus(),
        inductive_differential.corpus(),
        desugar_helpers_differential.corpus(),
        desugar_types_differential.corpus(),
        desugar_proofs_differential.corpus(),
        decorator_differential.corpus(),
        decorator_differential.core_corpus(),
        provider_differential.corpus(),
        desugar_differential.corpus(),
        inference_differential.corpus(),
        elaborate_term_differential.corpus(),
        elaborate_term_differential.connected_corpus(),
        elaborate_term_differential.second_pass_corpus(),
        lowering_differential.corpus(),
        lowering_differential.connected_corpus(),
        core_typing_differential.corpus(),
        core_typing_differential.connected_corpus(),
        ownership_differential.corpus(),
        ownership_differential.connected_corpus(),
        subtyping_differential.corpus(),
        subtyping_differential.horn_corpus(),
        subtyping_differential.checker_corpus(),
        subtyping_differential.recursion_corpus(),
        subtyping_differential.array_entailment_corpus(),
        subtyping_differential.qualifier_corpus(),
        subtyping_differential.connected_corpus(),
        subtyping_differential.connected_checker_corpus(),
        subtyping_differential.connected_entailment_corpus(),
        smt_prepare_differential.cases(),
        smt_prepare_differential.reflection_cases(),
        smt_prepare_differential.validity_cases(),
        smt_prepare_differential.real_validity_cases(),
        smt_prepare_differential.datatype_validity_cases(),
        smt_prepare_differential.set_macro_cases(),
        smt_prepare_differential.horn_cases(),
        smt_prepare_differential.connected_horn_corpus(),
        smt_prepare_differential.connected_reachability_corpus(),
        smt_prepare_differential.connected_preconditions_corpus(),
        runtime_differential.corpus(),
        runtime_differential.array_corpus(),
        runtime_differential.ndarray_corpus(),
        runtime_differential.managed_ndarray_corpus(),
        runtime_differential.scalar_native_corpus(),
        runtime_differential.contract_runtime_corpus(),
        llvm_cpu_differential.corpus(),
        llvm_arrays_differential.corpus(),
        llvm_ndarray_differential.corpus(),
        llvm_refinements_differential.range_corpus(),
        llvm_refinements_differential.checked_corpus(),
        runtime_differential.connected_corpus(),
        refinement_exec_differential.corpus(),
        refinement_exec_differential.connected_corpus(),
        verification_driver_differential.corpus(),
        verification_driver_differential.direct_corpus(),
        vc_display_differential.corpus(),
        theorem_completion_differential.corpus(),
        theorem_completion_differential.direct_corpus(),
        synthesis_problem_differential.corpus(),
        synthesis_problem_differential.connected_corpus(),
        joint_smt_differential.corpus(),
        joint_witness_differential.corpus(),
        bounded_cnf_differential.corpus(),
        property_sampling_differential.scalar_corpus(),
        property_sampling_differential.adt_corpus(),
        property_sampling_differential.backend_corpus(),
        property_sampling_differential.member_corpus(),
        search_worklist_differential.corpus(),
        search_components_differential.corpus(),
        synthesis_typeclasses_differential.corpus(),
        search_walk_differential.corpus(),
        search_walk_differential.eager_corpus(),
        search_walk_differential.stream_corpus(),
        search_walk_differential.joint_stream_corpus(),
        synthesis_assessment_differential.corpus(),
        search_recursive_differential.corpus(),
        search_guards_differential.corpus(),
        search_weakest_differential.corpus(),
        search_abduction_differential.corpus(),
        synthesis_runtime_differential.corpus(),
        synthesis_runtime_differential.search_corpus(),
        tactic_state_differential.corpus(),
        tactic_state_differential.connected_corpus(),
        literal_models_differential.corpus(),
        literal_models_differential.connected_corpus(),
        contata_refinement_differential.corpus(),
        compilation_differential.corpus(),
        compilation_differential.artifact_corpus(),
        compilation_differential.core_metadata_corpus(),
        compilation_differential.compile_output_corpus(),
        compilation_differential.link_corpus(),
        smt_prepare_differential.connected_set_corpus(),
        smt_prepare_differential.connected_datatype_corpus(),
        smt_prepare_differential.connected_real_corpus(),
        smt_prepare_differential.guarded_validity_cases(),
        smt_prepare_differential.connected_smt_corpus(),
        smt_prepare_differential.unicode_cases(),
        subtyping_differential.connected_recursion_corpus(),
    )
    # As before, 64 requests per transport with an unchanged 180-second
    # per-batch guard. No per-program time limit or corpus membership change.
    if args.wall_report:
        with args.wall_report.open("w", encoding="utf-8") as report:
            return compare_batches(args.probe.resolve(), requests, args.llvm_jobs, args.llvm_batch_size, report)
    return compare_batches(args.probe.resolve(), requests, args.llvm_jobs, args.llvm_batch_size)


if __name__ == "__main__":
    sys.exit(main())
