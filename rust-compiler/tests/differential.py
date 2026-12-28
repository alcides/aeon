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


def kind(value):
    if value == "base":
        return Kind.BASE
    if value == "star":
        return Kind.STAR
    a, b = value["arrow"]
    return ArrowKind(kind(a), kind(b))


def oracle(r):
    op = r["op"]
    if op == "provider_hoist":
        return provider_differential.oracle(r)
    if op == "decorators":
        return decorator_differential.oracle(r)
    if op == "desugar_proofs":
        return desugar_proofs_differential.oracle(r)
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--probe", type=Path, required=True)
    args = parser.parse_args()
    requests = (
        list(corpus())
        + list(ast_differential.corpus())
        + list(ast_differential.array_corpus())
        + list(parser_differential.corpus())
        + list(surface_differential.corpus())
        + list(surface_ast_differential.corpus())
        + list(binding_differential.corpus())
        + list(context_differential.corpus())
        + list(context_differential.bind_corpus())
        + list(typeclass_differential.corpus())
        + list(surface_ops_differential.corpus())
        + list(module_differential.corpus())
        + list(name_resolution_differential.corpus())
        + list(interfaces_differential.corpus())
        + list(inductive_differential.corpus())
        + list(desugar_helpers_differential.corpus())
        + list(desugar_types_differential.corpus())
        + list(desugar_proofs_differential.corpus())
        + list(decorator_differential.corpus())
        + list(provider_differential.corpus())
        + list(desugar_differential.corpus())
        + list(inference_differential.corpus())
        + list(elaborate_term_differential.corpus())
        + list(elaborate_term_differential.connected_corpus())
        + list(elaborate_term_differential.second_pass_corpus())
        + list(lowering_differential.corpus())
        + list(lowering_differential.connected_corpus())
        + list(core_typing_differential.corpus())
        + list(core_typing_differential.connected_corpus())
        + list(ownership_differential.corpus())
        + list(ownership_differential.connected_corpus())
        + list(subtyping_differential.corpus())
        + list(subtyping_differential.horn_corpus())
        + list(subtyping_differential.checker_corpus())
        + list(subtyping_differential.recursion_corpus())
        + list(subtyping_differential.array_entailment_corpus())
        + list(subtyping_differential.qualifier_corpus())
        + list(subtyping_differential.connected_corpus())
        + list(subtyping_differential.connected_checker_corpus())
        + list(subtyping_differential.connected_entailment_corpus())
        + list(subtyping_differential.connected_recursion_corpus())
    )
    proc = subprocess.run(
        [str(args.probe.resolve())],
        input="".join(json.dumps(r) + "\n" for r in requests),
        capture_output=True,
        encoding="utf-8",
        check=True,
        # Aggregate transport limit for the growing multi-phase corpus;
        # not a per-program compiler or verification deadline.
        timeout=180,
    )
    actual = [json.loads(line) for line in proc.stdout.rstrip("\n").split("\n")]
    if len(actual) != len(requests):
        raise AssertionError(f"Probe returned {len(actual)} responses for {len(requests)} requests")
    differences = []
    for i, (request, result) in enumerate(zip(requests, actual, strict=True)):
        expected = oracle(request)
        if result != expected:
            differences.append((i, request, expected, result))
    for diff in differences[:10]:
        print(json.dumps(diff, ensure_ascii=False))
    print(f"Native differential: {len(requests)} requests, {len(differences)} mismatches")
    return bool(differences)


if __name__ == "__main__":
    sys.exit(main())
