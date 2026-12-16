"""Generate once, check in Aeon, and optionally replay the same cases in Etna."""

import argparse
from contextlib import nullcontext
from collections import Counter
from dataclasses import replace
import json
from pathlib import Path
import subprocess
from time import perf_counter
from tempfile import TemporaryDirectory

from aeon.facade.driver import AeonConfig, AeonDriver
from aeon.synthesis.pbt import runner as pbt
from aeon.synthesis.pbt.backends import INPUT_SYNTHESIZERS
from aeon.synthesis.pbt.generators import build_adt_context
from aeon.synthesis.uis.api import SilentSynthesisUI
from . import calculus, ifc, lua, upstream

WORKLOADS = (*upstream.MODULES, "ifc")


def generate(workload, seed, backend, samples, *, measurements=None, keep_going=False):
    driver = AeonDriver(AeonConfig("none", SilentSynthesisUI(), 0))
    errors = driver.parse(filename=str(Path(__file__).with_name(workload + ".ae")))
    if errors:
        raise ValueError(errors)
    with driver.session.activate(), lua.refinements() if workload == "luparser" else nullcontext():
        core, ctx, meta = driver.core, driver.typing_ctx, driver.metadata
        env = driver.evaluation_ctx
        specs, skips = pbt._collect_properties(core, meta)
        if skips or not specs:
            raise ValueError((workload, skips))
        binders = (
            lua.syntax_binders(driver)
            if workload == "luparser"
            else [pbt.VariableBinder(n, t) for n, t in pbt._iter_top_level(core)]
        )
        adts = build_adt_context(ctx, binders)
        valid = pbt._input_validator(core, env, pbt.DEFAULT_TIMEOUT)
        link = pbt._input_linker(core)
        cache = {}
        for spec in specs:
            if samples is not None:
                spec = replace(spec, samples=samples)
            start = perf_counter()
            try:
                cases = pbt._generate_property_cases(spec, ctx, adts, meta, seed, (backend,), valid, cache, core)
            except RuntimeError as generation_error:
                if measurements is None or not keep_going:
                    raise
                measurements["errors"][spec.name.name] = str(generation_error)
                continue
            finally:
                if measurements is not None:
                    measurements["generation_seconds"] += perf_counter() - start
            if len(cases) != spec.samples or not cases:
                raise ValueError((spec.name, len(cases), spec.samples))
            for terms, _ in cases:
                call = pbt.Var(spec.name)
                for term in terms:
                    call = pbt.Application(call, term)
                args = tuple(pbt.aeon_eval(link(term), env) for term in terms)
                ok, error = pbt._eval_bool(pbt._replace_tail(core, call), env, pbt.DEFAULT_TIMEOUT)
                if ok is not True:
                    raise ValueError((spec.name, args, error))
                yield spec.name.name, args


def shape(t):
    if t[0] == "Tree_empty":
        return ".", 0, 0
    a, m, h = shape(t[-2])
    b, n, k = shape(t[-1])
    return f"({a}{b})", 1 + m + n, 1 + max(h, k)


def diversity(w, rows):
    stats = dict(cases=len(rows), distinct_arguments=len({args for _, args in rows}))
    if rows and w in ("bst", "rbt"):
        trees = [t for _, args in rows for t in args if isinstance(t, tuple)]
        shapes, sizes, heights = zip(*(shape(t) for t in trees))
        stats.update(
            trees=len(trees),
            distinct_trees=len(set(trees)),
            distinct_shapes=len(set(shapes)),
            shapes=Counter(shapes),
            sizes=Counter(sizes),
            heights=Counter(heights),
        )
    if w in ("stlc", "fsub"):
        terms = [calculus.elaborate(p, w == "fsub") for _, (p,) in rows]
        stats.update(distinct_terms=len(set(terms)), roots=Counter(t[0] for t in terms))
    return stats


def replay(w, rows, compiled=None, failed=()):
    if w == "ifc":
        names = ["reference"] + [k for k in ifc.RULES if "_" in k]
        results = ["".join("P" if ifc.ssni(pair, n) else "F" for n in names) for _, (pair,) in rows]
    else:
        directory, (props, names) = compiled
        if set(props) != {p for p, _ in rows} | set(failed):
            raise ValueError((props, set(p for p, _ in rows)))
        data = "".join(p + " " + upstream.serialize(w, args) + "\n" for p, args in rows)
        results = subprocess.check_output([directory / "replay"], input=data, text=True).splitlines()
    killed = set()
    witnesses = {}
    for idx, ((p, args), line) in enumerate(zip(rows, results, strict=True)):
        if len(line) != len(names) or line[0] in "ETF":
            raise ValueError((p, args, line))
        if line[0] == "P":
            for name, status in zip(names, line, strict=True):
                if status == "F":
                    killed.add(name)
                    witnesses.setdefault(name, {}).setdefault(p, idx)
    return dict(
        witnesses=witnesses,
        variants=names,
        outcomes=results,
        reference=Counter(s[0] for s in results),
        killed=sorted(killed),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--samples", type=int)
    parser.add_argument("--runs", type=int, default=1, help="number of consecutive seeds")
    parser.add_argument("--backend", default="tdsyn_random", choices=INPUT_SYNTHESIZERS)
    parser.add_argument("--workload", choices=WORKLOADS, action="append")
    parser.add_argument("--output", type=Path, default=Path("etna.json"))
    parser.add_argument("--upstream", type=Path, help="trusted Etna git checkout for mutation testing")
    parser.add_argument(
        "--keep-going", action="store_true", help="record input generation failures and continue with other properties"
    )
    opts = parser.parse_args()
    if opts.runs < 1 or (opts.samples is not None and opts.samples < 1):
        parser.error("runs and samples must be positive")
    report = dict(seed=opts.seed, runs=opts.runs, backend=opts.backend, revision=upstream.REVISION, workloads={})
    for w in opts.workload or WORKLOADS:
        start = perf_counter()
        rows = []
        offsets = {}
        measurements = {}
        failed = set()
        for seed in range(opts.seed, opts.seed + opts.runs):
            offsets[seed] = len(rows)
            info = {"errors": {}, "generation_seconds": 0.0}
            rows.extend(
                generate(
                    w,
                    seed,
                    opts.backend,
                    opts.samples,
                    measurements=info,
                    keep_going=opts.keep_going,
                )
            )
            measurements[seed] = info
            failed.update(info["errors"])
        stats = diversity(w, rows)
        result = dict(
            seed_offsets=offsets,
            measurements=measurements,
            aeon_seconds=perf_counter() - start,
            stats=stats,
            properties=Counter(p for p, _ in rows),
            rows=rows,
        )
        print(w, stats, "generation failures", sum(len(m["errors"]) for m in measurements.values()), flush=True)
        if opts.upstream:
            with TemporaryDirectory() as tmp:
                compiled = None if w == "ifc" else (Path(tmp), upstream.compile_suite(opts.upstream, Path(tmp), w))
                test = replay(w, rows, compiled, failed)
                result["mutation"] = test
                print("Reference", test["reference"], "killed", len(test["killed"]), "of", len(test["variants"]) - 1)
        report["workloads"][w] = result
    opts.output.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
