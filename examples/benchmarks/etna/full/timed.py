"""Fixed-time comparison of refined inputs, independent of property throughput."""

import argparse
from contextlib import nullcontext
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from random import Random
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter, sleep

METHODS = (
    "tdsyn",
    "tdsyn_backward",
    "tdsyn_random",
    "random_search",
    "enumerative",
    "pbt_gp",
    "pbt_fta",
    "pbt_mcts",
    "tdsyn_diverse",
)
DOMAINS = ("bst", "rbt", "stlc", "fsub", "ifc", "luparser.0", "luparser.1", "luparser.2")


def worker(method, domain, seed, budget, path):
    from aeon.facade.driver import AeonConfig, AeonDriver
    from aeon.synthesis.pbt import runner as pbt
    from aeon.synthesis.pbt.generators import TypeSampler, build_adt_context
    from aeon.synthesis.uis.api import SilentSynthesisUI
    from aeon.typechecking.linearity import check_linearity
    from . import calculus, lua

    workload, _, index = domain.partition(".")
    driver = AeonDriver(AeonConfig("none", SilentSynthesisUI(), 0))
    errors = driver.parse(filename=str(Path(__file__).with_name(workload + ".ae")))
    if errors:
        raise ValueError(errors)
    with (
        driver.session.activate(),
        lua.refinements() if workload == "luparser" else nullcontext(),
        path.open("w", buffering=1) as out,
    ):
        core, ctx, meta = driver.core, driver.typing_ctx, driver.metadata
        specs, skips = pbt._collect_properties(core, meta)
        if skips or not specs:
            raise ValueError(skips)
        spec = specs[int(index or 0)]
        ty = spec.arg_specs[0][1]
        binders = (
            lua.syntax_binders(driver)
            if workload == "luparser"
            else [pbt.VariableBinder(n, t) for n, t in pbt._iter_top_level(core)]
        )
        adts = build_adt_context(ctx, binders)
        link = pbt._input_linker(core)

        def sketch(term):
            return not check_linearity(link(pbt.Annotation(term, ty)), ctx)

        valid = pbt._input_validator(core, driver.evaluation_ctx, pbt.DEFAULT_TIMEOUT)
        start = perf_counter()
        print(json.dumps(dict(start=start, prop=spec.name.name)), file=out)
        stream = 0
        while perf_counter() - start < budget:
            sampler = TypeSampler(
                adts,
                ty,
                spec.name,
                meta,
                seed=seed + 3 * stream,
                validation_ctx=adts,
                check_sketch=None if method in ("random_search", "enumerative") else sketch,
                synthesizers=method,
                runtime_valid=valid,
            )
            while perf_counter() - start < budget:
                try:
                    term = sampler.sample()
                except RuntimeError as err:
                    if "exhausted its bounded candidate stream" not in str(
                        err
                    ) and "failed to produce a term within" not in str(err):
                        raise
                    stream += 1
                    print(json.dumps(dict(restart=stream, at=perf_counter() - start)), file=out)
                    break
                raw = pbt.aeon_eval(link(term), driver.evaluation_ctx)
                value = raw
                if workload in ("stlc", "fsub"):
                    value = calculus.elaborate(raw, workload == "fsub")
                    calculus.infer(value)
                elapsed = perf_counter() - start
                if elapsed <= budget:
                    print(json.dumps(dict(at=elapsed, value=value)), file=out)


def measure(job, *, module="examples.benchmarks.etna.full.timed"):
    method, domain, seed, seconds = job
    budget = seconds / 3 if domain.startswith("luparser.") else seconds
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "inputs"
        cmd = [
            sys.executable,
            "-m",
            module,
            "--worker",
            method,
            domain,
            str(seed),
            str(budget),
            str(path),
        ]
        with subprocess.Popen(cmd, stderr=subprocess.DEVNULL) as proc:
            try:
                until = perf_counter() + 60
                while proc.poll() is None and (not path.exists() or not path.stat().st_size):
                    if perf_counter() > until:
                        raise TimeoutError(job)
                    sleep(0.02)
                if not path.exists() or not path.stat().st_size:
                    raise RuntimeError((job, proc.returncode))
                with path.open() as f:
                    header = json.loads(f.readline())
                try:
                    code = proc.wait(timeout=max(0, header["start"] + budget + 0.15 - perf_counter()))
                    if code:
                        raise RuntimeError((job, code))
                except subprocess.TimeoutExpired:
                    proc.kill()
            finally:
                if proc.poll() is None:
                    proc.kill()
        events = [json.loads(line) for line in path.read_text().splitlines(keepends=True)[1:] if line.endswith("\n")]
        events = [event for event in events if event["at"] <= budget]
        return dict(method=method, domain=domain, seed=seed, budget=budget, prop=header["prop"], events=events)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--worker", nargs=5, help=argparse.SUPPRESS)
    parser.add_argument("--seconds", type=float, default=6)
    parser.add_argument("--workers", type=int, default=6)
    parser.add_argument("--output", type=Path, default=Path("etna-timed.jsonl"))
    opts = parser.parse_args()
    if opts.worker:
        method, domain, seed, budget, path = opts.worker
        worker(method, domain, int(seed), float(budget), Path(path))
        return
    if opts.seconds <= 0 or opts.workers < 1:
        parser.error("seconds and workers must be positive")
    jobs = [(m, d, s, opts.seconds) for s in range(3) for d in DOMAINS for m in METHODS]
    Random(42).shuffle(jobs)
    with opts.output.open("x", buffering=1) as out, ThreadPoolExecutor(opts.workers) as pool:
        for i, result in enumerate(pool.map(measure, jobs), 1):
            print(json.dumps(result), file=out)
            print(
                i,
                result["method"],
                result["domain"],
                result["seed"],
                sum("value" in e for e in result["events"]),
                flush=True,
            )


if __name__ == "__main__":
    main()
