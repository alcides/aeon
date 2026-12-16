"""Run generated properties or compare methods with equal wall-clock budgets."""

import argparse
from dataclasses import replace
import json
from pathlib import Path
from time import perf_counter

from aeon.facade.driver import AeonConfig, AeonDriver
from aeon.synthesis.modules.tdsyn.constraints import eager_pruning
from aeon.synthesis.pbt import runner as pbt
from aeon.synthesis.pbt.backends import INPUT_SYNTHESIZERS
from aeon.synthesis.pbt.generators import build_adt_context
from aeon.synthesis.uis.api import SilentSynthesisUI
from aeon.verification.state import VerificationState
from ..etna.full.timed import METHODS, measure
from . import terms, relations
from .diversity import shape, structural

ROOT = Path(__file__).parent
FILES = {p.stem: p for folder in (ROOT, ROOT.parent / "property_testing") for p in sorted(folder.glob("*.ae"))}
NEGATIVE = {"terms.subject_expansion"}


def load(suite):
    driver = AeonDriver(AeonConfig("none", SilentSynthesisUI(), 0))
    errors = driver.parse(filename=str(FILES[suite]))
    if errors:
        raise ValueError(errors)
    encodings = {
        "terms": terms.ENCODINGS,
        "intersections": relations.ENCODINGS,
        "toposortacle": {"acyclic": lambda g: relations.graph_predicate(g.sort())(g)},
    }
    if suite in encodings:
        driver.session.state(VerificationState).predicate_encodings.update(encodings[suite])
    specs, skips = pbt._collect_properties(driver.core, driver.metadata)
    if skips:
        raise ValueError(skips)
    return driver, {s.name.name: s for s in specs if s.arg_specs}


def trials(driver, spec, method, seed, samples, begin):
    with driver.session.activate():
        token = eager_pruning.set(False)
        try:
            core, ctx, meta = driver.core, driver.typing_ctx, driver.metadata
            env = driver.evaluation_ctx
            adts = build_adt_context(ctx, pbt._collect_constructors(core, driver.constructor_names))
            valid = pbt._input_validator(core, env, pbt.DEFAULT_TIMEOUT)
            link = pbt._input_linker(core)
            law = pbt.aeon_eval(pbt._replace_tail(core, pbt.Var(spec.name)), env)
            begin()
            cases = pbt._iter_property_cases(
                replace(spec, samples=samples), ctx, adts, meta, seed, (method,), valid, core
            )
            for args, _ in cases:
                values = tuple(pbt.aeon_eval(link(term), env) for term in args)
                if spec.name.name == "ceval_deterministic":
                    # This is the one potentially divergent property. Use Aeon's
                    # execution watchdog independently of the search budget.
                    call = pbt.Var(spec.name)
                    for term in args:
                        call = pbt.Application(call, term)
                    result, error = pbt._eval_bool(pbt._replace_tail(core, call), env, pbt.DEFAULT_TIMEOUT)
                    if error and error.startswith("timeout after"):
                        yield dict(timeout=values)
                        continue
                    if error:
                        raise RuntimeError(error)
                else:
                    result = law
                    for arg in values:
                        result = result(arg)
                if type(result) is not bool:
                    raise TypeError(result)
                yield dict(value=values, passed=result)
        finally:
            eager_pruning.reset(token)


def worker(method, domain, seed, budget, path):
    suite, name = domain.split(".")
    driver, specs = load(suite)
    with Path(path).open("w", buffering=1) as out:
        start = None

        def begin():
            nonlocal start
            if start is None:
                start = perf_counter()
                print(json.dumps(dict(start=start, prop=name)), file=out)

        while start is None or perf_counter() - start < float(budget):
            try:
                for event in trials(driver, specs[name], method, int(seed), 2**31, begin):
                    elapsed = perf_counter() - start
                    if elapsed > float(budget):
                        return
                    print(json.dumps(dict(at=elapsed, **event)), file=out)
            except RuntimeError as err:
                if err.__cause__ is not None or not any(
                    msg in str(err)
                    for msg in ("exhausted its bounded candidate stream", "failed to produce a term within")
                ):
                    raise
                seed = int(seed) + 1
                print(json.dumps(dict(at=perf_counter() - start, restart=seed)), file=out)


def summarize(domain, events):
    checks = [e for e in events if "value" in e]
    failures = [e for e in checks if not e["passed"]]
    timeouts = [e for e in events if "timeout" in e]
    status = "timeout" if timeouts else ("empty" if not checks else "pass")
    if checks and domain in NEGATIVE:
        status = "expected_counterexample" if failures else "missed_counterexample"
    elif failures:
        status = "failed"
    return dict(
        status=status,
        inputs=len(checks),
        distinct=len({json.dumps(e["value"]) for e in checks}),
        shapes=len({shape(e["value"]) for e in checks}),
        restarts=sum("restart" in e for e in events),
        timeouts=len(timeouts),
        counterexample=failures[0] if failures else None,
        **structural(e["value"] for e in checks),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--worker", nargs=5, help=argparse.SUPPRESS)
    parser.add_argument("--suite", action="append", choices=FILES)
    parser.add_argument("--case", help="property name prefix")
    parser.add_argument("--method", choices=[*INPUT_SYNTHESIZERS, "all"], action="append")
    parser.add_argument("--seed", type=int, default=0)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--samples", type=int, default=3)
    mode.add_argument("--seconds", type=float)
    parser.add_argument("--raw", action="store_true")
    opts = parser.parse_args()
    if opts.worker:
        return worker(*opts.worker)
    if opts.samples <= 0 or (opts.seconds is not None and opts.seconds <= 0):
        parser.error("expected positive budget")
    methods = opts.method or ["tdsyn"]
    failed = False
    count = 0
    for suite in opts.suite or FILES:
        driver, specs = load(suite)
        for name, spec in specs.items():
            if opts.case and not name.startswith(opts.case):
                continue
            domain = suite + "." + name
            for method in METHODS if "all" in methods else methods:
                count += 1
                row = dict(domain=domain, method=method, seed=opts.seed)
                try:
                    if opts.seconds:
                        row = measure((method, domain, opts.seed, opts.seconds), module="examples.benchmarks.pbt.run")
                        events = row.pop("events")
                    else:
                        events = list(trials(driver, spec, method, opts.seed, opts.samples, lambda: None))
                    row.update(summarize(domain, events))
                    if opts.raw:
                        row.update(events=events)
                    failed |= row["status"] not in ("pass", "expected_counterexample")
                except Exception as err:
                    row.update(status="error", error=str(err))
                    failed = True
                print(json.dumps(row), flush=True)
    if not count:
        parser.error("no matching properties")
    if failed:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
