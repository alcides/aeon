"""Actual checked-source candidate runtime gates, independent Python execution.

Candidates are fixed inputs, not chosen for success by the native solver.
Source uses its real compiler, shared logical problem, independent witness,
and bundled evaluator with the original candidate evaluation cache.
"""

import contextlib
import io
from collections import Counter

from aeon.core import terms as T, types as Y
from aeon.core.substitutions import substitution
from aeon.synthesis import fitness_eval
from aeon.synthesis.api import InvalidIndividualException, SpecificationViolation
from aeon.synthesis.identification import incomplete_functions_and_holes
from ast_differential import encode, decode
from core_typing_differential import n
from joint_smt_differential import witness
from llvm_cpu_differential import request
from synthesis_problem_differential import oracle as source_problem


def corpus():
    I = Y.t_int

    def q(source, values, names=()):
        query = request(source)
        query["op"] = "verification_driver"
        query["request"].update(
            kind="synthesis_source_problem",
            lexical_only=True,
            candidate=[encode("term", v if isinstance(v, T.Term) else T.Literal(v, I)) for v in values],
        )
        query["check_bindings"] = list(names)
        return query

    for value in (0, 1, 2, 3):
        yield q("@require(f = 1) def f:{v:Int|v>=0 && v<=2}:=?h;", [value], ("f",))
    for value in (0, 1):
        yield q("@require(f = 1) def f:Int:=?h;", [value], ("f",))
    for a, b in ((0, 1), (1, 0), (0, 0), (1, 1)):
        yield q(
            "def a:Int:=?a; def b:Int:=?b; @require(a + b = 1) def score:Int:=a+b;",
            [a, b],
            ("a", "b", "score"),
        )
    for value in (0, 1):
        yield q('@maximize_int(native "1 // 0") @require(f = 1) def f:Int:=?h;', [value], ("f",))
        yield q('@require(native "f == 1") def f:Int:=?h;', [value], ("f",))
    for value in (0, 1):
        yield q('@require(native "1 // 0 == 0") def f:Int:=?h;', [value], ("f",))
    for value in (1, 2, 3):
        yield q("@example(f = 2) def f:Int:=?h;", [value], ("f",))
    for a, b in ((0, 3), (2, 1), (1, 1)):
        yield q("@example(f 0 + g 0 = 3) def f(x:Int):Int:=?hf; def g(x:Int):Int:=?hg;", [a, b], ("f", "g"))
    for value in (0, 1, 2, 10):
        yield q(
            "def f:Int:=?h; def shared:Int:=f+1; "
            "@require(shared > 0) @require(shared < 10) @example(shared >= 1) @example(shared <= 11) "
            "def score:Int:=shared;",
            [value],
            ("f", "shared", "score"),
        )
    for value in (0, 1):
        yield q("@example(f >= 0) @require(f = 1) def f:Int:=?h;", [value], ("f",))
    for flag in (True, False):
        yield q("@require(f) def f:Bool:=?h;", [T.Literal(flag, Y.t_bool)], ("f",))
    for value in (0.25, 0.5):
        yield q("@require(f > 0.25) def f:Float:=?h;", [T.Literal(value, Y.t_float)], ("f",))
    yield q("@require(false) def f:Int:=?h;", [3], ("f",))
    for value in (0, 1):
        printed = q(
            "def f:Int:=?h; def shared:Int:=let p:=print f in f+1; "
            "@require(shared > 0) @require(shared = 2) def score:Int:=shared;",
            [value],
            ("f", "shared", "score"),
        )
        printed["compare_output"] = True
        yield printed
    yield q("@require(true) def f:Int:=?h;", [T.Hole(n("open", 123))], ("f",))
    yield q("@require(true) def f:Int:=?h;", [], ("f",))
    yield q("def f:Int:=?h;", [2], ("f",))

    # Rational expressions translate into exact Real SMT terms, while the
    # actual interpreter uses Float. A genuinely proved candidate can fail
    # its runtime example; this is not a type/logic rejection.
    def ratio(a, b):
        return T.Application(
            T.Application(T.TypeApplication(T.Var(n("/")), Y.t_float), T.Literal(a, Y.t_float)),
            T.Literal(b, Y.t_float),
        )

    yield q(
        "@example(f + g = 0.3) def f:Float:=?hf; def g:Float:=?hg;", [ratio(1.0, 10.0), ratio(1.0, 5.0)], ("f", "g")
    )
    yield q("@example(f + g = 0.5) def f:Float:=?hf; def g:Float:=?hg;", [ratio(1.0, 4.0), ratio(1.0, 4.0)], ("f", "g"))
    yield q("@bounded_cnf(1) @require(true) def f:Bool:=?h;", [T.Literal(True, Y.t_bool)], ("f",))
    yield q('def fixed:Int:=native "1 // 0"; @require(false) def f:Int:=?h;', [1], ("fixed", "f"))
    for value in (0, 1):
        yield q(
            'def a:Int:=5; def f:Int:=?h; @require(native "a + f == 6") def score:Int:=f;', [value], ("a", "f", "score")
        )

    yield q("def f:Int:=?h; @property(4) def related(x:Int):Bool:=f >= 0;", [2], ("f", "related"))
    # Source cache must not evaluate an unrelated failing binding on the
    # requirement slice; with no require, the source walks the suffix.
    for value in (0, 1):
        yield q(
            'def f:Int:=?h; def unrelated:Int:=native "1 // 0"; @require(f = 1) def score:Int:=f;',
            [value],
            ("f", "unrelated", "score"),
        )
    yield q(
        'def f:Int:=?h; def unrelated:Int:=native "1 // 0"; @example(f = 1) def score:Int:=f;',
        [1],
        ("f", "unrelated", "score"),
    )


def compare(query, native):
    return compare_terms(query, native, query["request"]["candidate"])


def compare_terms(query, native, encoded_terms):
    def actual(ctx, program, expected, problem, encoded, driver):
        del encoded
        terms = [decode("term", t) for t in encoded_terms]
        logical, whole = witness(ctx, program, expected, problem, terms)
        ready = logical and whole
        if not ready:
            return {
                "logical_and_type_checked": False,
                "status": "skipped",
                "observations": [],
                "binding_counts": {},
            }
        completed = program
        for hole, candidate in zip(problem.holes, terms, strict=True):
            completed = substitution(completed, candidate, hole.name)
        all_goals = list(dict.fromkeys(g for entry in driver.metadata.values() for g in entry.get("goals", [])))
        goals = [g for g in all_goals if g.kind in ("require", "example")]
        defer = any(g.kind not in ("require", "example") for g in all_goals) or any(
            "property" in entry for entry in driver.metadata.values()
        )
        # Bounded CNF is not implemented in the native satisfaction seam:
        # it must stop before runtime, irrespective of the reference outcome.
        if any("bounded_cnf" in entry for entry in driver.metadata.values()):
            return {
                "logical_and_type_checked": True,
                "status": "skipped",
                "observations": [],
                "binding_counts": {},
            }
        if not goals:
            return {
                "logical_and_type_checked": True,
                "status": "unsupported" if defer else "passed",
                "observations": [],
                "binding_counts": {},
            }
        driver.prepare_execution()
        targets = incomplete_functions_and_holes(driver.typing_ctx, program)
        anchor = targets[0][0]
        sliced = any(g.kind == "require" for g in goals)
        cache = fitness_eval.CandidateEvaluationCache() if sliced else None
        computed = Counter()
        underlying_errors = []
        original_eval = fitness_eval.aeon_eval
        original_collect = fitness_eval._collect_expression_goals
        collected = {}

        def counted(term, context):
            try:
                value = original_eval(term, context)
            except Exception as error:
                underlying_errors.append(type(error).__name__)
                raise
            if isinstance(term, (T.Let, T.Rec)) and isinstance(term.body, T.Var) and term.body.name == term.var_name:
                if term.var_name.name in query["check_bindings"]:
                    computed[term.var_name.name] += 1
            return value

        def collect(*args):
            values = original_collect(*args)
            collected.update(values)
            return values

        fitness_eval.aeon_eval = counted
        fitness_eval._collect_expression_goals = collect
        output = io.StringIO()
        try:
            with contextlib.redirect_stdout(output):
                fit = fitness_eval.make_bundled_fitness_evaluator(
                    goals, driver.evaluation_ctx, anchor, program, runtime_cache=cache
                )
                scores = fit(completed)
            status = "rejected" if any(score != 0 for score in scores) else "unsupported" if defer else "passed"
        except SpecificationViolation:
            status = "rejected"
        except (InvalidIndividualException, ZeroDivisionError, ValueError, TypeError, OverflowError):
            status = "error"
        finally:
            fitness_eval.aeon_eval = original_eval
            fitness_eval._collect_expression_goals = original_collect
        values = cache.values if cache is not None else collected
        observations = []
        # The source runs requirements first; numerical examples are only
        # subsequently visited. Generated helper identities may differ in
        # alpha-renamed IDs, but actual scores and ordering must agree.
        for goal in [g for g in goals if g.kind == "require"] + [g for g in goals if g.kind == "example"]:
            if goal.function in values:
                value = values[goal.function]
                observations.append((goal.kind, value))
                if goal.kind == "require" and value != 0:
                    break
        result = {
            "logical_and_type_checked": True,
            "status": status,
            "observations": observations,
            "binding_counts": dict(computed),
        }
        if status == "error":
            result["error_category"] = underlying_errors[-1]
        if query.get("compare_output"):
            result["output"] = output.getvalue()
        return result

    expected = source_problem(query, actual, include_driver=True)
    if "error" in expected:
        return {"error": native.get("error")}, {"error": expected["error"]}
    if "runtime" not in native:
        return native, expected
    runtime = native["runtime"]
    observed = {
        "logical_and_type_checked": native["logical_and_type_checked"],
        "status": runtime["end"]["status"],
        "observations": [(o["kind"], int(o["value"]["value"])) for o in runtime["observations"]],
        "binding_counts": dict(
            Counter(n["text"] for n in runtime["evaluated_bindings"] if n["text"] in query["check_bindings"])
        ),
    }
    if observed["status"] == "error":
        observed["error_category"] = runtime["end"]["category"]
    if query.get("compare_output") and observed["logical_and_type_checked"]:
        observed["output"] = runtime["output"]
    return observed, expected


def search_corpus():
    # Results can choose different Z3 models. Compare the native candidate
    # itself by independent source validation and runtime, including
    # models failing @require despite satisfying the logical problem.
    for source, bound, names in [
        ("@require(f = 1) def f:{v:Int|v>=0 && v<=2}:=?h;", 3, ("f",)),
        ("@require(f = 77) def f:{v:Int|v=1}:=?h;", 2, ("f",)),
        ("@require(true) def f:{v:Int|v=3}:=?h;", 2, ("f",)),
        ("@example(f 0 + g 0 = 3) def f(x:Int):Int:=?hf; def g(x:Int):Int:=?hg;", 2, ("f", "g")),
        ("def f:Int:=?h; @require(f >= 0) def score:Int:=f;", 2, ("f", "score")),
        ('@require(native "1 // 0 == 0") def f:{v:Int|v=1}:=?h;', 2, ("f",)),
        (
            "def a:{v:Int|0<=v && v<=1}:=?ha; def b:{v:Int|0<=v && v<=1}:=?hb; @require(a + b = 1) def score:Int:=a+b;",
            4,
            ("a", "b", "score"),
        ),
    ]:
        query = request(source)
        query["op"] = "verification_driver"
        query["request"].update(kind="synthesis_source_problem", lexical_only=True, joint_models=bound)
        query["check_bindings"] = list(names)
        query["runtime_search"] = True
        yield query


def compare_search(query, native):
    from joint_smt_differential import compare as compare_models

    actual, expected = compare_models(query, native)
    if "search" not in native:
        return actual, expected
    checked = []
    reference = []
    for index, terms in enumerate(native["search"]["candidates"]):
        result = {
            "logical_and_type_checked": native["logical_and_type_checked"][index],
            "runtime": native["runtime"][index],
        }
        a, b = compare_terms(query, result, terms)
        checked.append(a)
        reference.append(b)
    return {**actual, "runtime": checked}, {**expected, "runtime": reference}
