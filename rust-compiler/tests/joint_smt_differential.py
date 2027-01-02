"""Actual source joint solver and independent witness validation.

Arbitrary Z3 model choices are not compared as text. Every emitted witness is
checked against the source logical clauses and actual source type checking.
"""

import itertools

import z3

import synthesis_problem_differential as problem_fixture
from ast_differential import decode
from aeon.core.substitutions import liquefy, substitution
from aeon.core.terms import Abstraction
from aeon.synthesis.identification import get_holes
from aeon.synthesis.solver_z3 import _sort, enumerate_joint_z3
from aeon.typechecking.typeinfer import check_type_errors
from aeon.verification.smt import translate_liq


def corpus():
    # Reuse actual typed and checked source cases; several solutions are
    # nonunique, and clauses may be unsatisfiable even if the sketch checks.
    for request in itertools.chain(problem_fixture.corpus(), problem_fixture.connected_corpus()):
        request["request"]["joint_models"] = 1
        yield request
    # The source SMT backend defaults to non-lexical-only: prior scalar
    # definitions can be formal inputs, so these are separate real queries.
    for request in problem_fixture.connected_corpus():
        request["request"]["joint_models"] = 1
        request["request"]["lexical_only"] = False
        yield request
    # Explicit model-blocking tests: a unique model and a set of possible values.
    for i, request in enumerate(problem_fixture.corpus()):
        if i in (0, 7, 10, 14):
            request["request"]["joint_models"] = 3
            yield request


def query_status(problem):
    functions = {
        h.symbol: z3.Function(str(h.symbol), *[_sort(t) for _, t in h.params] or [z3.IntSort()], _sort(h.base))
        for h in problem.holes
    }
    solver = z3.Solver()
    solver.set(timeout=1000)
    for c in problem.clauses:
        env = {str(n): f for n, f in functions.items()}
        bindings = [z3.Const(str(n), _sort(t)) for n, t in c.variables]
        env.update({str(n): v for (n, _), v in zip(c.variables, bindings, strict=True)})
        clause = z3.Implies(translate_liq(c.premise, env), translate_liq(c.conclusion, env))
        solver.add(z3.ForAll(bindings, clause) if bindings else clause)
    return str(solver.check())


def candidate_functions(problem, terms):
    if len(terms) != len(problem.holes):
        return None
    functions = {}
    for h, candidate in zip(problem.holes, terms, strict=True):
        if get_holes(candidate):
            return None
        body = candidate
        for n in h.abstractions:
            if not isinstance(body, Abstraction) or body.var_name != n:
                return None
            body = body.body
        logical = liquefy(body)
        if logical is None:
            return None

        def apply(*args, h=h, logical=logical):
            env = {str(n): a for (n, _), a in zip(h.params, args, strict=False)}
            return translate_liq(logical, env)

        functions[str(h.symbol)] = apply
    return functions


def distinct(problem, models):
    for left, right in itertools.combinations(models, 2):
        a, b = candidate_functions(problem, left), candidate_functions(problem, right)
        if a is None or b is None:
            return False
        diffs = []
        for h in problem.holes:
            args = [z3.FreshConst(_sort(t)) for _, t in h.params] or [z3.IntVal(0)]
            diffs.append(a[str(h.symbol)](*args) != b[str(h.symbol)](*args))
        solver = z3.Solver()
        solver.set(timeout=1000)
        solver.add(z3.Or(*diffs))
        if solver.check() != z3.sat:
            return False
    return True


def witness(ctx, program, expected, problem, terms):
    functions = candidate_functions(problem, terms)
    if functions is None:
        return False, False
    completed = program
    for h, candidate in zip(problem.holes, terms, strict=True):
        completed = substitution(completed, candidate, h.name)
    if get_holes(completed):
        return False, False
    solver = z3.Solver()
    solver.set(timeout=1000)
    for c in problem.clauses:
        env = dict(functions)
        env.update({str(n): z3.Const(str(n), _sort(t)) for n, t in c.variables})
        solver.add(z3.Not(z3.Implies(translate_liq(c.premise, env), translate_liq(c.conclusion, env))))
        result = solver.check()
        if result != z3.unsat:
            return False, not bool(list(check_type_errors(ctx, completed, expected)))
        solver.reset()
        solver.set(timeout=1000)
    return True, not bool(list(check_type_errors(ctx, completed, expected)))


def compare(request, native):
    def actual(ctx, program, expected, problem, encoded):
        correct_problem = problem_fixture.normalized(native) == problem_fixture.normalized(encoded)
        if not correct_problem or "search" not in native:
            return {"problem_match": False}, {"problem_match": True}
        max_models = request["request"]["joint_models"]
        models = enumerate_joint_z3(problem, 1000)
        source = list(itertools.islice(models, max_models))
        models.close()
        reference = [witness(ctx, program, expected, problem, c.terms) for c in source]
        actual_terms = [[decode("term", t) for t in cand] for cand in native["search"]["candidates"]]
        actual_witnesses = [witness(ctx, program, expected, problem, cand) for cand in actual_terms]
        native_checks = [isinstance(c, dict) and "Ok" in c and not c["Ok"]["diagnostics"] for c in native["checks"]]
        native_logical = [x["status"] == "valid" and x["clauses"] == len(problem.clauses) for x in native["witnesses"]]
        status = query_status(problem)
        # Native candidates must all satisfy the actual source clauses; require
        # exact agreement on independent source and native validation.
        expected = {
            "count": len(reference),
            "all_logical": all(x[0] for x in reference),
            "whole": [x[1] for x in reference],
            "validation_agrees": True,
            "logical_validation_agrees": True,
            "combined_validation_agrees": True,
            "distinct": distinct(problem, [c.terms for c in source]),
            "end": "limit" if len(source) == max_models else "unsat",
            "status": status,
        }
        actual = {
            "count": len(actual_witnesses),
            "all_logical": all(x[0] for x in actual_witnesses),
            "whole": [x[1] for x in actual_witnesses],
            "validation_agrees": native_checks == [x[1] for x in actual_witnesses],
            "logical_validation_agrees": native_logical == [x[0] for x in actual_witnesses],
            "combined_validation_agrees": native["logical_and_type_checked"] == [a and b for a, b in actual_witnesses],
            "distinct": distinct(problem, actual_terms),
            "end": native["search"]["end"]["status"],
            "status": "sat" if actual_terms else native["search"]["end"]["status"],
        }
        return actual, expected

    result = problem_fixture.oracle(request, actual)
    if isinstance(result, tuple):
        return result
    return problem_fixture.normalized(native), problem_fixture.normalized(result)
