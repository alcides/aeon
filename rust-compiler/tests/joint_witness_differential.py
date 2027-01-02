"""Independently falsify decoded candidate implications using source liquid/Z3.

Unlike the search corpus, these are preselected good and bad product candidates;
the native witness checker receives no original search model.
"""

from aeon.core import liquid as L, terms as T, types as Y
from aeon.synthesis.solver_problem import SolverClause, SolverHole, SolverProblem
from ast_differential import encode, decode
from core_typing_differential import app, lit, n
from joint_smt_differential import candidate_functions
from aeon.verification.smt import translate_liq
from aeon.synthesis.solver_z3 import _sort
import z3


def request(problem, terms, timeout_ms=1000):
    return {
        "op": "verification_driver",
        "request": {
            "kind": "joint_witness",
            "problem": {
                "holes": [
                    {
                        "name": encode("name", h.name),
                        "symbol": encode("name", h.symbol),
                        "params": [[encode("name", k), encode("type", t)] for k, t in h.params],
                        "abstractions": encode("names", h.abstractions),
                        "base": encode("type", h.base),
                    }
                    for h in problem.holes
                ],
                "clauses": [
                    {
                        "variables": [[encode("name", k), encode("type", t)] for k, t in c.variables],
                        "premise": encode("liquid", c.premise),
                        "conclusion": encode("liquid", c.conclusion),
                    }
                    for c in problem.clauses
                ],
            },
            "candidate": [encode("term", t) for t in terms],
            "timeout_ms": timeout_ms,
        },
    }


def decoded(q):
    p = q["request"]["problem"]

    def schema(h):
        return SolverHole(
            decode("name", h["name"]),
            decode("name", h["symbol"]),
            tuple((decode("name", k), decode("type", t)) for k, t in h["params"]),
            tuple(decode("names", h["abstractions"])),
            decode("type", h["base"]),
        )

    def clause(c):
        return SolverClause(
            tuple((decode("name", k), decode("type", t)) for k, t in c["variables"]),
            decode("liquid", c["premise"]),
            decode("liquid", c["conclusion"]),
        )

    return SolverProblem(tuple(map(schema, p["holes"])), tuple(map(clause, p["clauses"])))


def corpus():
    I, B, F = Y.t_int, Y.t_bool, Y.t_float
    x, y = n("x", 19), n("y", 20)
    a, b = n("a", 21), n("b", 22)
    f, g = n("joint_f", 55), n("joint_g", 56)
    v = L.LiquidVar
    tr = lit(True)

    def call(sym, *args):
        return L.LiquidApp(sym, list(args) or [lit(0)])

    def term(value, ty=I):
        return T.Literal(value, ty)

    def binary(op, l, r):
        return T.Application(T.Application(T.Var(n(op)), l), r)

    def eq(l, r):
        return app("==", l, r)

    def clause(variables, conclusion, premise=tr):
        return SolverClause(tuple(variables), premise, conclusion)

    def schema(sym, ty=I, params=(), abstractions=()):
        return SolverHole(n("hole", sym.id), sym, tuple(params), tuple(abstractions), ty)

    for target in [0, -4, 17, 2**70]:
        p = SolverProblem((schema(f),), (clause((), eq(call(f), lit(target))),))
        for candidate in [target, target + 1]:
            yield request(p, [term(candidate)])
    for ty, target, incorrect in [(B, True, False), (B, False, True), (F, 0.125, 0.25), (F, -0.5, 0.5)]:
        p = SolverProblem((schema(f, ty),), (clause((), eq(call(f), lit(target))),))
        for candidate in [target, incorrect]:
            yield request(p, [term(candidate, ty)])
    # Nonlexical captured input x and separately recorded lambda binder y:
    # joint calls can reorder arguments; variables are universally quantified.
    p = SolverProblem(
        (schema(f, I, ((x, I), (y, I)), (y,)), schema(g, I, ((x, I),), ())),
        (
            clause(((a, I), (b, I)), eq(call(f, v(a), v(b)), app("-", v(a), v(b)))),
            clause(((a, I), (b, I)), eq(app("+", call(f, v(b), v(a)), call(g, v(a))), v(b))),
        ),
    )
    correct = T.Abstraction(y, binary("-", T.Var(x), T.Var(y)))
    swapped = T.Abstraction(y, binary("-", T.Var(y), T.Var(x)))
    for candidate in [(correct, T.Var(x)), (swapped, T.Var(x)), (correct, term(0))]:
        yield request(p, candidate)
    # Different constraints require different values; no empty/vacuous proof.
    for left, right in [(1, 1), (1, 2), (-1, 1)]:
        p = SolverProblem(
            (schema(f), schema(g)),
            (
                clause((), eq(call(f), lit(left))),
                clause((), eq(call(g), lit(right))),
                clause((), eq(call(f), call(g))),
            ),
        )
        yield request(p, [term(left), term(right)])
    # Implication validity is distinct from satisfiability of the conclusion.
    for body in [T.Var(x), binary("+", T.Var(x), term(1)), term(0), term(-1)]:
        p = SolverProblem(
            (schema(f, I, ((x, I),)),),
            (clause(((a, I),), app(">=", call(f, v(a)), lit(0)), app(">=", v(a), lit(0))),),
        )
        yield request(p, [body])
    for body in [T.If(binary("<", T.Var(x), term(0)), term(1), term(2)), term(1), term(2)]:
        p = SolverProblem(
            (schema(f, I, ((x, I),)),),
            (
                clause(((a, I),), eq(call(f, v(a)), lit(1)), app("<", v(a), lit(0))),
                clause(((a, I),), eq(call(f, v(a)), lit(2)), app(">=", v(a), lit(0))),
            ),
        )
        yield request(p, [body])
    # Zero-clause result is valid only for closed, well-formed candidate shape.
    p = SolverProblem((schema(f),), ())
    yield request(p, [term(5)])
    # Explicit malformed witnesses: source shape guard rejects lost lambda
    # wrappers, unresolved holes, and missing candidates.
    p = SolverProblem((schema(f, I, ((x, I),), (x,)),), (clause(((a, I),), eq(call(f, v(a)), v(a))),))
    yield request(p, [])
    yield request(p, [T.Var(x)])
    yield request(p, [T.Abstraction(y, T.Var(y))])
    yield request(p, [T.Abstraction(x, T.Hole(n("open", 23)))])
    yield request(p, [T.Abstraction(x, T.Var(x))], timeout_ms=0)


def oracle(q):
    if q["request"]["timeout_ms"] == 0:
        return {"status": "timeout"}
    p = decoded(q)
    terms = [decode("term", t) for t in q["request"]["candidate"]]
    functions = candidate_functions(p, terms)
    if functions is None:
        return {"status": "unsupported"}
    for index, clause in enumerate(p.clauses):
        env = dict(functions)
        env.update({str(k): z3.Const(str(k), _sort(t)) for k, t in clause.variables})
        solver = z3.Solver()
        solver.set(timeout=q["request"]["timeout_ms"])
        solver.add(z3.Not(z3.Implies(translate_liq(clause.premise, env), translate_liq(clause.conclusion, env))))
        result = solver.check()
        if result == z3.sat:
            return {"status": "invalid", "clause": index}
        if result == z3.unknown:
            return {"status": "unknown", "clause": index}
    return {"status": "valid", "clauses": len(p.clauses)}


def normalize(native):
    # Solver names/models can differ; require live model on an invalid result.
    if native["status"] == "invalid":
        assert native["model"] is not None, native
    return {k: v for k, v in native.items() if k not in ("model", "reason")}
