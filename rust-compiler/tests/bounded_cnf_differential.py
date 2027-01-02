"""Independent structural source oracle, not bounded solver templates."""

from itertools import product
from aeon.core import terms as T, types as Y, multiplicity as M
from aeon.synthesis import bounded_cnf as B
from ast_differential import encode, decode
from core_typing_differential import n


def boolean(v):
    return T.Literal(v, Y.t_bool)


def op(name, *args, ident=0):
    t = T.Var(n(name, ident))
    for arg in args:
        t = T.Application(t, arg)
    return t


def normalize_request(term, allowed, max_nodes=10000):
    return {
        "op": "verification_driver",
        "request": {
            "kind": "cnf_normalize",
            "term": encode("term", term),
            "allowed": [encode("name", name) for name in allowed],
            "max_nodes": max_nodes,
        },
    }


def program_request(term, bounds):
    return {
        "op": "verification_driver",
        "request": {
            "kind": "cnf_program",
            "term": encode("term", term),
            "metadata": {
                "functions": [[encode("name", name), {"bounded_cnf": str(bound)}] for name, bound in bounds],
                "core_queue": None,
            },
        },
    }


def corpus():
    x, y, z = n("x", 19), n("x", 20), n("é", 2**70)
    var = T.Var
    allowed = (x, y, z)
    a, b, c = map(var, allowed)
    atoms = (boolean(True), boolean(False), a, b, op("!", a), op("!", b))
    for p, q in product(atoms, repeat=2):
        yield normalize_request(op("&&", p, q), allowed)
        yield normalize_request(op("||", p, q), allowed)
    for e in (
        op("!", op("||", a, b)),
        op("!", op("&&", a, b)),
        op("!", op("!", a)),
        op("||", a, op("&&", b, c)),
        op("&&", op("||", a, b), op("||", b, a)),
        op("&&", boolean(False), op("uninterpreted", a)),
        op("||", boolean(True), op("uninterpreted", a)),
        op("&&", a, op("||", b, c)),
        op("&&", op("||", c, b), op("||", b, c)),
        op("||", a, op("!", b)),
        op("||", a, op("!", a)),
        op("&&", op("||", a, op("!", a)), b),
        op("&&", op("||", a, a), op("||", op("!", a), op("!", b))),
        op("&&", op("&&", a, b), a),
        op("!", boolean(True)),
        op("!", boolean(False)),
        op("&&", a),
        op("||", a, b, c),
        op("&&", a, b, ident=1),
        op("!", a, ident=1),
        var(n("x", 21)),
        T.If(a, b, c),
        T.Literal(1, Y.t_int),
        T.Literal(1, Y.t_bool),
        T.Hole(n("open", 111)),
        T.Annotation(a, Y.t_bool),
        T.TypeApplication(a, Y.t_bool),
        T.Annotation(op("||", T.TypeApplication(a, Y.t_bool), b), Y.t_bool),
    ):
        yield normalize_request(e, allowed)
    local = n("alias", 21)
    for e in (
        T.Let(local, op("||", a, b), op("&&", var(local), var(local))),
        T.Let(local, a, T.Let(local, b, var(local))),
        T.Let(x, a, T.Let(y, var(x), T.Let(x, c, var(y)))),
        T.Let(local, T.If(a, b, c), boolean(True)),
        T.Let(local, op("||", a, op("!", a)), boolean(False)),
        T.Let(local, a, var(local), multiplicity=M.M1),
        T.Let(local, a, boolean(True), multiplicity=M.M0),
        T.Let(local, op("&&", a, b), op("||", var(local), c)),
        T.Let(local, op("&&", a, b), var(local)),
        T.Let(local, a, op("!", var(local))),
    ):
        yield normalize_request(e, allowed)
    for max_nodes in range(0, 9):
        yield normalize_request(op("&&", op("||", a, b), op("!", c)), allowed, max_nodes)
    # Scope and exact whole-definition checks, independent of solver output.
    f, g = n("f", 31), n("g", 32)
    tail = T.Literal(1, Y.t_int)
    arrow = Y.AbstractionType(x, Y.t_bool, Y.t_bool)
    for value, ty in (
        (boolean(True), Y.t_bool),
        (boolean(False), Y.t_bool),
        (T.Abstraction(x, a), arrow),
        (T.Abstraction(x, op("!", a)), arrow),
        (T.Abstraction(x, op("&&", a, op("!", a))), arrow),
        (T.Abstraction(x, T.If(a, boolean(True), boolean(False))), arrow),
        (T.Abstraction(x, var(y)), arrow),
        (T.Abstraction(x, T.Let(local, a, var(local))), arrow),
        (boolean(True), arrow),
        (T.Abstraction(x, a), Y.AbstractionType(x, Y.t_bool, Y.t_bool, multiplicity=M.M1)),
        (T.Abstraction(x, boolean(True)), Y.AbstractionType(x, Y.t_int, Y.t_bool)),
        (T.Literal(0, Y.t_int), Y.t_int),
    ):
        for limit in (0, 1, 2, -1, 2**80):
            yield program_request(T.Rec(f, ty, value, tail), [(f, limit)])
    yield program_request(T.Rec(f, Y.t_bool, boolean(True), T.Rec(g, Y.t_bool, boolean(False), tail)), [(f, 0), (g, 1)])
    yield program_request(T.Rec(f, Y.t_bool, boolean(True), T.Rec(g, Y.t_bool, boolean(False), tail)), [(f, 0), (g, 0)])
    yield program_request(T.Rec(f, Y.t_bool, boolean(True), tail), [(f, 0), (g, 1)])
    yield program_request(T.Let(f, boolean(True), tail), [(f, 1)])
    yield program_request(tail, [])
    yield program_request(tail, [(f, 0)])


def encode_clauses(clauses):
    return [
        [[encode("name", key), polarity] for key, polarity in sorted(clause, key=lambda x: (x[0].name, x[0].id, x[1]))]
        for clause in clauses
    ]


def oracle(q):
    r = q["request"]
    term = decode("term", r["term"])
    if r["kind"] == "cnf_normalize":
        try:
            clauses = B.normalize(term, {decode("name", n) for n in r["allowed"]}, max_nodes=r["max_nodes"])
            return {"status": "passed", "clauses": encode_clauses(clauses)}
        except B.CNFResourceLimit:
            return {"status": "resource_limit"}
        except B.CNFError:
            return {"status": "invalid_syntax"}
    bounds = {decode("name", name): {"bounded_cnf": int(e["bounded_cnf"])} for name, e in r["metadata"]["functions"]}
    passed = B.check_program(term, bounds)
    if not passed:
        return {"status": "rejected"}
    pending = B.bounds(bounds)
    evidence = []
    while isinstance(term, (T.Rec, T.Let)):
        if term.var_name in pending:
            limit = pending.pop(term.var_name)
            ty, body = term.var_type, B.unannotate(term.var_value)
            allowed = set()
            while isinstance(ty, Y.AbstractionType):
                allowed.add(body.var_name)
                ty, body = ty.type, B.unannotate(body.body)
            evidence.append(
                {
                    "function": encode("name", term.var_name),
                    "limit": str(limit),
                    "clauses": encode_clauses(B.normalize(body, allowed)),
                }
            )
        term = term.body
    return {"status": "passed", "definitions": evidence}


def normalize(native):
    if "end" in native:
        status = native["end"]["status"]
        return {"status": status, **({"definitions": native["definitions"]} if status == "passed" else {})}
    return {k: v for k, v in native.items() if k != "reason"}
