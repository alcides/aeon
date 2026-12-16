"""List-pair constraints on the raw syntax with an independent tuple oracle."""

from collections import Counter
from functools import cache
import z3

NAMES = ("sortedFirst", "prefixOf", "suffixOf", "subsequence", "permutationOf")


@cache
def predicates(pair):
    seq = pair.accessor(0, 0).range()
    nil = seq.recognizer(0)
    head, tail = seq.accessor(1, 0), seq.accessor(1, 1)
    suffix = str(z3.FreshInt("seq"))
    x, y = z3.Consts("x y", seq)

    def relation(name):
        return z3.RecFunction(name + suffix, seq, seq, z3.BoolSort())

    ordered, prefix, ends, sub, perm = map(relation, NAMES)

    def define(f, body):
        z3.RecAddDefinition(f, (x, y), body)

    define(ordered, z3.If(nil(x), True, z3.And(z3.Or(nil(tail(x)), head(x) <= head(tail(x))), ordered(tail(x), y))))
    define(prefix, z3.If(nil(x), True, z3.If(nil(y), False, z3.And(head(x) == head(y), prefix(tail(x), tail(y))))))
    define(ends, z3.If(x == y, True, z3.If(nil(y), False, ends(x, tail(y)))))
    define(sub, z3.If(nil(x), True, z3.If(nil(y), False, sub(z3.If(head(x) == head(y), tail(x), x), tail(y)))))
    drop = z3.RecFunction("drop" + suffix, seq, seq, seq)
    define(drop, z3.If(nil(y), y, z3.If(head(x) == head(y), tail(y), seq.constructor(1)(head(y), drop(x, tail(y))))))
    rest = drop(x, y)
    define(perm, z3.If(nil(x), nil(y), z3.If(rest == y, False, perm(tail(x), rest))))
    return dict(zip(NAMES, (ordered, prefix, ends, sub, perm), strict=True))


def encoding(name):
    def apply(p):
        sort = p.sort()
        return predicates(sort)[name](sort.accessor(0, 0)(p), sort.accessor(0, 1)(p))

    return apply


ENCODINGS = {name: encoding(name) for name in NAMES}


def items(t):
    while len(t) > 1:
        yield t[1]
        t = t[2]


def law(p, a, b):
    x, y = tuple(items(p[1])), tuple(items(p[2]))
    it = iter(y)
    facts = dict(
        sortedFirst=list(x) == sorted(x),
        prefixOf=y[: len(x)] == x,
        suffixOf=len(x) <= len(y) and y[len(y) - len(x) :] == x,
        subsequence=all(i in it for i in x),
        permutationOf=Counter(x) == Counter(y),
    )
    return facts[a] and facts[b]


@cache
def graph_predicate(graph):
    """Incremental transitive closure over an edge list, independent of Kahn's algorithm."""
    suffix = str(z3.FreshInt("dag"))
    integer = z3.IntSort()
    reaches = z3.RecFunction("path" + suffix, graph, integer, integer, z3.BoolSort())
    acyclic = z3.RecFunction("dag" + suffix, graph, z3.BoolSort())
    g = z3.Const("g", graph)
    x, y = z3.Ints("x y")
    empty = graph.recognizer(0)(g)
    a, b, tail = (graph.accessor(1, i)(g) for i in range(3))
    z3.RecAddDefinition(
        reaches,
        (g, x, y),
        z3.If(empty, x == y, z3.Or(reaches(tail, x, y), z3.And(reaches(tail, x, a), reaches(tail, b, y)))),
    )
    z3.RecAddDefinition(acyclic, g, z3.If(empty, True, z3.And(acyclic(tail), z3.Not(reaches(tail, b, a)))))
    return acyclic
