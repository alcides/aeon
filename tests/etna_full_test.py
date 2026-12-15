from itertools import product
from random import Random

import pytest

from examples.benchmarks.etna.full import calculus, ifc, lua, redblack, run, upstream


@pytest.mark.parametrize(
    "workload,count", [("bst", 18), ("rbt", 10), ("stlc", 2), ("fsub", 2), ("luparser", 3), ("ifc", 1)]
)
def test_etna_properties(workload, count):
    cases = list(run.generate(workload, 0, "tdsyn", 1))
    assert len({name for name, _ in cases}) == len(cases) == count


def test_shape_ignores_labels_but_retains_orientation():
    e = ("Tree_empty",)

    def node(k, left=e, right=e):
        return ("Tree_node", k, True, left, right)

    assert run.shape(node(1, node(0))) == run.shape(node(3, node(2)))
    assert run.shape(node(1, node(0))) != run.shape(node(1, e, node(2)))
    assert run.shape(node(1, node(0), node(2)))[1:] == (3, 2)
    assert upstream.serialize("bst", (node(-1), 2, False)) == "((T E (Key (-1)) (Val True) E),(Key (2)),(Val False))"


def test_red_black_updates():
    def validate(t):
        if t == redblack.EMPTY:
            return [], 0
        _, k, v, black, left, right = t
        xs, m = validate(left)
        ys, n = validate(right)
        assert m == n
        assert black or not (redblack.red(left) or redblack.red(right))
        return xs + [(k, v)] + ys, m + black

    rng = Random(42)
    model = {}
    t = redblack.EMPTY
    for _ in range(1000):
        k = rng.randrange(50)
        if rng.randrange(2):
            model[k] = bool(rng.randrange(2))
            t = redblack.insert(k, model[k], t)
        else:
            model.pop(k, None)
            t = redblack.delete(k, t)
        assert not redblack.red(t)
        assert validate(t)[0] == sorted(model.items())


def test_type_application_and_beta():
    var = ("Plan_reference", 0)
    identity = ("Plan_lambdaTerm", ("Ty_parameter", 0), var)
    poly = ("Plan_typeLambda", ("Ty_base",), identity)
    plan = ("Plan_apply", ("Plan_typeApply", poly, ("Ty_base",)), var)
    assert calculus.preserve(plan, True, 40)
    assert calculus.parallel(calculus.elaborate(plan, True)) != calculus.elaborate(plan, True)
    mono = ("Plan_apply", ("Plan_lambdaTerm", ("Ty_base",), var), ("Plan_literal", True))
    assert calculus.parallel(calculus.elaborate(mono, False)) == ("lit", True)


def test_lua_round_trip():
    val = ("Lua_value", ("Lua_boolVal", True))
    table = ("Lua_table", ("Lua_named", 0, val, ("Lua_keyed", val, val, ("Lua_noFields",))))
    stmt = ("Lua_assign", ("Lua_ident", 0), table)
    assert lua.roundtrip(stmt, "stmt")
    assert "FieldKey" in upstream.lua_value(stmt)


def test_ifc_label_combinations():
    assert len(ifc.OPS) == 19 and len(ifc.RULES) == 89
    for labels in product(range(4), repeat=6):
        assert ifc.ssni(("Variation_pair", *labels, 0, 1))
    pair = ("Variation_pair", 0, 0, 1, 0, 0, 0, 0, 1)
    assert not ifc.ssni(pair, "OpMov_1")
