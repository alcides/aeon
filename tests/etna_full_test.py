from itertools import product
from random import Random

from pathlib import Path

import pytest

from examples.benchmarks.etna.full import calculus, ifc, lua, redblack, run, upstream


@pytest.mark.parametrize(
    "workload,count",
    [("bst", 18), ("rbt", 10), ("stlc", 2), ("fsub", 2), ("luparser", 3), ("ifc", 1)],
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


@pytest.fixture(scope="module")
def lua_driver():
    driver = run.AeonDriver(run.AeonConfig("none", run.SilentSynthesisUI(), 0))
    assert driver.parse(filename=str(Path(lua.__file__).with_name("luparser.ae"))) == []
    return driver


@pytest.fixture
def ae(lua_driver):
    with lua_driver.session.activate():

        def function(name):
            n = next(n for n, _ in run.pbt._iter_top_level(lua_driver.core) if n.name == name)
            return run.pbt.aeon_eval(run.pbt._replace_tail(lua_driver.core, run.pbt.Var(n)), lua_driver.evaluation_ctx)

        yield function


def test_lua_round_trip(ae):
    val = ("Expression_Val", ("Value_BoolVal", True))
    name = ("VarName_VarName", "_G")
    fields = ("TableFieldList_Cons", ("TableField_FieldKey", val, val), ("TableFieldList_Nil",))
    fields = ("TableFieldList_Cons", ("TableField_FieldName", name, val), fields)
    stmt = ("Statement_Assign", ("Var_Name", name), ("Expression_TableConst", fields))
    block = ("Block_Block", ("StatementList_Cons", stmt, ("StatementList_Nil",)))
    repeat = ("Statement_Repeat", block, val)
    assert ae("prop_roundtrip_stat")(repeat)
    assert ae("prettyStatement")(repeat) == "repeat _G = {_G = true, [true] = true}\nuntil true"
    assert ae("statementP")("repeat _G = {_G = true, [true] = true}\nuntil true") == (
        "ParsedStatement_GotStatement",
        repeat,
        "",
    )
    for number in (-42, -(2**63), 2**63 - 1):
        assert ae("prop_roundtrip_val")(("Value_IntVal", number))
    assert ae("prop_roundtrip_val")(("Value_StringVal", "São Paulo\n🌱\\123"))
    assert "FieldKey" in upstream.lua_value(stmt)


def test_lua_precedence_and_variables(ae):
    parse = ae("expP")
    pretty = ae("prettyExpr")
    for source in ["not (x + 2)", "(- 2).x[1].y", "(x + y) * z", "x - (y - z)", "- -2", "x .. y .. z"]:
        tag, e, rest = parse(source)(0)
        assert tag == "ParsedExpr_GotExpr" and rest == ""
        assert pretty(e) == source
    # Level.hs assigns modulo the same precedence as comparisons.
    expr = parse("x % y + z")(0)[1]
    assert expr[2] == ("Bop_Modulo",) and expr[3][2] == ("Bop_Plus",)
    for symbol in "+ - * // % == >= > <= < ..".split():
        assert ae("prop_roundtrip_exp")(parse(f"a {symbol} b")(0)[1])
    assert parse('"""')(0)[2] == '"'
    for text in ["{x = 1,}", "(", "a["]:
        assert parse(text)(0) == ("ParsedExpr_BadExpr",)


def test_lua_nested_statements(ae):
    src = "if nil then\n  ;\n  ;\n  else\n  while nil do ;\n  end\nend"
    tag, stmt, rest = ae("statementP")(src)
    assert (tag, rest) == ("ParsedStatement_GotStatement", "")
    assert ae("prettyStatement")(stmt) == src
    assert ae("prop_roundtrip_stat")(stmt)
    assert ae("statementP")("while true do ;") == ("ParsedStatement_BadStatement",)


def test_lua_refinements_match_etna(lua_driver):
    from aeon.core.terms import Application, Literal, Var
    from aeon.core.types import t_string
    from aeon.typechecking.typeinfer import check_type

    # Golden precondition outcomes from Etna's pinned Spec.hs.
    valid_names = ["_", "x0", "é7", "a1b", "IN", "\u1c89"]
    invalid_names = ["", "0x", "a-b", "变量", "a١", "return", "begin", "xwhiley"]
    valid_strings = ["", "a b", "a\nb", "\t", "🌱", "\\", "\xa0", "\U0001fbef"]
    invalid_strings = ['"', 'a"b', "\0", "\x1c", "\x7f"]
    driver = lua_driver
    with driver.session.activate(), lua.refinements():
        binders = [run.pbt.VariableBinder(n, t) for n, t in run.pbt._iter_top_level(driver.core)]
        ctx = run.build_adt_context(driver.typing_ctx, binders)
        constructors = {n.name: Var(n) for n, _ in run.pbt._iter_top_level(driver.core)}
        specs, _ = run.pbt._collect_properties(driver.core, driver.metadata)
        targets = {spec.name.name: spec.arg_specs[0][1] for spec in specs}
        for prop, accepted, rejected, predicate in [
            ("exp", valid_names, invalid_names, lua.valid_name),
            ("val", valid_strings, invalid_strings, lua.valid_literal),
        ]:
            for v in accepted + rejected:
                assert predicate(v) == (v in accepted)
                term = Literal(v, t_string)
                path = ["VarName_VarName", "Var_Name", "Expression_Var"] if prop == "exp" else ["Value_StringVal"]
                for key in path:
                    term = Application(constructors[key], term)
                assert check_type(ctx, term, targets["prop_roundtrip_" + prop]) == (v in accepted), v


def test_ifc_label_combinations():
    assert len(ifc.OPS) == 19 and len(ifc.RULES) == 89
    for labels in product(range(4), repeat=6):
        assert ifc.ssni(("Variation_pair", *labels, 0, 1))
    pair = ("Variation_pair", 0, 0, 1, 0, 0, 0, 0, 1)
    assert not ifc.ssni(pair, "OpMov_1")


def test_random_search_measurements():
    info = {"errors": {}, "generation_seconds": 0.0}
    rows = list(run.generate("ifc", 0, "random_search", 1, measurements=info))
    assert len(rows) == 1
    assert not info["errors"]
    assert info["generation_seconds"] > 0


def test_generation_errors_are_explicit(monkeypatch):
    def exhausted(*args):
        raise RuntimeError("exhausted")

    monkeypatch.setattr(run.pbt, "_generate_property_cases", exhausted)
    info = {"errors": {}, "generation_seconds": 0.0}
    with pytest.raises(RuntimeError, match="exhausted"):
        list(run.generate("ifc", 0, "tdsyn", 1, measurements=info))
    assert not list(run.generate("ifc", 0, "tdsyn", 1, measurements=info, keep_going=True))
    assert info["errors"] == {"prop_SSNI": "exhausted"}


@pytest.mark.parametrize("backend", ["enumerative", "tdsyn_backward"])
def test_etna_registered_backends(backend, monkeypatch, tmp_path):
    import json
    import sys

    output = tmp_path / "report.json"
    monkeypatch.setattr(sys, "argv", ["run", "--backend", backend, "--workload", "ifc", "--output", str(output)])
    run.main()
    report = json.loads(output.read_text())
    assert report["backend"] == backend
    result = report["workloads"]["ifc"]
    assert result["stats"]["cases"] == 5
    assert result["measurements"]["0"]["errors"] == {}


@pytest.mark.parametrize("backend", ["pbt_gp", "pbt_fta", "pbt_mcts", "tdsyn_diverse"])
def test_shape_search_uses_checked_constructor_inputs(backend):
    # Every sample supplies two unequal payloads and six bounded labels.
    rows = list(run.generate("ifc", 2, backend, 5))
    assert len({args for _, args in rows}) == 5
    for _, (pair,) in rows:
        assert all(0 <= label < 4 for label in pair[1:7])
        assert pair[7] != pair[8]


@pytest.mark.parametrize("backend", ["pbt_gp", "pbt_fta", "pbt_mcts", "tdsyn_diverse"])
def test_shape_search_on_recursive_terms(backend):
    rows = list(run.generate("stlc", 0, backend, 8))
    assert len(rows) == 16
    assert run.diversity("stlc", rows)["distinct_terms"] > 1


def test_diverse_search_prefers_distinct_tree_shapes():
    from contextlib import closing

    with closing(run.generate("bst", 0, "tdsyn_diverse", 4)) as stream:
        shapes = [run.shape(next(stream)[1][0])[0] for _ in range(4)]
    assert len(set(shapes)) == 4


def test_fta_retains_compatible_lua_statements():
    rows = list(run.generate("luparser", 0, "pbt_fta", 8))
    assert len(rows) == 24
    assert len({args for p, args in rows if p == "prop_roundtrip_stat"}) == 8


def test_timed_diversity_counts_values_and_shapes_separately():
    from examples.benchmarks.etna.full.timed_summary import summarize

    empty = ["Tree_empty"]
    left = ["Tree_node", 1, False, empty, empty]
    right = ["Tree_node", 2, True, empty, empty]
    events = [{"value": t, "at": 0.1} for t in (empty, left, right, left)]
    events.append({"restart": 1, "at": 0.4})
    row = summarize("bst", [{"budget": 1, "events": events}])
    assert (row["generated"], row["distinct"], row["patterns"]) == (4, 3, 2)
    assert (row["empty"], row["max_nodes"], row["restarts"]) == (1, 1, 1)
    events.append({"value": empty, "at": 1.1})
    with pytest.raises(ValueError, match="outside"):
        summarize("bst", [{"budget": 1, "events": events}])


def test_timed_tree_verification():
    from examples.benchmarks.etna.full.timed_summary import tree_stats

    e = ("Tree_empty",)
    with pytest.raises(ValueError):
        tree_stats(("Tree_node", 3, True, False, e, e), True)
    with pytest.raises(ValueError):
        tree_stats(("Tree_node", 3, True, True, ("Tree_node", 1, False, True, e, e), e), True)
    with pytest.raises(ValueError):
        tree_stats(("Tree_node", 3, True, ("Tree_node", 4, True, e, e), e), False)


def test_timed_calculus_and_ifc_patterns():
    from examples.benchmarks.etna.full.timed_summary import summarize

    def summary(w, values):
        return summarize(w, [{"budget": 1, "events": [{"at": 0.1, "value": v} for v in values]}])

    assert summary("stlc", [["lit", True], ["lit", False]])["patterns"] == 1
    row = summary("ifc", [["Variation_pair", 0, 1, 2, 3, 1, 1, 0, i] for i in [1, 2, 3]])
    assert row["distinct"] == 3 and row["patterns"] == 1
