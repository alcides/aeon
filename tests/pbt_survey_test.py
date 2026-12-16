"""Regression cases for the refinement-based literature benchmarks."""

from itertools import permutations
import re

import pytest

from aeon.core.substitutions import substitution_in_type
from aeon.core.terms import Application, Literal, Var
from aeon.core.types import t_int
from aeon.synthesis.pbt import runner as pbt
from aeon.synthesis.pbt.generators import build_adt_context
from aeon.typechecking.typeinfer import check_type
from aeon.verification.state import VerificationState
from examples.benchmarks.pbt import run, relations, structures, systems, terms


def test_inventory():
    names = [
        name for file in run.ROOT.glob("*.ae") for name in re.findall(r"@property\(\d+\)\s+def (\w+)", file.read_text())
    ]
    assert sorted(int(m[1]) for name in names if (m := re.match(r"p(\d+)_", name))) == list(range(1, 33))
    assert {f"{a}_{b}" for a in relations.NAMES for b in relations.NAMES} <= set(names)
    assert len(set(names)) == len(names)


@pytest.mark.parametrize("suite", sorted(run.FILES))
def test_checked_examples(suite):
    driver, specs = run.load(suite)
    assert specs
    for name, spec in specs.items():
        domain = f"{suite}.{name}"
        count = 3 if domain in run.NEGATIVE else 1
        events = list(run.trials(driver, spec, "tdsyn", 0, count, lambda: None))
        assert len(events) == count
        assert run.summarize(domain, events)["status"] == (
            "expected_counterexample" if domain in run.NEGATIVE else "pass"
        ), domain


def test_no_term_repair_or_solver_leak():
    driver, specs = run.load("terms")
    with driver.session.activate():
        ctors = pbt._collect_constructors(driver.core, driver.constructor_names)
        ctx = build_adt_context(driver.typing_ctx, ctors)
        symbols = {c.name.name: Var(c.name) for c in ctors}
        unit = symbols["Term_unit"]
        var = Application(symbols["Term_var"], Literal(0, t_int))
        abstraction = Application(symbols["Term_abs"], symbols["Ty_base"])
        typed = specs["p32_typed"].arg_specs[1][1]

        typed = substitution_in_type(typed, symbols["Context_empty"], specs["p32_typed"].arg_specs[0][0])
        linear = specs["linear_typed"].arg_specs[0][1]
        assert check_type(ctx, Application(abstraction, var), linear)
        assert check_type(ctx, Application(abstraction, unit), typed)
        assert not check_type(ctx, Application(abstraction, unit), linear)
        assert not check_type(ctx, Application(Application(symbols["Term_app"], unit), unit), typed)
        assert not check_type(ctx, var, typed)
        # Neither the source nor the argument is required to have the
        # binder type. Only the result of the transition has to typecheck.
        target = specs["subject_expansion"].arg_specs[0][1]
        fun = Application(Application(symbols["Lambda_fn"], symbols["Ty_base"]), symbols["Lambda_yes"])
        apply = symbols["Source_apply"]
        assert check_type(ctx, Application(Application(apply, fun), fun), target)
        assert not check_type(ctx, Application(Application(apply, symbols["Lambda_yes"]), fun), target)
        bind = Application(symbols["Context_bind"], symbols["Ty_base"])
        context = Application(bind, Application(bind, symbols["Context_empty"]))
        arg, body = specs["p32_typed"].arg_specs
        open_type = substitution_in_type(body[1], context, arg[0])
        assert check_type(ctx, Application(symbols["Term_var"], Literal(1, t_int)), open_type)
        assert not check_type(ctx, Application(symbols["Term_var"], Literal(2, t_int)), open_type)
    other, _ = run.load("numbers")
    assert not other.session.state(VerificationState).predicate_encodings


def test_reduction_and_capture():
    identity = ("Term_abs", ("Ty_base",), ("Term_var", 0))
    e = ("Term_app", identity, ("Term_unit",))
    for name in ("linear", "unique", "progress", "preservation", "soundness"):
        assert terms.law(e, name)
    ctx = ("Context_bind", ("Ty_base",), ("Context_bind", ("Ty_arrow", ("Ty_base",), ("Ty_base",)), ("Context_empty",)))
    assert terms.law(("Lambda_fn", ("Ty_base",), ("Lambda_ref", 1)), "substitute", ctx, ("Lambda_ref", 1))
    assert terms.law(e, "expansion")
    bad = ("Lambda_fn", ("Ty_base",), ("Lambda_yes",))
    assert not terms.law(("Source_apply", bad, bad), "expansion")
    assert not terms.law(("Source_branch", bad, ("Lambda_yes",), ("Lambda_yes",)), "expansion")
    assert terms.law(("Lambda_cond", ("Lambda_no",), ("Lambda_yes",), ("Lambda_no",)), "soundness")


def test_rotations_and_relocation():
    for order in permutations(range(4)):
        t = ("Tree_leaf",)
        for k in order:
            assert structures.insert(t, k, True)
            t = structures.put(t, k)
        assert systems.relocate_tree(t, 123, True)
        assert structures.delete(t, t[1])
    tip = ("Heap_tip",)
    tree = ("Heap_fork", 1, ("Heap_fork", 3, tip, tip), ("Heap_fork", 2, tip, tip))
    assert structures.heap(tree, 3, True)
    with pytest.raises(ValueError):
        structures.heap(("Heap_fork", 0, tip, tree), None, True)


def test_memory_models():
    assert systems.ring(4, 3, 3, 8)
    blocks = ("Blocks_block", 2, False, ("Blocks_block", 6, True, ("Blocks_end",)))
    for explicit in (True, False):
        for compact in (True, False):
            assert systems.allocate(blocks, 3, explicit, compact)
    t = ("Nats_cons", 1, ("Nats_cons", 4, ("Nats_nil",)))
    for mode in ("single", "double", "circular", "sorted"):
        assert systems.relocate_list(t, 53, mode)


def test_metrics():
    events = [dict(value=(("Nats_cons", i, ("Nats_nil",)),), passed=True) for i in [3, 3, 4]]
    stats = run.summarize("lists.p19_unique", events)
    assert (stats["inputs"], stats["distinct"], stats["shapes"]) == (3, 2, 1)
    assert run.summarize("terms.subject_expansion", [])["status"] == "empty"
    assert run.summarize("terms.subject_expansion", events)["status"] == "missed_counterexample"


def test_intersections_reject_mutations():
    driver, specs = run.load("intersections")
    with driver.session.activate():
        ctors = pbt._collect_constructors(driver.core, driver.constructor_names)
        ctx = build_adt_context(driver.typing_ctx, ctors)
        symbols = {c.name.name: Var(c.name) for c in ctors}

        def series(xs):
            t = symbols["Series_end"]
            for x in reversed(xs):
                t = Application(Application(symbols["Series_add"], Literal(x, t_int)), t)
            return t

        def accepts(name, x, y):
            pair = Application(Application(symbols["Pair_pair"], series(x)), series(y))
            return check_type(ctx, pair, specs[name].arg_specs[0][1])

        assert accepts("sortedFirst_subsequence", [1, 3], [1, 2, 3])
        assert not accepts("prefixOf_subsequence", [1, 3], [1, 2, 3])
        assert accepts("suffixOf_subsequence", [2, 3], [1, 2, 3])
        assert not accepts("sortedFirst_suffixOf", [3, 2], [1, 3, 2])
        assert accepts("sortedFirst_permutationOf", [1, 1, 2], [2, 1, 1])
        assert not accepts("sortedFirst_permutationOf", [1, 1, 2], [1, 2, 2])


def property_function(driver, spec):
    return pbt.aeon_eval(pbt._replace_tail(driver.core, Var(spec.name)), driver.evaluation_ctx)


def evaluate(f, *args):
    for arg in args:
        f = f(arg)
    return f


def test_nontrivial_compilation():
    driver, specs = run.load("imp")
    x = ("Expr_var", 37)
    s = ("State_number", 37, 4, ("State_flag", 37, True, ("State_initial",)))
    expr = ("Expr_minus", ("Expr_times", x, x), ("Expr_plus", ("Expr_lit", 0), ("Expr_lit", 17)))
    cond = ("Test_both", ("Test_read", 37), ("Test_neg", ("Test_eq", x, expr)))
    stack = ("Values_cons", 9, ("Values_cons", 42, ("Values_empty",)))
    code = ("Code_load", 37, ("Code_add", ("Code_halt",)))
    loop = ("Command_loop", ("Test_le", x, ("Expr_lit", 50)), ("Command_assign", 37, ("Expr_plus", x, ("Expr_lit", 1))))
    flag = ("Command_setFlag", 37, ("Test_neg", ("Test_read", 37)))
    with driver.session.activate():

        def check(name, *args):
            return evaluate(property_function(driver, specs[name]), *args)

        assert check("compiler", expr, cond, s, stack, code)
        assert check("optimization", expr, s)
        assert check("stack_step_deterministic", code, s, stack)
        assert check("ceval_deterministic", ("Command_seq", loop, flag), s)
        assert check("ceval_deterministic", ("Command_loop", ("Test_truth", True), ("Command_skip",)), s)
        assert check("no_whiles", loop)
        assert check("no_whiles", flag)
        assert check("aeval_relation", expr, s)
        assert check("beval_relation", cond, s)


def test_larger_teaching_domains():
    def text(s):
        t = ("Text_blank",)
        for c in reversed(s):
            t = ("Text_letter", ord(c), t)
        return t

    def tokens(*words):
        t = ("Tokens_empty",)
        for word in reversed(words):
            t = ("Tokens_word", text(word), t)
        return t

    def check(suite, *args):
        d, specs = run.load(suite)
        with d.session.activate():
            assert evaluate(property_function(d, next(iter(specs.values()))), *args)

    profile = ("Profile_vacant",)
    for a, b in [(0, 23), (0, 5), (21, 19), (11, 6)]:
        profile = ("Profile_row", a, b, profile)
    check("matcher", profile)
    check("toposortacle", ("Dag_arc", 10, -7, ("Dag_arc", -7, 2, ("Dag_noEdges",))))
    words = tokens("Café", "🌳", "foo", "bar", "Café")
    check("docdiff", words, tokens("CAFÉ", "bar"))
    check(
        "nile",
        (
            "Collections_row",
            words,
            ("Collections_row", tokens(), ("Collections_row", tokens("a", "b"), ("Collections_none",))),
        ),
    )
    folder = ("Layout_folder", text("root"))
    child = ("Layout_document", text("target"), text("a" * 80), folder)
    check(
        "filesystem",
        ("Layout_subfolder", ("Layout_subfolder", child, folder), ("Layout_subfolder", child, folder)),
        text("target"),
    )


def test_refinement_rejects_cycles():
    driver, specs = run.load("toposortacle")
    with driver.session.activate():
        ctors = pbt._collect_constructors(driver.core, driver.constructor_names)
        ctx = build_adt_context(driver.typing_ctx, ctors)
        symbols = {c.name.name: Var(c.name) for c in ctors}

        def arc(a, b, rest):
            return Application(Application(Application(symbols["Dag_arc"], Literal(a, t_int)), Literal(b, t_int)), rest)

        ty = specs["generated_toposort"].arg_specs[0][1]
        empty = symbols["Dag_noEdges"]
        chain = arc(7, -1, arc(9, 7, empty))
        assert check_type(ctx, chain, ty)
        assert not check_type(ctx, arc(-1, 9, chain), ty)
        assert not check_type(ctx, arc(1, 1, empty), ty)


def test_watchdog_is_not_a_completed_input(monkeypatch):
    driver, specs = run.load("imp")
    evaluate_bool = pbt._eval_bool

    def timeout(program, env, budget):
        # Input validation still runs normally. Simulate a watchdog firing
        # only when the runner starts evaluating the command property.
        if getattr(program, "body", None) is not None:
            tail = program
            while hasattr(tail, "body"):
                tail = tail.body
            if (
                isinstance(tail, Application)
                and isinstance(tail.fun, Application)
                and tail.fun.fun == Var(specs["ceval_deterministic"].name)
            ):
                return None, "timeout after 5s"
        return evaluate_bool(program, env, budget)

    monkeypatch.setattr(pbt, "_eval_bool", timeout)
    events = list(run.trials(driver, specs["ceval_deterministic"], "tdsyn", 0, 1, lambda: None))
    result = run.summarize("imp.ceval_deterministic", events)
    assert (result["status"], result["inputs"], result["timeouts"]) == ("timeout", 0, 1)
