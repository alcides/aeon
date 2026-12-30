"""Actual Synquid finite guard vocabulary and executable realizations."""

import json
from aeon.compilation.session import CompilationSession
from aeon.core import types as Y
from aeon.synthesis.modules.synquid.guards import (
    bool_terms_from_qualifier_atoms,
    bool_pairwise_conjunctions,
    bool_triple_conjunctions,
    bool_quad_conjunctions,
)
from aeon.synthesis.modules.synquid.qualifiers import vocabulary, condition_vocabulary, realize
from aeon.synthesis.modules.tdsyn.actions import _compile_guard
from aeon.verification.constructor_registry import register_constructors, register_measures
from ast_differential import encode, decode
from core_typing_differential import ctx, n, var_entry, ref, lit, app, vr, ab, ctor_entry, t, type_entry
from search_components_differential import normalize as normalize_grammar, request
from tactic_state_differential import prelude_entries
from literal_models_differential import eq
from search_walk_differential import EMPTY

I, B, F, S = Y.t_int, Y.t_bool, Y.t_float, Y.t_string
X, YN, Z, FLAG = n("x", 910), n("y", 911), n("z", 912), n("flag", 913)
x, y, z, flag = vr("x", 910), vr("y", 911), vr("z", 912), vr("flag", 913)
v = vr("v", 133)
REL = ("<", "<=", ">", ">=", "==", "!=")


def terms(entries, atoms, guards=(), limit=None, registry=None):
    return request(
        "search_guard_terms",
        entries,
        atoms=[encode("liquid", a) for a in atoms],
        guards=[encode("liquid", g) for g in guards],
        max_terms=limit,
        registry=registry or EMPTY,
    )


def vocab(entries, goal, registry=None):
    return request("search_guard_vocabulary", entries, goal=encode("type", goal), registry=registry or EMPTY)


def corpus():
    entries = [var_entry(X, I), var_entry(YN, ref(I, app(">=", v, lit(0)))), var_entry(FLAG, B), var_entry(Z, F)]
    all_atoms = [app(op, x, y) for op in REL]
    guards = all_atoms + [
        flag,
        lit(True),
        lit(False),
        app("&&", all_atoms[0], flag),
        app("!", flag),
        app("||", all_atoms[1], app("!", flag)),
        app("&&", lit(True), app("&&", flag, flag)),
        app("==", app("+", x, lit(1)), y),
        app("missing", x),
        app("==", z, x),
    ]
    for limit in (None, 0, 1, 7, 48):
        yield terms(entries, all_atoms, guards, limit)
    for atoms in (
        [],
        [flag],
        [app("<", v, lit(0))],
        [app("||", app("<=", v, lit(0)), app("!=", x, y))],
        [app("==", x, lit(1)), app("==", x, lit(1)), app("<", x, lit(0)), app("==", lit(0), lit(1))],
        [app("==", x, y, lit(1)), app("==", x, y, ident=5), app("<", vr("out", 921), x)],
    ):
        yield terms(entries, atoms, guards)
        yield terms([], atoms, guards)
    shadow = [*entries, var_entry(n("x", 920), I), var_entry(n("y", 922), I, "uninterpreted")]
    yield terms(shadow, all_atoms, guards)
    # Typed measures, including polymorphic datatype instantiation and
    # fallback for a condition that has no scalar grammar realization.
    a = n("a", 930)
    box = n("Box", 931)
    b = t("Box", I, ident=931)
    bv = t("Box", Y.TypeVar(a), ident=931)
    decl = ctor_entry(box, [a])
    measure = n("Box_size", 932)
    value = n("box", 933)
    val = vr("box", 933)
    measured = [
        decl,
        var_entry(value, b),
        var_entry(measure, Y.TypePolymorphism(a, Y.Kind.BASE, ab(bv, I, n("b", 934)))),
        var_entry(n("wrong_measure", 935), ab(b, B)),
        var_entry(n("different_measure", 936), ab(I, I)),
    ]
    registry = {
        **EMPTY,
        "groups": {"Box": ["Box_make"]},
        "parameter_counts": {"Box": 1},
        "measures": {"Box": ["Box_size"]},
        "structural_measures": {"Box": ["Box_size"]},
    }
    measure_guards = [
        app("==", app("Box_size", val, ident=932), lit(0)),
        app("<=", app("+", app("Box_size", val, ident=932), lit(1)), x),
        app("&&", app("==", app("Box_size", val, ident=932), lit(0)), flag),
        app("==", app("wrong_measure", val, ident=935), lit(0)),
        app("==", app("different_measure", val, ident=936), lit(0)),
        app("!", app("==", app("Box_size", val, ident=932), lit(0))),
    ]
    yield terms(entries + measured, measure_guards, measure_guards, registry=registry)
    # Vocabulary uses exact source qualifier harvesting and sort checks;
    # all tests below compare the unordered actual finite sets.
    max_goal = ref(I, app("&&", app("&&", app(">=", v, x), app(">=", v, y)), app("||", eq(v, x), eq(v, y))))
    for goal in (
        max_goal,
        ref(B, eq(v, app("<", x, y))),
        ref(I, app(">=", v, lit(0))),
        I,
        ref(B, app("||", flag, app("<", x, lit(3)))),
    ):
        yield vocab(entries, goal)
        yield vocab(entries + a_small(), goal)
    yield vocab(entries + measured, ref(I, eq(v, app("Box_size", val, ident=932))), registry)
    yield vocab(entries + measured, ref(B, app("==", app("Box_size", val, ident=932), lit(0))), registry)
    # Full actual source prelude provides nontrivial typed comparison
    # signatures and standard qualifier atoms, including measure filters.
    prelude = prelude_entries()
    yield vocab(prelude + entries, max_goal)
    yield vocab(prelude + entries, ref(B, eq(v, app("<", x, y))))
    yield vocab(
        prelude + entries + measured, ref(B, eq(v, app("==", app("Box_size", val, ident=932), lit(0)))), registry
    )
    # Abstract datatype relation parameters must contribute their sorts.
    p = n("p", 940)
    u = n("u", 941)
    rel_type = ab(I, B, u)
    from aeon.core.liquid import LiquidPredicate

    rel_box = t("RelBox", I, ident=942, refinements=[LiquidPredicate((u,), app(">=", vr("u", 941), lit(0)))])
    rel_decl = ctor_entry(n("RelBox", 942), [a], [Y.Kind.BASE], [(p, rel_type)])
    yield vocab(entries + [rel_decl, var_entry(n("rb", 943), rel_box)], max_goal)
    # Scoped type variable placeholder instantiation, even if a visible
    # binding has a different concrete sort.
    tv = n("t", 945)
    tt = Y.TypeVar(tv)
    a_key = n("alpha", 946)
    yield vocab(entries + [type_entry(tv, Y.Kind.BASE), var_entry(a_key, tt)], ref(tt, eq(v, vr("alpha", 946))))


def a_small():
    return [var_entry(n("_sq_path", 960), ref(B, app(">", x, lit(0))))]


def normalize(v):
    out = normalize_grammar(v)
    # These are finite source sets. Preserve ordering only for actual
    # generated program lists, not iteration order of Python frozenset.
    for key in ("vocabulary", "condition"):
        if key in out:
            out[key] = sorted(out[key], key=lambda item: json.dumps(item, sort_keys=True, ensure_ascii=False))
    return out


def oracle(q):
    r = q["request"]
    with CompilationSession().activate():
        reg = r["registry"]
        for name, cs in reg.get("groups", {}).items():
            register_constructors(name, cs, reg["parameter_counts"].get(name, 0), reg["fields"])
        for name, ms in reg.get("measures", {}).items():
            register_measures(name, ms, structural=reg.get("structural_measures", {}).get(name, []))
        context = ctx(r["entries"])
        if r["kind"] == "search_guard_vocabulary":
            goal = decode("type", r["goal"])
            return normalize(
                {
                    "vocabulary": [encode("liquid", a) for a in vocabulary(context, goal)],
                    "condition": [encode("liquid", a) for a in condition_vocabulary(context, goal)],
                }
            )
        atoms = frozenset(decode("liquid", a) for a in r["atoms"])
        guards = [decode("liquid", g) for g in r["guards"]]

        def pack(ts):
            return [encode("term", t) if t is not None else None for t in ts]

        return normalize(
            {
                "terms": pack(bool_terms_from_qualifier_atoms(context, atoms, max_terms=r["max_terms"])),
                "pairs": pack(bool_pairwise_conjunctions(context, atoms)),
                "triples": pack(bool_triple_conjunctions(context, atoms)),
                "quads": pack(bool_quad_conjunctions(context, atoms)),
                "realized": pack(realize(context, g) for g in guards),
                "compiled": pack(_compile_guard(context, g) for g in guards),
            }
        )
