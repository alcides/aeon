"""Actual source recursive hypotheses and eager fold production family."""

from aeon.compilation.session import CompilationSession
from aeon.errors import CoreWellformnessError
from aeon.core.multiplicity import M1
from aeon.core import terms as T, types as Y
from aeon.synthesis.modules.synquid.functions import recursive_context
from aeon.synthesis.modules.tdsyn import actions as A, constraints as C
from aeon.synthesis.modules.tdsyn.helpers import make_skip_fn
from aeon.synthesis.modules.tdsyn.library import clear_component_library_cache
from aeon.synthesis.modules.tdsyn.synthesizer import TDSynSynthesizer
from aeon.utils.name import fresh_counter
from aeon.verification.constructor_registry import register_constructors, register_measures
from ast_differential import encode, decode
from core_typing_differential import ctx, n, var_entry, ref, lit, app, vr, ab, ctor_entry, t
from literal_models_differential import eq
from search_components_differential import normalize as normalize_grammar, policy, request, pack_productions
from search_worklist_differential import typed, decode_hole
from search_walk_differential import EMPTY, walk, root, run_walk, decode_partial

I, B = Y.t_int, Y.t_bool
V = vr("v", 133)
H = n("h", 701)


def fold(entries, goal, registry, *, eager=False, skip=None, domain=False, **kwargs):
    return request(
        "search_recursive_fold",
        entries,
        hole=typed(H, goal, domain=domain, **kwargs),
        eager=eager,
        policy=skip or policy(),
        registry=registry,
    )


def context_request(entries, program, target, names, registry=None, *, direct=False, recursion=False):
    return request(
        "search_recursive_context",
        entries,
        program=encode("term", program),
        names=[encode("name", name) for name in names],
        policy=policy(target, recursion),
        direct=direct,
        registry=registry or EMPTY,
    )


def corpus():
    # A constructor with one scalar and one recursive argument, several
    # variables in exact lexical order, and a decreasing hypothesis with
    # two distinct recursive arguments. Source may produce up to 8 folds.
    data = t("List", I, ident=810)
    decl = ctor_entry(n("List", 810), [n("a", 811)])
    nil, cons, both = n("List_nil", 812), n("List_cons", 813), n("List_both", 814)
    dec, rec = n("dec", 815), n("List_rec", 816)
    scalar, other, tail, xs, ys = n("hd", 817), n("other", 818), n("tail", 819), n("xs", 820), n("ys", 821)
    formal = n("size_arg", 822)
    less = ref(I, app("<", V, lit(10)))
    reg = {
        **EMPTY,
        "groups": {"List": ["List_nil", "List_cons", "List_both"]},
        "parameter_counts": {"List": 1},
        "fields": {"List_cons": ["#0", "List"], "List_both": ["List", "List"]},
    }
    declarations = [
        decl,
        var_entry(nil, data),
        var_entry(cons, ab(I, ab(data, data, n("tl", 823)), n("hd", 824))),
        var_entry(both, ab(data, ab(data, data, n("rhs", 825)), n("lhs", 826))),
    ]
    dec_type = ab(data, ab(data, ab(less, data, formal), n("second", 828)), n("first", 827))
    functions = [var_entry(dec, dec_type), var_entry(rec, dec_type)]
    values = [
        var_entry(xs, data),
        var_entry(ys, data),
        var_entry(tail, data),
        var_entry(scalar, ref(I, eq(V, lit(3)))),
        var_entry(other, ref(I, eq(V, lit(12)))),
    ]
    entries = declarations + functions + values
    for eager in (False, True):
        yield fold(entries, data, reg, eager=eager)
        yield fold(entries, data, reg, eager=eager, skip=policy(unavailable=(both,)))
        yield fold(entries, data, reg, eager=eager, skip=policy(unavailable=(dec,)))
        yield fold(entries, data, reg, eager=eager, skip=policy(unavailable=(scalar, other)))
        yield fold(declarations + functions + values[:1], data, reg, eager=eager)
        yield fold(declarations + functions + values[:2], data, reg, eager=eager)
        yield fold(declarations + functions, data, reg, eager=eager)
        yield fold(declarations + functions + values, data, reg, eager=eager, domain=True)
        yield fold(entries, t("List", B, ident=810), reg, eager=eager)
        yield fold(entries, I, reg, eager=eager)
        yield fold(entries, ref(data, lit(False)), reg, eager=eager)
        yield fold(entries, ref(data, lit(True)), reg, eager=eager)
        yield fold(declarations + values + [var_entry(dec, ab(data, data))], data, reg, eager=eager)

    # Ordinary source lazy path bypasses constructor priority on these
    # seeds, and then checks a real closed fold before any RNG shuffle.
    def one(a, r, name):
        return Y.AbstractionType(name, a, r, multiplicity=M1)

    owned_declarations = [
        decl,
        var_entry(nil, data),
        var_entry(cons, one(I, one(data, data, n("tl", 823)), n("hd", 824))),
        var_entry(both, one(data, one(data, data, n("rhs", 825)), n("lhs", 826))),
    ]
    owned_dec = one(data, one(data, one(less, data, formal), n("second", 828)), n("first", 827))
    owned_entries = owned_declarations + [var_entry(dec, owned_dec)] + values
    for seed in (2, 15, 20, 22):
        for skip in (policy(), policy(unavailable=(dec,))):
            yield walk(entries, root(data), seed, first_index=0, registry=reg, skip=skip)
            yield walk(owned_entries, root(data), seed, first_index=0, registry=reg, skip=skip)
    # Source recursive_context direct and prepare_context: exact prior
    # binding, lexical position and metric-bearing declaration.
    f, fn, nn = n("f", 840), n("n", 841), n("actual_n", 842)
    schema = ab(ref(I, app(">=", V, lit(0))), ref(I, app(">=", V, lit(0))), fn)
    prog = T.Rec(f, schema, T.Abstraction(nn, T.Hole(H)), T.Literal(True, B), decreasing_by=(T.Var(nn),))
    prior = [var_entry(f, schema), var_entry(nn, I), var_entry(n("f", 844), I)]
    yield context_request(prior, prog, f, (f, nn, n("f", 844)))
    yield context_request(prior, prog, f, (f, nn, n("f", 844)), direct=True)
    no_metric = T.Rec(f, schema, T.Abstraction(nn, T.Hole(H)), T.Literal(True, B))
    yield context_request(prior, no_metric, f, (f, nn))
    yield context_request(prior, no_metric, f, (f, nn), direct=True)
    yield context_request(prior, T.Literal(True, B), f, (f, nn), direct=True)
    # Multiple metrics and dependent parameter types; both caller metrics
    # remain distinct from the alpha-renamed callee tuple. Last scalar
    # argument owns the conjunction (even if it is not itself a metric).
    x, y, z = n("x", 850), n("y", 851), n("z", 852)
    ax, ay, az = n("actual_x", 853), n("actual_y", 854), n("actual_z", 855)
    schema2 = ab(I, ab(ref(I, app(">=", V, vr("x", 850))), ab(I, I, z), y), x)
    prog2 = T.Rec(
        f,
        schema2,
        T.Abstraction(ax, T.Abstraction(ay, T.Abstraction(az, T.Hole(H)))),
        T.Literal(True, B),
        decreasing_by=(T.Var(ax), T.Var(ay)),
    )
    prior2 = [var_entry(f, schema2), var_entry(ax, I), var_entry(ay, I), var_entry(az, I)]
    yield context_request(prior2, prog2, f, (f, ax, ay, az))
    # Mutual metrics use each member's own aligned formal and the
    # owner's actual entry tuple, not the companion's caller metrics.
    g, gn, actual_g = n("g", 860), n("gn", 861), n("actual_g", 862)
    gs = ab(I, ref(I, eq(V, vr("gn", 861))), gn)
    gv = T.Abstraction(actual_g, T.Literal(0, I))
    for measures in ((T.Var(actual_g),), (), (T.Var(actual_g), T.Literal(0, I))):
        companion = T.MutualCompanion(g, gs, decreasing_by=measures, formals=(actual_g,), value=gv)
        mutual = T.Rec(
            f,
            schema,
            T.Abstraction(nn, T.Hole(H)),
            T.Literal(True, B),
            decreasing_by=(T.Var(nn),),
            mutual_group_id=3,
            companions=(companion,),
        )
        yield context_request(prior + [var_entry(g, gs)], mutual, f, (f, g, nn))
    # Align renamed type polymorphic binder and actual value names.
    ta, tb = n("a", 870), n("body_a", 871)
    p_schema = Y.TypePolymorphism(ta, Y.Kind.BASE, ab(Y.TypeVar(ta), ab(I, Y.TypeVar(ta), fn), n("element", 872)))
    px = n("body_element", 873)
    body = T.TypeAbstraction(tb, Y.Kind.BASE, T.Abstraction(px, T.Abstraction(nn, T.Hole(H))))
    pp = T.Rec(f, p_schema, body, T.Literal(True, B), decreasing_by=(T.Var(nn),))
    yield context_request([var_entry(f, p_schema), var_entry(px, Y.TypeVar(tb)), var_entry(nn, I)], pp, f, (f, px, nn))
    # Actual source-compiled termination metrics, not invented schemas.
    from llvm_cpu_differential import request as source_request

    for source in [
        "def f(n:{v:Int | v>=0}):Int decreasing_by [n] := ?body;",
        "def f(n:Int)(m:Int):Int decreasing_by [n,m] := ?body;",
        "def f(n:Int):Int := ?body;",
        "inductive Nat | zero : {v:Nat | size v = 0} | succ (prev:Nat) : {v:Nat | size v = size prev + 1} + size (v:Nat) : Int\ndef f(n:Nat):Nat decreasing_by [Nat.size n] := ?body;",
        "inductive List a\n| nil : {xs:(List a) | len xs = 0}\n| cons (x:a) (xs:(List a)) : {ys:(List a) | len ys = 1 + len xs}\n+ len (xs:(List a)) : {v:Int | v >= 0}\ndef append (xs:(List a)) (ys:(List a)) : {v:(List a) | List.len v = List.len xs + List.len ys} decreasing_by [List.len xs] := ?hole;",
    ]:
        q = source_request(source)
        q["op"] = "verification_driver"
        q["request"].update(kind="search_recursive_source")
        yield q


def normalize(value):
    # Source allocator IDs for the explicitly introduced recursive_arg
    # and extract_parts anonymous refinement binders may differ after
    # actual compilation. These fixtures never declare such user names.
    ids = {}

    def visit(v):
        if isinstance(v, dict):
            if set(v) == {"text", "id"} and v["text"] in ("_sq_recursive_arg", "_"):
                key = (v["text"], v["id"])
                if key not in ids:
                    ids[key] = str(len(ids) + 1)
                return {"text": v["text"], "id": ids[key]}
            return {k: visit(x) for k, x in sorted(v.items()) if k != "family"}
        if isinstance(v, list):
            return [visit(x) for x in v]
        return v

    return visit(normalize_grammar(value))


def source_oracle(r):
    import os
    from aeon.facade.driver import AeonConfig, AeonDriver
    from aeon.synthesis.uis.api import SilentSynthesisUI
    from aeon.synthesis.identification import incomplete_functions_and_holes, get_holes_info
    from aeon.synthesis.fitness_eval import without_main_placeholder

    old, cwd = fresh_counter.counter, os.getcwd()
    fresh_counter.counter = 0
    try:
        os.chdir(r["cwd"])
        driver = AeonDriver(AeonConfig("none", SilentSynthesisUI(), 0, no_main=True, check_only=True))
        errors = driver.parse(r["path"])
        if errors:
            return {"error": "SourceRejected", "reason": str(errors)}
        with driver.session.activate():
            program = without_main_placeholder(driver.core)
            targets = incomplete_functions_and_holes(driver.typing_ctx, program)
            info = get_holes_info(driver.typing_ctx, program, Y.Top(), targets, refined_types=True)
            sites = []
            for fun, names in targets:
                for name in names:
                    goal, local = info[name]
                    before = local.type_of(fun)
                    after = TDSynSynthesizer().prepare_context(local, program, fun, driver.metadata)
                    sites.append(
                        {
                            "name": encode("name", name),
                            "function": encode("name", fun),
                            "goal": encode("type", goal),
                            "before": encode("type", before),
                            "after": encode("type", after.type_of(fun)),
                            "recursion": bool(driver.metadata.get(fun, {}).get("recursion", False)),
                        }
                    )
            return normalize({"sites": sites})
    finally:
        os.chdir(cwd)
        fresh_counter.counter = old


def oracle(q):
    r = q["request"]
    if r["kind"] == "search_recursive_source":
        return source_oracle(r)
    old = fresh_counter.counter
    fresh_counter.counter = 0
    try:
        with CompilationSession().activate():
            clear_component_library_cache()
            reg = r["registry"]
            for name, cs in reg.get("groups", {}).items():
                register_constructors(name, cs, reg["parameter_counts"].get(name, 0), reg["fields"])
            for name, ms in reg.get("measures", {}).items():
                register_measures(name, ms, structural=reg.get("structural_measures", {}).get(name, []))
            c = ctx(r["entries"])
            pol = r["policy"]
            target = decode("name", pol["target"])
            metadata = {target: {"recursion": pol["recursion"]}}
            excluded = {decode("name", name) for name in pol["unavailable"]}
            base = make_skip_fn(target, metadata)

            def skip(name):
                return name in excluded or base(name)

            if r["kind"] == "search_recursive_context":
                program = decode("term", r["program"])
                prepared = (
                    recursive_context(c, program, target)
                    if r["direct"]
                    else TDSynSynthesizer().prepare_context(c, program, target, metadata)
                )
                names = [decode("name", name) for name in r["names"]]
                return normalize(
                    {
                        "bindings": [
                            [
                                encode("name", name),
                                encode("type", prepared.type_of(name)) if prepared.type_of(name) is not None else None,
                            ]
                            for name in names
                        ],
                        "policy": {**pol, "recursion": metadata[target].get("recursion", False)},
                    }
                )
            if r["kind"] == "search_lazy_walk":
                return normalize(
                    run_walk(
                        decode_partial(r["partial"], c),
                        skip,
                        r["seed"],
                        r["max_depth"],
                        r["eager"],
                        r.get("first_index"),
                    )
                )
            hole = decode_hole(r["hole"], c)
            token = C.eager_pruning.set(r["eager"])
            try:
                return normalize({"folds": pack_productions(A.recursive_fold_candidates(hole, skip))})
            except CoreWellformnessError:
                return {"error": {"status": "unsupported", "reason": "Wellformedness"}}
            finally:
                C.eager_pruning.reset(token)
    finally:
        fresh_counter.counter = old
