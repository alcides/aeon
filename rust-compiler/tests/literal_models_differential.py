"""Typed model extraction against the actual source solve_literals API."""

from aeon.core import types as Y, terms as T
from aeon.compilation.session import CompilationSession
from ast_differential import encode, decode
from core_typing_differential import ctx, n, var_entry, ref, lit, app, vr, t as ctor, ab
from tactic_state_differential import req, prelude_entries, LOC, FILE

I, B, F, S = Y.t_int, Y.t_bool, Y.t_float, Y.t_string
H, J, X, W = [n(s, i) for s, i in zip(("h", "j", "x", "w"), (103, 104, 101, 105), strict=True)]
V = vr("v", 133)


def hole(name, ty, bindings=(), constraints=(), guards=(), domain=False):
    return dict(
        name=encode("name", name),
        expected=encode("type", ty),
        bindings=[[encode("name", n), encode("type", t)] for n, t in bindings],
        constraints=[encode("liquid", p) for p in constraints],
        guards=[encode("liquid", p) for p in guards],
        refinement_domain=domain,
    )


def model_request(holes, entries=(), max_models=1, registry=None):
    q = dict(kind="literal_models", holes=holes, entries=list(entries), max_models=max_models)
    if registry is not None:
        q["registry"] = registry
    return dict(op="verification_driver", request=q)


def eq(x, y):
    return app("==", x, y)


def corpus():
    prelude = prelude_entries()
    # Determinate integer/Bool/String values, including unconstrained source
    # defaults (no query), false contracts, unsupported and exact Unicode.
    types = [
        I,
        B,
        F,
        S,
        Y.t_unit,
        ref(I, lit(True)),
        ref(I, lit(False)),
        ref(I, eq(V, lit(37))),
        ref(I, eq(V, lit(-(10**80)))),
        ref(I, app("&&", app(">", V, lit(0)), app("<", V, lit(0)))),
        ref(B, eq(V, lit(True))),
        ref(B, eq(V, lit(False))),
        ref(S, eq(V, lit(""))),
        ref(S, eq(V, lit("olá😀"))),
        ref(S, eq(V, lit("a\x00b\n"))),
        ref(S, eq(V, lit(r"\u{41}"))),
        ref(I, app("missing_symbol", V)),
        ref(I, app(">", V, lit(2))),
        ref(I, app(">", V, lit(1), lit(2))),
    ]
    for ty in types:
        yield model_request([hole(H, ty)], max_models=1)
    # Exact original #698 tiny / huge and binary Float cases. Arithmetic
    # operator spelling is the actual core source float op.
    for value in (5e-12, -5e-12, 1.234567891234567, 1e-300, 1e300, 5e-324, -5e-324, 1.7976931348623157e308):
        yield model_request([hole(H, ref(F, eq(V, lit(value))))])
    for sign in (-1, 1):
        p = app("&&", eq(app("*", V, V), lit(2.0)), app(">" if sign > 0 else "<", V, lit(0.0)))
        yield model_request([hole(H, ref(F, p))])
    # Huge ratio, exact rational rounding, lower and upper.
    for numerator, denominator in ((10**500 + 1, 10**500), (2**53 + 1, 2**53), (3, 2**1075), (-1, 2**1075), (1, 3)):
        predicate = eq(app("*", V, lit(denominator)), lit(numerator))
        yield model_request([hole(H, ref(F, predicate))])
    yield model_request([hole(H, ref(F, app("&&", app(">", V, lit(0.0)), app("<", V, lit(1e-11)))))], max_models=3)
    yield model_request([hole(H, ref(I, eq(V, lit(3)))), hole(H, ref(I, eq(V, lit(4))))], max_models=3)
    # Dependent prior witness, constraints accumulated from different holes,
    # guards, overlap fallback, model completion and exact tuple blocking.
    h, j, x, w = [vr(a.name, a.id) for a in (H, J, X, W)]
    yield model_request([hole(H, ref(I, eq(V, lit(7)))), hole(J, ref(I, eq(V, app("+", h, lit(2)))))], max_models=3)
    yield model_request(
        [hole(H, I, [(W, ref(I, eq(V, lit(9))))], [eq(h, w)]), hole(J, I, constraints=[eq(j, app("+", h, lit(1)))])]
    )
    yield model_request([hole(H, ref(I, eq(V, lit(0))), guards=[lit(False)], constraints=[eq(h, lit(5))])])
    yield model_request([hole(H, ref(I, eq(V, lit(0))), guards=[lit(True)], constraints=[eq(h, lit(5))])])
    yield model_request([hole(H, ref(I, eq(V, x)))], [var_entry(X, ref(I, eq(V, lit(11))))])
    yield model_request([hole(H, ref(I, eq(V, lit(1))))], [var_entry(H, ref(I, eq(V, lit(0))))])
    yield model_request([hole(H, ref(I, eq(V, lit(0))))], [var_entry(X, ref(I, lit(False)))])
    yield model_request([hole(H, I, constraints=[lit(True)]), hole(J, B)], max_models=2)
    yield model_request([hole(H, ref(I, eq(V, lit(1)))), hole(J, B)], max_models=2)
    yield model_request([hole(H, ref(I, eq(V, lit(1)))), hole(J, B, domain=True)])
    yield model_request([hole(H, ref(I, eq(V, lit(1)))), hole(J, Y.t_unit)])
    yield model_request([hole(H, ref(I, eq(V, lit(1))))], max_models=0)
    # Both atoms must constrain the *same* native datatype value. A
    # freshly redeclared datatype per atom would permit unrelated witnesses.
    reg = {
        "groups": {"List": ["List_nil", "List_cons"], "Nat": ["Nat_zero", "Nat_succ"]},
        "parameter_counts": {"List": 1, "Nat": 0},
        "fields": {"List_cons": ["#0", "List"], "Nat_succ": ["Nat"]},
        "measures": {"List": ["List_size"], "Nat": ["Nat_size"]},
        "structural_measures": {"List": ["List_size"], "Nat": ["Nat_size"]},
    }
    li, lb = ctor("List", I, ident=200), ctor("List", B, ident=201)
    nat = ctor("Nat")
    nil = vr("List_nil")

    def cons(head):
        return app("List_cons", head, nil)

    x_entries = [var_entry(X, li)]
    for v in (0, 7, -9):
        constraints = [eq(x, cons(lit(v)))]
        yield model_request(
            [
                hole(H, ref(I, eq(V, app("$field:List_cons:0", x))), constraints=constraints),
                hole(J, ref(I, eq(V, app("List_size", x)))),
            ],
            x_entries,
            registry=reg,
        )
    yield model_request(
        [hole(H, ref(I, eq(V, lit(1))), constraints=[eq(x, nil), app("$is:List_cons:0", x)])], x_entries, registry=reg
    )
    yield model_request(
        [hole(H, ref(I, eq(V, lit(1))), constraints=[eq(x, cons(lit(5))), app("$is:List_nil:0", x)])],
        x_entries,
        registry=reg,
    )
    yield model_request(
        [
            hole(H, ref(I, eq(V, app("$field:List_cons:0", x))), constraints=[eq(x, cons(lit(7)))]),
            hole(J, ref(B, eq(V, app("$field:List_cons:0", w))), constraints=[eq(w, cons(lit(True)))]),
        ],
        x_entries + [var_entry(W, lb)],
        registry=reg,
    )
    zero = vr("Nat_zero")
    succ = app("Nat_succ", zero)
    yield model_request(
        [hole(H, ref(I, eq(V, app("Nat_size", x))), constraints=[eq(x, succ)])], [var_entry(X, nat)], registry=reg
    )
    # Real guarded recursive reflection in the lexical context: selection
    # of the Nat branch and result contract are prepared before each atom.
    formal = n("arg", 95)
    fv = vr("arg", 95)
    fn = n("count", 96)
    recursive = app(
        "ite", app("$is:Nat_zero:0", fv), lit(0), app("+", lit(1), app("count", app("$field:Nat_succ:0", fv), ident=96))
    )
    decl = {
        "name": encode("name", fn),
        "data": {
            "category": "reflected",
            "ty": encode("type", ab(nat, I, formal)),
            "params": encode("names", [formal]),
            "body": encode("liquid", recursive),
        },
    }
    for actual, expected in ((zero, 0), (succ, 1), (app("Nat_succ", succ), 2)):
        scope = [var_entry(X, ref(nat, eq(V, actual))), decl]
        cf = app("count", x, ident=96)
        yield model_request(
            [hole(H, ref(I, eq(V, cf))), hole(J, ref(I, eq(V, app("+", cf, lit(1)))))], scope, registry=reg
        )
        yield model_request([hole(H, ref(I, eq(V, cf)), constraints=[eq(h, lit(expected + 1))])], scope, registry=reg)
    # Arrays use actual sequence carriers in the shared existential solver.
    array = ctor("Array", I)
    arr = app("__array_literal", lit(5), lit(9), lit(11))
    scope = [var_entry(X, array)]
    yield model_request(
        [
            hole(H, ref(I, eq(V, app("__array_get", x, lit(1)))), constraints=[eq(x, arr)]),
            hole(J, ref(I, eq(V, app("__array_size", x)))),
        ],
        scope,
    )
    yield model_request(
        [hole(H, ref(I, eq(V, app("__array_get", x, lit(1)))), constraints=[eq(x, arr), eq(h, lit(10))])], scope
    )
    # Actual nominal uninterpreted signature retained across atom boundaries.
    fn = n("weight", 119)
    token = ctor("Token")
    applied = app("weight", x, ident=119)
    entries = [var_entry(X, token), var_entry(fn, ab(token, I))]
    yield model_request([hole(H, ref(I, eq(V, applied)), constraints=[eq(applied, lit(13))])], entries)
    yield model_request(
        [hole(H, ref(I, eq(V, applied)), constraints=[eq(applied, lit(13)), eq(applied, lit(14))])], entries
    )
    # Actual proof of a rounded Float is distinct from extraction.
    # Characterize arbitrary-size exact Real ratios over a broad exponent range.
    import random

    rng = random.Random(652)
    ratios = [
        (1, 2**1075),
        (2**53 - 1, 2**1075),
        (2**53 + 3, 2**53),
        (2**1024 - 2**970, 1),
        (2**1024 - 2**971, 1),
        (-(2**1024), 1),
    ]
    for _ in range(64):
        n1 = rng.getrandbits(rng.randint(1, 1100)) + 1
        d1 = rng.getrandbits(rng.randint(1, 1100)) + 1
        ratios.append((n1 if rng.randrange(2) else -n1, d1))
    for numerator, denominator in ratios:
        yield model_request([hole(H, ref(F, eq(app("*", V, lit(denominator)), lit(numerator))))])
    # Feasibility is not a proof: UNKNOWN/untranslatable constraints retain
    # the candidate, while actual contradictions prune.
    for bindings, predicates, entries, registry in (
        ([(H, I)], [], [], None),
        ([(H, ref(I, lit(False)))], [], [], None),
        ([(H, ref(I, eq(V, lit(3))))], [eq(h, lit(4))], [], None),
        ([(H, ref(I, eq(V, lit(3))))], [eq(h, lit(3))], [], None),
        ([(H, I)], [app("unsupported", h)], [], None),
        ([(H, I)], [eq(x, nil), app("$is:List_cons:0", x)], x_entries, reg),
        ([(H, I)], [eq(x, cons(lit(9))), eq(h, app("$field:List_cons:0", x))], x_entries, reg),
    ):
        q = dict(
            kind="literal_feasible",
            entries=entries,
            bindings=[[encode("name", n), encode("type", ty)] for n, ty in bindings],
            predicates=[encode("liquid", p) for p in predicates],
        )
        if registry is not None:
            q["registry"] = registry
        yield dict(op="verification_driver", request=q)
    # Closed Float literal must be checked separately. Real 1/3 and sqrt(2)
    # cannot be represented as exact Float literals.
    for value, ty in (
        (5e-12, ref(F, app("&&", app(">", V, lit(0.0)), app("<", V, lit(1e-11))))),
        (0.0, ref(F, app(">", V, lit(0.0)))),
        (1 / 3, ref(F, eq(app("*", V, lit(3.0)), lit(1.0)))),
        (2**0.5, ref(F, eq(app("*", V, V), lit(2.0)))),
        (37, ref(I, eq(V, lit(37)))),
        (36, ref(I, eq(V, lit(37)))),
    ):
        t = T.Literal(value, F if isinstance(value, float) else I)
        yield dict(
            op="verification_driver",
            request=dict(kind="literal_satisfies", term=encode("term", t), expected=encode("type", ty)),
        )
    for ty in types + [ref(F, eq(V, lit(5e-12))), ref(F, eq(V, lit(-5e-324)))]:
        yield req(
            "tactic_step",
            T.Annotation(T.Hole(H, FILE), ty, LOC),
            ty,
            prelude,
            target=encode("name", H),
            step="choose_literal",
        )
    for ty, steps in (
        (I, ["choose_literal"]),
        (B, ["choose_literal"]),
        (F, ["choose_literal"]),
        (S, ["choose_literal"]),
        (ref(I, eq(V, lit(42))), ["choose_literal"]),
        (ref(I, app("&&", eq(V, lit(2)), app(">", V, lit(3)))), ["split", "choose_literal"]),
        (ref(F, eq(V, lit(5e-12))), ["choose_literal"]),
        (ref(F, eq(app("*", V, V), lit(2.0))), ["choose_literal"]),
        (Y.AbstractionType(X, I, ref(I, eq(V, lit(3)))), ["constructor", "choose_literal"]),
        (Y.AbstractionType(X, I, ref(I, eq(V, x))), ["constructor", "choose_literal"]),
    ):
        yield dict(
            op="verification_driver",
            request=dict(kind="explicit_tactics", expected=encode("type", ty), entries=prelude, steps=steps),
        )


def oracle(r):
    from aeon.synthesis.grammar.nonterminals import ExpressionDomain
    from aeon.synthesis.modules.tdsyn.worklist import TypedHole
    from aeon.synthesis.modules.tdsyn.smt_solve import solve_literals, literal_satisfies

    q = r["request"]
    if q["kind"] == "literal_satisfies":
        return {"satisfies": literal_satisfies(decode("term", q["term"]), decode("type", q["expected"]))}
    with CompilationSession().activate():
        from aeon.verification.constructor_registry import register_constructors, register_measures

        reg = q.get("registry", {})
        for name, ctors in reg.get("groups", {}).items():
            register_constructors(name, ctors, reg.get("parameter_counts", {}).get(name, 0), reg.get("fields", {}))
        for name, measures in reg.get("measures", {}).items():
            register_measures(name, measures, structural=reg.get("structural_measures", {}).get(name, []))
        c = ctx(q["entries"])
        if q["kind"] == "literal_feasible":
            from aeon.synthesis.modules.tdsyn.constraints import feasible

            return {
                "feasible": feasible(
                    c,
                    {decode("name", n): decode("type", ty) for n, ty in q["bindings"]},
                    [decode("liquid", p) for p in q["predicates"]],
                )
            }
        hs = [
            TypedHole(
                decode("name", h["name"]),
                decode("type", h["expected"]),
                c,
                constraints=[decode("liquid", p) for p in h["constraints"]],
                bindings={decode("name", n): decode("type", t) for n, t in h["bindings"]},
                guards=tuple(decode("liquid", p) for p in h["guards"]),
                domain=ExpressionDomain.REFINEMENT if h["refinement_domain"] else ExpressionDomain.TERM,
            )
            for h in q["holes"]
        ]
        return {
            "models": [
                [[encode("name", n), encode("term", t)] for n, t in sol.items()]
                for sol in solve_literals(hs, q["max_models"])
            ]
        }


def connected_corpus():
    from pathlib import Path
    from module_differential import fixture
    from verification_driver_differential import request

    root, repo = fixture(), Path(__file__).resolve().parents[2]
    cases = [
        "def make (x:{v:Int | v=3}):{p:Unit | true}:=unit; theorem witness:true := by (constructor; choose_literal);",
        "def make (x:{v:Int | v=3}):{p:Unit | true}:=unit; theorem witness:true := by constructor;",
        "def make (x:{v:Int | v>0 && v<0}):{p:Unit | true}:=unit; theorem witness:true := by (constructor; choose_literal);",
        "def make (x:Bool):{p:Unit | true}:=unit; theorem witness:true := by (constructor; choose_literal);",
        "def make (x:{v:Float | v=0.000000000005}):{p:Unit | true}:=unit; theorem witness:true := by (constructor; choose_literal);",
        "def make (x:{v:Float | v*v=2.0}):{p:Unit | true}:=unit; theorem witness:true := by (constructor; choose_literal);",
        "def make (x:Int):{p:Unit | true}:=unit; theorem witness:true := by (constructor; choose_literal);",
        "def make (1 x:Int):{p:Unit | true}:=print x; theorem witness:true := by (constructor; choose_literal);",
    ]
    for source in cases:
        yield request(source, root, repo)
