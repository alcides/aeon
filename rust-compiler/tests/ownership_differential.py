"""Independent QTT usage, ownership and linked-core linearity comparison.

Facts are compared per runtime AST occurrence, not by structural equality.
Loan/branch set iteration has no source ordering contract; compare the
complete diagnostic multiset, preserving locations within each diagnostic.
"""

import itertools
import random
from pathlib import Path

from aeon.core import terms as T, types as Y, multiplicity as M
from aeon.errors import (
    BorrowingError,
    ClosureOwnershipError,
    ErasedUsedAtRuntimeError,
    LinearBranchMismatchError,
    LinearTypeNotBoundLinearlyError,
    LinearUnusedError,
    LinearUsedTooManyTimesError,
)
from aeon.typechecking import linearity as Q, ownership as O, context as C
from ast_differential import encode, decode, encode_location
from core_typing_differential import n, t, v, ref, lit, ctx, ctor_entry, var_entry, sort_json


def name(x):
    return encode("name", x)


def roots(xs):
    return sort_json([name(x) for x in xs])


def ty(x):
    return encode("type", x) if x is not None else None


def own(x):
    return dict(
        owned=x.owned,
        result=own(x.result) if x.result is not None else None,
        borrows=roots(x.borrows),
        parameter=name(x.parameter) if x.parameter is not None else None,
    )


def dec_own(x):
    return O.Ownership(
        x["owned"],
        dec_own(x["result"]) if x["result"] is not None else None,
        frozenset(decode("name", n) for n in x["borrows"]),
        decode("name", x["parameter"]) if x["parameter"] is not None else None,
    )


def moves(x):
    if isinstance(x, Q._Mismatch):
        return dict(tag="mismatch", then_uses=x.then_uses, else_uses=x.else_uses)
    if isinstance(x, Q._Deferred):
        return dict(tag="deferred", minimum=encode("mult", x.minimum))
    if isinstance(x, Q._Bottom):
        return dict(tag="bottom")
    return dict(tag="exact", mult=encode("mult", x))


def usage(x):
    if isinstance(x, Q._BorrowAccess):
        return dict(moves=moves(x.moves), read=dict(after_move=x.after_move, captured=x.captured))
    return dict(moves=moves(x), read=None)


def dec_usage(x):
    m = x["moves"]
    mv = {
        "exact": lambda: decode("mult", m["mult"]),
        "mismatch": lambda: Q._Mismatch(m["then_uses"], m["else_uses"]),
        "deferred": lambda: Q._Deferred(decode("mult", m["minimum"])),
        "bottom": lambda: Q._BOTTOM,
    }[m["tag"]]()
    return Q._BorrowAccess(mv, **x["read"]) if x["read"] is not None else mv


def tally(us, cs):
    return dict(
        uses=sort_json([[name(n), usage(u)] for n, u in us.items()]),
        counts=sort_json([[name(n), c] for n, c in cs.items()]),
    )


def dec_tally(x):
    return ({decode("name", n): dec_usage(u) for n, u in x["uses"]}, {decode("name", n): c for n, c in x["counts"]})


def detail(e):
    if isinstance(e, BorrowingError):
        return dict(kind="borrowing", reason=e.reason)
    if isinstance(e, ClosureOwnershipError):
        return dict(kind="closure_ownership", reason=e.reason)
    if isinstance(e, LinearUnusedError):
        return dict(kind="unused", declared=encode("mult", e.declared))
    if isinstance(e, LinearUsedTooManyTimesError):
        return dict(
            kind="duplicated",
            declared=encode("mult", e.declared),
            actual_uses=e.actual_uses,
            cause=e.cause,
            use_locations=[encode_location(l) for l in e.use_locations],
        )
    if isinstance(e, ErasedUsedAtRuntimeError):
        return dict(kind="erased", use_locations=[encode_location(l) for l in e.use_locations])
    if isinstance(e, LinearTypeNotBoundLinearlyError):
        return dict(kind="linear_type", type_name=name(e.type_name), declared=encode("mult", e.declared))
    if isinstance(e, LinearBranchMismatchError):
        return dict(kind="branch", then_uses=e.then_uses, else_uses=e.else_uses)
    raise AssertionError(type(e))


def diagnostic(e):
    return dict(
        name=name(e.name),
        term_loc=encode_location(e.term.loc),
        position=encode_location(e.position()),
        detail=detail(e),
    )


def binder(u, quantity, count):
    x = n("x", 74)
    term = T.Abstraction(x, T.Var(x))
    errors = []
    Q._check_binder(x, quantity, {x: u}, {x: count}, term, errors)
    if not errors:
        return None
    assert len(errors) == 1
    e = errors[0]
    if isinstance(e, BorrowingError):
        return dict(
            tag={
                "the owner has already been consumed": "borrow_after_move",
                "a closure capture must be read-only or consumed exactly once": "borrow_capture",
                "a borrowed parameter cannot be consumed or transferred as an owned value": "borrow_transfer",
            }[e.reason]
        )
    if isinstance(e, ErasedUsedAtRuntimeError):
        return dict(tag="erased", use_locations=bool(e.use_locations))
    if isinstance(e, LinearBranchMismatchError):
        return dict(tag="branch", then_uses=e.then_uses, else_uses=e.else_uses)
    if isinstance(e, LinearUnusedError):
        return dict(tag="unused")
    assert isinstance(e, LinearUsedTooManyTimesError)
    return dict(tag="duplicated", actual_uses=e.actual_uses, scaled=e.cause == "scaled-to-omega")


def analyze(term, context, full):
    initial = dict(context.vars()) if context is not None else {}
    linear = (
        frozenset(e.name for e in context.entries if isinstance(e, C.TypeConstructorBinder) and e.linear)
        if context is not None
        else frozenset()
    )
    facts = O.OwnershipFacts(linear, Q._is_native_ffi_call)
    walker = Q._Walker(initial, [], frozenset(initial), linear, facts)

    def reads(body):
        us, _ = walker.tally(body)
        return frozenset(n for n, u in us.items() if isinstance(u, Q._BorrowAccess) and u.moves is M.M0)

    facts.read_captures = reads
    try:
        facts.infer(term, initial)
        result = dict(
            tally=tally(*walker.tally(term)),
            diagnostics=sort_json([diagnostic(e) for e in Q.check_linearity(term, context)]),
        )
        if full:
            entries = []

            def walk(t):
                entries.append(
                    dict(
                        value=own(facts.values[id(t)]),
                        ty=ty(facts.types.get(id(t))),
                        refs=roots(facts.references[id(t)]),
                        borrow_roots=roots(facts.borrow_roots(t)),
                    )
                )
                match t:
                    case T.Annotation(expr, _):
                        walk(expr)
                    case T.Application(fun, arg):
                        walk(fun)
                        walk(arg)
                    case (
                        T.Abstraction(_, body)
                        | T.TypeApplication(body, _)
                        | T.RefinementApplication(body, _)
                        | T.TypeAbstraction(_, _, body)
                        | T.RefinementAbstraction(_, _, body)
                    ):
                        walk(body)
                    case T.Let(_, val, body, _, _) | T.Rec(_, _, val, body, _, _, _):
                        walk(val)
                        walk(body)
                    case T.If(cond, yes, no):
                        walk(cond)
                        walk(yes)
                        walk(no)

            walk(term)
            result.update(
                facts=entries,
                linear_types=roots(linear),
                borrowed_functions=roots(facts.borrowed_functions),
                origins=sort_json([[name(n), name(o)] for n, o in facts.origins.items()]),
                recursive=sort_json([[name(n), own(o)] for n, o in facts.recursive.items()]),
                bindings=sort_json(
                    [
                        [name(n), dict(ty=ty(b.ty), value=own(b.ownership), quantity=encode("mult", b.quantity))]
                        for n, b in facts.bindings.items()
                    ]
                ),
            )
        return result
    except (ValueError, AssertionError, KeyError) as e:
        return dict(error=type(e).__name__)


def connected(context, term):
    return dict(stage="linearity", result=analyze(term, context, False))


def oracle(r):
    req = r["request"]
    k = req["kind"]

    def conv(f):
        try:
            return f()
        except (ValueError, KeyError) as e:
            return dict(error=type(e).__name__)

    if k == "shape":
        fs = O.OwnershipFacts(frozenset(decode("name", x) for x in req["linear_types"]), Q._is_native_ffi_call)
        t = decode("type", req["ty"]) if req["ty"] is not None else None
        o = dec_own(req["value"])
        other = dec_own(req["other"])
        formal = decode("name", req["formal"]) if req["formal"] is not None else None
        loans = frozenset(decode("name", x) for x in req["loans"])
        q = decode("mult", req["quantity"])
        return dict(
            can_retain=O.can_retain(t),
            from_type=own(fs.from_type(t)),
            linear=own(fs.from_type(t, linear=True)),
            external=own(fs.external_type(t)),
            recursive=own(fs.recursive_shape(o, t)),
            specialize=own(fs.specialize(o, t)),
            fits=fs.fits(o, t, q),
            has=fs.has_ownership(o),
            merge=own(O.merge(o, other)),
            substitute=own(o.substitute(formal, loans)),
            borrowing=own(o.borrowing(loans)),
            retaining=own(o.retaining()),
        )
    if k == "usage":
        a, b = dec_usage(req["left"]), dec_usage(req["right"])
        s = decode("mult", req["scale"])
        q = decode("mult", req["quantity"])
        x = n("x", 74)
        c = req["count"]
        d = req["else_count"]
        return dict(
            add=conv(lambda: usage(Q._add_usage(a, b))),
            scale=conv(lambda: usage(Q._scale_usage(s, a))),
            branch=conv(lambda: usage(Q._branch_merge({x: a}, {x: c}, {x: b}, {x: d})[0][x])),
            binder=binder(a, q, c),
        )
    if k == "tally":
        a, ac = dec_tally(req["left"])
        b, bc = dec_tally(req["right"])
        s = decode("mult", req["scale"])
        x = decode("name", req["alias"])
        y = decode("name", req["target"])
        return dict(
            add=conv(lambda: tally(Q._tally_add(a, b), Q._counts_add(ac, bc))),
            scale=conv(lambda: tally(Q._tally_scale(s, a), Q._counts_scale(s, ac))),
            branch=conv(lambda: tally(*Q._branch_merge(a, ac, b, bc))),
            alias=conv(lambda: tally(*Q._alias_project(a, ac, x, T.Var(y)))),
            drop=tally(*Q._drop(a, ac, x)),
        )
    assert k == "analyze"
    return analyze(decode("term", req["term"]), ctx(req["entries"]) if req["entries"] is not None else None, True)


def request(**kwargs):
    return dict(op="ownership", request=kwargs)


def arrow(domain, result, mult=M.MOmega, formal=None):
    return Y.AbstractionType(formal or n("a", 42), domain, result, multiplicity=mult)


def corpus():
    rng = random.Random(4372)
    names = [n("a", 1), n("b", 2), n("c", 3), n("a", 3)]
    ms = [M.M0, M.M1, M.MN, M.MOmega, M.MBorrow]
    owner = t("Resource", ident=8)
    unowned = t("List", Y.t_int)
    types = [
        None,
        Y.t_int,
        Y.t_bool,
        Y.t_float,
        Y.t_string,
        Y.t_unit,
        owner,
        t("Resource", ident=9),
        unowned,
        Y.top,
        v("a"),
        ref(owner, lit(True)),
        Y.TypePolymorphism(n("a"), Y.Kind.BASE, Y.t_int),
        Y.ExistentialType(((n("tmp", 20), Y.t_int),), owner),
    ]
    types.extend(
        arrow(a, b, m)
        for a, b, m in itertools.product([Y.t_int, owner], [Y.t_int, owner, unowned, arrow(owner, unowned, M.M1)], ms)
    )

    def random_shape(depth=0):
        return O.Ownership(
            rng.choice([True, False]),
            random_shape(depth + 1) if depth < 3 and rng.randrange(3) != 0 else None,
            frozenset(rng.sample(names, rng.randrange(3))),
            rng.choice([None, *names]),
        )

    for _ in range(500):
        yield request(
            kind="shape",
            linear_types=roots(frozenset({owner.name})),
            ty=ty(rng.choice(types)),
            value=own(random_shape()),
            other=own(random_shape()),
            formal=name(f) if (f := rng.choice([None, *names])) else None,
            loans=roots(rng.sample(names, rng.randrange(3))),
            quantity=encode("mult", rng.choice(ms)),
        )
    move_options = [*ms[:4], Q._BOTTOM, Q._Mismatch(1, 2), Q._Mismatch(0, 1), *(Q._Deferred(m) for m in ms[:4])]
    options = [
        *move_options,
        *(Q._BorrowAccess(m, a, c) for m, a, c in itertools.product(move_options, [False, True], [False, True])),
    ]
    for _ in range(1200):
        yield request(
            kind="usage",
            left=usage(rng.choice(options)),
            right=usage(rng.choice(options)),
            scale=encode("mult", rng.choice(ms)),
            quantity=encode("mult", rng.choice(ms)),
            count=rng.randrange(5),
            else_count=rng.randrange(5),
        )

    # Distinct diagnostic counts, erased scaling, missing keys, sticky Bottom,
    # alias projection and branch-dependent deferred lower bounds.
    def random_tally():
        return tally(
            {n: rng.choice(options) for n in rng.sample(names, rng.randrange(5))},
            {n: rng.randrange(5) for n in rng.sample(names, rng.randrange(5))},
        )

    for _ in range(350):
        yield request(
            kind="tally",
            left=random_tally(),
            right=random_tally(),
            scale=encode("mult", rng.choice(ms)),
            alias=name(rng.choice(names)),
            target=name(rng.choice(names)),
        )
    x, y, f, g, z = names + [n("z", 5)]
    read, move, share, consume, make = [n(s, 0) for s in ["read", "move", "share", "consume", "make"]]
    create = ctor_entry(owner.name)
    create["data"]["linear"] = True
    entries = [
        create,
        var_entry(read, arrow(owner, Y.t_int, M.MBorrow)),
        var_entry(move, arrow(owner, Y.t_int, M.M1)),
        var_entry(share, arrow(owner, Y.t_int, M.MOmega)),
        var_entry(consume, arrow(Y.t_int, Y.t_int, M.M1)),
        var_entry(make, arrow(Y.t_int, owner, M.MOmega)),
        var_entry(n("native", 0), arrow(Y.t_string, Y.top)),
    ]

    # The source checker sees actual core syntax, not precomputed classifications.
    def var(n):
        return T.Var(n)

    def integer(i=0):
        return T.Literal(i, Y.t_int)

    def call(f, *args):
        for a in args:
            f = T.Application(f, a)
        return f

    def let(n, value, body, m=M.MOmega):
        return T.Let(n, value, body, multiplicity=m)

    def lam(n, body, ty):
        return T.Annotation(T.Abstraction(n, body), ty)

    cond = T.Literal(True, Y.t_bool)
    owned = call(var(make), integer())
    read_x = call(var(read), var(x))
    move_x = call(var(move), var(x))
    partial = lam(y, read_x, arrow(Y.t_int, Y.t_int, M.MOmega))
    owning = lam(y, move_x, arrow(Y.t_int, Y.t_int, M.MOmega))
    bodies = [
        var(x),
        integer(),
        T.Hole(n("hole")),
        T.If(cond, var(x), integer()),
        T.If(cond, var(x), var(x)),
        read_x,
        move_x,
        call(var(share), var(x)),
        let(y, read_x, move_x),
        let(y, move_x, read_x),
        let(y, var(x), call(var(move), var(y))),
        let(y, var(x), let(z, call(var(move), var(y)), read_x)),
        let(f, partial, let(z, call(var(f), integer()), move_x)),
        let(z, let(f, partial, call(var(f), integer())), move_x),
        let(f, owning, call(var(f), integer())),
        let(f, owning, integer()),
        partial,
        owning,
        call(var(n("native", 0)), T.Literal("x", Y.t_string)),
        T.TypeApplication(var(x), Y.t_int),
    ]
    for m, body, with_context in itertools.product(ms, bodies, [False, True]):
        term = let(x, owned if with_context else integer(), body, m)
        yield request(kind="analyze", term=encode("term", term), entries=entries if with_context else None)
        yield request(
            kind="analyze",
            term=encode("term", lam(x, body, arrow(owner if with_context else Y.t_int, Y.t_int, m))),
            entries=entries if with_context else None,
        )
    for _ in range(140):
        body = rng.choice(bodies)
        for _ in range(3):
            body = rng.choice(
                [
                    T.If(cond, body, rng.choice(bodies)),
                    let(rng.choice([y, f, g, z]), rng.choice(bodies), body, rng.choice(ms)),
                    call(var(consume), body),
                    T.Annotation(body, Y.t_int),
                ]
            )
        yield request(kind="analyze", term=encode("term", let(x, owned, body, rng.choice(ms))), entries=entries)

    # Opaque recursive type and real mutually recursive function shape fixed point.
    ft = arrow(Y.t_int, Y.top, formal=y)
    yield request(kind="analyze", term=encode("term", T.Rec(f, ft, T.Abstraction(y, var(f)), integer())), entries=None)
    closure_ty = arrow(Y.t_int, Y.t_int, formal=z)
    maker_ty = arrow(Y.t_int, closure_ty, formal=y)
    made = let(x, owned, T.Abstraction(z, move_x), M.M1)
    for q in ms:
        a = T.Rec(
            f,
            maker_ty,
            T.Abstraction(y, call(var(g), var(y))),
            T.Rec(
                g,
                maker_ty,
                T.Abstraction(y, T.If(cond, call(var(f), var(y)), made)),
                let(z, call(var(f), integer()), call(var(z), integer()), q),
                companions=(T.MutualCompanion(f, maker_ty),),
                mutual_group_id=1,
            ),
            companions=(T.MutualCompanion(g, maker_ty),),
            mutual_group_id=1,
        )
        yield request(kind="analyze", term=encode("term", a), entries=entries)
    # Full curried resource call takes a later observation before moving the
    # owner; passing a still-live loan in the same call is a different case.
    curried = n("curried", 0)
    borrow_callback = n("callback", 0)
    for pm in [M.M1, M.MBorrow, M.MOmega]:
        more = entries + [
            var_entry(curried, arrow(owner, arrow(Y.t_int, Y.t_int, pm), M.M1)),
            var_entry(borrow_callback, arrow(closure_ty, Y.t_int, pm)),
        ]
        for b in [
            call(var(curried), var(x), read_x),
            call(var(curried), var(x), move_x),
            let(f, partial, call(var(borrow_callback), var(f))),
            call(var(borrow_callback), partial),
            call(var(borrow_callback), owning),
        ]:
            yield request(kind="analyze", term=encode("term", let(x, owned, b, M.M1)), entries=more)


def connected_corpus():
    from desugar_differential import corpus as sources

    prototype = next(iter(sources()))
    # Actual source path: parse, elaborate, lower and bind first; then compare
    # the separate native and Python linearity checks, not SMT acceptance.
    programs = []
    for q, body in itertools.product(
        ["0 ", "1 ", "", "n "],
        ["a", "42", "a+a", "if true then a else 0", "if true then a else a", "let b:=a in b+b", "?goal"],
    ):
        programs.append(f"def main(i:Int):Int:=let {q}a:=5 in {body};")
    for body in [
        "let read := Array.get arr in read 0 + read 1",
        "let read: (i:Int)->Int := fun i=>Array.length arr+i in read 0+read 1",
        "let read:=Array.get arr in let alias:=read in alias 0+read 1",
        "let read:=Array.get arr in let n:=read 0 in let _:=Array.dispose arr in n",
        "let read:=Array.get arr in let _:=Array.dispose arr in read 0",
        "let 1 alias:=arr in let read:=Array.get alias in let n:=read 0 in let _:=Array.dispose arr in n",
    ]:
        programs.append(f"import Array; def main(_:Int):Int:=let 1 arr:=#[5,9] in {body};")
        programs.append(
            f"import Array; def main(_:Int):Int:=let 1 arr:=#[5,9] in let n:=({body}) in let _:=Array.dispose arr in n;"
        )
    programs.extend(
        [
            "import Array; def leak (borrow f:(i:Int)->Int):(i:Int)->Int:=f; def main(_:Int):Int:=0;",
            "import Array; def leak (borrow arr:(Array Int)):(i:Int)->Int:=let read:(i:Int)->Int:=fun i=>Array.length arr in read; def main(_:Int):Int:=0;",
            "def twice (1 a:Int):Int:=a+a; def main(_:Int):Int:=0;",
            "def f (borrow a:Int):Int:=a; def main(_:Int):Int:=0;",
            "def f (1 a:Int)(1 b:Int):Int:=a+b; def main(_:Int):Int:=0;",
            "def f (1 a:Int)(1 b:Int):Int:=a; def main(_:Int):Int:=0;",
            'def f(1 x:Int):Int:=native "x"; def main(_:Int):Int:=0;',
            'def f(1 x:Int):Int:=if true then native "x" else x; def main(_:Int):Int:=0;',
            "def f(1 x:Int):Int:=x+?hole; def main(_:Int):Int:=0;",
            "def f(1 x:Int):Int:=x+x+?hole; def main(_:Int):Int:=0;",
        ]
    )
    factory = "def make (_:Int):(x:Int)->Int:=let 1 arr:=#[5,9] in fun x=>Array.consume Array.sum arr;"
    for q in ["1 ", ""]:
        programs.append("import Array; " + factory + f"def main(_:Int):Int:=let {q}f:=make 0 in f 0;")
        programs.append(
            "import Array; "
            + factory
            + f"def keep : forall a:*, (1 value:a)->a:=Λa:*=>fun value=>value; def main(_:Int):Int:=let {q}f:=keep (make 0) in f 0;"
        )
        programs.append(f"""import Array; mutual
        def first(n:Int):(i:Int)->Int:=second n;
        def second(n:Int):(i:Int)->Int:=if n>0 then first(n-1) else let 1 arr:=#[5,9] in fun i=>Array.consume Array.sum arr;
        end
        def main(_:Int):Int:=let {q}f:=first 1 in f 0;""")
    programs.extend(
        [
            "import List; def main(_:Int):Int:=let values:=List.append [1,2] [3] in List.length values+List.length values;",
            "import Array; def make(n:Int):(x:Int)->Int:=if n>0 then let f:=make(n-1) in fun x=>f 0+f 1 else let 1 arr:=#[5,9] in fun x=>Array.consume Array.sum arr; def main(_:Int):Int:=let 1 f:=make 1 in f 0;",
            "import Array; def main(_:Int):Int:=let 1 arr:=#[5,9] in let 1 update:=Array.set arr in Array.consume Array.sum(update 0 7);",
            "import Array; def main(_:Int):Int:=let 1 arr:=#[5,9] in let 1 update:=Array.set arr in Array.consume Array.sum(update (Array.length arr-1) 7);",
            "import Array; def twice(borrow f:(i:{j:Int|j>=0 && j<2})->Int):Int:=let alias:=f in alias 0+f 1; def main(_:Int):Int:=let 1 arr:=#[5,9] in let n:=twice (Array.get arr) in let _:=Array.dispose arr in n;",
        ]
    )
    # Frozen array_borrowing_test.py controls: later argument observations
    # occur before ownership transfer, unlike moves/aliases in the same call.
    programs.extend(
        [
            "import Array; def main(_:Int):Int:=let 1 xs:=#[5,9] in let 1 updated:=Array.set xs (Array.length xs-1) (Array.get xs 0) in Array.take updated 1;",
            "import Array; def same(borrow left:(Array Int))(borrow right:(Array Int)):Bool:=Array.length left=Array.length right; def main(_:Int):Int:=let 1 arr:=#[5,9] in let equal:=same arr arr in let first:=Array.get arr 0 in let 1 updated:=Array.set arr 0 (first+1) in let result:=if equal then Array.get updated 0 else 0 in let _:=Array.dispose updated in result;",
            "import Array; def early(1 arr:(Array Int)):(index:Int)->Int:=let _:=Array.dispose arr in fun index=>index; def main(_:Int):Int:=let 1 arr:=#[5,9] in early arr (Array.length arr);",
            "def early(1 value:Int):(index:Int)->Int:=let n:=value+1 in fun index=>n+index; def main(_:Int):Int:=early 3 4;",
            "import Array; def finish(1 xs:(Array Int))(n:Int):Int:=let _:=Array.dispose xs in n; def invoke(f:(1 xs:(Array Int))->(n:Int)->Int)(1 xs:(Array Int)):Int:=f xs (Array.length xs); def main(_:Int):Int:=invoke finish #[5,9];",
        ]
    )
    alias_prelude = "import Array; def own_then_read(1 left:(Array Int))(borrow right:(Array Int)):Int:=let n:=Array.length right in let _:=Array.dispose left in n; def read_then_own(borrow left:(Array Int))(1 right:(Array Int)):Int:=let n:=Array.length left in let _:=Array.dispose right in n;"
    for body in [
        "own_then_read arr arr",
        "read_then_own arr arr",
        "own_then_read arr (Array.set arr 0 7)",
        "Array.consume Array.sum (Array.set arr (let _:=Array.dispose arr in 0) 7)",
    ]:
        programs.append(alias_prelude + f"def main(_:Int):Int:=let 1 arr:=#[5,9] in {body};")
    for source in programs:
        yield {
            **prototype,
            "request": {
                **prototype["request"],
                "source": source,
                "package": str(Path(__file__).resolve().parents[2] / "aeon"),
                "lower": True,
                "bind_result": True,
                "check_linearity": True,
                "wellformed": False,
                "subtyping": False,
            },
        }
