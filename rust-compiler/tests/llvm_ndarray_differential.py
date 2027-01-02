"""Checked surface programs crossing the real CPU descriptor ABI."""

from llvm_cpu_differential import request


def corpus():
    pre = "open Array\nopen NDArray\n"
    for rank, dims in [(1, (4,)), (2, (2, 3)), (3, (2, 1, 3)), (2, (0, 3)), (3, (2, 0, 3))]:
        ty = f"(NDArray Int Rank{rank})"
        create = f"(full{rank} {' '.join(map(str, dims))} 7)"
        yield request(
            pre
            + f"@llvm\ndef identity(1 m:{ty}):{ty}:=m; def main(u:Int):Int:=let 1 m:=identity {create} in let n:=NDArray.count m in let _:=discard m in n;"
        )
        yield request(
            pre
            + f"@llvm\ndef change(1 m:{ty}):{ty}:=fill m 42; def main(u:Int):(Array Int):=to_array (to_1d (change {create}));"
        )
    # Typed dimensions with concrete shape facts avoid the existing
    # surface borrow/unification gap; these truly execute the descriptor.
    for rank, dims in [(1, (4,)), (2, (2, 3)), (3, (2, 1, 3)), (3, (2, 0, 3))]:
        ty = f"(NDArray Int Rank{rank})"
        facts = " && ".join([f"r.ndim={rank}", *(f"r.dimension_size {axis}={n}" for axis, n in enumerate(dims))])
        create = f"full{rank} {' '.join(map(str, dims))} 7"
        for op in ["NDArray.count m", *(f"dimension m {axis}" for axis in range(rank))]:
            yield request(
                pre
                + f"@llvm\ndef measure(borrow m:{{r:{ty}|{facts}}}):Int:={op}; def main(u:Int):Int:=let 1 m:={create} in let n:=measure m in let _:=discard m in n;"
            )
    yield request(
        pre
        + "@llvm\ndef read(borrow m:{r:(NDArray Int Rank2)|r.dimension_size 0=2 && r.dimension_size 1=3}):Int:=get2 m 1 2; def main(u:Int):Int:=let 1 m:=full2 2 3 7 in let n:=read m in let _:=discard m in n;"
    )
    yield request(
        pre
        + "@llvm\ndef reshape_fill(1 m:{r:(NDArray Int Rank2)|r.elements=6}):(NDArray Int Rank3):=let 1 flat:=to_1d m in let 1 volume:=from_1d3 flat 1 2 3 in fill volume 13; def main(u:Int):(Array Int):=to_array (to_1d (reshape_fill (full2 2 3 7)));"
    )
    for rank, dims in [(1, (4,)), (2, (2, 3)), (3, (2, 1, 3))]:
        typ = f"(NDArray Int Rank{rank})"
        indices = " ".join(str(n - 1) for n in dims)
        facts = " && ".join(f"r.dimension_size {axis} = {n}" for axis, n in enumerate(dims))
        create = f"(full{rank} {' '.join(map(str, dims))} 7)"
        yield request(
            pre
            + f"@llvm\ndef change(1 m:{{r:{typ}|{facts}}}):{typ}:=set{rank} m {indices} 42; def main(u:Int):(Array Int):=to_array (to_1d (change {create}));"
        )
        yield request(
            pre
            + f"@llvm\ndef read(1 m:{{r:{typ}|{facts}}}):Int:=take{rank} m {indices}; def main(u:Int):Int:=read {create};"
        )
    for typ, n, v in [("Float", "0.1", "0.25"), ("Bool", "false", "true")]:
        yield request(
            pre
            + f"@llvm\ndef fill_it(1 m:(NDArray {typ} Rank2))(v:{typ}):(NDArray {typ} Rank2):=fill m v; def main(u:Int):(Array {typ}):=to_array (to_1d (fill_it (full2 2 3 {n}) {v}));"
        )
    for dims in [(2, 3), (0, 7), (1, 2, 3), (2, 0, 3)]:
        rank = len(dims)
        count = 1
        for n in dims:
            count *= n
        dimstr = " ".join(map(str, dims))
        yield request(
            pre
            + f"@llvm\ndef flatten(1 m:(NDArray Int Rank{rank})):(NDArray Int Rank1):=to_1d m; def main(u:Int):(Array Int):=to_array (flatten (full{rank} {dimstr} 9));"
        )
        yield request(
            pre
            + f"@llvm\ndef reshape_it(1 m:{{r:(NDArray Int Rank1)|r.elements={count}}}):(NDArray Int Rank{rank}):=from_1d{rank} m {dimstr}; def main(u:Int):(Array Int):=to_array (to_1d (reshape_it (full1 {count} 9)));"
        )

    yield from row_corpus()
    yield from collective_corpus()
    yield from elementwise_corpus()
    yield from prefix_axis_corpus()
    yield from fusion_corpus()
    yield from schedule_corpus()
    yield from normalized_schedule_corpus()
    yield from conditional_schedule_corpus()
    yield from helper_schedule_corpus()
    yield from computed_helper_corpus()
    yield from local_helper_corpus()
    yield from shared_scalar_corpus()
    yield from scalar_result_corpus()
    yield from nested_scalar_corpus()
    yield from anonymous_helper_corpus()
    yield from ordinary_borrowed_helper_corpus()


def row_corpus():
    pre = "open Array\nopen NDArray\n"
    for rows, cols in [(0, 7), (5, 0), (1, 3), (256, 1), (257, 7), (513, 3)]:
        yield request(
            pre
            + f"@llvm\ndef rows_it(1 m:(NDArray Int Rank2))(salt:Int):(NDArray Int Rank2):=map_rows m (fun i => fun row => fill row (i+salt)); def main(u:Int):(Array Int):=to_array (to_1d (rows_it (full2 {rows} {cols} 0) 11));"
        )
    for typ, start, value in [("Int", "0", "7"), ("Float", "0.5", "1.25"), ("Bool", "false", "true")]:
        yield request(
            pre
            + f"@llvm\ndef rows_it(1 m:(NDArray {typ} Rank2))(seed:{typ}):(NDArray {typ} Rank2):=map_rows m (fun i => fun row => fill row seed); def main(u:Int):(Array {typ}):=to_array (to_1d (rows_it (full2 3 2 {start}) {value}));"
        )
    for n in [0, 1, 2, 5]:
        yield request(
            pre
            + f"@llvm\ndef rows_it(1 m:(NDArray Int Rank2))(salt:Int):(NDArray Int Rank2):=map_rows m (fun i => fun row => if i<salt then fill row (i+1) else fill row (salt-i)); def main(u:Int):(Array Int):=to_array (to_1d (rows_it (full2 4 3 9) {n}));"
        )
    yield request(
        pre
        + "@llvm\ndef rows_it(1 m:{r:(NDArray Int Rank2)|r.dimension_size 1=3}):(NDArray Int Rank2):=map_rows m (fun i => fun row => set1 row 2 (i+10)); def main(u:Int):(Array Int):=to_array (to_1d (rows_it (full2 4 3 9)));"
    )


def collective_corpus():
    pre = "open Array\nopen NDArray\n"
    for rank, dims in [(1, (4,)), (2, (2, 3)), (3, (2, 1, 3)), (1, (0,)), (2, (5, 0)), (3, (0, 7, 2))]:
        ty = f"(NDArray Int Rank{rank})"
        create = f"full{rank} {' '.join(map(str, dims))} 7"
        for combiner in ["fun a => fun x => a+x", "fun a => fun x => a-x"]:
            yield request(
                pre
                + f"@llvm\ndef fold(borrow m:{ty}):Int:=NDArray.reduce m ({combiner}) 13; def main(u:Int):Int:=let 1 m:={create} in let n:=fold m in let _:=discard m in n;"
            )
        for limit in [6, 8]:
            yield request(
                pre
                + f"@llvm\ndef select(1 m:{ty})(bound:Int):(NDArray Int Rank1):=NDArray.filter m (fun x => x>bound); def main(u:Int):(Array Int):=to_array (select ({create}) {limit});"
            )
    for typ, value, init, combine, pred in [
        ("Float", "0.25", "0.5", "fun a => fun x => a-x", "fun x => x>0.0"),
        ("Bool", "true", "false", "fun a => fun x => a||x", "fun x => x"),
    ]:
        yield request(
            pre
            + f"@llvm\ndef fold(borrow m:(NDArray {typ} Rank2)):{typ}:=NDArray.reduce m ({combine}) {init}; def main(u:Int):{typ}:=let 1 m:=full2 2 3 {value} in let n:=fold m in let _:=discard m in n;"
        )
        yield request(
            pre
            + f"@llvm\ndef select(1 m:(NDArray {typ} Rank2)):(NDArray {typ} Rank1):=NDArray.filter m ({pred}); def main(u:Int):(Array {typ}):=to_array (select (full2 2 3 {value}));"
        )
    yield request(
        pre
        + "@llvm\ndef combine(a:Int)(x:Int):Int:=a-x; @llvm\ndef fold(borrow m:(NDArray Int Rank2)):Int:=NDArray.reduce m combine 100; def main(u:Int):Int:=let 1 m:=full2 2 3 2 in let n:=fold m in let _:=discard m in n;"
    )
    yield request(
        pre
        + "@llvm\ndef even(x:Int):Bool:=x%2=0; @llvm\ndef select(1 m:(NDArray Int Rank2)):(NDArray Int Rank1):=NDArray.filter m even; def main(u:Int):(Array Int):=to_array (select (from_1d2 (from_array #[4,1,6,3,2,7]) 2 3));"
    )
    yield request(
        pre
        + "@llvm\ndef fold(borrow m:(NDArray Int Rank2))(offset:Int):Int:=NDArray.reduce m (fun a => fun x => if x>offset then a+x else a-x) 1; def main(u:Int):Int:=let 1 m:=from_1d2 (from_array #[1,2,3,4,5,6]) 2 3 in let n:=fold m 3 in let _:=discard m in n;"
    )
    yield request(
        pre
        + "@llvm\ndef select(1 m:(NDArray Int Rank3))(offset:Int):(NDArray Int Rank1):=NDArray.filter m (fun x => if x>offset then x%2=0 else false); def main(u:Int):(Array Int):=to_array (select (from_1d3 (from_array #[6,1,4,3,2,7]) 1 2 3) 2);"
    )
    yield request(
        pre
        + "@llvm\ndef fold_rows(1 m:(NDArray Int Rank2)):(NDArray Int Rank2):=map_rows m (fun i => fun row => let n:=NDArray.reduce row (fun a => fun x => a+x) i in fill row n); def main(u:Int):(Array Int):=to_array (to_1d (fold_rows (from_1d2 (from_array #[1,2,3,4,5,6]) 2 3)));"
    )
    yield request(
        pre
        + "@llvm\ndef select(1 m:(NDArray Int Rank2)):(NDArray Int Rank1):=NDArray.filter m (fun x => x%2=0); @llvm\ndef fold(borrow m:(NDArray Int Rank1)):Int:=NDArray.reduce m (fun a => fun x => a+x) 5; def main(u:Int):Int:=let 1 m:=select (from_1d2 (from_array #[1,2,3,4,5,6]) 2 3) in let n:=fold m in let _:=discard m in n;"
    )


def elementwise_corpus():
    pre = "open Array\nopen NDArray\n"
    for rank, dims in [(1, (4,)), (2, (2, 3)), (3, (2, 1, 3)), (1, (0,)), (2, (5, 0)), (3, (0, 7, 2))]:
        ty = f"(NDArray Int Rank{rank})"
        shape = " ".join(map(str, dims))
        facts = " && ".join([f"r.ndim={rank}", *(f"r.dimension_size {axis}={n}" for axis, n in enumerate(dims))])
        create = f"(full{rank} {shape} 7)"
        other = f"(full{rank} {shape} 2)"
        yield request(
            pre
            + f"@llvm\ndef map_it(1 a:{ty})(bias:Int):{ty}:=NDArray.map a (fun x => if x>bias then x-bias else x+bias); def main(u:Int):(Array Int):=to_array (to_1d (map_it {create} 3));"
        )
        yield request(
            pre
            + f"@llvm\ndef zip_it(1 b:{{r:{ty}|{facts}}})(1 a:{{r:{ty}|{facts}}})(bias:Int):{ty}:=NDArray.zipWith a b (fun x => fun y => (x+bias)-y); def main(u:Int):(Array Int):=to_array (to_1d (zip_it {other} {create} 11));"
        )
    for typ, value, expr in [("Float", "0.25", "x+x"), ("Bool", "true", "!x")]:
        yield request(
            pre
            + f"@llvm\ndef map_it(1 a:(NDArray {typ} Rank2)):(NDArray {typ} Rank2):=NDArray.map a (fun x => {expr}); def main(u:Int):(Array {typ}):=to_array (to_1d (map_it (full2 2 3 {value})));"
        )
    yield request(
        pre
        + "@llvm\ndef map_it(1 a:(NDArray Int Rank2)):(NDArray Bool Rank2):=NDArray.map a (fun x => x>2); def main(u:Int):(Array Bool):=to_array (to_1d (map_it (from_1d2 (from_array #[4,1,6,2,7,0]) 2 3)));"
    )
    yield request(
        pre
        + "@llvm\ndef zip_it(1 a:{r:(NDArray Int Rank2)|r.ndim=2 && r.dimension_size 0=2 && r.dimension_size 1=3})(1 b:{r:(NDArray Int Rank2)|r.ndim=2 && r.dimension_size 0=2 && r.dimension_size 1=3}):(NDArray Bool Rank2):=NDArray.zipWith a b (fun x => fun y => x>y); def main(u:Int):(Array Bool):=to_array (to_1d (zip_it (from_1d2 (from_array #[4,1,6,2,7,0]) 2 3) (full2 2 3 3)));"
    )
    yield request(
        pre
        + "@llvm\ndef twice(x:Int):Int:=x+x; @llvm\ndef map_it(1 a:(NDArray Int Rank1)):(NDArray Int Rank1):=NDArray.map a twice; def main(u:Int):(Array Int):=to_array (map_it (from_array #[4,1,6,2]));"
    )
    yield request(
        pre
        + "@llvm\ndef minus(x:Int)(y:Int):Int:=x-y; @llvm\ndef zip_it(1 a:{r:(NDArray Int Rank1)|r.ndim=1 && r.dimension_size 0=4})(1 b:{r:(NDArray Int Rank1)|r.ndim=1 && r.dimension_size 0=4}):(NDArray Int Rank1):=NDArray.zipWith a b minus; def main(u:Int):(Array Int):=to_array (zip_it (from_array #[4,1,6,2]) (full1 4 3));"
    )


def prefix_axis_corpus():
    pre = "open Array\nopen NDArray\n"
    for rank, dims in [(1, (4,)), (2, (2, 3)), (3, (2, 1, 3)), (1, (0,)), (2, (5, 0)), (3, (0, 7, 2))]:
        ty = f"(NDArray Int Rank{rank})"
        shape = " ".join(map(str, dims))
        create = f"(full{rank} {shape} 7)"
        for op in ["scan", "scan_exclusive"]:
            yield request(
                pre
                + f"@llvm\ndef prefix(1 a:{ty})(seed:Int):{ty}:=NDArray.{op} a (fun x => fun y => x-y) seed; def main(u:Int):(Array Int):=to_array (to_1d (prefix {create} 33));"
            )
    for dims, axis in [
        ((4,), 0),
        ((2, 3), 0),
        ((2, 3), 1),
        ((2, 3, 4), 0),
        ((2, 3, 4), 1),
        ((2, 3, 4), 2),
        ((0, 3), 0),
        ((0, 3), 1),
        ((2, 0, 3), 1),
        ((2, 3, 0), 2),
        ((1, 3), 0),
    ]:
        rank = len(dims)
        ty = f"(NDArray Int Rank{rank})"
        shape = " ".join(map(str, dims))
        facts = f"r.ndim={rank}"
        n = 1
        for d in dims:
            n *= d
        values = ",".join(str((i % 5) + 1) for i in range(n))
        create = (
            f"(full{rank} {shape} 0)"
            if n == 0
            else (f"(from_array #[{values}])" if rank == 1 else f"(from_1d{rank} (from_array #[{values}]) {shape})")
        )
        yield request(
            pre
            + f"@llvm\ndef axis_fold(1 a:{{r:{ty}|{facts}}})(axis:{{v:Int|v>=0 && v<{rank}}})(seed:Int):{ty}:=NDArray.reduce_axis a axis (fun x => fun y => x-y) seed; def main(u:Int):(Array Int):=to_array (to_1d (axis_fold {create} {axis} 33));"
        )
    for typ, value, seed, callback in [
        ("Float", "0.25", "0.5", "fun x => fun y => x-y"),
        ("Bool", "true", "false", "fun x => fun y => x||y"),
    ]:
        for op in ["scan", "scan_exclusive"]:
            yield request(
                pre
                + f"@llvm\ndef prefix(1 a:(NDArray {typ} Rank2)):(NDArray {typ} Rank2):=NDArray.{op} a ({callback}) {seed}; def main(u:Int):(Array {typ}):=to_array (to_1d (prefix (full2 2 3 {value})));"
            )
        yield request(
            pre
            + f"@llvm\ndef axis_fold(1 a:{{r:(NDArray {typ} Rank2)|r.ndim=2}}):(NDArray {typ} Rank2):=NDArray.reduce_axis a 1 ({callback}) {seed}; def main(u:Int):(Array {typ}):=to_array (to_1d (axis_fold (full2 2 3 {value})));"
        )
    yield request(
        pre
        + "@llvm\ndef subtract(x:Int)(y:Int):Int:=x-y; @llvm\ndef prefix(1 a:(NDArray Int Rank1)):(NDArray Int Rank1):=NDArray.scan_exclusive a subtract 42; def main(u:Int):(Array Int):=to_array (prefix (from_array #[4,1,6,2]));"
    )
    yield request(
        pre
        + "@llvm\ndef axis_fold(1 a:{r:(NDArray Int Rank2)|r.ndim=2})(bias:Int):(NDArray Int Rank2):=NDArray.reduce_axis a 0 (fun x => fun y => if y>bias then x+y else x-y) 7; def main(u:Int):(Array Int):=to_array (to_1d (axis_fold (from_1d2 (from_array #[1,2,3,4,5,6]) 2 3) 3));"
    )


def fusion_corpus():
    pre = "open Array\nopen NDArray\n"
    for dims in [(4,), (2, 3), (2, 1, 3), (0,), (5, 0), (0, 7, 2)]:
        rank = len(dims)
        ty = f"(NDArray Int Rank{rank})"
        shape = " ".join(map(str, dims))
        facts = " && ".join([f"r.ndim={rank}", *(f"r.dimension_size {axis}={n}" for axis, n in enumerate(dims))])
        create = f"(full{rank} {shape} 7)"
        other = f"(full{rank} {shape} 2)"
        yield request(
            pre
            + f"@llvm\ndef fused(1 a:{ty})(bias:Int):{ty}:=NDArray.map (NDArray.map a (fun x => x+bias)) (fun x => x*2); def main(u:Int):(Array Int):=to_array (to_1d (fused {create} 3));"
        )
        yield request(
            pre
            + f"@llvm\ndef fused(1 b:{{r:{ty}|{facts}}})(1 a:{{r:{ty}|{facts}}})(bias:Int):{ty}:=let 1 c:=NDArray.zipWith a b (fun x => fun y => x-y) in let 1 d:=NDArray.map c (fun x => x*2) in NDArray.map d (fun x => x+bias); def main(u:Int):(Array Int):=to_array (to_1d (fused {other} {create} 11));"
        )
    for n in [0, 1, 4, 257]:
        yield request(
            pre
            + f"@llvm\ndef fused(1 a:(NDArray Float Rank1)):(NDArray Float Rank1):=NDArray.map (NDArray.map a (fun x => x + 1.0)) (fun x => x - 16777216.0); def main(u:Int):(Array Float):=to_array (fused (full1 {n} 16777216.0));"
        )
    for typ, body in [
        ("Int", "let 1 b:=NDArray.map a (fun x => x>2) in NDArray.map b (fun x => if x then 1 else 0)"),
        ("Bool", "NDArray.map (NDArray.map a (fun x => x>2)) (fun x => !x)"),
        ("Int", "NDArray.map (NDArray.map a (fun x => x+2147483647)) (fun x => if x<0 then 99 else 48)"),
        ("Int", "NDArray.map (NDArray.map a (fun x => if x>2 then x+1 else x-1)) (fun x => let y:=x*2 in y+3)"),
    ]:
        yield request(
            pre
            + f"@llvm\ndef fused(1 a:(NDArray Int Rank1)):(NDArray {typ} Rank1):={body}; def main(u:Int):(Array {typ}):=to_array (fused (from_array #[4,1,6,2]));"
        )
    yield request(
        pre
        + "@llvm\ndef fused(1 a:{r:(NDArray Int Rank1)|r.ndim=1 && r.dimension_size 0=4})(1 b:{r:(NDArray Bool Rank1)|r.ndim=1 && r.dimension_size 0=4})(bias:Int):(NDArray Int Rank1):=NDArray.map (NDArray.zipWith a b (fun x => fun y => if y then x+bias else x-bias)) (fun x => x+x); def main(u:Int):(Array Int):=to_array (fused (from_array #[4,1,6,2]) (full1 4 true) 3);"
    )


def schedule_corpus():
    pre = "open Array\nopen NDArray\n"
    for dims in [(4,), (2, 3), (2, 1, 3), (0,), (5, 0), (0, 7, 2)]:
        rank = len(dims)
        ty = f"(NDArray Int Rank{rank})"
        shape = " ".join(map(str, dims))
        create = f"(full{rank} {shape} 7)"
        for body in [
            "NDArray.scan (NDArray.map a (fun x => x+bias)) (fun x => fun y => x+y) 7",
            "let 1 b:=NDArray.scan a (fun x => fun y => x+y) 7 in NDArray.map b (fun x => x*bias)",
            "let 1 b:=NDArray.scan a (fun x => fun y => x-y) 7 in NDArray.scan_exclusive b (fun x => fun y => x-y) bias",
        ]:
            yield request(
                pre
                + f"@llvm\ndef scheduled(1 a:{ty})(bias:Int):{ty}:={body}; def main(u:Int):(Array Int):=to_array (to_1d (scheduled {create} 3));"
            )
    for n in [0, 4]:
        yield request(
            pre
            + f"@llvm\ndef scheduled(1 a:(NDArray Int Rank1))(bias:Int):(NDArray Int Rank1):=NDArray.scan a (fun x => fun y => x+y) (bias+1); def main(u:Int):(Array Int):=to_array (scheduled (full1 {n} 3) 7);"
        )
        yield request(
            pre
            + f"@llvm\ndef scheduled(1 a:(NDArray Int Rank1)):(NDArray Bool Rank1):=let 1 b:=NDArray.map a (fun x => x>2) in NDArray.scan b (fun x => fun y => x||y) false; def main(u:Int):(Array Bool):=to_array (scheduled (full1 {n} 3));"
        )
    yield request(
        pre
        + "@llvm\ndef scheduled(1 a:(NDArray Int Rank1)):(NDArray Int Rank1):=let 1 b:=NDArray.map a (fun x => x>2) in let 1 c:=NDArray.scan b (fun x => fun y => x||y) false in NDArray.map c (fun x => if x then 1 else 0); def main(u:Int):(Array Int):=to_array (scheduled (from_array #[1,2,3,4]));"
    )
    for cutoff in [0, 4, 9]:
        yield request(
            pre
            + f"@llvm\ndef scheduled(1 a:(NDArray Int Rank2))(cutoff:Int):(NDArray Int Rank1):=let 1 b:=NDArray.map a (fun x => x+3) in NDArray.filter b (fun x => x>cutoff); def main(u:Int):(Array Int):=to_array (scheduled (from_1d2 (from_array #[1,2,3,4,5,6]) 2 3) {cutoff});"
        )
        yield request(
            pre
            + f"@llvm\ndef scheduled(1 a:(NDArray Int Rank2))(cutoff:Int):(NDArray Int Rank1):=let 1 b:=NDArray.filter a (fun x => x>cutoff) in NDArray.scan b (fun x => fun y => x+y) 7; def main(u:Int):(Array Int):=to_array (scheduled (from_1d2 (from_array #[1,2,3,4,5,6]) 2 3) {cutoff});"
        )
    for dims in [(2, 3), (0, 3), (2, 0)]:
        d0, d1 = dims
        # The source axis proof requires the output of the first operation
        # to retain its rank fact. Characterize checked nested calls.
        yield request(
            pre
            + f"@llvm\ndef scheduled(1 a:{{r:(NDArray Int Rank2)|r.ndim=2}})(seed:Int):(NDArray Int Rank2):=let 1 b:=NDArray.scan a (fun x => fun y => x+y) seed in NDArray.reduce_axis b 1 (fun x => fun y => x-y) (seed+1); def main(u:Int):(Array Int):=to_array (to_1d (scheduled (full2 {d0} {d1} 3) 7));"
        )
    yield request(
        pre
        + "@llvm\ndef scheduled(1 a:{r:(NDArray Int Rank1)|r.ndim=1 && r.dimension_size 0=4})(1 b:{r:(NDArray Bool Rank1)|r.ndim=1 && r.dimension_size 0=4}):(NDArray Int Rank1):=NDArray.scan (NDArray.zipWith a b (fun x => fun y => if y then x+1 else x-1)) (fun x => fun y => x+y) 7; def main(u:Int):(Array Int):=to_array (scheduled (from_array #[1,2,3,4]) (full1 4 true));"
    )
    yield request(
        pre
        + "@llvm\ndef scheduled(1 a:{r:(NDArray Int Rank2)|r.ndim=2})(axis:{v:Int|v>=0 && v<2}):(NDArray Int Rank2):=NDArray.reduce_axis a (axis+0) (fun x => fun y => x-y) 7; def main(u:Int):(Array Int):=to_array (to_1d (scheduled (full2 2 3 3) 1));"
    )
    yield request(
        pre
        + "@llvm\ndef scheduled(1 a:(NDArray Float Rank1)):(NDArray Float Rank1):=NDArray.scan (NDArray.map a (fun x => x + 1.0)) (fun x => fun y => x + y) 0.0; def main(u:Int):(Array Float):=to_array (scheduled (full1 4 16777216.0));"
    )


def normalized_schedule_corpus():
    pre = "open Array\nopen NDArray\n"
    for dims in [(4,), (2, 3), (2, 1, 3), (0,), (5, 0), (0, 7, 2)]:
        rank = len(dims)
        ty = f"(NDArray Int Rank{rank})"
        create = f"(full{rank} {' '.join(map(str, dims))} 7)"
        for body in [
            "let 1 b:=NDArray.map a (fun x => x+bias) in let 1 c:=NDArray.map b (fun x => x*2) in NDArray.scan c (fun x => fun y => x+y) 7",
            "NDArray.map (NDArray.map (NDArray.scan a (fun x => fun y => x-y) 7) (fun x => x+bias)) (fun x => x*2)",
            "NDArray.scan (NDArray.map (NDArray.map a (fun x => x>bias)) (fun x => if x then 1 else 0)) (fun x => fun y => x+y) 0",
        ]:
            yield request(
                pre
                + f"@llvm\ndef normalized(1 a:{ty})(bias:Int):{ty}:={body}; def main(u:Int):(Array Int):=to_array (to_1d (normalized {create} 3));"
            )
    for n in [0, 4, 257]:
        yield request(
            pre
            + f"@llvm\ndef normalized(1 a:(NDArray Float Rank1)):(NDArray Float Rank1):=NDArray.scan (NDArray.map (NDArray.map a (fun x => x + 1.0)) (fun x => x - 16777216.0)) (fun x => fun y => x + y) 0.0; def main(u:Int):(Array Float):=to_array (normalized (full1 {n} 16777216.0));"
        )
    yield request(
        pre
        + "@llvm\ndef normalized(1 a:(NDArray Int Rank1)):(NDArray Int Rank1):=NDArray.scan (NDArray.map (NDArray.map a (fun x => x+1)) (fun x => x/2)) (fun x => fun y => x+y) 0; def main(u:Int):(Array Int):=to_array (normalized (full1 4 2147483647));"
    )
    yield request(
        pre
        + "@llvm\ndef normalized(1 a:{r:(NDArray Int Rank1)|r.ndim=1 && r.dimension_size 0=4})(1 b:{r:(NDArray Bool Rank1)|r.ndim=1 && r.dimension_size 0=4}):(NDArray Int Rank1):=NDArray.filter (NDArray.map (NDArray.zipWith a b (fun x => fun y => if y then x+1 else x-1)) (fun x => x*2)) (fun x => x>5); def main(u:Int):(Array Int):=to_array (normalized (from_array #[1,2,3,4]) (full1 4 true));"
    )
    # The source type system carries the shape facts through the input
    # pair; checked independent bindings must resolve in operand order.
    # Raw witnesses additionally cover the failure before later launches.
    yield request(
        pre
        + "@llvm\ndef normalized(1 a:{r:(NDArray Int Rank1)|r.ndim=1 && r.dimension_size 0=4})(1 b:{r:(NDArray Int Rank1)|r.ndim=1 && r.dimension_size 0=4}):(NDArray Int Rank1):=let 1 left:=NDArray.scan a (fun x => fun y => x+y) 1 in let 1 right:=NDArray.scan b (fun x => fun y => x+y) 1 in NDArray.zipWith right left (fun x => fun y => x-y); def main(u:Int):(Array Int):=to_array (normalized (full1 4 2) (full1 4 3));"
    )


def conditional_schedule_corpus():
    pre = "open Array\nopen NDArray\n"
    for dims in [(4,), (2, 3), (2, 1, 3), (0,), (5, 0), (0, 7, 2)]:
        rank = len(dims)
        ty = f"(NDArray Int Rank{rank})"
        create = f"(full{rank} {' '.join(map(str, dims))} 7)"
        for gate in ["true", "false"]:
            for body in [
                "if gate then NDArray.map a (fun x => x+1) else NDArray.scan a (fun x => fun y => x-y) 7",
                "NDArray.scan (if gate then let 1 b:=NDArray.map a (fun x => x+1) in NDArray.map b (fun x => x*2) else a) (fun x => fun y => x+y) 0",
            ]:
                yield request(
                    pre
                    + f"@llvm\ndef conditional(1 a:{ty})(gate:Bool):{ty}:={body}; def main(u:Int):(Array Int):=to_array (to_1d (conditional {create} {gate}));"
                )
    for gate, bias in [("true", 1), ("true", 0), ("false", 1), ("false", 0)]:
        yield request(
            pre
            + f"@llvm\ndef conditional(1 a:(NDArray Int Rank1))(gate:Bool)(bias:Int):(NDArray Int Rank1):=NDArray.map (if gate then (if bias>0 then NDArray.scan a (fun x => fun y => x+y) 1 else a) else NDArray.map a (fun x => x-1)) (fun x => x+10); def main(u:Int):(Array Int):=to_array (conditional (from_array #[1,2,3,4]) {gate} {bias});"
        )
    for gate in ["true", "false"]:
        yield request(
            pre
            + f"@llvm\ndef conditional(1 a:{{r:(NDArray Int Rank2)|r.ndim=2}})(gate:Bool):(NDArray Int Rank2):=NDArray.scan (if gate then NDArray.reduce_axis a 1 (fun x => fun y => x+y) 1 else NDArray.map a (fun x => x*2)) (fun x => fun y => x+y) 0; def main(u:Int):(Array Int):=to_array (to_1d (conditional (from_1d2 (from_array #[1,2,3,4,5,6]) 2 3) {gate}));"
        )
        yield request(
            pre
            + f"@llvm\ndef conditional(1 a:(NDArray Int Rank1))(gate:Bool):(NDArray Bool Rank1):=if gate then NDArray.map a (fun x => x>2) else NDArray.map (NDArray.map a (fun x => x>2)) (fun x => !x); def main(u:Int):(Array Bool):=to_array (conditional (from_array #[1,2,3,4]) {gate});"
        )


def helper_schedule_corpus():
    pre = "open Array\nopen NDArray\n"
    for dims in [(4,), (0,), (2, 3), (2, 0), (2, 1, 3)]:
        rank = len(dims)
        ty = f"(NDArray Int Rank{rank})"
        create = f"(full{rank} {' '.join(map(str, dims))} 7)"
        helper = f"@llvm\ndef helper(1 a:{ty})(bias:Int):{ty}:=NDArray.map a (fun x => x+bias); "
        for body, gate in [
            ("helper a 3", "true"),
            ("NDArray.map (helper a bias) (fun x => x*2)", "true"),
            ("if gate then helper a bias else NDArray.map a (fun x => x-3)", "true"),
            ("if gate then helper a bias else NDArray.map a (fun x => x-3)", "false"),
            ("NDArray.scan (helper a bias) (fun x => fun y => x+y) 0", "true"),
            ("helper (NDArray.map a (fun x => x*2)) bias", "true"),
        ]:
            yield request(
                pre
                + helper
                + f"@llvm\ndef run(1 a:{ty})(bias:Int)(gate:Bool):{ty}:={body}; "
                + f"def main(u:Int):(Array Int):=to_array (to_1d (run {create} 7 {gate}));"
            )
    one = "(NDArray Int Rank1)"
    for bias in [1, 4, 9]:
        yield request(
            pre
            + f"@llvm\ndef helper(1 a:{one})(bias:Int):{one}:=NDArray.filter (NDArray.scan a (fun x => fun y => x+y) 0) (fun x => x>bias); "
            + f"@llvm\ndef run(1 a:{one})(bias:Int):{one}:=NDArray.map (helper a bias) (fun x => x*2); "
            + f"def main(u:Int):(Array Int):=to_array (run (from_array #[1,2,3,4]) {bias});"
        )
    yield request(
        pre
        + f"@llvm\ndef helper(1 a:{one})(bias:Int):{one}:=NDArray.map a (fun x => x+bias); "
        + f"@llvm\ndef twice(1 a:{one})(bias:Int):{one}:=NDArray.map (helper a bias) (fun x => x*2); "
        + f"@llvm\ndef run(1 a:{one})(bias:Int):{one}:=NDArray.scan (twice a bias) (fun x => fun y => x+y) 0; "
        + "def main(u:Int):(Array Int):=to_array (run (from_array #[1,2,3,4]) 7);"
    )


def computed_helper_corpus():
    pre = "open Array\nopen NDArray\n"
    for dims in [(4,), (0,), (2, 3)]:
        rank = len(dims)
        ty = f"(NDArray Int Rank{rank})"
        create = f"(full{rank} {' '.join(map(str, dims))} 7)"
        for hb, actual, bias in [
            ("NDArray.map a (fun x => x + bias/2)", "bias+1", "2147483647"),
            ("NDArray.map a (fun x => bias/2 + bias/2 + x)", "bias+1", "2147483647"),
            ("NDArray.map a (fun x => x+3)", "bias+1", "2147483647"),
            ("NDArray.map a (fun x => x+bias/2)", "if bias>0 then bias+1 else 0", "2147483647"),
            ("NDArray.scan a (fun x => fun y => x+y) bias", "bias+1", "4"),
            ("NDArray.scan a (fun x => fun y => x-y) bias", "(bias*2)-3", "7"),
        ]:
            yield request(
                pre
                + f"@llvm\ndef helper(1 a:{ty})(bias:Int):{ty}:={hb}; "
                + f"@llvm\ndef run(1 a:{ty})(bias:Int):{ty}:=helper a ({actual}); "
                + f"def main(u:Int):(Array Int):=to_array (to_1d (run {create} {bias}));"
            )
    one = "(NDArray Int Rank1)"
    for bias, gate in [(2, "true"), (4, "true"), (4, "false"), (0, "true")]:
        yield request(
            pre
            + f"@llvm\ndef helper(1 a:{one})(gate:Bool):{one}:=NDArray.map a (fun x => if gate then x+10 else x-10); "
            + f"@llvm\ndef run(1 a:{one})(bias:Int)(gate:Bool):{one}:=helper a ((bias>2)&&!gate); "
            + f"def main(u:Int):(Array Int):=to_array (run (from_array #[1,2,3,4]) {bias} {gate});"
        )
    for size, bias in [(4, "16777216.0"), (0, "16777216.0"), (4, "0.5")]:
        typ = "(NDArray Float Rank1)"
        yield request(
            pre
            + f"@llvm\ndef helper(1 a:{typ})(bias:Float):{typ}:=NDArray.map a (fun x => x + (bias - 16777216.0)); "
            + f"@llvm\ndef run(1 a:{typ})(bias:Float):{typ}:=helper a (bias + 1.0); "
            + f"def main(u:Int):(Array Float):=to_array (run (full1 {size} 1.0) {bias});"
        )
    for bias in [1, 2147483647]:
        yield request(
            pre
            + f"@llvm\ndef helper(1 a:{one})(bias:Int):{one}:=NDArray.map a (fun x => x+bias/2); "
            + f"@llvm\ndef twice(1 a:{one})(bias:Int):{one}:=NDArray.map (helper a (bias+1)) (fun x => x*2); "
            + f"@llvm\ndef run(1 a:{one})(bias:Int):{one}:=NDArray.scan (twice a (bias*1)) (fun x => fun y => x+y) 0; "
            + f"def main(u:Int):(Array Int):=to_array (run (from_array #[1,2,3,4]) {bias});"
        )


def local_helper_corpus():
    pre = "open Array\nopen NDArray\n"
    for dims in [(4,), (0,), (2, 3), (2, 0), (2, 1, 3)]:
        rank = len(dims)
        ty = f"(NDArray Int Rank{rank})"
        create = f"(full{rank} {' '.join(map(str, dims))} 7)"
        helper = f"let helper : (1 arr:{ty}) -> {ty} := fun arr => NDArray.map arr (fun x => x+bias) in "
        explicit = (
            f"let helper : (1 arr:{ty}) -> (n:Int) -> {ty} := fun arr => fun n => NDArray.map arr (fun x => x+n/2) in "
        )
        for body, bias in [
            (helper + "helper a", 7),
            (helper + "NDArray.map (helper a) (fun x => x*2)", 7),
            (explicit + "helper a (bias+1)", 2147483647),
            (helper + "NDArray.map a (fun x => x*2)", 7),
            (helper + "let 1 tmp:=helper a in helper tmp", 7),
        ]:
            yield request(
                pre
                + f"@llvm\ndef run(1 a:{ty})(bias:Int):{ty}:={body}; "
                + f"def main(u:Int):(Array Int):=to_array (to_1d (run {create} {bias}));"
            )
    one = "(NDArray Int Rank1)"
    for bias in [0, 7]:
        yield request(
            pre
            + f"@llvm\ndef run(1 a:{one})(bias:Int):{one}:=if bias>0 then "
            + f"let helper : (1 arr:{one}) -> {one} := fun arr => NDArray.map arr (fun x => x+bias) in helper a "
            + "else NDArray.map a (fun x => x-3); "
            + f"def main(u:Int):(Array Int):=to_array (run (from_array #[1,2,3,4]) {bias});"
        )
    yield request(
        pre
        + f"@llvm\ndef run(1 a:{one})(bias:Int):{one}:=let helper : (1 arr:{one}) -> {one} := "
        + "fun arr => NDArray.map arr (fun x => x+bias) in let 1 tmp:=helper a in "
        + f"let helper : (1 arr:{one}) -> {one} := fun arr => NDArray.map arr (fun x => x*2) in helper tmp; "
        + "def main(u:Int):(Array Int):=to_array (run (from_array #[1,2,3,4]) 7);"
    )
    for bias in [0, 2, 9]:
        yield request(
            pre
            + f"@llvm\ndef run(1 a:{one})(bias:Int):{one}:=let helper : (1 arr:{one}) -> {one} := "
            + "fun arr => NDArray.filter (NDArray.scan arr (fun x => fun y => x+y) 0) (fun x => x>bias) in "
            + "NDArray.map (helper a) (fun x => x*2); "
            + f"def main(u:Int):(Array Int):=to_array (run (from_array #[1,2,3,4]) {bias});"
        )
    four = f"{{r:{one}|r.ndim=1 && r.dimension_size 0=4}}"
    yield request(
        pre
        + f"@llvm\ndef run(1 a:{four})(1 b:{four})(bias:Int):{one}:=let helper : (1 arr:{four}) -> {four} := "
        + "fun arr => NDArray.map arr (fun x => x+bias) in "
        + "NDArray.zipWith (helper a) (helper b) (fun x => fun y => x-y); "
        + "def main(u:Int):(Array Int):=to_array (run (full1 4 2) (full1 4 3) 7);"
    )


def shared_scalar_corpus():
    pre = "open Array\nopen NDArray\n"
    for dims in [(4,), (0,), (2, 3), (2, 0), (2, 1, 3)]:
        rank = len(dims)
        ty = f"(NDArray Int Rank{rank})"
        create = f"(full{rank} {' '.join(map(str, dims))} 7)"
        for body, bias in [
            ("let seed:=bias+1 in NDArray.map a (fun x => x+seed/2)", 2147483647),
            ("let seed:Int:=bias+1 in NDArray.map a (fun x => x+seed/2)", 2147483647),
            ("let seed:=bias+1 in NDArray.map (NDArray.scan a (fun x => fun y => x+y) seed) (fun x => x+seed)", 3),
            ("let seed:=bias+1 in NDArray.map a (fun x => x*2)", 3),
            ("let seed:=3 in NDArray.map a (fun x => x+seed)", 7),
            ("let seed:=bias in NDArray.map a (fun x => x+seed)", 7),
        ]:
            yield request(
                pre
                + f"@llvm\ndef run(1 a:{ty})(bias:Int):{ty}:={body}; "
                + f"def main(u:Int):(Array Int):=to_array (to_1d (run {create} {bias}));"
            )
    one = "(NDArray Int Rank1)"
    for gate in ["true", "false"]:
        for body in [
            "if gate then let seed:=bias+1 in NDArray.map a (fun x => x+seed) else NDArray.map a (fun x => x)",
            "let seed:=bias+1 in if gate then NDArray.map a (fun x => x+seed) else a",
            "let gate2:=!gate in if gate2 then NDArray.map a (fun x => x+bias) else a",
        ]:
            yield request(
                pre
                + f"@llvm\ndef run(1 a:{one})(bias:Int)(gate:Bool):{one}:={body}; "
                + f"def main(u:Int):(Array Int):=to_array (run (from_array #[1,2,3,4]) 7 {gate});"
            )
    for body, bias in [
        (
            f"let seed:=bias+1 in let helper : (1 arr:{one}) -> {one} := fun arr => NDArray.map arr (fun x => x+seed/2) in helper a",
            2147483647,
        ),
        ("let seed:=bias+1 in let seed:=seed*2 in NDArray.map a (fun x => x+seed/2)", 2147483647),
        ("NDArray.map (let seed:=bias+1 in NDArray.map a (fun x => x+seed)) (fun x => x*2)", 7),
        ("NDArray.map (let seed:=3 in NDArray.map a (fun x => x+seed)) (fun x => x*2)", 7),
        (
            f"let helper : (1 arr:{one}) -> (n:Int) -> {one} := fun arr => fun n => let seed:Int:=n+1 in NDArray.map arr (fun x => x+seed/2) in helper a (bias+1)",
            2147483646,
        ),
    ]:
        yield request(
            pre
            + f"@llvm\ndef run(1 a:{one})(bias:Int):{one}:={body}; "
            + f"def main(u:Int):(Array Int):=to_array (run (from_array #[1,2,3,4]) {bias});"
        )
    for n in [0, 4]:
        typ = "(NDArray Float Rank1)"
        yield request(
            pre
            + f"@llvm\ndef run(1 a:{typ})(bias:Float):{typ}:=let seed:=bias + 1.0 in NDArray.map a (fun x => x + (seed - 16777216.0)); "
            + f"def main(u:Int):(Array Float):=to_array (run (full1 {n} 1.0) 16777216.0);"
        )


def scalar_result_corpus():
    pre = "open Array\nopen NDArray\n"
    for dims in [(4,), (0,), (2, 3), (2, 0), (2, 1, 3)]:
        rank = len(dims)
        ty = f"(NDArray Int Rank{rank})"
        create = f"(full{rank} {' '.join(map(str, dims))} 7)"
        for ret, body in [
            ("Int", "NDArray.reduce (NDArray.map a (fun x => x+bias)) (fun acc => fun x => acc-x) (bias+1)"),
            (
                "Int",
                "let 1 b:=NDArray.map a (fun x => x+bias) in let n:=NDArray.reduce b (fun acc => fun x => acc+x) 0 in let _:=discard b in n",
            ),
            (
                "Int",
                "let 1 b:=NDArray.filter a (fun x => x>bias) in let n:=NDArray.reduce b (fun acc => fun x => acc-x) 100 in let _:=discard b in n+bias",
            ),
            ("Int", "NDArray.reduce (NDArray.scan a (fun acc => fun x => acc+x) bias) (fun acc => fun x => acc-x) 100"),
            ("Int", "let n:=NDArray.reduce a (fun acc => fun x => acc+x) bias in let _:=discard a in n"),
            ("Unit", "let 1 b:=NDArray.map a (fun x => x+bias) in discard b"),
            (
                "Int",
                "let 1 b:=NDArray.map a (fun x => x+bias) in let n:=NDArray.reduce b (fun acc => fun x => acc+x) 0 in let m:=NDArray.reduce b (fun acc => fun x => acc-x) 100 in let _:=discard b in n+m",
            ),
            ("Int", "let 1 b:=NDArray.map a (fun x => x+bias) in let _:=discard b in 42"),
        ]:
            yield request(
                pre + f"@llvm\ndef run(1 a:{ty})(bias:Int):{ret}:={body}; " + f"def main(u:Int):{ret}:=run {create} 3;"
            )
    one = "(NDArray Int Rank1)"
    for gate in ["true", "false"]:
        for ret, body in [
            (
                "Int",
                "if gate then NDArray.reduce (NDArray.map a (fun x => x+bias)) (fun acc => fun x => acc+x) bias else NDArray.reduce (NDArray.map a (fun x => x-bias)) (fun acc => fun x => acc-x) bias",
            ),
            ("Unit", "if gate then discard (NDArray.map a (fun x => x+bias)) else discard a"),
        ]:
            yield request(
                pre
                + f"@llvm\ndef run(1 a:{one})(bias:Int)(gate:Bool):{ret}:={body}; "
                + f"def main(u:Int):{ret}:=run (from_array #[1,2,3,4]) 7 {gate};"
            )
    for typ, create, seed, mapper, combiner in [
        ("Float", "0.25", "0.5", "fun x => x + 0.125", "fun acc => fun x => acc - x"),
        ("Bool", "true", "false", "fun x => !x", "fun acc => fun x => acc||x"),
    ]:
        for dims in [(4,), (0,), (2, 3)]:
            rank = len(dims)
            ty = f"(NDArray {typ} Rank{rank})"
            yield request(
                pre
                + f"@llvm\ndef run(1 a:{ty}):{typ}:=NDArray.reduce (NDArray.map a ({mapper})) ({combiner}) {seed}; "
                + f"def main(u:Int):{typ}:=run (full{rank} {' '.join(map(str, dims))} {create});"
            )
    for ret, body in [
        ("Int", "let n:Int:=NDArray.reduce a (fun acc => fun x => acc+x) bias in let _:=discard a in n"),
        ("Int", "NDArray.reduce (NDArray.map a (fun x => x)) (fun acc => fun x => acc/2) (bias+1)"),
        ("Int", "let _:=discard (NDArray.map a (fun x => x)) in 2147483648"),
        ("Float", "let _:=discard (NDArray.map a (fun x => x)) in 0.1"),
        (
            "Int",
            "NDArray.reduce (NDArray.filter (NDArray.map a (fun x => x+bias)) (fun x => x>9)) (fun acc => fun x => acc+x) 0",
        ),
        ("Unit", "discard a"),
    ]:
        yield request(
            pre
            + f"@llvm\ndef run(1 a:{one})(bias:Int):{ret}:={body}; "
            + f"def main(u:Int):{ret}:=run (from_array #[1,2,3,4]) 2147483647;"
        )


def nested_scalar_corpus():
    pre = "open Array\nopen NDArray\n"
    one = "(NDArray Int Rank1)"
    reduce = "(NDArray.reduce (NDArray.map a (fun x => x+bias)) (fun acc => fun x => acc+x) 0)"
    cases = []
    for op in ["+", "-", "*", "/", "%", "<", ">", "=", "!=", "<=", ">="]:
        ret = "Bool" if op in ["<", ">", "=", "!=", "<=", ">="] else "Int"
        cases.append((ret, f"{reduce} {op} 3"))
        # The source checker cannot prove a reduction is nonzero.
        if op not in ["/", "%"]:
            cases.append((ret, f"(bias+1) {op} {reduce}"))
    cases.extend(
        [
            ("Int", f"({reduce}+bias)*2"),
            ("Int", f"let n:={reduce}+bias in n*2"),
            ("Bool", f"!({reduce}>10)"),
            ("Bool", f"({reduce}>10)&&gate"),
            ("Int", f"if {reduce}>10 then bias+1 else bias-1"),
            ("Int", f"if {reduce}>100 then 2147483648 else 7"),
            ("Int", f"if {reduce}>10 then 2147483648 else 7"),
            ("Int", f"if {reduce}>bias then bias else 3"),
            ("Int", f"if {reduce}>bias then if gate then bias+2 else bias-2 else 3"),
            ("Int", f"(if {reduce}>10 then bias+1 else bias-1)*3"),
            ("Int", f"{reduce} + (bias+1)/2"),
            ("Int", f"(bias+1)/2 + {reduce}"),
        ]
    )
    for ret, body in cases:
        yield request(
            pre
            + f"@llvm\ndef run(1 a:{one})(bias:Int)(gate:Bool):{ret}:={body}; "
            + f"def main(u:Int):{ret}:=run (from_array #[1,2,3,4]) 7 true;"
        )
    second = "(NDArray.reduce (NDArray.map b (fun x => x-bias)) (fun acc => fun x => acc-x) 0)"
    for ret, body in [("Int", f"{reduce}+{second}"), ("Bool", f"({reduce}>5)&&({second}<99)")]:
        yield request(
            pre
            + f"@llvm\ndef run(1 a:{one})(1 b:{one})(bias:Int):{ret}:={body}; "
            + f"def main(u:Int):{ret}:=run (from_array #[1,2,3,4]) (from_array #[4,5,6,7]) 7;"
        )
    reduce = "(NDArray.reduce (NDArray.map a (fun x => x+3)) (fun acc => fun x => acc+x) 0)"
    for bias in ["2147483647", "(0-2147483648)"]:
        for body in [f"(bias+1)/2+{reduce}", f"{reduce}+(bias+1)/2"]:
            yield request(
                pre
                + f"@llvm\ndef run(1 a:{one})(bias:Int):Int:={body}; "
                + f"def main(u:Int):Int:=run (from_array #[1,2,3,4]) {bias};"
            )
    reduce = "(NDArray.reduce (NDArray.map a (fun x => x + 0.125)) (fun acc => fun x => acc+x) 0.5)"
    for ret, body in [
        ("Float", f"{reduce} + 0.1"),
        ("Float", f"(bias + 1.0) - {reduce}"),
        ("Bool", f"{reduce} > bias"),
        ("Float", f"if {reduce} > 0.1 then bias + 0.125 else bias - 0.125"),
    ]:
        yield request(
            pre
            + f"@llvm\ndef run(1 a:(NDArray Float Rank1))(bias:Float):{ret}:={body}; "
            + f"def main(u:Int):{ret}:=run (full1 4 0.25) 0.5;"
        )
    reduce = "(NDArray.reduce (NDArray.map a (fun x => !x)) (fun acc => fun x => acc||x) false)"
    for ret, body in [("Bool", f"!{reduce}"), ("Bool", f"{reduce}||gate"), ("Int", f"if {reduce} then 1 else 2")]:
        yield request(
            pre
            + f"@llvm\ndef run(1 a:(NDArray Bool Rank1))(gate:Bool):{ret}:={body}; "
            + f"def main(u:Int):{ret}:=run (full1 4 true) true;"
        )


def anonymous_helper_corpus():
    pre = "open Array\nopen NDArray\n"
    for dims in [(4,), (0,), (2, 3), (2, 0), (2, 1, 3)]:
        rank = len(dims)
        typ = f"(NDArray Int Rank{rank})"
        create = f"(full{rank} {' '.join(map(str, dims))} 7)"
        af = f"(1 arr:{typ})"
        mapped = "NDArray.map arr (fun x => x+bias)"
        fold = f"NDArray.reduce ({mapped}) (fun acc => fun x => acc+x) 0"
        for ret, body, bias in [
            (typ, f"((fun arr => {mapped}) : {af} -> {typ}) a", 7),
            (typ, f"NDArray.map (((fun arr => {mapped}) : {af} -> {typ}) a) (fun x => x*2)", 7),
            (
                typ,
                f"((fun arr => fun n => NDArray.map arr (fun x => x+n/2)) : {af} -> (n:Int) -> {typ}) a (bias+1)",
                2147483647,
            ),
            (
                typ,
                f"let seed:=bias+1 in ((fun arr => NDArray.map arr (fun x => x+seed/2)) : {af} -> {typ}) a",
                2147483647,
            ),
            ("Int", f"let helper : {af} -> Int := fun arr => {fold} in helper a", 7),
            ("Int", f"((fun arr => {fold}) : {af} -> Int) a", 7),
            ("Int", f"let helper : {af} -> Int := fun arr => {fold} in (helper a)+bias", 7),
            ("Unit", f"let helper : {af} -> Unit := fun arr => discard ({mapped}) in helper a", 7),
            ("Unit", f"((fun arr => discard ({mapped})) : {af} -> Unit) a", 7),
        ]:
            main = f"run {create} {bias}"
            rt = ret
            if ret == typ:
                main = f"to_array (to_1d ({main}))"
                rt = "(Array Int)"
            yield request(pre + f"@llvm\ndef run(1 a:{typ})(bias:Int):{ret}:={body}; def main(u:Int):{rt}:={main};")
    one = "(NDArray Int Rank1)"
    for ret, body, helper_body in [
        ("Int", "helper a bias", "NDArray.reduce (NDArray.map arr (fun x => x+bias)) (fun acc => fun x => acc+x) 0"),
        (
            "Int",
            "(helper a bias)+bias",
            "NDArray.reduce (NDArray.map arr (fun x => x+bias)) (fun acc => fun x => acc+x) 0",
        ),
        (
            "Bool",
            "helper a bias>10",
            "NDArray.reduce (NDArray.map arr (fun x => x+bias)) (fun acc => fun x => acc+x) 0",
        ),
        ("Unit", "helper a bias", "discard (NDArray.map arr (fun x => x+bias))"),
    ]:
        hret = "Unit" if ret == "Unit" else "Int"
        yield request(
            pre
            + f"@llvm\ndef helper(1 arr:{one})(bias:Int):{hret}:={helper_body}; @llvm\ndef run(1 a:{one})(bias:Int):{ret}:={body}; def main(u:Int):{ret}:=run (from_array #[1,2,3,4]) 7;"
        )
    for ret, body in [
        (
            "Int",
            f"let helper : (1 arr:{one}) -> Int := fun arr => NDArray.reduce (NDArray.map arr (fun x => x+bias)) (fun acc => fun x => acc+x) 0 in if helper a>10 then 5 else 3",
        ),
        (
            "Int",
            f"let n:=bias+1 in ((fun arr => NDArray.reduce (NDArray.map arr (fun x => x+n/2)) (fun acc => fun x => acc+x) 0) : (1 arr:{one}) -> Int) a",
        ),
    ]:
        yield request(
            pre
            + f"@llvm\ndef run(1 a:{one})(bias:Int)(gate:Bool):{ret}:={body}; def main(u:Int):{ret}:=run (from_array #[1,2,3,4]) 7 true;"
        )
    for typ, mapper, comb, seed, val in [
        ("Float", "fun x => x + 0.125", "fun acc => fun x => acc+x", "0.5", "0.25"),
        ("Bool", "fun x => !x", "fun acc => fun x => acc||x", "false", "true"),
    ]:
        array = f"(NDArray {typ} Rank1)"
        for body in [
            f"((fun arr => NDArray.reduce (NDArray.map arr ({mapper})) ({comb}) {seed}) : (1 arr:{array}) -> {typ}) a",
            f"let helper : (1 arr:{array}) -> {typ} := fun arr => NDArray.reduce (NDArray.map arr ({mapper})) ({comb}) {seed} in helper a",
        ]:
            yield request(
                pre + f"@llvm\ndef run(1 a:{array}):{typ}:={body}; def main(u:Int):{typ}:=run (full1 4 {val});"
            )
    for body, ret in [
        (
            f"let helper : (1 arr:{one}) -> Int := fun arr => NDArray.reduce (NDArray.map arr (fun x => x+bias)) (fun acc => fun x => acc+x) 0 in let n:=helper a in n*2",
            "Int",
        ),
        (
            f"let helper : (1 arr:{one}) -> Unit := fun arr => discard (NDArray.map arr (fun x => x+bias)) in let _:=helper a in 2147483648",
            "Int",
        ),
        (
            f"let helper : (1 arr:{one}) -> {one} := fun arr => NDArray.map arr (fun x => x+bias) in NDArray.reduce (helper a) (fun acc => fun x => acc+x) 0",
            "Int",
        ),
        (
            f"let helper : (1 arr:{one}) -> {one} := fun arr => NDArray.map arr (fun x => x+bias) in discard (helper a)",
            "Unit",
        ),
        (
            f"let helper : (1 arr:{one}) -> Int := fun arr => NDArray.reduce (NDArray.map arr (fun x => x+bias)) (fun acc => fun x => acc+x) 0 in if gate then helper a else helper a",
            "Int",
        ),
        (
            f"if (((fun arr => NDArray.reduce (NDArray.map arr (fun x => x+bias)) (fun acc => fun x => acc+x) 0) : (1 arr:{one}) -> Int) a)>10 then 5 else 3",
            "Int",
        ),
    ]:
        yield request(
            pre
            + f"@llvm\ndef run(1 a:{one})(bias:Int)(gate:Bool):{ret}:={body}; def main(u:Int):{ret}:=run (from_array #[1,2,3,4]) 7 true;"
        )


def ordinary_borrowed_helper_corpus():
    pre = "open Array\nopen NDArray\n"
    dims_cases = [(4,), (0,), (2, 3), (2, 0), (2, 1, 3)]
    for dims in dims_cases:
        rank = len(dims)
        typ = f"(NDArray Int Rank{rank})"
        create = f"full{rank} {' '.join(map(str, dims))} 7"
        af = f"(borrow arr:{typ})"
        fold = "NDArray.reduce arr (fun acc => fun x => acc+x) 0"
        width = "NDArray.reduce arr (fun acc => fun x => acc+x+n/2) 0"
        # A borrowed first parameter in a partially applied anonymous
        # lambda is rejected by source borrowing; use a named binding.
        for body, bias in [
            (f"((fun arr => {fold}) : {af} -> Int) a", 7),
            (f"let helper : {af} -> Int := fun arr => {fold} in helper a", 7),
            (f"let helper : {af} -> (n:Int) -> Int := fun arr => fun n => {width} in helper a (bias+1)", 2147483647),
        ]:
            yield request(
                pre
                + f"@llvm\ndef run(borrow a:{typ})(bias:Int):Int:={body}; def main(u:Int):Int:=let 1 a:={create} in let n:=run a {bias} in let _:=discard a in n;"
            )
    for typ, mapper, seed, val in [
        ("Float", "fun acc => fun x => acc+x", "0.5", "0.25"),
        ("Bool", "fun acc => fun x => acc||x", "false", "true"),
    ]:
        array = f"(NDArray {typ} Rank1)"
        for body in [
            f"((fun arr => NDArray.reduce arr ({mapper}) {seed}) : (borrow arr:{array}) -> {typ}) a",
            f"let helper : (borrow arr:{array}) -> {typ} := fun arr => NDArray.reduce arr ({mapper}) {seed} in helper a",
        ]:
            yield request(
                pre
                + f"@llvm\ndef run(borrow a:{array}):{typ}:={body}; def main(u:Int):{typ}:=let 1 a:=full1 4 {val} in let n:=run a in let _:=discard a in n;"
            )
    for dims in dims_cases:
        rank = len(dims)
        typ = f"(NDArray Int Rank{rank})"
        create = f"full{rank} {' '.join(map(str, dims))} 7"
        af = f"(borrow arr:{typ})"
        width = "NDArray.reduce arr (fun acc => fun x => acc+x+n/2) 0"
        for body in [
            f"((fun n => fun arr => {width}) : (n:Int) -> {af} -> Int) (bias+1) a",
            f"let helper : (n:Int) -> {af} -> Int := fun n => fun arr => {width} in helper (bias+1) a",
            f"let helper : {af} -> (n:Int) -> Int := fun arr => fun n => NDArray.reduce arr (fun acc => fun x => acc-x) n in helper a (bias+1)",
        ]:
            yield request(
                pre
                + f"@llvm\ndef run(borrow a:{typ})(bias:Int):Int:={body}; def main(u:Int):Int:=let 1 a:={create} in let n:=run a 2147483647 in let _:=discard a in n;"
            )
    # Odd element counts distinguish a narrowed ordinary actual from an
    # incorrectly substituted, widened in-plan expression even after
    # the reduction's final i32 return.
    for dims in [(3,), (1, 3), (1, 1, 3)]:
        rank = len(dims)
        typ = f"(NDArray Int Rank{rank})"
        create = f"full{rank} {' '.join(map(str, dims))} 7"
        af = f"(borrow arr:{typ})"
        width = "NDArray.reduce arr (fun acc => fun x => acc+x+n/2) 0"
        for body in [
            f"((fun n => fun arr => {width}) : (n:Int) -> {af} -> Int) (bias+1) a",
            f"let helper : {af} -> (n:Int) -> Int := fun arr => fun n => {width} in helper a (bias+1)",
        ]:
            yield request(
                pre
                + f"@llvm\ndef run(borrow a:{typ})(bias:Int):Int:={body}; def main(u:Int):Int:=let 1 a:={create} in let n:=run a 2147483647 in let _:=discard a in n;"
            )
