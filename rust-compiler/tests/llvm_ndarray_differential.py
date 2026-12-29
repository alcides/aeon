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
