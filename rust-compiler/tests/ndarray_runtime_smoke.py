"""Standalone native NDArray runtime ABI versus independent Python evaluation."""

import argparse
import json
import os
from pathlib import Path
import subprocess

from runtime_differential import ndarray_corpus, managed_ndarray_corpus, oracle


def reference_storage_witnesses():
    """Reference identity and state checks outside the wire-comparison count."""
    from aeon.bindings.ndarray import BorrowedBuffer, from_array, full

    values = [1, 2, 3, 4]
    x = from_array(values)
    try:
        x.from_1d2(2, 3)
    except ValueError:
        pass
    else:
        raise AssertionError("incompatible reshape consumed or accepted")
    assert x.data is values
    matrix = x.from_1d2(2, 2)
    assert matrix.data is values
    assert matrix.strides == (2, 1)
    try:
        _ = x.shape
    except ValueError:
        pass
    else:
        raise AssertionError("old owner still usable")
    assert matrix.set(1, 0, 42) is matrix
    assert matrix.to_1d().to_array() is values
    assert values == [1, 2, 42, 4]

    huge_empty = full((0, 2**31 - 1, 2**31 - 1), 0)
    assert huge_empty.strides == ((2**31 - 1) ** 2, 2**31 - 1, 1)
    zero = full((2,), 0)
    storage = zero._storage
    assert storage.version == storage.zero_version == 0
    zero._write_data([0, -0.0])
    assert storage.version == 0 and type(storage.host[1]) is int
    zero._write_data([2, 3])
    assert storage.version == 1 and storage.zero_version == 0
    zero.fill(0)
    assert storage.version == storage.zero_version == 2

    escaped = []

    def step(i):
        def read(view):
            escaped.append(view)
            return lambda destination: destination.fill(view[0] + 1)

        return read

    initial = full((2,), 1)
    result = initial.iterate(2, 0, step)
    assert result.data == [3, 3]
    assert all(isinstance(view, BorrowedBuffer) for view in escaped)
    for view in escaped:
        try:
            _ = view[0]
        except ValueError:
            pass
        else:
            raise AssertionError("borrow survived callback")
    print("Source storage witnesses: identity, versions, zero stride, borrow expiry")


def reference_managed_witnesses():
    from aeon.bindings.ndarray import ManagedArray, NDArray, from_array, full

    managed = ManagedArray([1, 2, 3])
    first, second = from_array(managed), NDArray(managed, (1, 3))
    assert first._storage is second._storage is managed._storage
    assert managed._storage.host is managed
    second.set(0, 0, 7)
    assert managed._storage.version == 1
    assert first._read_data() == [7, 2, 3]
    assert first.to_array() is managed
    assert not managed._storage.exposed
    try:
        managed[9] = 4
    except IndexError:
        pass
    else:
        raise AssertionError("out-of-range mutation was accepted")
    assert managed._storage.version == 2
    view = second.snapshot()
    managed[0] = 8
    assert view[0] == 8 and managed._storage.version == 3
    assert view == [8, 2, 3] and view == (8, 2, 3) and view[::-1] == [3, 2, 8]
    assert isinstance(view[::-1], ManagedArray)
    assert not managed._storage.exposed
    original = full((2, 3), 4)
    reduced = original.reduce_axis(0, lambda acc: lambda x: acc + x, 0)
    assert reduced.shape == (1, 3)
    assert type(reduced._storage.host) is ManagedArray
    assert reduced._storage.version == 0
    assert original.data == [4] * 6
    assert reduced.data == [8] * 3
    empty = full((2, 0, 3), 0).reduce_axis(1, lambda acc: lambda x: acc + x, 7)
    assert empty.shape == (2, 1, 3) and empty.data == [7] * 6

    rows = NDArray(ManagedArray([1, 2, 3, 4]), (2, 2))

    def row(index):
        def fill_row(value):
            assert isinstance(value._storage.host, ManagedArray)
            return value.fill(index)

        return fill_row

    assert rows.map_rows(row) is rows
    assert rows.data == [0, 0, 1, 1] and rows._storage.version == 3
    print(
        "Source managed witnesses: shared metadata, invalid mutation, persistent snapshot, axis fold and row versions"
    )


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--probe", required=True, type=Path)
    args = parser.parse_args()
    requests = list(ndarray_corpus()) + list(managed_ndarray_corpus())
    proc = subprocess.run(
        [str(args.probe.resolve())],
        input="".join(json.dumps(q) + "\n" for q in requests),
        capture_output=True,
        encoding="utf-8",
        env={**os.environ, "PATH": "/nonexistent"},
        check=True,
        timeout=120,
    )
    lines = proc.stdout.splitlines()
    assert len(lines) == len(requests)
    for q, line in zip(requests, lines, strict=True):
        expected = oracle(q)
        actual = json.loads(line)
        assert actual == expected, (q, actual, expected)
    reference_storage_witnesses()
    reference_managed_witnesses()
    print(f"Native NDArray runtime: {len(requests)} independent comparisons, zero mismatches")


if __name__ == "__main__":
    main()
