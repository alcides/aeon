# Generating ordered trees

This bounded adaptation of the [Etna BST workload](https://github.com/jwshi21/etna)
uses the ordering discipline of [LiquidHaskell's Bst](https://github.com/ucsd-progsys/liquidhaskell/blob/56f4991e19433d66dd9e00566dc1c858eb09befb/tests/pos/BST.hs).
The constructor uses subtree extrema to constrain every descendant. The
property counts the actual nodes and checks every descendant against each
ancestor independently of those measures. No helper returns a ready-made tree.

```sh
python -m aeon --test --input-synthesizer tdsyn examples/benchmarks/etna/bst_inputs.ae
```

TDSyn first searches constructor shapes for refined data and solves the
scalar fields jointly. By default five expansions introducing holes are
available per term. Each nonempty node consumes one, including siblings.
For larger cases change both occurrences of `= 5` and pass a matching
`--input-depth`. Larger limits can increase search cost considerably.
Several models may share the same shape.

## Comparing revisions

Run the following command at the repository root with both checkouts using
the same Python environment.

```sh
python examples/benchmarks/etna/measure.py /path/to/baseline .
```

Each trial starts a fresh CLI process, requests one sample and checks it.
Times in seconds include parsing, typechecking, input generation and property
execution. The default is three trials per goal with a 10-second limit per
process. A timeout only means the process exceeded that limit.
