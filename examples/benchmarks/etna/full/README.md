# Etna in Aeon

This suite ports the five workloads from the Etna paper and the LuParser
workload from [Etna at f22b56b](https://github.com/jwshi21/etna/tree/f22b56be223b88a277f2823fb4c69867ccc53199/workloads).
It requires the constructor-aware PBT sampler from [Aeon #744](https://github.com/alcides/aeon/pull/744).
Run from the Aeon repository root with its Python environment active.

```sh
python -m examples.benchmarks.etna.full.run --output etna.json
python -m examples.benchmarks.etna.full.run --workload bst --workload rbt --seed 42 --runs 5 --output trees.json
python -m aeon --test --input-synthesizer tdsyn_random examples/benchmarks/etna/full/bst.ae
```

| Workload | Laws | Cases per law | Mutants | Input and oracle |
| --- | ---: | ---: | ---: | --- |
| [BST](bst.ae) | 18 | 8 | 8 | Ordered maps with Boolean values. Validity, lookup, list models and algebraic laws for insert, delete and left-biased union |
| [RBT](rbt.ae) | 10 | 8 | 15 | Ordered red-black maps. The same families of checks for insert and delete |
| [STLC](stlc.ae) | 2 | 12 | 10 | Closed simply typed terms with Booleans. Single and multi-step preservation |
| [F<:](fsub.ae) | 2 | 12 | 18 | Bounded polymorphism with subtyping. Single and multi-step preservation |
| [IFC](ifc.ae) | 1 | 5 | 70 | Single-step noninterference over paired states for all 19 instruction rules |
| [LuParser](luparser.ae) | 3 | 8 | 16 | Value, expression and statement pretty-print/parse round trips |

## Measuring diversity

The constructor contracts enforce ordering through subtree extrema. RBT also
requires a black root, no consecutive red nodes and equal black counts along
each path. Tree size and height are unconstrained. Aeon's ordinary search
budget still limits which constructors it can explore. Operations return an
unrestricted map so validity checks can expose faulty outputs.

The default run checks 301 cases with randomized TDSyn starting at seed 0.
Use `--backend tdsyn` for enumerative search. Use `--runs` for consecutive
seeds or `--samples` to override the draw count per property. Individual
streams can exhaust, especially for small domains. The runner fails on
missing samples, skipped properties and Aeon failures.

The JSON records raw arguments per law in `rows`, the starting row of each
seed in `seed_offsets`, and elapsed Aeon time including compilation and checking.
Aeon can reuse inputs across properties. Repeated inputs count towards the
histograms. Distinct arguments ignore the property name. Each tree argument
is counted separately. Empty trees have zero nodes and height zero. A dot
denotes an empty tree and parentheses enclose the ordered left and right
shapes, ignoring keys, values and colours. The calculus reports count terms
after elaboration, since many plans can yield the same term.

## Mutation testing

Install GHC with the pretty package and supply a trusted upstream Git checkout.
The adapter reads the pinned commit, builds isolated variants in temporary
directories and replays the exact generated arguments. It checks every law
against every mutant in its workload. This is a fixed-corpus comparison.
It does not reproduce the paper's timed trials or strategy rankings.

```sh
git clone https://github.com/jwshi21/etna.git /tmp/etna
python -m examples.benchmarks.etna.full.run --upstream /tmp/etna --output mutations.json
```

Each string in `mutation.outcomes` corresponds to one row. Its characters
follow the order of `variants` starting with the reference. P means pass,
F means false, - means discarded, E means execution error and T means the
100 ms Haskell timeout expired. A mutant counts as killed only when a passing
reference case returns false on that mutant. The first such zero-based row
per mutant and law is in `witnesses`. Crashes and timeouts are recorded separately
from falsifications. A failing reference stops the run.

## Porting choices

* BST is written in Aeon. RBT uses native persistent insertion and deletion
  with independently checked Aeon laws. The replay uses Etna's Haskell maps.
* Aeon generates calculus syntax plans with nonnegative binder selectors.
  A native elaborator resolves references in scope and adapts incompatible
  applications using abstractions. A separate inference pass checks the
  resulting term before and after parallel reduction. Replay uses the
  elaborated term. Plans and typed terms have different distributions.
* Lua uses syntax category refinements, safe identifiers, nonnegative
  integers and a small string alphabet. The local printer uses explicit
  parentheses and an independent Lark parser. Replay uses Etna's printer,
  parser and preconditions.
* IFC is a Python port of the Coq smart SSNI check with the reference and
  mutant rule tables from Machine.v. Each variation instantiates all opcodes
  with a fixed register layout, two initial memory frames, an optional
  return frame and addition for the binary operation. It checks observable
  state, stack cropping, reachability and high-step stuttering. Blocked
  instructions are skipped. This exercises a subset of machine states.
  IFC runs locally without a Coq or QuickChick comparison.
* The Haskell bridge adds Read instances for Lua syntax and replaces
  eqChar with equality. Two ill-typed mutant annotations need repairs.
  The RBT no_balance_insert_2 branch calls the recursive ins helper.
  The Lua tableConstP_1 branch wraps the parsed string in VarName.
  Both repaired variants are included in the counts.
