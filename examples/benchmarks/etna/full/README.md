# Etna in Aeon

This suite adapts the six workloads described in [Etna, §3.2](https://alperenkeles.com/documents/etna-jfp.pdf#page=8),
using [Etna at f22b56b](https://github.com/jwshi21/etna/tree/f22b56be223b88a277f2823fb4c69867ccc53199/workloads).
It requires the constructor-aware PBT sampler from [Aeon #744](https://github.com/alcides/aeon/pull/744).
Run from the Aeon repository root with its Python environment active.
Normal runs, timed runs and tests work offline without GHC or an Etna checkout.
Use the suite driver to register the Lua string predicates before synthesis.

```sh
python -m examples.benchmarks.etna.full.run --output etna.json
python -m examples.benchmarks.etna.full.run --workload luparser --output lua.json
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

Only the optional `--upstream` replay of original Haskell mutants needs GHC
with the pretty package and a trusted upstream Git checkout.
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
* Lua mirrors LuSyntax, with separate monomorphic lists for statements
  and table fields. The recursive Spec preconditions reduce to checks at
  VarName and StringVal. The SMT and runtime predicates share inclusive
  Unicode intervals in `lua_unicode.json`, captured by evaluating the pinned
  Spec character predicates over all code points with GHC 9.14.1. The solver
  checks the entire identifier, including forbidden substrings. String
  literals allow printable characters and whitespace except double quotes.
  IntVal uses signed 64-bit bounds. There are no structural bounds in the
  refinements. Z3 string synthesis can propose characters through U+2FFFF.
  The input distribution depends on the Aeon backend, with no QuickCheck
  frequencies, fixed name pool or table-length limit. The Aeon implementation in
  `luparser.ae` prints each syntax tree, parses the resulting string and
  compares the reconstructed tree with the input. It targets the refined
  round-trip domain. As in Etna, parsing accepts a successful prefix.
  The implementation uses native string primitives and shares character
  checks with the solver. Input search sees Lua syntax constructors only,
  excluding the parser's intermediate types and helper functions.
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

## Comparing input generators

The runner accepts Aeon's registered PBT input generators. All use the
same refinement checks. The original five full search configurations are

| Backend | Search policy |
| --- | --- |
| `enumerative` | Breadth-first traversal of the native grammar |
| `random_search` | Random walks through the grammar with literal completion |
| `tdsyn` | TDSyn with forward and backward expansions and joint solving of constructor fields |
| `tdsyn_backward` | TDSyn restricted to backward expansions |
| `tdsyn_random` | TDSyn with randomized expansion and model order |

`tdsyn_enumerative` aliases `tdsyn`. Names beginning with `forward_` or
`backward_` select one initial action and use TDSyn to finish the term.
For a comparison, use the same draw counts and contracts. Run each
workload and seed in a fresh process to isolate solver state.

```sh
for backend in tdsyn tdsyn_backward tdsyn_random random_search enumerative; do
    for workload in bst rbt stlc fsub luparser ifc; do
        for seed in 0 1 2; do
            python -m examples.benchmarks.etna.full.run --backend "$backend" \
                --workload "$workload" --seed "$seed" --keep-going \
                --upstream /tmp/etna --output "$backend-$workload-$seed.json"
        done
    done
done
```

The per-seed `measurements` include time spent generating and validating
inputs, including cache hits. They exclude parsing, property evaluation and
mutation replay. Use `--keep-going` to record input generation errors per
property and continue. A failed batch contributes no cases. Always check
the error counts before comparing totals. Use the union of mutant names
within each workload to avoid counting repeated detections across seeds.

### Experimental constructor search policies

These PBT adapters use the existing typed constructor expansions, solve
scalar fields jointly and submit every proposal to the usual full type and
execution checks. Separate scalar arguments use enumerative TDSyn.
The search objective is to generate a stream of valid inputs. The adapters
do not inspect property outcomes or mutation results.

| Backend | Policy |
| --- | --- |
| `pbt_gp` | Genetic programming over codon sequences. A population of eight uses Aeon's tournament selection, crossover and mutation. Fitness rewards solvable shapes and gives a bonus for the first occurrence of each shape. |
| `pbt_fta` | Bottom-up finite tree automaton using Aeon's FTA component collection and transition products. States retain distinct monomorphic constructor templates, with symbolic scalar fields. Unary integer measure equalities prune incompatible transitions. |
| `pbt_mcts` | Aeon's UCT search with default guidance and a fresh search for each new solvable shape. Reuses expansions and solver results. No learned policy or training data. |
| `tdsyn_diverse` | Breadth-first expansion with seeded sibling order. Emits one scalar model per new constructor shape, then cycles through remaining models after eight shapes, 64 visited terminals or exhaustion. |

These policies search constructor applications only. The standalone
synthesizers have different objectives and may also search general programs.
For example, the PBT automaton keeps symbolic shapes distinct instead of
merging programs by their outputs on synthesis examples. A shape supplies
at most five SMT models. A request can exhaust even when the underlying
type has more inhabitants. Use `--keep-going` to capture those failures.
Change the backend list in the loop above to
`pbt_gp pbt_fta pbt_mcts tdsyn_diverse` to compare them.

### Fixed-time input generation

Run the nine methods under identical wall-clock limits from the repository root.
Choose a new output path for each run. The summary command checks that every
method has every expected workload and seed before writing the CSV.

```sh
python -m examples.benchmarks.etna.full.timed --seconds 6 --workers 6 --output etna-timed.jsonl
python -m examples.benchmarks.etna.full.timed_summary etna-timed.jsonl
```

The default gives each method 108 seconds in total. The six workloads
receive six seconds each for seeds 0, 1 and 2. Lua splits its time equally
across the three syntax categories. A fresh process samples the first
property argument for each distinct domain. This counts individual trees,
elaborated calculus terms, IFC variations and Lua syntax values. It avoids
counting the same tree again for each law that reuses it. Independent
key/value arguments and combinations of multiple trees are excluded.

The clock starts after parsing and building the shared typing context.
It covers sampler setup, search, refinement checks, materialization,
calculus elaboration and the cost of streaming prior results. There is no
fixed sample count. Each completed value is timestamped. An external
watchdog stops a search that crosses the deadline and only values completed
by the cutoff count. The worker starts a fresh stream with the seed
incremented by three on bounded exhaustion or a failed attempt batch.
Retries consume the same budget. The CSV records restart counts. Property
evaluation and mutant replay are outside this experiment.

Counts pool the three trials. Generated includes repeats. Distinct counts
use exact input equality within a workload, including all scalar fields.
Patterns retain ordered tree shapes or syntax constructors and omit scalar
fields. For IFC they retain the six security labels. Shapes include the
empty tree. The summary independently checks BST ordering, red-black
invariants and IFC label and payload constraints. Inspect workload rows
alongside totals because domains differ greatly in generation cost.
