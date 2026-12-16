# Refinement-based PBT benchmarks

From the repository root with Aeon's Python environment active, run

```sh
python -m examples.benchmarks.pbt.run --samples 3
python -m examples.benchmarks.pbt.run --suite lists --case p19 --seconds 10 --method all --seed 0 --raw
python -m examples.benchmarks.pbt.run --suite terms --case linear --seconds 10 --method tdsyn --method random_search
python -m pytest -q tests/pbt_survey_test.py
```

The runner covers 118 properties in this directory and nine generated checks in [the teaching suite](../property_testing/). Existing fixed tests stay in their source files. The [six Etna workloads](../etna/full/) retain their separate runner. See the [survey and source index](../../../docs/benchmarks/pbt.md) for paper links, the complete list of numbered predicates and other Aeon suites.

See the [smoke results](SMOKE.md) for all 127 properties and one timed comparison.

## Reading the results

The default is three trials per property with TDSyn and seed zero. Repeat `--suite` to combine files. `--case` selects a property name prefix. `--method all` uses the nine methods in the Etna comparison. Each JSON line represents one method, property and seed. Use `--raw` to keep argument tuples and verdicts.

* `inputs` counts completed trials including repetitions. `distinct` counts exact input tuples. `shapes` erases primitive values but keeps constructor names and argument order. Scalar-only properties have one shape even when many values differ.
* Natural lists report lengths, distinct elements and zero-based positions at which a value has already appeared. Trees report observed heights with leaves at zero. Color trees also report black heights. These statistics are computed after generation.
* Timed runs use a fresh subprocess per job. The budget starts after parsing and linking. It includes synthesis, validation, execution of the property and event recording. Compare methods within a property. Etna's generation-only timings measure a different quantity. An exhausted stream restarts with the next seed, preserving duplicates and counting restarts. A watchdog keeps completed events when a search stalls.
* `counterexample` reports the first failing tuple and, for timed runs, elapsed seconds. Only `terms.subject_expansion` expects failure. Empty runs, missing expected failures, exceptions and unexpected failures produce a nonzero exit. Subject expansion searches applications and conditionals with a well-typed one-step result. A predecessor may be well typed or ill typed. A run with no failure reports `missed_counterexample`.
* Use this module for the literature suite. The term, graph and list-pair relations declared uninterpreted in Aeon receive recursive SMT definitions in the corresponding compiler session. Plain `--test` does not install these definitions or distinguish the negative control. The grammar uses constructors, and eager partial pruning is disabled. Aeon's normal whole-input type check and evaluation still run. Python supplies some independent oracles via Aeon's native interface. No GHC, Coq or external application is required.

## Workload map

| Source | Count | Cases |
|---|---:|---|
| [numbers](numbers.ae) | 11 | Palamedes 1–9, maximum, five symbols |
| [lists](lists.ae) | 19 | 10–20, sorted insertion, membership, sized sets, four relocatable lists, focus rotation on a unique window sequence |
| [trees](trees.ae) | 16 | 21–27, sized tree and BST, local AVL insertion, unbalanced set insertion, size-balanced map deletion, two indexed leaf cases, two relocatable trees |
| [color](color.ae) | 3 | 28–29 and color balance without a prescribed black height or key order |
| [stack](stack.ae) | 1 | 30, ordinary and return frames |
| [terms](terms.ae) | 11 | 31–32, raw and linear terms, seven STLC theorem checks |
| [imp](imp.ae) | 11 | Four arithmetic and Boolean checks, five Imp checks, stack compiler and arithmetic optimization |
| [intersections](intersections.ae) | 25 | All ordered intersections including diagonals. Sortedness applies to the first list, sublist means ordered subsequence, permutation preserves multiplicity |
| [heaps](heaps.ae), [queues](queues.ae) | 5 | Sized and leftist min-heaps, batched and banker’s queues, finite stream prefixes |
| [distribution](distribution.ae) | 3 | Boolean lists, unrestricted colored trees, ternary trees |
| [systems](systems.ae) | 7 | Ring buffer, landing-priority runway, mission identifier authorization and four allocator variants |
| [fragments](fragments.ae) | 6 | Timestamped fork, descriptor duplication, integer addition at two widths, policy condition typing, specification expressions and free variables in propositional formulas |

## Scope of the adaptations

* Palamedes parameters are sampled along with the data. Requested exact sizes range from 0 to 4, requested perfect, AVL and black heights from 0 to 2. Cases 27 and 29 reserve space for three distinct keys. Case 26 uses the nonempty fold. Keys use strict BST order even at zero. Case 27 uses the paper's global path condition. Use `avl_insert`, `unbalanced_set` and `color_only` for diversity without a height target. Backend search limits still apply.
* [Palamedes and QuickChick terms](terms.ae) use separate syntaxes. Both support arbitrary finite de Bruijn contexts and nested function types. Palamedes retains unit. The [QuickChick STLC](https://softwarefoundations.cis.upenn.edu/plf-current/Stlc.html) uses Booleans and conditionals. Substitution generates a term and replacement under a common context and shifts free indices under binders. Subject expansion checks the actual predecessor supplied by the generator. In `Source.branch`, fields are the false branch, true branch and guard in that order. This lets the search vary an unselected expression independently of the guard. The SMT step and the executable evaluator are separate implementations.
* [Typed Imp](imp.ae) encodes [natural and Boolean variables](https://softwarefoundations.cis.upenn.edu/qc-current/TImp.html) as pairs of a sort and an arbitrary natural index. The finite store defaults to zero or false. Both sorts support assignment. Subtraction saturates at zero. The [stack compiler](https://softwarefoundations.cis.upenn.edu/qc-current/QuickChickTool.html) checks both expression sorts with arbitrary initial stacks and instruction continuations. Booleans occupy one stack slot. The compiler preserves subtraction operand order.
* Command execution checks each Aeon transition against an independent control stack and store. It stops at termination or a repeated configuration. The infinite-loop control checks a two-step cycle. There is no step limit. Aeon's per-case watchdog on the command agreement check reports non-repeating runs that exceed its time limit as timeouts. They are excluded from completed trials. The external timed worker can also stop during a trial. These checks do not prove termination.
* [Matcher](../property_testing/matcher.ae) generates one preference row per participant on each side. For a market of size n, both ranks in each row are below n!, covering every pair of complete preference orders. [Toposortacle](../property_testing/toposortacle.ae) constrains arbitrary signed edge endpoints by recursive reachability. Vertices are those present in the edge list. DocDiff and Nile use recursive lists of Unicode strings and support empty data. Filesystem generates arbitrary finite trees, file contents and queries, then compares counts, usage, search and paths against an independent traversal. Search bounds affect how often larger examples appear. Original fixtures remain available.
* The Lucas-inspired cases combine the seven systems models, sorted insertion, BST and AVL insertion, and six relocation tests. The latter encode relative links from generated structures and compare traversal after moving the base. Allocators model first-fit split and free. These tests omit the original C runtimes and instrumentation. Map deletion rebuilds changed subtrees by median. The focus case models a single workspace.
* Repository examples and Cedar use small semantic fragments. They do not execute Tezos, Xen, LLVM, ASL or Cedar, reproduce production implementations, or compare versions of those systems. The policy test compares two local type checkers.
