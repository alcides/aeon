# Property-based testing in Aeon

Inventory of the `codex/etna-full` working tree on 16 December 2026. [Every local property](pbt-properties.csv) lists its source file, line, name, decorator arguments and full signature. The survey below focuses on QuickChick and papers that evaluate constrained generation, testing or shrinking. Papers reuse workloads, so counts across studies overlap. A generator predicate, an executable law and a law paired with a mutant are three different units.

## Which suites can compare input generators?

The [literature runner](../../examples/benchmarks/pbt/README.md) covers **127 generated checks** across 13 new files and the six teaching problems. The six Etna workloads add 36 generated checks in their own runner. The table below lists the 12 Etna and teaching problems, including all 47 fixed controls. The [workload map](../../examples/benchmarks/pbt/README.md#workload-map) lists the other 118 checks and explains which examples use small semantic models.

| Workload | Checks with arguments | Fixed checks | What Aeon checks |
|---|---:|---:|---|
| [Binary search trees](../../examples/benchmarks/etna/full/bst.ae) | 18 | 0 | Insert, delete and left-biased union preserve order, implement lookup and a list model, and obey composition laws |
| [Red-black trees](../../examples/benchmarks/etna/full/rbt.ae) | 10 | 0 | Insert and delete preserve search order, black root, equal black heights and red-child constraints, plus lookup, model and composition laws |
| [Simply typed lambda calculus](../../examples/benchmarks/etna/full/stlc.ae) | 2 | 0 | Single-step and repeated reduction preserve types |
| [System F<:](../../examples/benchmarks/etna/full/fsub.ae) | 2 | 0 | The same preservation checks with bounded polymorphism |
| [Information-flow control](../../examples/benchmarks/etna/full/ifc.ae) | 1 | 0 | Single-step noninterference for paired machine states |
| [LuParser](../../examples/benchmarks/etna/full/luparser.ae) | 3 | 0 | Pretty-print and parse values, expressions and statements |
| [Sortacle](../../examples/benchmarks/property_testing/sortacle.ae) | 4 | 5 | Insertion sort satisfies ordering, permutation and their conjunction. Negative controls expose weak predicates |
| [Toposortacle](../../examples/benchmarks/property_testing/toposortacle.ae) | 1 | 8 | Check vertices, uniqueness and edge order in a proposed topological sort |
| [Matcher](../../examples/benchmarks/property_testing/matcher.ae) | 1 | 5 | Stable matching, including blocking pairs, missing participants and duplicates |
| [DocDiff](../../examples/benchmarks/property_testing/docdiff.ae) | 1 | 8 | Document similarity, normalization and incorrect scoring variants |
| [Filesystem](../../examples/benchmarks/property_testing/filesystem.ae) | 1 | 14 | File counts, disk usage, search and path recovery |
| [Nile](../../examples/benchmarks/property_testing/nile.ae) | 1 | 7 | Recommend individual books and pairs from collections |

The [Etna runner](../../examples/benchmarks/etna/full/README.md) checks 36 laws with 301 default property trials. Several laws reuse inputs. The [timed runner](../../examples/benchmarks/etna/full/timed.py) measures eight input domains because LuParser has three. Neither runner adds a depth constraint to the six workloads. Search limits still affect reachability. STLC and F<: elaborate syntax plans into typed terms. IFC uses a subset of machine states. These distinctions matter when comparing to direct generation from typing or indistinguishability relations. The [other six adaptations](../../examples/benchmarks/property_testing/README.md) come from the teaching and conceptual mutation testing literature.

The [five-node BST](../../examples/benchmarks/etna/bst_inputs.ae) is a separate size-constrained generation experiment with one property. Keep it separate from structural diversity measurements. The older local master checkout also contains three bounded prototypes with eight checks in total, covering BST updates, RBT rotations and insertion, and STLC progress, preservation and projection. These overlap the current families and are excluded from this working-tree count.

## Complete local source inventory

The [CSV](pbt-properties.csv) covers every uncommented line beginning with `@property` in Aeon source files under `examples/`. Counts classify each following definition by its arguments. They describe the source, without assuming that synthesis holes have been solved or that every example passes.

| Group | Files | With arguments | Fixed | Scope |
|---|---:|---:|---:|---|
| [Etna](../../examples/benchmarks/etna/) | 7 | 37 | 0 | Six workloads plus the five-node probe |
| [Property testing papers](../../examples/benchmarks/property_testing/) | 6 | 9 | 47 | Six problems above |
| [Literature suite](../../examples/benchmarks/pbt/) | 13 | 118 | 0 | Refinement predicates, theorem instances and semantic models |
| [PBT demos](../../examples/pbt/) | 6 | 15 | 0 | Argument parsing (3), arithmetic (3), dependent bounds and parity (3), lists (3), Maybe (2), TCP backlog (1) |
| [Library tests](../../examples/testing/) | 15 | 46 | 93 | Array, image, list, map, math, Maybe, pair, set, stack, string and tuple |
| [Contata](../../examples/benchmarks/contata/reference/) | 30 | 56 | 0 | Recursive laws over trees, forests, tries, lists, arithmetic and matching parentheses |
| [BNSynth](../../examples/benchmarks/bnsynth/) | 55 | 52 | 3 | Boolean relations and circuit specifications |
| [Burst](../../examples/benchmarks/burst/) | 90 | 96 | 0 | Recursive functions over Booleans, naturals, lists and trees |
| [Clause2Inv](../../examples/benchmarks/clause2inv/) | 366 | 1,098 | 0 | Loop invariant checks |
| [Trio](../../examples/benchmarks/trio/) | 60 | 60 | 0 | Synthesis specifications |
| [Trio JFP](../../examples/benchmarks/trio-jfp/) | 65 | 65 | 0 | Related synthesis specifications |
| [Other synthesis examples](../../examples/synthesis/) | 6 | 6 | 0 | Boolean relations, relational CATA, Pell equation and a polynomial sketch |
| **Total** | **719** | **1,658** | **143** | **1,801 declarations** |

Two additional manual harnesses use the older PropTesting library for [additive inverses](../../examples/pbt/pbt_int.ae) and [reverse preserving array length](../../examples/pbt/pbt_reverse.ae). The remaining files in the demo folder illustrate worked examples, or synthesis sketches for inverse and doubling whose property annotations are commented out.

## QuickChick examples by source

| Source | Examples and evaluation | Relationship to Aeon |
|---|---|---|
| [QuickChick: Property-Based Testing for Coq, §1–2](https://lemonidas.github.io/pdf/QuickChickCoq.pdf) | Dynamic IFC abstract machines and noninterference. Coq kernel pattern matching, confluence and subject reduction are discussed as research directions | IFC overlaps. Kernel testing was proposed separately |
| [Foundational Property-Based Testing, §§2,4](https://lemonidas.github.io/pdf/Foundational.pdf) | Red-black insertion preserves invariants. Generate pairs of indistinguishable states for machine noninterference | RBT and partial IFC coverage |
| [Generating Good Generators for Inductive Relations, §§2–3,7](https://lemonidas.github.io/pdf/GeneratingGoodGenerators.pdf) | Sorted insertion, binary-tree mirror involution, nonempty trees, perfect trees, a leaf-only relation at index zero, bounded BSTs, a leaf with equal indices, constrained stacks and paired IFC states. Software Foundations through STLC covers 232 non-unit theorems, of which 160 were testable with the implementation | [Mirror](../../examples/benchmarks/contata/reference/ds/mirror_tree.ae), BST and IFC overlap. The leaf-only relations are useful unsatisfiable-input controls |
| [Coverage Guided, Property Based Testing, §4](https://www.cs.umd.edu/~mwh/papers/fuzzchick.pdf) | Sorted insertion as an illustration. Two machine models of different complexity for testing noninterference under mutation | One restricted IFC workload |
| [Computing Correctly with Inductive Relations, §6](https://lemonidas.github.io/pdf/ComputingCorrectly.pdf) | BST insertion, STLC substitution and lifting, IFC, and sorted lists for computational reflection. Also tests derivation across 38 Logical Foundations and 71 Programming Language Foundations relations | Etna covers related bug classes. Derivation and reflection measure different capabilities |
| [Merging Inductive Relations, §4](https://lemonidas.github.io/pdf/MergingInductiveRelations.pdf) | AVL trees, red-black trees, terms that are both linear and well typed, and the 5 × 5 combinations of sortedness, prefix, suffix, sublist and permutation | Linear STLC and the 25 intersections run in the literature suite |
| [QuickChick textbook, core](https://softwarefoundations.cis.upenn.edu/qc-current/QC.html), [typed Imp](https://softwarefoundations.cis.upenn.edu/qc-current/TImp.html), [stack compiler](https://softwarefoundations.cis.upenn.edu/qc-current/QuickChickTool.html) | Lists and sized generators, binary and ternary trees, mirror, shrinking and BST preconditions. List maps, contexts, typed expressions, states and programs. Arithmetic optimization and correctness of compilation to a stack machine | Includes typed Imp and stack compilation in the literature suite |
| [Testing Theorems, Fully Automatically, §5](https://lemonidas.github.io/pdf/TestingTheorems.pdf) | Cedar policy typechecker differential testing, Etna BST and STLC, and the 16 theorem targets below | Adds typed contexts, evaluator relations, negative controls and a real policy language |

### All 16 theorem targets from the 2026 QuickChick study

[Table 2](https://lemonidas.github.io/pdf/TestingTheorems.pdf#page=21) includes several retry settings for the same statement. Each theorem appears once here.

| Domain | Targets |
|---|---|
| STLC (7) | Substitution preserves typing, weakening from the empty context, uniqueness of types, progress, preservation, subject expansion, multistep type soundness |
| Arithmetic and Booleans (4) | Determinism of addition steps, determinism of stack arithmetic, correspondence of arithmetic evaluation with its relation, analogous Boolean correspondence |
| Imp (5) | Deterministic command evaluation, increment by two, multiply X and Y into Z, nontermination of an infinite loop, correspondence of the check for absence of while loops with its relation |

Subject expansion was falsified. The infinite-loop test discarded every attempt. These are useful controls for distinguishing a real counterexample from failure to generate satisfying inputs.

## Recent generator and testing studies

| Source | Workloads or generator targets |
|---|---|
| [Cobb, OOPSLA 2025, Tables 1–2](https://www.cs.purdue.edu/homes/bendy/Cobb/cobb-final.pdf) | Sized lists, lists containing duplicates, unique lists, sorted lists, even lists, sized trees, complete trees, BSTs, red-black trees and well-typed STLC. The different incomplete sketches are variants of each task |
| [Tuning Random Generators, OOPSLA 2025, §§2,7](https://rtjoa.com/papers/oopsla25-tuning-generators.pdf) | Distribution examples include lists, a five-symbol choice, colored trees and raw versus typed terms. Bug finding uses Etna BST, RBT and STLC |
| [Etna, JFP 2026, §3](https://alperenkeles.com/documents/etna-jfp.pdf) | BST, RBT, STLC, System F<:, LuParser and IFC. All six have local adaptations |
| [The Search for Constrained Random Generators, PLDI 2026, Appendix E](https://lemonidas.github.io/pdf/Palamedes.pdf#page=35) | All 32 predicates are listed below. Includes comparisons with QuickChick and Cobb |
| [Fail Faster, §4](https://arxiv.org/pdf/2503.19797) | Boolean lists, BST and STLC for generator throughput. BST and STLC for bug finding |
| [QuickerChick](https://lemonidas.github.io/pdf/QuickerChick.pdf) | A two-argument maximum example, then BST, RBT and STLC for extraction, compilation and execution timing |
| [Programmable Property-Based Testing, §6](https://lemonidas.github.io/pdf/ProgrammablePBT.pdf) | BST, RBT and STLC for generation and parallelism, IFC for feedback-guided mutation, System F for shrinking |
| [Polymorphic Coverage Types, §9](https://jfp.episciences.org/en/articles/17755/download) | Sized, sorted and unique lists, sized and complete trees, RBT, sized BST, batched and banker’s queues, streams, sized and leftist heaps, sized and unbalanced sets, STLC generators and combinators. Repository examples cover Tezos block trees, Xen file descriptors, typed LLVM values, Arm specification syntax and logical terms |
| [Random Testing via Runtime Abstract Interpretation, Table 1](https://doi.org/10.1145/3839513) | All 16 Lucas workloads. Ring queue, runway simulator, mission key management, sorted list, BST, AVL, six position-independent variants (singly linked, doubly linked, circular and sorted lists, BST and AVL), and four allocator variants (implicit or explicit free lists with or without coalescing) |

### All 32 Palamedes predicates

These are **input-generation tasks**. The paper’s size and height parameters belong to those individual predicates. Our Etna diversity measurements should continue to leave height unconstrained. [Appendices D and E](https://lemonidas.github.io/pdf/Palamedes.pdf#page=29) give the definitions and the comparison with QuickChick.

| IDs | Type | Constraints in paper order |
|---|---|---|
| 1–5 | Natural | (1) Equal to two, (2) reversed equality with two, (3) two or five, (4) same choice with an extra true conjunct, (5) successor of an existential witness equal to three |
| 6–9 | Natural | (6) Inclusive interval 5–10, (7) above five, (8) between two parameters, (9) zero or between the parameters |
| 10–15 | List | (10) All twos, (11) all twos and even length, (12) even length, (13) consecutive values from one, (14) length k, (15) length k and all twos |
| 16–20 | List | (16) Nondecreasing within bounds, (17) only even elements, (18) always-true recursive check, (19) all distinct, (20) at least one duplicate |
| 21–26 | Tree | (21) All twos, (22) bounded BST, (23) perfect tree of specified height, (24) maximum depth, (25) labels increase by one from root value one along each path, (26) nonempty |
| 27–29 | Tree | (27) Ordered and height-balanced under the paper’s AVL predicate, (28) red-black color and black-height conditions alone, (29) both those conditions and BST ordering |
| 30 | Stack | Specified length, ordinary or return frames, atom payloads limited to zero and one |
| 31–32 | Lambda term | (31) Closed and well scoped, (32) well typed in a supplied context |

There is a discrepancy for task 26 in Appendix D. The recursive definition rejects leaves and demands that both children satisfy it, which excludes every finite tree. Its fold accepts any node. The Aeon benchmark uses the fold. Task 27 also deserves a separate label from textbook AVL balance because the printed predicate passes the same decremented height budget to both children.

## Earlier baselines directly relevant to refinements

- [Type Targeted Testing, §5](https://goto.ucsd.edu/~nvazou/liquidcheck/esop15_liquidcheck.pdf) tests sorted-list insertion, red-black insertion, deletion in size-balanced Data.Map, and moving focus in an XMonad StackSet with unique windows. It measures API coverage for the latter three structures.
- [Beginner’s Luck, §5](https://www.cs.tufts.edu/comp/150FP/archive/john-hughes/beginners-luck.pdf) includes sortedness, membership, distinctness, BST and red-black predicates, typed lambda terms with polymorphism and related IFC states.

## Running the new examples

The [runner documentation](../../examples/benchmarks/pbt/README.md) maps the survey to source files, commands, metrics and scope limits. It includes list uniqueness and duplicates, AVL and color-only trees, raw and refined lambda terms, typed Imp, a stack compiler and generated inputs for all six teaching problems. Subject expansion is an expected failure. The infinite-loop control checks a repeatable two-step cycle. Command execution uses an external time watchdog without a fuel parameter.

This is a source inventory and a targeted literature survey. The paper entries enumerate named cases and benchmark tables at the indicated granularity. Large Software Foundations corpora are reported at the published aggregate level. The inventory excludes Python unit-test fixtures, standalone worked examples and arbitrary synthesis targets without an active property declaration.
