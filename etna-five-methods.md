# Etna input synthesis comparison

Each method received the same 36 laws, refinements and sample counts. Seeds 0, 1 and 2 ran in separate processes for each workload. The 92-second limit per process covers setup, generation, evaluation and replay. Timed-out jobs contribute no rows. The JSON file retains inputs, replay outcomes and first counterexample indices.

## Results across all three seeds

The full suite requests 903 cases per method. Times are medians of the three per-seed sums of input generation and validation time. These exclude compilation, property evaluation and replay. Concurrent processes shared one machine, so small timing differences are inconclusive. A dash indicates missing coverage.

| Backend | Completed cases | Full suite (s) | Mutants detected | Common workloads (s) | Common mutants detected |
|---|---:|---:|---:|---:|---:|
| tdsyn | 903 | 8.12 | 40 | 1.09 | 27 |
| tdsyn_backward | 903 | 7.62 | 40 | 1.04 | 27 |
| tdsyn_random | 903 | 17.24 | 50 | 3.47 | 34 |
| random_search | 903 | 83.92 | 35 | 41.72 | 21 |
| enumerative | 231 | — | 20 | 10.93 | 20 |

Common workloads include stlc, fsub, luparser, ifc (114 mutants). Only a passing reference case falsifying a mutant counts. The five Haskell workloads use pinned Etna implementations including the two compiler fixes in the README. IFC uses the local one-step machine.

## Mutants detected by workload

| Workload | tdsyn | tdsyn_backward | tdsyn_random | random_search | enumerative |
|---|---:|---:|---:|---:|---:|
| bst / 8 | 6 | 6 | 8 | 7 | — |
| rbt / 15 | 7 | 7 | 8 | 7 | — |
| stlc / 10 | 4 | 4 | 4 | 0 | 0 |
| fsub / 18 | 1 | 1 | 2 | 0 | 0 |
| luparser / 16 | 5 | 5 | 11 | 6 | 3 |
| ifc / 70 | 17 | 17 | 17 | 15 | 17 |

## Generation and validation (seconds)

| Workload | tdsyn | tdsyn_backward | tdsyn_random | random_search | enumerative |
|---|---:|---:|---:|---:|---:|
| bst | 4.65 | 4.16 | 9.95 | 14.82 | — |
| rbt | 2.38 | 2.44 | 3.68 | 10.47 | — |
| stlc | 0.16 | 0.15 | 0.17 | 7.5 | 0.83 |
| fsub | 0.34 | 0.27 | 1.18 | 32.78 | 1.02 |
| luparser | 0.54 | 0.56 | 1.5 | 6.65 | 9.0 |
| ifc | 0.06 | 0.06 | 0.06 | 0.13 | 0.06 |

## Diversity across the three seeds

Tree shapes preserve left and right orientation, ignoring keys, colours and values. Counts include empty trees. Term counts use the elaborated calculus terms.

| Measure | tdsyn | tdsyn_backward | tdsyn_random | random_search | enumerative |
|---|---:|---:|---:|---:|---:|
| bst distinct trees | 29 | 29 | 206 | 59 | — |
| bst distinct shapes | 3 | 3 | 10 | 2 | — |
| rbt distinct trees | 19 | 19 | 73 | 44 | — |
| rbt distinct shapes | 3 | 3 | 3 | 2 | — |
| stlc distinct terms | 4 | 4 | 11 | 3 | 3 |
| fsub distinct terms | 3 | 3 | 8 | 1 | 1 |
| luparser distinct arguments | 24 | 24 | 56 | 12 | 11 |
| ifc distinct arguments | 5 | 5 | 5 | 11 | 5 |

## Differences between methods

* tdsyn_backward matched 903/903 TDSyn argument rows in order. It detected 0 additional mutants and missed 0 detected by TDSyn on the same workloads.
* tdsyn_random matched 25/903 TDSyn argument rows in order. It detected 10 additional mutants and missed 0 detected by TDSyn on the same workloads.
* random_search matched 17/903 TDSyn argument rows in order. It detected 11 additional mutants and missed 16 detected by TDSyn on the same workloads.
* enumerative matched 102/231 TDSyn argument rows in order. It detected 0 additional mutants and missed 7 detected by TDSyn on the same workloads.

## Interpretation

Randomized TDSyn detected every mutant found by default TDSyn plus ten more.
Random search found 8 additional variants, giving 58 detections across both runs at twice the case count.

All six breadth-first tree jobs exceeded the process limit. In separate
seed-zero traces for the first BST and RBT properties, enumeration exhausted
its candidate stream after three tree expressions. Each evaluated to the empty
tree, including the two nested conditional expressions. The property runner
requires eight draws for each of those laws.

These results use a fresh process for each workload and seed. The earlier
comparison reused processes across workloads. Under isolation, changing
the seed repeated the same inputs for deterministic TDSyn. The prior
diversity and mutation totals should not be pooled with this run.
