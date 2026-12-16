# Etna constructor search experiments

All methods used the same 36 laws and the same unmodified input refinements, with seeds 0, 1 and 2 in fresh processes. Each method requested 903 cases. The first five rows reuse the earlier isolated runs. The last four use the new PBT adapters described in the benchmark README. All recorded cases passed the reference checks.

Randomized TDSyn detected 50 mutants in 17.24 seconds per seed. GP detected 54 in 67.93 seconds per seed. Together their two corpora detected 56 of 137 mutants. Detection counts are pooled across seeds.

## Mutation detection and time

The initial limit was 92 seconds per workload and seed including setup and replay. A timed-out process contributes no results to the limited columns. For the new methods only, timed-out jobs were rerun with a 420-second limit. The final columns include these separate reruns. Native enumeration still lacks both tree workloads.

Seconds are the median over seeds of summed generation and validation time, excluding compilation, property evaluation and mutant replay. Parallel processes shared a machine. Timings are approximate, especially near the limit. Mutants are counted once per workload across all seeds.

| Backend | Cases within limit | Mutants within limit | Timeouts | Final cases | Final mutants | Seconds |
|---|---:|---:|---:|---:|---:|---:|
| tdsyn | 903 | 40 | 0 | 903 | 40 | 8.12 |
| tdsyn_backward | 903 | 40 | 0 | 903 | 40 | 7.62 |
| tdsyn_random | 903 | 50 | 0 | 903 | 50 | 17.24 |
| random_search | 903 | 35 | 0 | 903 | 35 | 83.92 |
| enumerative | 231 | 20 | 6 | 231 | 20 | — |
| pbt_gp | 759 | 54 | 1 | 903 | 54 | 67.93 |
| pbt_fta | 903 | 40 | 0 | 903 | 40 | 14.47 |
| pbt_mcts | 903 | 47 | 0 | 903 | 47 | 43.79 |
| tdsyn_diverse | 231 | 34 | 6 | 903 | 48 | 412.71 |

## Mutants detected by workload, including reruns

Only passing reference cases that falsify a mutant count. The five Haskell workloads use pinned Etna implementations including the two compilation fixes in the README. IFC uses the local one-step machine. A dash indicates missing coverage. The shared subset includes stlc, fsub, luparser, ifc.

| Backend | bst / 8 | rbt / 15 | stlc / 10 | fsub / 18 | luparser / 16 | ifc / 70 | Shared subset |
|---|---:|---:|---:|---:|---:|---:|---:|
| tdsyn | 6 | 7 | 4 | 1 | 5 | 17 | 27 |
| tdsyn_backward | 6 | 7 | 4 | 1 | 5 | 17 | 27 |
| tdsyn_random | 8 | 8 | 4 | 2 | 11 | 17 | 34 |
| random_search | 7 | 7 | 0 | 0 | 6 | 15 | 21 |
| enumerative | — | — | 0 | 0 | 3 | 17 | 20 |
| pbt_gp | 6 | 9 | 8 | 2 | 12 | 17 | 39 |
| pbt_fta | 6 | 8 | 4 | 0 | 5 | 17 | 26 |
| pbt_mcts | 7 | 8 | 4 | 0 | 11 | 17 | 32 |
| tdsyn_diverse | 6 | 8 | 5 | 0 | 12 | 17 | 34 |

## Diversity across the three seeds, including reruns

Tree shapes preserve left and right orientation, ignoring keys, colours and values. Empty trees count. Term counts use the elaborated calculus terms.

| Backend | BST values | BST shapes | RBT values | RBT shapes | STLC terms | Fsub terms | Lua inputs | IFC inputs |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| tdsyn | 29 | 3 | 19 | 3 | 4 | 3 | 24 | 5 |
| tdsyn_backward | 29 | 3 | 19 | 3 | 4 | 3 | 24 | 5 |
| tdsyn_random | 206 | 10 | 73 | 3 | 11 | 8 | 56 | 5 |
| random_search | 59 | 2 | 44 | 2 | 3 | 1 | 12 | 11 |
| enumerative | — | — | — | — | 3 | 1 | 11 | 5 |
| pbt_gp | 583 | 12 | 199 | 4 | 14 | 10 | 59 | 5 |
| pbt_fta | 16 | 3 | 22 | 3 | 4 | 2 | 24 | 5 |
| pbt_mcts | 214 | 4 | 74 | 4 | 7 | 3 | 38 | 5 |
| tdsyn_diverse | 516 | 9 | 192 | 9 | 11 | 4 | 50 | 5 |

## Generation and validation time by workload, including reruns

| Backend | bst | rbt | stlc | fsub | luparser | ifc |
|---|---:|---:|---:|---:|---:|---:|
| tdsyn | 4.65 | 2.38 | 0.16 | 0.34 | 0.54 | 0.06 |
| tdsyn_backward | 4.16 | 2.44 | 0.15 | 0.27 | 0.56 | 0.06 |
| tdsyn_random | 9.95 | 3.68 | 0.17 | 1.18 | 1.5 | 0.06 |
| random_search | 14.82 | 10.47 | 7.5 | 32.78 | 6.65 | 0.13 |
| enumerative | — | — | 0.83 | 1.02 | 9.0 | 0.06 |
| pbt_gp | 41.78 | 15.38 | 1.35 | 3.57 | 7.93 | 0.14 |
| pbt_fta | 7.21 | 4.86 | 0.35 | 0.63 | 1.2 | 0.17 |
| pbt_mcts | 23.14 | 10.74 | 0.91 | 3.32 | 6.88 | 0.11 |
| tdsyn_diverse | 189.53 | 206.75 | 1.9 | 8.43 | 13.46 | 0.19 |

## Additional coverage relative to randomized TDSyn

* pbt_gp detected 6 additional mutants and missed 2 detected by randomized TDSyn. New detections include luparser/stringValP_1, rbt/no_balance_insert_2, stlc/shift_var_none, stlc/substTop_no_shift, stlc/substTop_no_shift_back, stlc/subst_var_none.
* pbt_fta detected 1 additional mutant and missed 11 detected by randomized TDSyn. New detections include rbt/no_balance_insert_2.
* pbt_mcts detected 1 additional mutant and missed 4 detected by randomized TDSyn. New detections include luparser/stringValP_1.
* tdsyn_diverse detected 3 additional mutants and missed 5 detected by randomized TDSyn. New detections include luparser/stringValP_1, rbt/no_balance_insert_2, stlc/subst_var_none.

## Extended runs

| Backend | Seed | Workload | Generation time (s) |
|---|---:|---:|---:|
| pbt_gp | 0 | bst | 99.8 |
| tdsyn_diverse | 0 | bst | 198.8 |
| tdsyn_diverse | 0 | rbt | 230.87 |
| tdsyn_diverse | 1 | bst | 189.53 |
| tdsyn_diverse | 1 | rbt | 166.14 |
| tdsyn_diverse | 2 | bst | 182.13 |
| tdsyn_diverse | 2 | rbt | 206.75 |

## Search policies

All four new policies select constructor applications. They share typed constructor expansion, SMT completion of remaining scalar fields, and the same final executable and type checks. Standalone scalar arguments use enumerative TDSyn. No mutant results enter the search.

* GP evolves constructor choices with eight genomes per generation, tournament selection, crossover and mutation. It rewards solvable shapes with a bonus for the first occurrence.
* FTA builds a bottom-up bank of symbolic templates with integer measure compatibility checks. It preserves distinct shapes.
* MCTS uses UCT and default guidance. Each new shape starts a search that reuses grammar expansions and cached solutions. No model was trained.
* Diversity-guided TDSyn explores breadth first and delays repeated shapes. It can spend considerable time searching for another feasible shape before returning an additional scalar model.
