# Etna under equal generation budgets

Nine methods × six workloads × three starting seeds. Each method received 108 seconds. Each workload had three 6-second trials. Lua split each trial into 2 seconds per syntax category. Compilation, property evaluation and mutant replay were excluded. The six concurrent workers shared one machine, so small differences may reflect scheduling.

One input is one validated structured argument. Trees include their keys and values. Calculus terms are counted after elaboration. IFC counts variations and Lua counts syntax values. Each domain used the first matching property. Independent scalar arguments and combinations of several trees were excluded. No size or height was required in a refinement.

One of 216 trials returned no inputs. GP did not finish a Lua statement within the 2-second window for seed 2. That trial contributes zero.

## Totals across the six domains

Distinct counts pool the trials and deduplicate within each workload. The last column is the median of the three individual trial totals for distinct values, before deduplicating across seeds. If a candidate stream exhausted its bounded search, the worker restarted it with a seed incremented by three. Restart costs are included.

| Method | Generated | Distinct | Distinct share | Restarts | Median distinct per 36 s |
|---|---:|---:|---:|---:|---:|
| tdsyn_random | 1,421 | 582 | 41.0% | 0 | 235 |
| pbt_gp | 4,171 | 525 | 12.6% | 546 | 258 |
| pbt_fta | 5,080 | 491 | 9.7% | 512 | 458 |
| tdsyn_backward | 1,962 | 413 | 21.0% | 0 | 405 |
| tdsyn | 1,863 | 403 | 21.6% | 0 | 398 |
| random_search | 812 | 376 | 46.3% | 0 | 142 |
| pbt_mcts | 3,886 | 330 | 8.5% | 565 | 204 |
| tdsyn_diverse | 3,857 | 223 | 5.8% | 589 | 159 |
| enumerative | 1,191 | 140 | 11.8% | 0 | 140 |

## Generated / distinct inputs by workload

Each entry combines three trials, or 18 seconds per workload. High-volume workloads influence the overall totals more than slower ones.

| Method | bst | rbt | stlc | fsub | ifc | luparser |
|---|---:|---:|---:|---:|---:|---:|
| tdsyn_random | 138 / 128 | 119 / 108 | 276 / 34 | 667 / 129 | 33 / 23 | 188 / 160 |
| pbt_gp | 103 / 101 | 97 / 95 | 256 / 77 | 380 / 66 | 2,374 / 87 | 961 / 99 |
| pbt_fta | 207 / 71 | 138 / 46 | 846 / 95 | 816 / 41 | 2,452 / 87 | 621 / 151 |
| tdsyn_backward | 150 / 51 | 122 / 41 | 472 / 49 | 340 / 18 | 375 / 125 | 503 / 129 |
| tdsyn | 140 / 48 | 123 / 41 | 472 / 46 | 315 / 17 | 375 / 125 | 438 / 126 |
| random_search | 101 / 26 | 72 / 21 | 45 / 3 | 17 / 1 | 314 / 307 | 263 / 18 |
| pbt_mcts | 108 / 100 | 63 / 51 | 145 / 20 | 120 / 4 | 2,440 / 87 | 1,010 / 68 |
| tdsyn_diverse | 27 / 25 | 15 / 13 | 108 / 17 | 120 / 4 | 2,567 / 84 | 1,020 / 80 |
| enumerative | 6 / 1 | 6 / 1 | 408 / 3 | 371 / 1 | 355 / 119 | 45 / 15 |

## Distinct structural patterns

Tree shapes ignore keys, values and colours and retain the ordering of left and right branches. Calculus and Lua skeletons retain constructor names and omit scalar fields. For IFC the pattern is the six-label tuple without either payload.

| Method | bst | rbt | stlc | fsub | ifc | luparser |
|---|---:|---:|---:|---:|---:|---:|
| tdsyn_random | 18 | 11 | 22 | 106 | 23 | 38 |
| pbt_gp | 17 | 10 | 41 | 56 | 77 | 24 |
| pbt_fta | 15 | 10 | 53 | 38 | 77 | 51 |
| tdsyn_backward | 11 | 9 | 30 | 17 | 92 | 30 |
| tdsyn | 11 | 9 | 29 | 16 | 92 | 30 |
| random_search | 2 | 2 | 2 | 1 | 279 | 7 |
| pbt_mcts | 8 | 5 | 12 | 4 | 77 | 15 |
| tdsyn_diverse | 9 | 5 | 12 | 4 | 76 | 17 |
| enumerative | 1 | 1 | 2 | 1 | 112 | 7 |

## Tree observations

The empty tree counts as one shape. Height is measured after generation and is zero for an empty tree. Ordering and red-black invariants were checked independently for every distinct tree.

| BST | Trees | Empty | Distinct trees | Shapes | Max nodes | Max height |
|---|---:|---:|---:|---:|---:|---:|
| tdsyn_random | 138 | 3 | 128 | 18 | 5 | 5 |
| pbt_gp | 103 | 3 | 101 | 17 | 5 | 5 |
| pbt_fta | 207 | 3 | 71 | 15 | 5 | 3 |
| tdsyn_backward | 150 | 3 | 51 | 11 | 5 | 5 |
| tdsyn | 140 | 3 | 48 | 11 | 5 | 5 |
| random_search | 101 | 67 | 26 | 2 | 1 | 1 |
| pbt_mcts | 108 | 3 | 100 | 8 | 3 | 3 |
| tdsyn_diverse | 27 | 3 | 25 | 9 | 3 | 3 |
| enumerative | 6 | 6 | 1 | 1 | 0 | 0 |

| RBT | Trees | Empty | Distinct trees | Shapes | Max nodes | Max height |
|---|---:|---:|---:|---:|---:|---:|
| tdsyn_random | 119 | 3 | 108 | 11 | 5 | 3 |
| pbt_gp | 97 | 3 | 95 | 10 | 5 | 3 |
| pbt_fta | 138 | 3 | 46 | 10 | 5 | 3 |
| tdsyn_backward | 122 | 3 | 41 | 9 | 5 | 3 |
| tdsyn | 123 | 3 | 41 | 9 | 5 | 3 |
| random_search | 72 | 52 | 21 | 2 | 1 | 1 |
| pbt_mcts | 63 | 3 | 51 | 5 | 3 | 2 |
| tdsyn_diverse | 15 | 3 | 13 | 5 | 3 | 2 |
| enumerative | 6 | 6 | 1 | 1 | 0 | 0 |
