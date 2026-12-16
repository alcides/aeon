# Etna generator comparison

Each backend used seeds 0, 1 and 2, the same contracts, search limits and sample counts. All 36 properties ran for every seed. The JSON file retains arguments, replay outcomes and per-property witnesses.

## Generation and validation time

Seconds per seed, median of three runs. The total is the median of three sums. It excludes compilation, evaluation of the properties and mutation replay. Jobs ran concurrently on one machine, so treat timings as approximate.

| Workload | tdsyn | random_search |
|---|---:|---:|---:|
| bst | 4.95 | 17.16 |
| rbt | 2.7 | 10.68 |
| stlc | 0.14 | 5.42 |
| fsub | 0.27 | 36.27 |
| luparser | 0.51 | 11.43 |
| ifc | 0.07 | 0.2 |
| Total | 8.62 | 78.41 |

## Mutants detected

Count each variant once per workload across all seeds. Only a false result on a passing reference input counts. The five Haskell workloads use pinned Etna implementations, including two compile repairs documented in the suite README. IFC uses the local one-step machine.

| Workload | tdsyn | random_search |
|---|---:|---:|---:|
| bst / 8 | 6 | 7 |
| rbt / 15 | 8 | 6 |
| stlc / 10 | 4 | 0 |
| fsub / 18 | 1 | 0 |
| luparser / 16 | 5 | 5 |
| ifc / 70 | 24 | 15 |
| Total / 137 | 48 | 33 |

## Input diversity

Counts pool the three seeds. Shapes preserve left and right orientation and ignore keys, values and colours. Tree counts include repeated arguments, including multiple inputs to one law. Terms are counted after elaborating syntax plans.

| Measure | tdsyn | random_search |
|---|---:|---:|---:|
| bst trees | 624 | 624 |
| bst distinct_trees | 118 | 59 |
| bst distinct_shapes | 3 | 2 |
| rbt trees | 240 | 240 |
| rbt distinct_trees | 49 | 36 |
| rbt distinct_shapes | 3 | 2 |
| stlc distinct terms | 4 | 3 |
| fsub distinct terms | 3 | 1 |

| bst nodes | tdsyn | random_search |
|---|---:|---:|---:|
| 0 | 78 | 424 |
| 1 | 390 | 200 |
| 2 | 156 | 0 |

| rbt nodes | tdsyn | random_search |
|---|---:|---:|---:|
| 0 | 30 | 176 |
| 1 | 150 | 64 |
| 2 | 60 | 0 |

## Complementary coverage

Both backends detected 28 of the same variants. TDSyn alone detected 20 and random search alone detected 5. Together they detected 53 variants, using twice the number of cases.

## Additional randomized TDSyn tree runs

Using the same three seeds, `tdsyn_random` produced 231 distinct BSTs with 10 shapes and detected all 8 BST mutants. It produced 102 distinct red-black trees with 3 shapes and detected 8 of 15 mutants. These additional runs are separate from the two-backend totals.
