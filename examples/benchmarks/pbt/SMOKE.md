# Smoke checks on 16 December 2026

Seed 0 with three TDSyn samples per property produced 381 trials. All 126 positive properties passed. Subject expansion passed on two predecessors and failed on the third. The term `if true then true else #0` steps to `true` even though the unused branch has an unbound variable. Four singleton problems and the three generic Sortacle checks produced one distinct tuple each. The separate tied-key check exercises nonempty sorting.

The earlier one-second test below verifies the comparison path on the unique-list predicate. Other tests ran concurrently, so these numbers should not be used to rank methods.

```sh
python -m examples.benchmarks.pbt.run --suite lists --case p19 --seconds 1 --method all
python -m examples.benchmarks.pbt.run --samples 3 --raw
```

| Method | Inputs | Distinct | Shapes | Lengths |
|---|---:|---:|---:|---|
| tdsyn | 25 | 25 | 6 | 0, 1, 2, 3, 4, 5 |
| tdsyn_backward | 25 | 25 | 6 | 0, 1, 2, 3, 4, 5 |
| tdsyn_random | 26 | 26 | 6 | 0, 1, 2, 3, 4, 5 |
| random_search | 50 | 10 | 2 | 0, 1 |
| enumerative | 2 | 1 | 1 | 0 |
| pbt_gp | 25 | 25 | 6 | 0, 1, 2, 3, 4, 5 |
| pbt_fta | 27 | 26 | 6 | 0, 1, 2, 3, 4, 5 |
| pbt_mcts | 27 | 26 | 6 | 0, 1, 2, 3, 4, 5 |
| tdsyn_diverse | 27 | 26 | 6 | 0, 1, 2, 3, 4, 5 |

## Per-property checks

| Property | Outcome | Distinct tuples out of three | Shapes |
|---|---|---:|---:|
| `color.p28_color` | pass | 3 | 3 |
| `color.p29_red_black` | pass | 3 | 3 |
| `color.color_only` | pass | 3 | 2 |
| `distribution.boolean_list` | pass | 3 | 2 |
| `distribution.colored_tree` | pass | 3 | 2 |
| `distribution.ternary_tree` | pass | 2 | 2 |
| `fragments.tezos_fork` | pass | 3 | 2 |
| `fragments.xen_descriptor` | pass | 3 | 1 |
| `fragments.llvm_add` | pass | 3 | 1 |
| `fragments.cedar_condition` | pass | 3 | 3 |
| `fragments.asl_expression` | pass | 3 | 3 |
| `fragments.logical_term` | pass | 3 | 3 |
| `heaps.sized_heap` | pass | 3 | 3 |
| `heaps.leftist_heap` | pass | 3 | 2 |
| `imp.compiler` | pass | 3 | 3 |
| `imp.optimization` | pass | 3 | 2 |
| `imp.plus2_spec` | pass | 3 | 2 |
| `imp.times_spec` | pass | 3 | 2 |
| `imp.no_whiles` | pass | 3 | 3 |
| `imp.loop_never_stops` | pass | 3 | 2 |
| `imp.aeval_relation` | pass | 3 | 2 |
| `imp.beval_relation` | pass | 3 | 2 |
| `imp.ceval_deterministic` | pass | 3 | 3 |
| `imp.step_deterministic` | pass | 3 | 2 |
| `imp.stack_step_deterministic` | pass | 3 | 3 |
| `intersections.sortedFirst_sortedFirst` | pass | 3 | 2 |
| `intersections.sortedFirst_prefixOf` | pass | 3 | 2 |
| `intersections.sortedFirst_suffixOf` | pass | 3 | 2 |
| `intersections.sortedFirst_subsequence` | pass | 3 | 2 |
| `intersections.sortedFirst_permutationOf` | pass | 3 | 2 |
| `intersections.prefixOf_sortedFirst` | pass | 3 | 2 |
| `intersections.prefixOf_prefixOf` | pass | 3 | 2 |
| `intersections.prefixOf_suffixOf` | pass | 3 | 2 |
| `intersections.prefixOf_subsequence` | pass | 3 | 2 |
| `intersections.prefixOf_permutationOf` | pass | 3 | 2 |
| `intersections.suffixOf_sortedFirst` | pass | 3 | 2 |
| `intersections.suffixOf_prefixOf` | pass | 3 | 2 |
| `intersections.suffixOf_suffixOf` | pass | 3 | 2 |
| `intersections.suffixOf_subsequence` | pass | 3 | 2 |
| `intersections.suffixOf_permutationOf` | pass | 3 | 2 |
| `intersections.subsequence_sortedFirst` | pass | 3 | 2 |
| `intersections.subsequence_prefixOf` | pass | 3 | 2 |
| `intersections.subsequence_suffixOf` | pass | 3 | 2 |
| `intersections.subsequence_subsequence` | pass | 3 | 2 |
| `intersections.subsequence_permutationOf` | pass | 3 | 2 |
| `intersections.permutationOf_sortedFirst` | pass | 3 | 2 |
| `intersections.permutationOf_prefixOf` | pass | 3 | 2 |
| `intersections.permutationOf_suffixOf` | pass | 3 | 2 |
| `intersections.permutationOf_subsequence` | pass | 3 | 2 |
| `intersections.permutationOf_permutationOf` | pass | 3 | 2 |
| `lists.p10_twos` | pass | 3 | 3 |
| `lists.p11_twos_even_length` | pass | 3 | 3 |
| `lists.p12_even_length` | pass | 3 | 2 |
| `lists.p13_successors` | pass | 3 | 3 |
| `lists.p14_length` | pass | 3 | 3 |
| `lists.p15_length_twos` | pass | 3 | 3 |
| `lists.p16_sorted` | pass | 3 | 1 |
| `lists.p17_evens` | pass | 3 | 2 |
| `lists.p18_true` | pass | 3 | 2 |
| `lists.p19_unique` | pass | 3 | 2 |
| `lists.p20_duplicates` | pass | 3 | 1 |
| `lists.sorted_insert` | pass | 3 | 2 |
| `lists.list_membership` | pass | 3 | 1 |
| `lists.sized_set` | pass | 3 | 3 |
| `lists.relative_single` | pass | 3 | 1 |
| `lists.relative_double` | pass | 3 | 1 |
| `lists.relative_circular` | pass | 3 | 1 |
| `lists.relative_sorted` | pass | 3 | 1 |
| `lists.xmonad_focus` | pass | 3 | 1 |
| `numbers.p01_two` | pass | 1 | 1 |
| `numbers.p02_reverse` | pass | 1 | 1 |
| `numbers.p03_choice` | pass | 2 | 1 |
| `numbers.p04_conjunction` | pass | 2 | 1 |
| `numbers.p05_successor` | pass | 1 | 1 |
| `numbers.p06_fixed_range` | pass | 3 | 1 |
| `numbers.p07_above` | pass | 3 | 1 |
| `numbers.p08_between` | pass | 3 | 1 |
| `numbers.p09_zero_or_between` | pass | 3 | 1 |
| `numbers.maximum` | pass | 3 | 1 |
| `numbers.five_symbols` | pass | 3 | 1 |
| `queues.batched_queue` | pass | 3 | 2 |
| `queues.bankers_queue` | pass | 3 | 2 |
| `queues.stream_prefix` | pass | 3 | 2 |
| `stack.p30_good_stack` | pass | 3 | 3 |
| `systems.ring_queue` | pass | 3 | 1 |
| `systems.runway` | pass | 3 | 1 |
| `systems.mission_keys` | pass | 3 | 1 |
| `systems.explicit_coalescing` | pass | 3 | 1 |
| `systems.explicit_split` | pass | 3 | 1 |
| `systems.implicit_coalescing` | pass | 3 | 1 |
| `systems.implicit_split` | pass | 3 | 1 |
| `terms.p31_scoped` | pass | 3 | 3 |
| `terms.p32_typed` | pass | 3 | 3 |
| `terms.linear_typed` | pass | 3 | 3 |
| `terms.substitution` | pass | 3 | 3 |
| `terms.weakening` | pass | 3 | 3 |
| `terms.unique_types` | pass | 3 | 3 |
| `terms.progress` | pass | 3 | 3 |
| `terms.preservation` | pass | 3 | 3 |
| `terms.type_soundness` | pass | 3 | 3 |
| `terms.subject_expansion` | expected_counterexample | 3 | 3 |
| `terms.raw_term` | pass | 3 | 2 |
| `trees.p21_twos` | pass | 3 | 3 |
| `trees.p22_bounded_bst` | pass | 3 | 1 |
| `trees.p23_perfect` | pass | 3 | 3 |
| `trees.p24_max_depth` | pass | 3 | 1 |
| `trees.p25_increasing` | pass | 3 | 3 |
| `trees.p26_nonempty` | pass | 3 | 1 |
| `trees.p27_paper_avl` | pass | 3 | 2 |
| `trees.sized_tree` | pass | 3 | 3 |
| `trees.sized_bst` | pass | 3 | 3 |
| `trees.avl_insert` | pass | 3 | 2 |
| `trees.unbalanced_set` | pass | 3 | 2 |
| `trees.map_delete` | pass | 3 | 1 |
| `trees.equal_index_leaf` | pass | 3 | 1 |
| `trees.half_complete` | pass | 1 | 1 |
| `trees.relative_avl` | pass | 3 | 1 |
| `trees.relative_bst` | pass | 3 | 1 |
| `docdiff.generated_overlap` | pass | 3 | 3 |
| `filesystem.generated_layout` | pass | 3 | 3 |
| `matcher.generated_matching` | pass | 3 | 3 |
| `nile.generated_recommendations` | pass | 3 | 3 |
| `sortacle.prop_isort_isValid` | pass | 1 | 1 |
| `sortacle.prop_isort_ordered` | pass | 1 | 1 |
| `sortacle.prop_isort_permutation` | pass | 1 | 1 |
| `sortacle.generated_ties` | pass | 3 | 1 |
| `toposortacle.generated_toposort` | pass | 3 | 2 |
