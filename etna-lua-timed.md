# LuParser input generation

All 1,058 distinct inputs across nine methods passed the original Etna Haskell round-trip properties at f22b56b. No inputs were discarded.

Each method had 18 seconds across seeds 0, 1 and 2, split equally between values, expressions and statements. Compilation and Haskell replay ran outside the clock. Each pattern retains the ordered constructors and omits scalar payloads. Counts pool all three seeds.

| Method | Generated | Distinct inputs | Patterns |
|---|---:|---:|---:|
| tdsyn_random | 321 | 305 | 137 |
| pbt_mcts | 571 | 290 | 27 |
| pbt_gp | 508 | 285 | 45 |
| tdsyn_diverse | 376 | 196 | 27 |
| pbt_fta | 540 | 125 | 71 |
| tdsyn | 295 | 97 | 23 |
| tdsyn_backward | 313 | 95 | 23 |
| random_search | 220 | 21 | 7 |
| enumerative | 39 | 11 | 6 |

These results supersede the Lua rows of the earlier timed comparison. The input types and string constraints have changed.
