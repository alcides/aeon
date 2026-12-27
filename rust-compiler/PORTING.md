# Migration progress (not release-ready)

See [PARITY.md](PARITY.md) for the contract and baseline. This is a staged
migration to a native compiler; the default executable remains Python.

## Inventory

Baseline contains 90,075 Python lines in `aeon/` (including synthesis and
bindings), with ~27,000 in core/sugar/elaboration/typechecking/verification/
compilation alone. These counts are scope indicators, not percent-complete
metrics. The pipeline and public observables define completion.

| Reference | Native implementation | State |
|---|---|---|
| `core/multiplicity.py` | `src/multiplicity.rs` | Native arithmetic, parser tokens, display; differential all pairs |
| `core/types.py` (kinding operations) | `src/kind.rs` | Native kind display, source rendering, compatibility, constructor kinds; type AST pending |
| `utils/superscripts.py` | `src/scripts.rs` | Native Unicode mapping |
| `utils/location.py` | `src/location.rs` | Native file/synthetic positions |
| `utils/name.py` | `src/name.rs` | Native immutable name value, rendering, equality, id ordering, fresh counter; shared mutable binder identity and rename invalidation pending |
| `utils/persistent.py` | `src/persistent.rs` | Native persistent ordered containers, immutable snapshots; serialization compatibility and shared mutable values need integration |
| `core/types.py`, `core/liquid.py`, `core/terms.py`, liquid substitution and predicates | `src/ast.rs`, typed test adapter | All declared core syntax variants represented; primitive literal AST, type helpers, source comparison and liquid/predicate substitution differential-tested. Native parser, shared binder renaming, runtime-object values, synthesis extensions and other substitutions pending |
| Surface AST, grammar, parser | — | Pending |
| Binding, desugaring, elaboration and lowering | — | Pending |
| Type checking, refinement verification, proofs, ownership/termination | — | Pending |
| Module resolution, linking, interfaces, cache, artifact persistence | — | Pending |
| Evaluation/export/LLVM code generation | — | Pending |
| CLI, LSP, synthesis orchestration and backend integrations | — | Pending; define separately which non-compiler backends must be native |

## Test correspondence

- `tests/multiplicity_test.py` scalar/token cases are covered by exhaustive
  `add` and `mul` requests and token acceptance/rejection. Grammar, elaboration
  and lowering cases in the source test remain **unported**.
- Names cover signed and arbitrary-width IDs, ordering by ID (not by text),
  equality, Unicode whitespace and rendered subscripts/superscripts; source
  name-index invalidation tests remain unported.
- Position tests cover file and synthesized locations; parser-origin span
  preservation remains unported.
- Persistent collections exercise snapshots, duplicate keys and updates at
  chunk boundaries against the original Python implementations; compiler
  context caching/invalidation/serialization tests remain unported.

`aeon-port-probe` is a test adapter, not an `aeon` implementation. It never
runs Python. No PyO3 or hidden Python fallback has been introduced. Native
functions are designed for later Rust AST/compiler consumers; production is
not switched to them yet. The Python oracle uses the frozen `uv.lock`, to
avoid unrelated upstream dependency drift observed on existing Python CI.

## Verification

- Rust 1.101.0: `cargo build --all-targets --all-features`, `cargo test
  --all-features` (4 passed), `cargo clippy --all-targets --all-features --
  -D warnings`: passed; `cargo fmt --all` applied to new files.
- Python 3.12 with frozen test + ML extras: differential harness — **1,662
  inputs compared, zero mismatches** in the migrated leaf seam only.
- Errors at the probe boundary compare structured classes/categories;
  Python repr formatting for invalid multiplicity tokens is deliberately not
  tested there. Observable compiler diagnostics are still required at cutover.
- Original Python focused tests: `pytest -q tests/multiplicity_test.py tests/indexed_bindings_test.py tests/parser_locations_test.py` — 32 passed.
- Repository-wide `pre-commit run --all-files`: passed after formatting the new Python differential harness.
- No complete native parser, type checker, executable compiler, or end-to-end
  Rust compilation has been validated. Passing the leaf probe cannot establish
  compiler parity.

## Checkpoint 2 — native core syntax and logical substitution

- Core terms (including annotations, implicit refinement holes, recursion with
  mutual companions and decreasing measures), type variants (including both
  polymorphisms and flat existentials), literal/variable/application/Horn/hole
  refinement nodes and predicate binders are represented as immutable typed
  Rust data with source spans, arbitrary integers/IDs and exact IEEE float bits.
- `source_eq` is intentionally distinct from structural identity. The source
  liquid application prefix comparison is not transitive, Horn equality ignores
  arguments, annotations ignore types, and recursive equality ignores mutual
  companions. The implementation retains that behavior in the named comparator
  while native structural Eq/Hash retains all fields. Core float literals compare
  bits; liquid floats compare numerically. Source identity shortcuts on shared
  mutable objects and arbitrary user objects (including Python-only literal
  values and synthesis `JointCandidate`) are not asserted equivalent yet.
- Native type helpers cover `base`, `with_binders`, `is_bare`, `type_free_term_vars`,
  `get_type_vars`, `refined_to_unrefined_type`, `extract_parts`, and
  `as_predicate_type`. Preserve source quirks: ALL_OPS are strings, so the
  Name-vs-string filter is ineffective; constructor type vars are not traversed;
  unrefining an abstraction resets multiplicity/location just as in the source.
- Native liquid substitution uses a per-operation DAG memo, including the
  source's Horn-name preservation; predicate application uses simultaneous
  substitution and predicate substitution avoids capture. No changes to Python.
- Typed probe reconstructs real Python classes and compares their fields (not
  merely a hand-authored expected tree), source equality, renderings, free
  variables, type helpers and successful/error substitution results. A separate
  `core_parser_corpus.py` supplies 63 actual Python core parser outputs as inputs
  to the AST seam. It does **not** yet compare native parsing of source strings.
- Validation: 7,184 differential requests (1,662 original leaf + 5,522 new AST
  requests) with **zero mismatches**; 10 Rust tests (including 6 core AST tests),
  build, fmt and Clippy passed. Focused Python source tests (liquid, substitutions,
  core properties, parser types, polytypes): 52 passed. Repository pre-commit
  passed after formatting. Rust formatting of
  finite float text compared also on 256 seeded arbitrary IEEE bit patterns;
  no universal claim over every float/Unicode version. Source LiquidHole's
  address-bearing default repr is excluded from display comparisons; source
  diagnostic text remains a later required gate.
- No native .ae parser, binding/elaboration/typechecking, solver or executable
  compiler implemented yet. Future parser checkpoints must compare actual
  independent source parsing (valid and invalid), not just encode Python AST.

- Independently characterized the 15 malformed core source strings in
  `core_parser_corpus.py`: all rejected by Python (14 UnexpectedToken, one
  UnexpectedCharacters for an unterminated string). Native parser comparisons
  must preserve raw core error positions (e.g. `let x = 1` reports EOF at
  line 1 column 9, offset 8), distinct from surface `syntax_diagnostic` insertion
  positions. Also verified the actual Unicode surface error described in PARITY.
