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
| Surface/core AST, grammar, parser | — | Pending |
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
