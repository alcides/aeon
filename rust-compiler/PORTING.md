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
| `core/aeon_core.lark`, `core/parser.py`, parser-facing term-to-liquid helpers | `src/core_parser.rs`, `src/generated/core_tables.json` | Native core expression/type parsing and contextual lexer; differential 1,562 requests. Surface parser and registry-driven reflection remain separate |
| `sugar/aeon_sugar.lark`, `sugar/proof_layout.py`, postlexer, `errors/syntax.py` | `src/surface_parser.rs`, `src/proof_layout.rs`, `src/generated/surface_tables.json` | Native program, expression and type start rules, layout, position-bearing concrete syntax tree and syntax diagnostics |
| `sugar/stypes.py`, `sugar/program.py`, `TreeToSugar` and proof expansion | `src/surface_ast.rs`, `src/surface_transform.rs` | Typed surface AST and native parser actions for program/expression/type; source field parity tested, mutable binder identity and remaining AST helpers pending |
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

## Checkpoint 3 — native core source parser

- `parse_term` and `parse_type` are native Rust entrypoints for the existing
  **core** grammar (`aeon/core/aeon_core.lark`), not the separate `.ae` surface
  program grammar. Checked-in deterministic LALR state tables preserve the
  source grammar's conflict resolution, contextual terminal order and keyword
  remapping. Development-only `tools/generate_core_tables.py` exports them
  from the frozen Lark grammar; the runtime Rust lexer, state stack, bounded
  CST arena and semantic actions do not call Python. CI verifies the tables
  and regex-terminal assumptions against the source grammar before building.
- Native semantic actions construct typed Rust core nodes (including curried
  operators, the reference's right-recursive core arithmetic, signed floats,
  dependent/refinement types, kinds and lambda/let/rec/type applications).
  Parser-facing term substitution, beta/let inlining and conversion to liquid
  syntax support empty-registry refinement parsing. The source sometimes
  successfully parses a refinement whose conversion gives Python `None`;
  Rust records an explicit `Unliquefiable` node, invalid for checking, rather
  than accepting it as a valid liquid proposition. Registry-driven datatype
  eliminator reflection and the full substitution passes remain to be ported.
- Native lexing reproduces priority-sensitive signed floats, comments, operator
  identifiers and contextual keyword recognition. Primitive string escapes
  include named Unicode characters via pinned Unicode 15 names (Python 3.12
  reference); lone surrogate escapes cannot be represented in Rust's UTF-8
  `String` and report `UnsupportedScalar` rather than silently changing the
  value. Full parity for surrogate-containing runtime strings is outstanding.
  Explicit resource limits (16,384 LR stack states, 512 semantic/inline depth)
  report `ResourceLimit`, not a successful parse or syntax rejection; revisit
  these when moving to the full grammar and downstream iterative transforms.
- Independent differential input is the actual source string. Compare full AST
  wire output of Python Lark vs native Rust, or raw `UnexpectedToken`,
  `UnexpectedCharacters`, `VisitError` category, token kind/text, expected
  terminals and scalar line/column/offset (core raw EOF uses the last token's
  start). Source core AST uses synthesized default locations; surface parser
  must independently preserve real spans and editor diagnostics. Error-message
  prose from raw transformer exceptions remains a later diagnostic gate.
- Verification: **8,746 total differential requests, zero mismatches**. New
  parser seam: 1,562 requests (1,530 distinct domain/source combinations), 895
  accepted, 609 UnexpectedToken, 53 UnexpectedCharacters, 5 VisitError. Reused
  138 distinct constant source strings in tests importing the core parser,
  plus precedence, malformed input, lexer priority, Unicode, generated nested
  expressions and 600 deterministic token-level noise controls. No Python in Cargo runtime. 16 native tests (6
  new parser tests), build, fmt and Clippy passed. Focused existing Python
  backend/typevars/parser types/wellformed/parser locations: 49 passed.
  Repository-wide pre-commit passed after formatting.
- Next: migrate **surface AST** and the full surface program grammar, including
  postlexing (method/constructor dot distinction), actual source-span fields,
  declarations, inductives/typeclasses, imports and proof syntax. Reuse the
  fixture controls listed in PARITY.md, existing `.ae` example corpus and
  source diagnostic tests. No end-to-end Rust compilation yet.

## Checkpoint 4 — native surface program syntax and diagnostics

- The entire program start grammar in `aeon/sugar/aeon_sugar.lark` is now
  recognized by native Rust (333 grammar productions, 716 LR states). This
  is the **concrete syntax tree** stage, before `TreeToSugar`, not yet
  the surface semantic AST. It covers declarations, imports, namespaces,
  reexports, inductives/abstract refinements, typeclasses, QTT binders,
  pipelines, proof syntax, list/array literals, pattern matching and holes.
  No Python runtime is needed to recognize programs. Standalone expression
  and type start-rule APIs still need dedicated native entrypoints.
- Share the native contextual scanner and LR state/arena engine with the
  core grammar; distinguish surface-specific regex priorities and named
  Unicode operators. Implement `MethodDotPostLex` using adjacent significant
  token scalar offsets, including method chains, and `proof_layout` including
  indentation, comments, escaped strings, array brackets, CRLF and Python
  Unicode word-boundary behavior. The generated deterministic tables
  include exact Lark tree-filtering/inline/placeholder metadata. Rust builds
  the native tree, token spans and container spans, including the distinction
  between parenthesized expression spans and inner expression spans.
- Native source-oriented syntax diagnostics use grammar-derived FIRST
  categories and LR continuation acceptance (including reductions), not
  guesses from the first few tokens. Match raw lexer/parser error class,
  expected tokens, token kind/text, scalar coordinates, and actual public
  Python diagnostic message, file location, source excerpt, tab-expanded
  caret and EOF insertion position. Freeze Python 3.12 Unicode 15 word and
  printable classifications for proof layout and unexpected-character repr.
  Source errors from semantic actions are not part of this syntax boundary.
- Independent source comparisons: 890 distinct program strings (582
  recognized by Python Lark, 273 UnexpectedToken, 35 UnexpectedCharacters),
  plus 43 proof-layout requests; **933 new requests, zero differences**.
  Includes stratified samples of actual `.ae` examples across directories,
  deterministic malformed-source generation, namespace/class/instance and
  theorem fixtures, Unicode columns, dot attachment, left associativity,
  layout and syntax-error controls. Compare all tree nodes and tokens,
  child counts and full scalar spans/container spans when accepted, or raw
  and rendered diagnostic values when rejected. The source oracle does not
  feed Python trees to the Rust parser. Aggregate **9,679 differential
  requests, zero mismatches**; 20 native Rust tests, build, fmt and Clippy;
  203 existing Python parser-location, pipeline, syntax-diagnostic,
  method-call, theorem-syntax and typeclass tests passed; repository-wide
  pre-commit also passed. Native probe recognized a program with no Python
  on PATH.
- CI checks both grammar exports reproducibly; surface table export verified
  with differing Python hash seeds. Python code remains unchanged. The
  raw parse operates on the layout-expanded source as in Lark; the error
  renderer uses original source lines. LSP UTF-16 conversion, semantic
  AST locations, full `TreeToSugar` transformations, semantic errors,
  and compiler verification are still outstanding. Native syntax acceptance
  does not imply semantic AST construction or successful typechecking.
- Next: use the native program tree to construct typed surface AST
  (`stypes.py`, `program.py`, `TreeToSugar`, `proofs.py`). Characterize
  native vs actual Python AST fields with a deterministic fresh counter
  and true file locations; parser-generated proof/desugaring constructs
  must not be discarded. Then move on to binding, import resolution and
  elaboration/lowering as planned.

## Checkpoint 5 — native semantic surface AST and all parser starts

- The typed surface representation includes all declared surface type and
  term variants (including elaboration-only instance/implicit-refinement
  holes), branches, imports, opaque/linear types, inductives and measures,
  decorators, definitions with all binder metadata, classes and instances,
  namespace/export/reexport handling and mutual recursion. Namespace/group
  flattening follows the source `Program` transformation. Names and kinds
  use existing native values, terms/types use immutable typed Arc nodes.
- Native `surface_transform::parse_program`, `parse_expression` and
  `parse_type` construct semantic ASTs directly from Rust syntax trees.
  The expression and type start-rule tables are exported independently from
  the corresponding frozen reference Lark configurations, not simulated
  by parsing a dummy definition. Filename and a caller-owned fresh counter
  are explicit. Reference left-to-right transformation order is preserved,
  including parser-generated refinement names, instance arguments, mutual
  IDs, typed-lambda holes, theorem/proof names and synthesized/file spans.
- Semantic actions preserve reference distinctions: simple builtin and
  applied constructor names, `Set` default arguments, QTT multiplicities,
  operator and method desugaring, anonymous/qualified match branches,
  destructuring lets, proof combinator applications, list constructors,
  power-of-two array chunk construction and balanced concatenation, axioms
  and tactic/proof expansion. `calc` checks source equality of adjacent
  endpoints using the source dataclass comparator, separate from structural
  Rust identity. In particular annotations ignore type/loc for source
  comparison, qualified variables include loc, and floating surface literals
  compare numerically rather than by bits; the AST wire still preserves bits
  and all fields. Scope/binder sharing and mutation are not yet ported.
- Syntax diagnostics use the selected real grammar start. Semantic
  `TypeApplicationSyntaxError` and `ProofElaborationError` preserve
  reference message and location; transformer `VisitError` compares the
  original exception class, not its full Python stack/exception prose.
  The source explicitly empty proof fact list may yield a missing let value
  (Python None); native `SLet.var_value: Option<STerm>` preserves the
  invalid absence rather than manufacturing a proof. This is a semantic AST,
  not a well-typed program or proof, and downstream checking must reject
  malformed missing values. Lone-surrogate escapes still report
  UnsupportedScalar. Explicit ResourceLimit guards remain (512 syntax-tree
  traversal depth, 256 list elements and 512 proof-sequence bindings for
  recursive semantic expansions); revisit these limits and recursive
  serialization/comparison before full parity. They are not successful parses
  or claimed matched Python syntax errors.
- Independent semantic AST tests compare every dataclass field (including
  source/synthetic locations, raw IEEE bits and arbitrary-width name/ID/
  integer strings, order of named decorators, and final fresh-counter
  state) against the actual Python parser. Actual source strings include
  933 program, 206 expression and 195 type requests, with actual source
  tests' literal calls, stratified real example files, malformed fixtures,
  proof/layout/binder controls, array chunk boundaries and generated noise.
  All **1,334 new requests, zero observed differences** (714 AST outputs,
  611 syntax errors and 9 semantic errors). Aggregate **11,013 differential
  requests; zero mismatches**. Syntax errors compare raw and rendered
  diagnostic values. Not all elaboration-only node categories are created
  by the parser, and shared mutable object identities are not compared.
- Rust build, fmt, Clippy, 25 tests (five new semantic/limit tests) passed.
  Deterministic grammar regeneration for all start rules verified using
  differing hash seeds. Repository-wide pre-commit passed. 219 focused
  existing Python tests passed (parser types/locations, pipelines, method
  calls, theorem syntax, typeclasses, match/inductives, roundtrips, n-ary
  refinements and string escapes). A broader run including the heavyweight
  paper-proof verification test was stopped at the proof test after several
  minutes; that suite is not claimed to have passed. Python product and
  default executable unchanged.
- Next: migrate surface AST helpers/analysis, binding and shared mutable
  binder identity (including cache and rename behavior); then imports,
  desugaring, elaboration and lowering, before type/ownership/termination
  checking and SMT. Parser parity is not compiler parity.

## Checkpoint 6 — native surface/core binding and live name scopes

- `surface_bind.rs`: native term/type/program binding, including definition
  and mutually recursive group pre-registration, inductive forward references,
  per-inductive measure scopes, dependent QTT and instance binders, refinement
  parameters before argument types, leading abstraction scopes for termination
  metrics, match patterns, holes and decorator traversal. Preserve the source
  distinction between binder identity and lookup by text (even for an already
  assigned incoming ID); type declarations for builtins take canonical ID 0.
  Scope and fresh-allocation order, preserved and reset span fields, and
  expression/type/program error shapes are compared to the reference.
  `bind_expanded_program` deliberately implements `expand_classes=False`;
  actual typeclass expansion is outstanding.
- `core_bind.rs`: type, liquid and term binding, including predicate scopes,
  Horn argument sorts, recursive metrics, and post-binding mutual companion
  reconstruction. Native context entry binding mirrors both core and surface
  versions including constructor/formal sorts and core builtin reinjection.
  Source-unsupported existential/invalid liquid nodes and unsupported
  elaboration AST shapes reject rather than progressing to verification.
- `name.rs` now shares immutable name allocations across clones, with
  structural equality/hash unchanged and explicit pointer identity separate.
  Surface differential traces compare the complete partition of newly
  minted name occurrences by field path (source actual object identity vs
  Rust allocation identity). No serialized value-only stand-in for these
  fresh binder references. Existing parse/global builtin object aliases are
  not measured by this partition.
- `bindings.rs`: native shared mutable binder/name handles and persistent
  scope snapshots, separate raw list mutation, exact first-binding core
  lookup, latest textual elaboration lookup/method resolution, live types,
  name mutation/replace epoch invalidation of cached prefix hits and deferred
  suffix insertion. The context differential corpus includes the #723
  warmed-cache regression, structure edits, independent and shared name
  cells, refinement exclusion and 120 generated mutation traces. Type
  checking and elaboration are not yet integrated with this layer. In
  particular the bound AST stores immutable Name values (not mutable
  context handles), so arbitrary later AST name mutations, full context
  metadata/trust/kinding, constructor registries/instances and artifact
  persistence remain outstanding. Raw invalid mutation inputs and full
  assertion diagnostic prose are not covered. No performance claim.
- Independent comparisons: **4,831 added requests, zero differences**:
  1,425 surface parse/bind, 1,562 core parse/bind, 1,671 constructed core
  bind/companion, 121 context mutation traces (including repeated lookups),
  and 52 context/term binding requests. Aggregate **15,844 differential
  requests; zero mismatches**. 30 Rust tests, Cargo build/fmt/Clippy and 71
  focused existing Python tests (indexed bindings, snapshots/linking,
  scopes, decreasing metrics, mutual recursion and parser types/locations)
  passed. The native mutual binding probe works without Python on PATH.
  Python compiler/default entrypoint are unchanged. The previous checkpoint's
  Rust and Docs workflows passed; its independent Python full-suite and
  rl_mcts jobs failed. No full compiler parity or cutover is claimed.
- Next: migrate surface AST analysis/equality/substitutions and typeclass
  expansion, then imports/resolution/desugaring and elaboration/lowering.
  As more compiler phases use contexts, complete the registry/instance/trust
  fields and validate the cross-phase alias behavior on real programs.

## Checkpoint 7 — surface transformations and typeclass expansion

- `surface_analysis.rs`: free type variable analysis matching source
  location-sensitive variable equality, lower-case constructor variable
  convention, ignored refinement sort/predicate variables and polymorphic
  binder filtering. Native surface diagnostic rendering for declared
  parser-reachable type/term forms supports source ValueError messages and
  instance-head/superclass diagnostics. Arbitrary SInduction dataclass repr
  and unification variables are still outside this seam.
- `surface_substitute.rs`: all public source surface substitution operations
  (one-step nested refinement normalization, exact Name and textual skolem
  matching in types and terms, higher-kinded constructor application,
  value substitution respecting the source's particular binder scopes,
  refinement parameter renaming and top-level refinement alignment).
  Preserve source locations on rebuilt terms, synthesized defaults on
  rebuilt types except alignment, argument multiplicities, instance flags,
  recursive companions/metrics and match binders. Source unsupported nodes
  return typed errors; no verification claim.
- `surface_equality.rs`: alpha comparison preserves the source's specific
  binder-renaming rules separately from structural Eq and dataclass-style
  comparison. Retain the source's ignored quantities/instance flags in
  alpha comparison and checked annotation types; numeric comparison
  handles exact arbitrary-width int/float/bool equality at the surface
  boundary without rounding large integers to floats. Literal wire still
  preserves bit identity.
- `typeclasses.rs`: compilation-local class/instance registry, type-variable
  kind inference, superclass topological traversal, duplicate/cycle/unknown
  checks, dictionary inductives, superclass and eta-expanded method
  projections (including polymorphism and QTT argument metadata), instance
  defaults, ordered constraints and named/anonymous providers. Native
  first-order head-overlap unification includes repeated variables, disjoint
  variable scopes and occurs check. Registry qualification and reset tested.
  `surface_bind::bind_program` now expands before binding, retaining registry
  metadata for elaboration. The independent parse/expand/default-bind seam
  compares generated AST, registry, exact TypeClassError messages/locations,
  fresh counter and newly bound Name alias partitions. Source namespace
  imports/hoisting, dictionary resolution and checking laws remain future
  work; emitted native projection strings are not executed in this stage.
- Source helper constants/constructors are represented by existing native
  STerm/SType factories; unused private `_stype_head_name` is not ported.
  Surface immutable AST sharing/mutation and artificial same-spelling
  distinct type-variable set iteration order remain limitations; source
  dataclass SInduction repr and runtime objects not claimed equivalent.
- Independent differential validation: **4,834 added requests**, comprising
  4,596 typed surface transformation/equality cases (actual parsed and
  constructed ASTs), 238 independently parsed typeclass expand/default-bind
  cases (146 AST outputs, 88 TypeClassError outputs, 4 syntax errors; 119
  distinct programs including real examples/source tests and controlled
  errors). All zero mismatches; aggregate **20,678 differential requests,
  zero mismatches**. An initial broad search for words in example comments
  was stopped and replaced with the declaration-specific corpus; that
  preliminary run is not claimed passed. Rust build, fmt, Clippy,
  38 native unit tests and
  69 focused existing Python tests (equality, substitutions, typeclass
  expansion/resolution/higher kinds) passed. The previous checkpoint's
  Rust and Docs workflows passed; Python workflow failed separately.
- Next: migrate real module/import discovery and dependency ordering,
  declaration/constructor canonicalization, and remaining desugaring
  transformations. Integrate the native context registry, constructor
  dictionaries, imported classes, metadata, proof blocks/reflection and
  type-variable introduction, then elaboration/lowering. The actual
  compile_program path intentionally binds with expand_classes=False before
  desugar; imported classes are gathered and expanded once during desugar,
  not preemptively by the isolated default binder. Keep actual compiler
  verification/CLI cutover gates.

## Checkpoint 8 — source sessions, import and module name resolution, interface lifting

- `module_resolution.rs`: real filesystem source resolver and explicit
  compilation-local source session. Ordered search containers, package
  fallback, platform path separator, canonical dedup of symlink aliases and
  relative roots, symlink-aware parent/missing-suffix resolution and loop
  detection, package-only containment, attempted source paths, override-only
  files and universal-newline disk reading, and parsed-module cache keyed
  by canonical path. Cache returns shared immutable AST handles; clears and
  independent sessions are observable. Parse failures do not cache; imported
  syntax diagnostics carry the actual filename/source excerpt. Missing
  module message uses source path-list repr; tested IO categories/path, not
  platform-specific OS error prose. Linux filesystem fixtures only;
  non-UTF-8/Windows paths remain unverified. CompilationOptions carries
  source defaults and positive-value validation; solver options not active
  until verification. No compiled-unit cache or trusted source acceptance.
- Native `file_imports`, DFS dependency-order projection and imported
  typeclass metadata discovery (including shared dependency diamond and
  repeated local datatype opens). The source metadata helper skips errors;
  this cannot count as successful source compilation. Cyclic/missing cache
  entry ordering matches the source helper only; actual graph compilation,
  cycle diagnostics and cache invalidation remain pending.
- `name_resolution.rs`: qualified and ordered unqualified/constructor scopes,
  lexical term/type/definition reference resolution, dependent refinements,
  match pattern qualifiers, unknown-qualifier nested method recovery,
  ambiguous opens, local module prefixing and refresh of inductive
  constructor scopes. Preserve source-specific metadata omissions on
  reconstructed definitions, recursive terms and instance arrows rather than
  changing behavior during migration (recorded separately for later fixes).
  Full source import inlining requires inductive expansion and is outstanding.
- `import_interfaces.rs`: metadata-only import interface descriptors,
  module-qualified/aliased/open/selective scope construction from supplied
  interfaces, type declaration deduplication, dependency-first imported
  class/instance metadata, and extension of elaboration scope and
  constructor maps with imported declarations, exports and uninterpreted
  signatures. Existing entry handles remain shared; instance values are
  copied, mutable instance-list identity is not yet ported. Descriptors are
  explicitly not checked artifacts and are never assigned trust.
- `lifting.rs`: all public source core-to-surface lift operations plus
  predicate-to-term/lift, including conditional predicates, implicit holes,
  exact source/synthesized spans, quantities, and reference behavior of
  dropping unresolved Horn-only refinements from exposed signatures.
  Unsupported existential or malformed liquid nodes reject. Actual
  lower-to-core, SMT checking, proof obligations and dictionary verification
  are still to be migrated.
- **2,081 added differential requests, zero mismatches**: 106 real-filesystem
  source-session traces (1,268 operations including cache identity, aliases,
  overlays, errors, fresh counter and source paths), 184 dependency-order
  graphs, 881 name/scope resolutions, 71 metadata-interface/extended-context
  cases, 839 constructed core-to-surface lifts (393 liquid, 373 terms, 67
  types, 6 predicates). Aggregate **22,759 differential requests, zero
  mismatches**. Native 45 unit
  tests, Cargo build/fmt/Clippy and 122 focused Python source tests passed
  (compilation sessions/units, shared imports, syntax diagnostics, context
  linking, package-only import resolution). Previous checkpoint Rust and Docs
  green; Python workflow failed separately. No end-to-end Rust compilation
  claim: source Python run of the shared-dependency execution test is
  reference-only.
- Next: migrate `sugar/inductives.py` (inference/expansion of inductive
  refinement params, constructors, measures, recursors), `sugar/induction.py`
  and remaining pure desugaring transforms, then integrate actual source
  imports/recursive body inlining, canonical declarations and full
  desugar/lowering/elaboration. Preserve actual compile_program pre-binding
  with expand_classes=False until imported classes have been gathered.

## Checkpoint 9 — inductive expansion, structural induction, source inlining and spine construction

- `inductives.rs`: all public source inductive rforall inference and
  expansion operations, measure canonicalization, typed constructor metadata
  registry, constructor/projection/measure/recursor definitions and predicate
  parameter retention checks. Structural measure detection follows actual
  declared equations (integer sums, direct recursive-field occurrence counts,
  conjunction, either orientation, correct self binder), including the
  existing Nat zero vs Tree leaf-one regression. Preserve source quirks in
  generated fields and quantities (constructor vs recursor-handler metadata).
  Registry replacement/clear behavior matches source metadata; actual SMT
  cache clearing and recursive-function installation remain unported.
- `induction.rs`: source proof-induction expansion over local/imported
  datatypes, validate constructor and induction-hypothesis arity, synthesize
  recursive calls and scoped let facts, preserve explicit metrics or add
  structuralRank when the source has one. Preserve traversal into direct
  term fields/match branches, exact ProofElaborationError location/message.
  Does not itself check a theorem or termination.
- `source_imports.rs`: source `handle_imports` over the real native source
  session, inference/expansion, dependency-first inline order, module
  prefixing, per-inductive public member aliases, local/import-shadowing and
  visibility, preserved native-import definitions (not executed), selective
  imports/open ambiguity, reexports, seen module state and constructor
  scopes. Compare actual file resolution, registry, freshness and errors
  against reference. Source traversal skips already-seen cycles; full
  compile-cycle rejection, interface trust and compiled artifact lifecycle
  remain separate.
- `desugar_helpers.rs`: source main-tail selection, type-decl dedup by
  arity, type-of-definition, actual unary Int recursive-call metric
  inference, definition-to-SRec conversion and mutual companion signatures,
  uninterpreted entries and source-order spine construction, pattern
  lowering to generated recursors with declaration-order handlers. Source
  unresolved matches/omitted handlers remain unresolved or explicit holes,
  never a proof. These helpers are still isolated from the remaining
  desugar stages; native strings in constructor/recursor AST nodes are
  **not** executed by a Python runtime.
- **771 added differential requests**: 437 inductive/proof requests
  (443 phase traces), 12 new filesystem source-inline traces
  (48 inline operations; repeated cache clears and independent sessions),
  and 322 pure signature/spine/match helper requests. New registry lifetime
  comparison snapshots the actual Python mutable state at each observation
  (rather than inadvertently retaining later dict edits). Aggregate
  **23,530 differential requests, zero mismatches** in the complete run.
  Cargo build,
  formatter, Clippy, 51 Rust unit tests and 63 focused existing Python tests
  passed (inductive/measure, imports, recursion/termination, list induction,
  indexed relation contracts). Previous checkpoint Rust and Docs workflows
  passed; Python workflow still fails separately. No end-to-end Rust
  compilation or checked theorem claim.
- Next: migrate remaining pure desugaring stages: concrete type
  canonicalization and scope replacement, bare parametric types and
  implicit forall/rforall introduction, refinement-library inline and
  reflection markers, tactic/metadata/decorator queues and provider hoisting.
  Then integrate actual module context and full desugar orchestration with
  pre-binding and imported typeclasses in the reference order; elaborate,
  lower, typecheck/verify and link. Maintain native-only runtime end state.

### Checkpoint 10 — definition type preparation and source proof preparation

- `desugar_types.rs`: native bare parametric constructor expansion with a
  per-definition fresh-argument cache; implicit forall discovery across
  signature and body, with inferred kinds and explicit scope; implicit
  refinement parameter inference including source-file and imported names,
  sort consistency and forall nesting. Native definition and imported
  constructor canonicalization, exact-ID and normalized textual concrete
  replacement, conditional traversal based on used variables and nested
  refinements, context signatures/maps and source metadata resets.
- `desugar_proofs.rs`: source `_` reflection expansion, recursion detection,
  metric inference and unreflectable-construct checks (including actual
  registered recursor handlers); source standard refinement predicate
  inlining; native import detection and `@gpu` scope injection; native
  lowering of tactic blocks to distinct holes and ordered script metadata,
  including existing metadata collisions. Neither generated equations nor
  inferred metrics nor script metadata establish proof or solver trust.
  Recursive predicate inlining is bounded with an explicit failure, not
  acceptance; this pathological resource-bound behavior is documented
  separately from ordinary source parity.
- New differential probes independently parse source or transform explicitly
  typed fixtures, compare every intermediate phase's AST and fresh counter,
  actual error category/message, imported context fields/maps,
  inferred sorts and tactic metadata. Constructed SBy fixtures are explicit
  because some proof syntax is lowered by the parser itself. No hidden
  Python execution in the Rust code.
- Next: decorator metadata/queue processing (surface and core boundary),
  provider hoisting including native-expression lexical dependencies, then
  full native desugar orchestration with actual source sessions, registry
  clearing, import scopes, local/combined inductives and mutual-group
  restoration. Finish elaboration, lowering, verifier, linking, execution
  and CLI/LSP/synthesis. The Python compiler remains authoritative.
- Verification: **1,041 new differential requests** (732 definition/type/
  context requests and 309 reflection/proof-preparation requests, including
  actual class/inductive expansion for higher-kinded dictionary types and
  explicit tactic metadata fixtures). Aggregate **24,571 requests, zero
  mismatches**. 59 native unit tests; 57 focused existing Python tests
  (reflection, higher-kinded classes, parametric refinements, GPU scope),
  build, fmt, Clippy and pre-commit passed. Native type and reflection
  preparation also ran with no Python on PATH. Previous head's Rust and
  Docs CI passed; the separate full Python workflow still failed. New CI
  pending. Not an end-to-end checked compiler yet.

### Checkpoint 11 — surface decorators, display preparation and provider hoisting

- `decorators.rs`: typed function metadata, goal and ground I/O values,
  registry and arity/prefix splitting, every registered sugar decorator
  (`bounded_cnf`, optimization and multi-objective helpers, `require`,
  recursion/error/cluster/property, documentation, examples, CSV), and
  ordered primary/helper definitions. Preserve numeric training extraction
  only for the source's supported patterns, legacy list values vs registered
  fully applied constructor trees, and runtime targets independently of
  fitness. CSV text parsing has an explicit caller-supplied file reader,
  Unicode 15.0 numeric digits, row width/types, quote/newline handling,
  exact numeric or categorical error AST. Merge tactic metadata with other
  function metadata. Collect core-phase decorator queue, do not run it.
- `surface_pretty.rs`: native expression/type display and memoized doc
  algebra, precedence/associativity, Unicode operator spelling, source
  width/indent rules, display-only normalization and unused binders. Example
  text and typed metadata compared with the source printer. Recursor-schema
  display restoration and complete whole-program formatter/fallback repr
  remain pending; nothing here counts as a proof or optimization.
- `provider_hoist.rs`: stable native-import partition and native dependency
  collection in bodies/signatures including lexical native-expression
  globals. Pin RustPython parser 0.4.0 with `num-bigint` (syntax only, no
  interpreter), Unicode normalization 0.1.22 (Unicode 15.0). Compare actual
  CPython 3.12 symtable projection including nested lambda/comprehension,
  inline versus generator locals, normalized identifiers and malformed
  scope/syntax. Real provider ordering including class/inductive expansion,
  exact Name references and source-order dependency traversal. Unsupported
  native syntax and eventual native body execution remain open; the source
  hoister's skipped invalid expressions are not accepted as checked code.
- New differential probes use actual reference decorators, printer and
  symtable, source AST and temporary CSV fixture files. No native expression,
  property, fitness objective, core hook or tactic is evaluated by the probes.
- Next: actual native desugaring orchestration (source-session imports,
  pre-bound program and imported typeclasses, constructor maps and names,
  decorators, metadata, mutual restoration, canonical contexts and spine)
  then module-interface path. Native elaboration, lowering, verifier,
  checked artifact/linking, execution, synthesis and public interfaces still
  pending. Python stays the compiler of record.
- Verification: **1,708 added differential requests** (647 decorator/pretty
  requests, 1,061 native lexical/provider-order requests). Decorator corpus:
  429 successful expansion requests, 87 decorator/data/syntax error requests,
  129 successful term/type display requests and two parse errors. 1,288
  decorator phase outputs. Native lexical corpus: 941 successfully analyzed
  expressions and ten source syntax/scope failures; 110 complete provider
  order requests, including actual class/inductive expansions. Aggregate
  **26,279 requests, zero mismatches**. 70 native unit tests; 54 focused
  existing Python tests (CSV, decorator phases/incremental, docs, examples,
  minimize and pretty printing; three synthesis-heavy tests deselected),
  Cargo build/fmt/Clippy and repository pre-commit passed. Native lexical
  and decorator probe ran with no Python on PATH. Previous head Rust and Docs
  CI passed; separate Python workflow still failed. New CI pending.

### Checkpoint 12 — connected surface desugaring and preparation

- `desugar.rs` composes actual prebound source → elaboration-input preparation:
  GPU import insertion, source/metadata class collection, constructor state
  reset, class/inductive expansion, reversed file import processing, native
  provider ordering, local/combined inductive and type declaration folding,
  datatype constructors/measures, dotted and local namespace name resolution,
  refinement predicates/reflection, decorators and tactics, implicit
  polymorphism, mutual companion restoration, canonical type and context
  construction, and final match lowering. Both source-inlined and supplied
  module-interface paths use the same connected phase; ordered interfaces
  preserve the source first-declaration priority. All 29 source prelude
  signatures use the native type parser with independent fresh state and
  preserve the source entry overwrite order. Native expressions remain AST
  strings, not executed.
- `surface_prepare.rs`: theorem statement-hole check, induction expansion and
  prebinding with deferred typeclass expansion, and final binding of the
  actual resulting term/context. Unfinished proof bodies are not verified;
  their later rejection is a separate required gate. Generated decorator-type
  syntax failures retain actual parser diagnostics for the connected phase.
- New connected differential corpus uses actual Python `desugar`, not a
  reassembled expected sequence of leaf calls. Compare complete desugared IR,
  context, metadata, constructor maps, local/combined inductives, bound output
  and registry/fresh state, including failures. Cover actual source fixtures,
  real packaged libraries (Refinement, Copy, List, Either, Math), namespace,
  mutual recursion, theorem statements, typeclass instances, CSV files,
  explicit extra-variable overrides and ordered supplied module interfaces.
- Verification: **504 additional connected requests, zero mismatches**;
  aggregate **26,783 requests, zero mismatches**. 73 native Rust unit tests,
  60 focused Python reference tests passed (11 deselected), Cargo build,
  formatter and Clippy passed. Previous-head Rust and Docs workflows passed;
  full Python workflow failed separately. No end-to-end checked compiler yet.
- Next: native elaboration context, fresh unification variables, unification
  constraints, typeclass resolution, inference/checking with diagnostics,
  then lower native elaborated AST into core. Continue core verification,
  ownership/termination, SMT/Horn and actual proof completion, checked module
  compilation/linking, artifact codec, evaluation/codegen and native public
  entrypoints. Supplied metadata is not a trusted CompiledUnit. No full Rust
  compiler or cutover claim.

### Checkpoint 13 — elaboration inference graph, instantiation and resolution

- `elaboration_types.rs`: compilation-local typed arena with stable type
  object identities, mutable bound graphs, constructor applications with
  unresolved heads, unions/intersections, surface import/export boundary,
  source-bound provenance, and per-variable polymorphic metadata. Capture-
  avoiding type substitution and variable instantiation, free-name analysis
  through cyclic graphs, constructor application and shallow forall expansion.
- Source structural unification including contravariant arrows, covariant
  constructor arguments, higher-kinded applications, polymorphic fresh
  instantiation, transparent refinements, ordered upper/lower propagation,
  identity-based bound idempotence, causal source terms, and cached direction
  extraction/invalidation. Distinct equal bounds retain independent
  identities. This is inference, never the refinement verifier.
- `inference_resolution.rs`: native first-concrete-bound resolution,
  alpha-aware and quantity-sensitive inferred arrow comparison, inferred
  predicate-hole merging without silently weakening explicit datatype
  predicates, union/intersection collapse and base subtype. Retain the
  source's actual replacement behavior (union of reachable leaves and empty
  auxiliary polarity lists). Preserves exact conflict requirements,
  causal source provenance and polymorphic parameter/function selection.
  `inference_diagnostics.rs` renders fully surface-resolved subtyping and
  collapse errors with the actual source spans and pretty-printer; unresolved
  graph errors remain structured. Native refinement method resolution,
  source excerpt attachment and recursive type error-contract parity pending.
- **1,863 new differential requests; zero mismatches** (1,841 graph traces
  and 22 shallow forall requests), including actual reference instantiation,
  shared/cyclic mutable graph traces, higher-kind unification, direction
  cache invalidation, alpha-aware dependent arrows, inferred element
  predicates and exact renderable conflict messages. Aggregate **28,646
  requests, zero mismatches** in the exact final run (2m33s). Increased the
  aggregate probe transport limit from 60s to 180s after the growing corpus
  exceeded it; no per-program compiler/verification budget changed. 77
  native Rust unit tests, 55 focused Python reference tests (one deselected),
  build, fmt, Clippy and pre-commit all passed. Native conflict diagnostic
  probe also ran without Python on PATH. Previous-head Rust and Docs
  workflows passed; full Python workflow failed separately.
- Next: connect the graph to native bidirectional term elaboration, with
  inference-typed term annotations, explicit/implicit type applications,
  predicate and instance holes, lexical method and dictionary resolution,
  full inference removal, error-collecting top-level spine and lowering.
  Complete actual checking/SMT, linking, execution and CLI/LSP/synthesis.
  Current inference-type comparisons are not full native compilation.

## Checkpoint 14 — bidirectional term elaboration and the first diagnostic pass

- `elaborate_term.rs`: typed intermediate terms referencing the compilation
  graph; actual synth/check of ordinary terms and their annotations,
  dependent arrows, explicit/implicit type/refinement instantiation, instance
  holes, scope/companions, anonymous constructor fallback, receiver-position
  method rewriting and partial-call eta-expansion. Explicit type applications
  record both bounds and original source; native literals preserve pre-bind
  shared primitive type identity. Match the source's permissive assertion
  about differing type-abstraction kinds at this seam; downstream checking
  remains required.
- Native graph refinement-parameter renaming preserves shadowing and type
  identity. Value substitution of an inference-typed term whose surface
  export is unavailable proceeds only when the parameter is unused. A
  referenced unresolved annotation produces explicit UnresolvedReplacement,
  rather than silently deleting it. One existing reference example exhibits
  this concrete gap and is kept as an independently checked known divergence.
- First-pass top-level diagnostic recovery is separated from successful
  elaboration through `FirstPass::Rejected`; preserve declared signatures
  and exact source recovery order. This does not port the second removal
  pass yet. The diagnostic tree is not accepted compiler output.
- Added 601 independent differential requests: 344 expression-level
  bidirectional cases and 257 connected parse/prepare/desugar/bind/check
  cases including real method, typeclass, refinement and multiple-error
  source fixtures. The existing `differential.py` CI gate distinguishes
  the explicitly known unsupported predicate case from unexpected
  differences; never counts it as successful parity.
- Next: represent inference-typed predicate terms *inside* the type graph so
  dependent substitution retains their internal annotations (including
  explicit refinement lambdas and dictionary references), and remove the
  known-gap exception. Then implement the second elaboration pass, resolve
  instance dictionaries from the actual registry and lexical givens,
  re-synthesize type applications/let values as the reference does, preserve
  Horn refinement holes, check ordered comparisons, render/accumulate
  second-pass diagnostics, and lower actual inference-free terms to core.
  Continue checking/SMT, linking, execution and CLI/LSP/synthesis. No
  native full compilation or verification is claimed.
- Verification: 82 Rust unit tests (five new), Cargo build/fmt/Clippy,
  116 existing focused Python tests (112 elaboration/method/typeclass and
  four multiple-errors tests; one luhn case deselected), and repository
  pre-commit all passed. Native connected parse/desugar/bind/check of a
  polymorphic function called with a resolved method receiver ran with no
  Python available on PATH and no first-pass errors. The previous revision's
  Rust and Docs workflows passed; full Python workflow failed separately.
- Exact final corpus: **29,247 requests, 29,246 matches, one explicitly
  checked known divergence, zero unexpected mismatches** (2m59s total).
  Both frozen grammar export checks passed. The Python driver's mixed
  unknown-name/Boolean-ordering control returned only the first-pass unknown
  variable error, at line 1 columns 21–28; the comparison-only control
  returned two second-pass non-orderable comparison errors. First-pass
  native differential recovery includes the mixed and later-reference case;
  the second pass remains to be ported.

## Checkpoint 15 — typed dependent predicates and both elaboration passes

- `inference_terms.rs`: graph-typed predicate terms, datatype refinements,
  recursive declaration annotations, companion signatures and metrics, shared
  source lifting and capture-aware value substitution. Preserve exact inferred
  type application identity in an embedded predicate/dictionary. Native
  dataclass and alpha comparisons stay distinct, including the source's
  false alpha comparison for inference-only types. Type export refuses
  unresolved annotations instead of displaying invented syntax.
- Reworked the synth/check implementation to use the same typed intermediate
  for source and re-synthesis; ordered bound provenance and conflict source
  terms now carry graph annotations. Remove the temporary optional
  replacement/error path and the explicit known-gap exception from the
  differential gate. The original explicit type/explicit refinement lambda
  regression and captured-variable wrappers now match the independent source.
- `elaboration_remove.rs`: actual second pass, context-sensitive type
  resolution and lexical refinement-method rewriting, re-synthesis of let
  values and type application bodies, honest Top fallback, inferred Horn
  holes, ordered comparison checks and preservation of explicit refinements.
  First-pass failure prevents removal entirely, and second-pass diagnostic
  recovery returns no eligible term on error.
- `instance_resolution.rs`: actual instance dictionary selection from lexical
  givens, transitive superclass projections and class registry. Full type
  argument matching, higher-kinded heads, repeated parameters, unique
  compatible unresolved lexical constraints, recursive instance evidence,
  ambiguity, missing instance and decreasing-size/trail checks. No dictionary
  is trusted or verified at elaboration.
- Added 560 independent second-pass differential requests (257 previous
  connected fixtures, 290 expression-level check/spine cases, and 13 new
  real-library/refinement-method/captured-variable controls). Native outcomes:
  201 eligible intermediate terms without internal type tags in their wire
  representations, 301 diagnostic rejections, 49 preparation/parse failures,
  nine other/assertion results. A matching rejection is not accepted
  verification. Actual source driver accepts the captured wrapper with
  input 4/output >0, rejects input 1/output >10 and the same-input 4/output
  >10 mutant with a refinement relation error; all three elaborate in both
  implementations. Preserve these controls for core checking.
- Verification: 86 Rust unit tests (four new), build/fmt/Clippy, 140 focused
  Python reference tests (one luhn deselected). Valid complete source
  elaboration runs without Python on PATH. The previous checkpoint's Rust
  and Docs workflows passed, full Python workflow failed separately.
- Next: lower the actual successful elaboration result and context to core
  (including liquid/ordinary/refinement-polymorphic conversion, Horn
  environments, predicate terms and lowering error categories); complete
  core binding/companion reconstruction, ownership and type checking,
  SMT/Horn and actual proof completion, checked module linking/artifacts,
  evaluation/codegen and native public CLI/LSP/synthesis. The compiler is
  not yet a verifier or a runnable replacement.
- Exact final corpus: **29,807 requests, zero mismatches** (3m19s).
  The former checkpoint 14 known divergence is now an ordinary matching
  case. Source and target tested independently; no exception masks a
  mismatch. Repository pre-commit also passed.

## Checkpoint 16 — native lowering and bound core

- `lowering.rs`: actual surface term/type/liquid translation, fresh dependent
  binder substitution, Horn argument scope, optional/nonliquid distinction
  and exact LiquefactionException, type/refinement quantifiers, Set
  default element, datatype predicate arguments, quantities and recursive
  metric/group metadata. Lower context with builtin insertion, uninterpreted
  refinement-quantifier erasure and type-quantifier preservation.
- `core_liquid.rs`: extracted previously parser-local substitution and
  normalization into a shared native implementation with explicit work/depth
  limits; handles core type substitution through predicate Horn sorts,
  independent first-order liquefaction, datatype predicate conversion and
  registry-backed guarded recursor equations/field substitution. Partial,
  malformed or function-field handlers are not turned into arbitrary liquid
  equations. Source core parser now uses this same implementation with an
  empty registry. Deliberately malformed raw typed-wire literal fixtures
  preserve payload bits; the ordinary parsed compiler path has canonical
  literal sorts. No SMT interpretation is implemented by this seam.
- The connected test runs actual source parsing, preparation, desugaring,
  binding, both elaboration passes, lowering of terms/contexts and native
  core binding/companion reconstruction. Tracks both raw and bound core.
  It does **not** precheck source refinement calls, execute/refold closed
  refinements, complete proofs, check types or accept programs. The actual
  driver has that precheck-before-folding order and a first context lowering
  that also allocates IDs; preserve it in the later connected driver.
- Added 1,664 independent differential requests: 1,379 leaf/typed requests
  (1,274 results, 17 LiquefactionExceptions, 65 assertions, 12 parse
  errors, 10 ValueErrors, one generic exception) and 285 connected
  source requests (118 lowered core/context, 126 elaboration failures,
  37 other preparation/parse results, two missing modules, two binding
  failures). Actual packaged libraries, explicit/captured predicates,
  mutual recursion companions, known precondition and refinement-execution
  controls included. A matched structural result is not proof or runtime
  evidence.
- Verification: 93 native Rust unit tests (seven new), Cargo build/fmt/Clippy,
  89 focused Python source tests (three synthesis-hole prompt tests
  deselected). These source tests include precondition-before-execution
  negatives/positives, closed List.all execution and partial constant
  arithmetic folding, mutual recursion and refinement contracts. All pass
  in the frozen Python reference; no native inference or verification
  result claimed. Native complete source-to-bound-core probe ran with
  Python absent from PATH, producing a Rec and 36 ordered context entries.
  Previous head Rust and Docs workflows passed, full Python workflow failed
  separately.
- Next: core typing context (kind/sort queries, explicit trust boundary),
  primitive literal/operator refinements and liquid type inference; then
  well-formedness, core substitutions/VC/subtyping, checking/ownership/
  termination/SMT/Horn. Connect refinement-call precheck **before**
  compile-time folding once native entailment exists, native execution of
  eligible closed predicate portions, theorem completion and checked module
  export/cache rules. Retain the precondition_diagnostics_test.py and
  refinement_exec_test.py matched controls, captured-predicate controls and
  division_by_zero_test.py negatives/positives; use theorem_syntax_test.py
  induction-hole and checked-library cases for later proof boundary.
  Do not treat raw bound core as a verified module or execute it on this
  milestone's authority.
- Exact final corpus: **31,471 requests, zero mismatches**. Both frozen
  grammar export checks and repository pre-commit also passed. All
  comparisons are independent reference/native stage observations, never
  proof of acceptance or execution.

## Checkpoint 17 — core typing context, primitive signatures, liquid sorts and well-formedness

- `core_typing.rs` ports the actual source context queries on the existing
  live scopes: exact-first type and type-variable lookup, newest constructor
  declaration, concrete lexical shadowing for synthesis, type variables,
  higher constructor kinds and instantiated datatype predicate sorts. A
  separate trust set is never populated by this pre-checking stage.
  Primitive literal/operator refinements reproduce the source fresh order:
  boolean negation, Unit equality, generic numeric and Set operators, and
  explicit nonzero divisor contracts (both / and %). Native ordinary type
  substitution and type-variable instantiation are separate operations;
  preserve binder shadowing versus instantiation, refinement conjunction,
  applied higher-kinded constructor heads, and predicate Horn-slot sort
  transformation. The source can construct malformed refined abstractions
  and nonliteral Horn slots during raw instantiation; these are not verified
  types. Invalid literal Horn slots still fail.
- `liquid_typing.rs` ports actual qualifier admission, function-signature
  projection and liquid context lowering (needed-name fast path, fallback
  existential expansion, bound shadowing, refinement/reflected and
  uninterpreted binders, implicit Array_get evidence). Native liquid sort
  inference unifies polymorphic/nested constructor sorts with occurs checks,
  numeric widening and default Set Int, nullary schemas, conditional
  branches, operator arity/restrictions, and exact literal sorts. Compare
  map contents and known-type multiset, not source hash iteration order.
  Sort checking gives no SMT truth/entailment result.
- `well_formed.rs` ports structural kind/refinement sort well-formedness:
  Bool literal fast path, exact Base/Star fallback and type-variable rules,
  existential and abstraction scopes, refinement forall predicate binders,
  and datatype relation-domain instantiation with exact fresh witnesses.
  A well-formed refinement may be false. Do not equate any result at this
  seam with checked definitions, trusted exports or proof completion.
- 1,586 leaf/typed requests (1,127 results, 379 LiquidTypeCheckExceptions,
  46 assertions, 34 ValueErrors) and 119 connected source requests using
  the actual lowered/bound context signatures and lexical Rec declaration
  spine. They compare outcomes, full types, ordered context queries and
  fresh counts; error classes rather than full diagnostic prose.
  The connected source cases include genuine packaged libraries,
  predicate applications, typeclasses, mutual recursion and refinement
  fixtures. Precondition-before-folding, core body checking, solver and
  runtime remain outstanding; no claim of checked source parity.
- Verification: 101 Rust unit tests (eight new), build/fmt/Clippy;
  100 focused Python tests for liquid/kinding/instantiation/indexed bindings,
  division-by-zero, higher kinds and typecheck cache. Python reference
  remains unchanged. Prior revision Rust and Docs workflows passed;
  separate Python CI dependency failures remain.
- Next: actual VC construction and core subtyping (including existential
  binding, refinement alignment, quantities, polymorphic instantiation
  and predicate arguments), then core synth/check, ownership, termination,
  native SMT/Horn and theorem completion. Preserve real driver ordering of
  refinement-call precheck before closed evaluation/folding. For the later
  LLVM/CUDA milestone retain tests/cuda_array_pipeline_test.py lines
  193–222 (one upload and final host sync/download, no intermediate host
  boundary) and 387–394 (float32 intermediate rounding across fusion).
  Numeric end results alone do not validate device transfer semantics.
- Exact final corpus: **33,176 requests, zero mismatches** (4m04s).
  Both frozen grammar export checks and repository pre-commit passed.
  Native source-to-well-formedness probe ran with Python absent from
  PATH, yielding 29 declaration checks, all well formed. This is not
  successful core body verification, SMT entailment or execution.

## Checkpoint 18 — native verification conditions and core subtyping

- `vcs.rs` ports every source constraint variant, full raw fields and
  dedicated source equality (ignores the refinement declaration flag, respects
  constraint locations), true-identity conjunction, the explicit constraint
  stack and scoped alpha normalization. Python-compatible Unicode 15
  printable/alphanumeric ranges are generated deterministically by
  `tools/generate_vc_unicode.py` and checked in CI. The exact alpha-key
  formatter preserves source scope allocation order, constructor predicate
  parameters, Unicode string repr, raw Horn display and dataclass existential
  fallback. Source key omits quantities/flags and most source locations:
  it is not a structural proof cache key. The legacy free-name projection
  deliberately preserves source str-vs-Name comparison and omissions.
  An unresolved LiquidHole's process-specific source repr is rejected rather
  than fabricated as a proof key.
- `core_value_substitute.rs` ports direct liquid and term-derived dependent
  substitution through the actual bound core types, not type-variable
  substitution. Refined base is outside its value binder; predicate capture
  avoidance freshens only the actual colliding parameters, existential
  binder scopes stop at shadowing, and matching refinement forall sort
  handling differs for the two operations. Preserve source locations and
  multiplicities, nonliquid abstraction no-op, generic exception for
  unsupported implicit-refinement placeholder.
- `subtyping.rs` ports actual core subtyping and VC declaration generation.
  Fresh singleton names, constructor argument covariance and invariant
  datatype relation arguments (both directional implications, actual predicate
  sort check, missing relations cannot be reconstructed), function domain
  contravariance/dependent codomain covariance and borrow mismatch,
  rigid forall opening and abstract predicate constraints, existential-left
  assumptions and legacy opaque right-supertype behavior. First-order
  declaration projection preserves parametric type constructors, omits
  polymorphic bare type-variable results unless registered measures, and
  erases untrusted function return contracts. Reflected signatures keep
  domains without assuming own postconditions; keep-refinements is an
  explicit caller input, not inferred trust.
- Independent differential corpus compares exact raw VC, source equality,
  alpha-key string, legacy free projection, type fields, outcomes and fresh
  counter. 4,396 leaf/typed requests (4,240 values, 30 assertions, 126
  unsupported replacement Exceptions) and 67 connected program requests:
  actual lowered contexts and recursive declared signatures, with 32
  successful constraint-construction results, 23 elaboration failures, eight
  other preparation/parse results, two missing modules and two binding
  failures. Source inputs include packaged libraries, explicit/captured
  predicates, mutual recursion and refinement fixtures. The connected probe
  generates untrusted declaration constraints and reflexive signature
  subtyping obligations, not proof of bodies or successful verification.
  JSON-lines transport splits at actual LF, not arbitrary Unicode line
  separators inside JSON string values.
- Verification: 111 native unit tests (10 new), Cargo build/fmt/Clippy;
  145 focused source tests for subtyping, polymorphic soundness, constraint
  simplification, existentials and preconditions, scoped borrowing, n-ary
  and parametric refinements. Previous head Rust/Docs workflows passed;
  separate Python application dependency failures remain. No Python
  product changes. All three generation checks and pre-commit tracked below.
- Next: actual core synthesis/check of term typing, selfification and
  application/existential witnesses, refinement instantiation with explicit
  predicates or Horn, then ownership and termination/reflection trust,
  native SMT/Horn, proof completion and checked module linking. Respect
  exact source driver precondition-before-folding, and never conflate
  generation of constraints with successful entailment or execution.
- Exact final corpus: **37,639 requests, zero mismatches** (3m46s).
  All three generated table checks and repository pre-commit passed.
  Native source-to-constraint probe with Python absent from PATH yielded
  30 declaration constraints and four recursive signature subtyping
  constructions. These are generated obligations, not proof outcomes.

## Checkpoint 19 — native abstract refinement instantiation and core term checking

- `refinement_instantiation.rs`: explicit LiquidPredicate or curried lambda
  instantiation with source simultaneous argument substitution, recursive
  nested argument traversal, implicit Horn applications with predicate sort
  domains and overflow fallback, literal-slot validation, captured predicate
  parameters and datatype predicate-argument substitution. Preserve source
  divergent scoping rules for the type walk and predicate argument wrappers.
- `horn.rs`: fresh logical unknowns from the actual admissible lexical
  context, original domain for abstraction extension, sequential existential
  binding, datatype predicate-domain instantiation and fresh parameter order.
  Explicitly reject missing and higher-order domains. Horn occurrence
  detection includes reflected bodies whereas the occurrence list does not,
  matching source behavior. Neither operation solves logical unknowns.
- `core_value_substitute.rs`: actual liquid-value substitution through term
  annotations, refinement abstraction sort/body scopes and embedded types;
  recursive metrics and mutual companion metadata stay intact.
- `core_check.rs`: native synth/check of nonrecursive core terms (primitive
  literals, exact builtin or lexical variables, selfification with source
  identity/budget rules, hole schemas vs expected checks, annotation, expected
  lambda, type and refinement application, refinement abstraction, expected
  type abstraction, ordinary application, scalar let and conditional).
  Argument capture avoids exponential duplicate synthesis. Open existential
  result witnesses only for the current argument/branch obligations, never
  around an earlier call's precondition. Guard result facts cannot justify
  the guard's own call; branch-local result witnesses remain conditional.
  Predicate-context conversion is only for erased predicate arguments, not
  executable logical parameters. Source raw conjunctions, location resets
  and fresh-name ordering preserved.
- Remaining explicit deferred rules: Rec (incl. mutual groups, trust and
  termination), function-valued let reflection, dependent recursor motives,
  array literal values (scalar-only core literal wire currently), plus
  ownership/QTT, SMT/Horn solving and checking final proof/driver outputs.
  Error classes only, not full diagnostic payload. No source or native
  acceptance inferred from a constructed verification condition.
- Independent differential additions: 2,385 abstract-refinement/Horn/
  embedded-substitution requests and 3,018 core synth/check/selfification
  requests. Both minimal/malformed contexts and real lowered prelude
  signatures used, including the three source existential precondition
  placements (curried argument, checked guard, inferred guard through let),
  valid and invalid control inputs, zero-divisor and polymorphic/captured
  refinement cases. A separate 17 connected source inputs reach the actual
  front-end and bound core: 16 body-constraint outputs (21 non-recursive
  fixture definitions), one elaboration error. Previous 67 connected
  declaration-constraint tests additionally compare fresh signatures.
  For earlier-call versus result-witness scope, compare VC shape first;
  native proof rejection/acceptance remains a future solver milestone.
- Validation: 117 Rust unit tests (6 added), Cargo build/fmt/Clippy;
  75 focused Python reference tests including refinement instantiation,
  parametric/n-ary refinements, selfification, all three existential
  precondition cases, existential replacement, division by zero, array-head
  refinements and dependent callbacks passed (52.74 s). These prove Python
  behavior only. Previous head Rust and Docs workflows passed; separate
  Python application dependency drift remains. Native corpus and generation
  checks are reported below.
- Next: actual reflection gate (including array logical body, structured
  identity, external symbol admissibility and no unproved recursive
  reflection), Rec and mutual declarations and termination obligations,
  dependent recursor checking, ownership/QTT and array literal checking.
  Native entailment/SMT/Horn solving must reproduce positive and negative
  controls for the three impossible-result placements and Array.take_head
  size-50 false-acceptance case and element/callback positives, then actual
  driver precondition-before-folding, proof completions and module linkage.
- Exact final corpus: **43,059 requests, zero mismatches** (4m26s). 5,420
  added requests, including 5,403 typed leaf/synth/check and 17 connected
  source cases. The new leaf cases produced 3,335 value/VC responses and
  2,068 source errors; deferred native-only rules are not counted as matches.
  All three generated table checks and repository pre-commit passed. The
  separate exact `array_refinement_contracts_test.py` reference suite passed
  all 17 tests (64.94 s), so **92 focused Python tests** total, including the
  size-50 false-acceptance case and matched positive and negative controls.
  A native source-to-body-constraint probe with Python absent from PATH
  constructed VCs for division, branching, let and explicit abstract
  refinement polymorphism (five definitions in four source inputs).
  These are not verified proof outcomes.

## Checkpoint 20 — recursive checking, termination, reflection and constructor cases

- `core_reflection.rs`: return-only refinement erasure for an unproved
  recursive hypothesis, exact native builtin-head recognition (only for source
  constraint signature selection), source reflection-result flag and candidate
  logical-body extraction. Match lambda/type formals and substitute identities;
  reject Horn/opaque native/refinement-dependent bodies, use structured
  result identity for external first-order symbols, registered datatype
  operations/constructors/measures. Recursive body candidates need metric
  metadata and a separate termination obligation. Actual Array logical body
  recognition requires exact native code spelling/types/head identity and
  Copy evidence agreement; no source code execution. Source function-valued
  Let now uses this reflection gate.
- `core_check.rs`: actual Rec synth and check (including mutual sibling
  signatures, check-mode freshening, weakening hypotheses when the group
  lacks a metric, scoped reflection-call flag and restoration, continuation
  scope/escaping existential). Separate body, continuation and termination
  constraints; the latter never assumes self-reflection. No ordinary source
  declaration is automatically added to the trusted artifact set.
- `termination.rs`: independent actual metric construction with ordered
  caller and callee formals/types, source alpha alignment, path and let/beta
  substitution, nested lambda facts and branch-handler constructor evidence,
  existential handler peeling, cross-member calls against the caller's entry
  metric, strict lexicographic decrease **and nonnegative callee metrics**.
  Wrap scopes and abstract predicate declarations explicitly, preserve source
  conjunctions/locations. Native-only resource or deferred failures are not
  treated as missing optional source facts. No SMT outcomes.
- `branch_evidence.rs` and `core_recursor.rs`: one shared constructor
  equation/evidence for both termination and match checking. Specialize
  dependent motive and actual arguments, retained datatype relations or safe
  erased evidence, bound explicit/implicit predicate claims with actual
  field obligations, including computed scrutinee witness handling.
  Implement narrow syntactic unreachable-pattern rejection. Auxiliary
  entailment for other nontrivially refined scrutinees is explicitly deferred
  until native SMT; no fabricated reachability result. Full ownership/QTT,
  array-valued core literal checking, solver and module trust remain pending.
- Added 2,584 independent leaf/typed requests (2,509 value/VC responses, 75
  source errors) for reflection/array recognition, type erasure/native-head
  gate, exact metric construction and Rec checking/synthesis (including
  mutual group cases), lexicographic constraints and branch evidence/field
  relation obligations. 26 connected actual source inputs use full bound
  core Rec checking, including pinned constructor decrease/nondecrease,
  explicit and inferred integer descent without bounds, lexicographic and
  valid guarded recursion, mutually recursive definitions, absurd
  codomain/continuation poisoning, retained/erased relation matches and
  obviously unreachable branch. No source body result has been promoted to
  native entailment. Source reference compare raw fields, freshness, key and
  projection and error class; unsupported auxiliary entailment is not counted
  as a matched success.
- Validation: 123 Rust tests (six added), Cargo build/fmt/Clippy; 83 focused
  Python source tests (76 across recursion soundness, explicit metrics,
  termination, mutual recursion, recursive reflection and match path
  sensitivity; seven refined match and predicate safety controls, four
  heavyweight synthesis tests deselected). Source tests validate the
  reference only. Previous head Rust and Docs workflows passed; full Python
  application workflow failed separately. Exact aggregate and generator/
  precommit results reported below.
- Next: actual ownership/linearity (QTT usage, alias projection, loans and
  ordered borrow/consume, resource types), array-valued core literals,
  native SMT/Horn and entailment. Keep the source branch reachability
  query/fallback, termination validity, whole-constraint Horn assignment,
  proof discharge and unfolding/deadline limits explicit. Then full driver
  preconditions before refinement evaluation, theorem/module artifacts,
  native evaluator/LLVM/CLI/LSP/synthesis. Do not equate generation of a
  falseable metric condition with a verified recursive function.
- Exact final corpus: **45,669 requests, zero mismatches** (4m39.661s).
  All three generated table checks and repository pre-commit passed. Eight
  actual connected programs executed the Rust probe with Python absent
  from PATH: seven full recursive-constraint results (guarded and unbounded
  recursion, structural decrease/nondecrease, mutual recursion, retained
  and erased relation match), one syntactic UnreachablePatternError. The
  separate source solver acceptance/rejection tests passed (76 in 20.85s,
  seven in 12.25s); they do not discharge the native VCs.

## Checkpoint 21 — ownership inference and ordered QTT checking

- Ported `aeon/typechecking/ownership.py` and `linearity.py` as
  `ownership.rs`, `ownership_facts.rs`, `qtt_usage.rs`, `linearity.rs`.
  Actual native `check_linearity` is separate from type checking, as in the
  source. Typed ownership profiles propagate owners and formal loans across
  returned closures, higher-order calls, actual lexical bindings, refinement
  and type applications and annotations. Conservative opaque external
  results, exact linear-constructor identities, recursive shape collapse and
  mutual fixed point; no trust inference from names or metadata. Runtime
  occurrences are isolated before analysis, so shared AST Arc nodes in
  different lexical positions cannot overwrite each other's facts.
- Source QTT usage algebra includes separate counts, sticky mismatch/Bottom,
  deferred lower bounds and ordered reads/consumption. Actual walker computes
  capture reads even during ownership inference, uses the declared argument
  multiplicities, reserves a complete resource call's owners until all later
  arguments have evaluated, distinguishes loan roots from moves, and
  substitutes aliases where aggregation would lose read/move order. Typed
  diagnostic visitor includes retained/returned ownership, callback loans,
  escape or move while a lexical borrowed closure is still in scope, early
  curried resource work, recursive closure captures, and all per-binder QTT
  violations with exact location fields. Rejected/incomplete analyses do not
  become clean usage results. The source's exact native/FFI spelling gate and
  nondeterministic order of simultaneous loan errors are documented in PARITY.
- 2,611 typed/leaf comparisons: 500 shape, 1,200 usage, 350 tally, 561 full
  analysis (per-occurrence values/types/references/loans and binding/origin/
  recursive maps plus actual tallies and diagnostics). 70 additional connected
  source programs through actual parse/desugar/elaborate/lower/bind and native
  usage checking, using the real packaged Array, Copy and List libraries.
  Includes accepted complete updates with nested later observations, repeated
  reads, same-call owner/loan aliases and moves in later arguments, scoped
  read closures, higher-order callback transfers, partial owning closures,
  annotation/identity and polymorphic factories, recursive and mutual
  factories and reusable recursive list results. The source implementation
  after #702/#703, not the original #701 description, is the oracle.
- Eight new native unit tests cover usage sentinels, loan/move order, shape
  merge/collapse, shared-Arc occurrence isolation, opaque recursion, scoped
  closure and complete reserved-owner calls (131 total). All of the above
  compare usage diagnostics only, not an actual SMT or runtime outcome.
  Cached imported artifacts, native arrays and eventual checked execution
  remain separate gates.
- Next: represent array-valued core literals and implement source typed
  element checks, then native SMT lowering, solver and Horn assignment
  (whole-constraint before diagnostic splitting), reflection and proof
  discharge, auxiliary recursor reachability, actual driver preconditions
  before refinement folding/evaluation, module trust/artifacts, native
  execution/LLVM/CLI/LSP/synthesis. Do not equate an empty usage diagnostic
  list with a verified definition. Preserve the frozen complete-update
  acceptance and simultaneous own/borrow alias rejection when integrating
  solver and native runtime. Source array_borrowing_test.py 164–303 and
  scoped_borrowing_test.py and closure_ownership_test.py are gate fixtures.
- Local source verification: 105 focused tests passed (62 linearity and
  linear-type; 15 array borrowing; six recursive/closure ownership; 22 scoped
  borrowing), including source runtime results where those tests exercise them.
  A larger combined run hit its bounded deadline without a full-suite result;
  it is not counted. All three native grammar/Unicode generation checks and
  repository pre-commit passed. The native source probe ran all 70 connected
  programs with Python absent from PATH: 36 with no usage violations, 34
  with explicit usage violations. These are usage diagnostics, not compiler
  acceptance. Previous checkpoint CI: Rust and Docs successful; Python
  application workflow failed separately. Keep the 15 pinned
  `tests/liquidjava_protocols_test.py` cases as an integrated verifier/ownership
  gate (lock lifecycle, reader, email builder, and downloader); preserve
  cached-import ownership and actual runtime results at later stages.
- Exact final corpus: **48,350 requests, zero mismatches** (2,681 added),
  all 131 native unit tests, all-target/all-feature build, fmt and Clippy
  with warnings denied passed. Independent Python source code unchanged.

## Checkpoint 22 — native array payloads, entailment context and qualifiers

- Core runtime payloads are now separate from first-order liquid scalars
  (`CoreValue`), preserving existing scalar wire formats while adding
  recursive typed array values. Legacy list equality differs from native
  structural identity; exact top-level float bits and arbitrary-width
  integers remain intact. Source scalar-only syntax and liquid APIs still
  use the separate logical scalar representation. Explicit deferred
  core-to-surface array lifting remains for synthesis/resugaring.
- The actual native checker ports `_synth_array_literal`: well-formed Array
  constructor with exactly one element type; recursively check every value
  using its actual scalar class or the declared nested Array base; combine
  all element obligations. Retain the source's exact Array_size signature
  and declaration identity gate, newest qualifying uninterpreted binder,
  and observed length only. No arbitrary content assumption or array
  logical constant. Malformed scalar/array payload and unbound lookalike
  constructors follow the source error path.
- `entailment.rs` ports lexical VC projection before Horn/SMT, preserving
  ordered scope and exact identity, parametric types, refinement binder
  flag, explicit retained uninterpreted/first-order lexical contracts, and
  reflected declarations. No inferred trust or validity.
- `qualifiers.rs` ports source finite atom extraction, conjunct filtering,
  type/term traversal and unary set-valued measure membership templates,
  stable dedup and truncation. Candidate atoms are not facts. Legacy
  malformed prefix/hash interactions and equal-repr cap ties are explicitly
  documented in PARITY; native resource limits/unhashable holes return errors.
- Added 2,398 typed checker/projection requests, 2,028 qualifier requests,
  441 runtime-array AST comparisons and 24 actual connected source
  programs. 23 reach projected VCs (28 selected definitions) and one
  rejects during elaboration; five real bound Array result types exercise
  fifteen candidate array payloads. Real Array contexts contain 194
  distinct qualifier atoms and the List context 21. Native connected
  programs ran with Python absent from PATH; outputs compare VC structure
  and atoms, not validity. Five additional Rust unit tests (136 total).
- Next: canonical SMT scope flattening with scoped collision-only alpha
  renaming and shared-sibling freshness, declaration curried formals, actual
  per-call guarded return contracts and specialization; guarded reflection
  versus bounded PLE, concrete carrier sorts/arrays/sets/datatypes and SMT
  validity. Then whole-constraint Horn assignment before splitting and
  native entailment integration (including deferred recursor branch
  reachability). Keep actual compiler precondition checks before reduction,
  proofs and checked imports separate from solver proof state. No fake
  valid answer for unknown/unsupported/timeouts. Preserve source contexts
  and proof-status distinctions, not only boolean success.
- Focused Python baseline: 33 passed (native array literal typing,
  qualifiers, array refinement contracts), including actual solver-side
  negatives in the source implementation. Native all-target/all-feature
  build, 136 unit tests, fmt and Clippy passed. Full differential validation
  and repository pre-commit results below.
- Full differential gate: **53,241 requests, zero mismatches** (4,891
  added), exit 0 in 4m45.688s. All three native grammar/Unicode generation
  checks and repository pre-commit passed. Previous-head Rust and Docs CI
  passed; Python application CI failed separately. No Python product
  code or dependency modification.
- Runtime gate from the frozen source: preserve the 35-element once-only,
  left-to-right array trace across the 32-element chunk boundary in
  `tests/array_constructors_test.py` (adapt Python FFI test helpers to native
  hooks), and the 31/32/33 and 63/64/65 size controls. At solver integration
  compare actual raw-array verdicts, including wrong length and mixed
  nested values. Explicitly distinguish SAT counterexample from unknown
  with reason (inject deterministic unknown for the test rather than a
  fragile tiny wall-time limit), and session validity cache from TDSyn's
  retryable uncertain-candidate cache. Neither uncertainty is a proof.

## Checkpoint 23 — actual native SMT preparation, reflection and first proof discharge

- `smt_prepare.rs`: actual source `SMTContext` and canonical scope
  traversal with persistent ordered environments, source trivial cases,
  exact collision-only alpha renaming including sibling freshness, full
  conservative name occurrences and memoized constraint rewriting;
  curried formal variables and nested type arguments; lazy source-order
  leaf visitor with shared fresh counter and early counterexample stop.
  Actual per-call guarded result contracts from goal **and premises**,
  scope/gating checks, lowered type-variable/name specialization, field
  and nested application typing, Copy-erased logical Array reads and
  reflected twins, shared per-leaf specialization table. Legacy sorted
  concrete signature key and source scope/name quirks explicitly documented;
  no proof identity based on it. Extend deterministic Unicode 15 generated
  classifications to source lowercase test and reuse exact alnum in core
  rendering and contract operator detection.
- `smt_reflect.rs`: source dependency-cycle and datatype-operation mode
  selection, actual bounded acyclic PLE and guarded ground equations.
  Guarded mode simultaneously substitutes fresh temporaries, checks all
  input domain refinements and selected branch conditions using actual
  Z3 entailment, queues undecided calls and adds only proven-domain
  equations, preserves specialization state and source work bounds.
  Unsupported guard decisions cannot manufacture equations; a final SAT
  with unsupported path translation is reported unsupported.
- `smt_solver.rs`: first actual native validity implementation. Pin Rust
  `z3=0.25.2`, official Z3 release 5.4.1 via `z3-sys` gh-release with
  `Z3_SYS_Z3_VERSION` in Cargo config, matching locked Python oracle 5.4.1.0.
  Int/Bool/String/Unit, nested concrete sequences and Int/Bool set
  carriers, concrete set operations and first-order uninterpreted
  functions; arbitrary integer numerals, signed floor division/modulo,
  source escaped StringVal, exact Unit sort, literal/concatenated sequence
  length/access and balanced symbolic table access with out-of-bounds
  fallback. Real/Float, abstract set macros, exact inductive datatype
  theory/recursive measures, custom/opaque carriers, Horn assignment and
  other unsupported paths remain explicit. Verify only UNSAT negated leaf
  or trivially false negated leaf; SAT counterexample model, unknown reason
  and unsupported distinct. Use a fresh native context and solver for
  each independent clause, no unsafe proof caches. Lazy traversal avoids
  inspecting later siblings after failure.
- Native dependency: official GitHub release asset
  `z3-5.4.1-x64-glibc-2.39.zip`, SHA256
  `b548bac48ef2452b4e09ea2945cf4b011d5f43fcf39e4799df268ee7e0769d85`,
  contains static libz3.a. Local gh-release downloader could not reach
  GitHub API from its rustls client on this cloud computer; obtained the
  same official asset via curl, verified SHA256, populated z3-sys's
  official per-build OUT_DIR native archive cache, and built without
  changing crate code, disabling certificate checks, or using Python
  libraries. Version observed **5.4.1.0 145c0c5**; ldd shows no dynamic
  libz3.so. CI smoke invokes the statically linked native probe with
  PATH=/nonexistent and verifies a SAT counterexample and exact version.
  Other existing Cargo package versions retained (new build dependencies
  only). Platform portability beyond this Linux validation is still to
  be tested.
- Added 3,504 typed preparation requests, 673 reflection-mode/bounded
  unfolding requests, 569 real native Z3 leaf verdict requests, 96
  solver-backed guarded recursion/domain verdict requests, 4 Unicode
  specialization requests and 24 actual connected source programs.
  All 19 ordinary connected programs reach native SMT, 10 valid and 9
  invalid. The exact seven frozen native-refinement recursion fixtures
  (direct argument, let-bound, argument subtyping, ghost axiom all valid;
  unspecified/weak helper and circular ordinary postcondition invalid)
  pass both sides. Five actual Array result types exercise 30 raw
  payloads: 8 valid, 5 SMT-invalid and 17 core type errors, including
  length and refined/nested/mixed type controls. This is native parse →
  elaboration → core VCs → entailment → solver, not the full driver.
- 143 native unit tests, including actual SAT/UNSAT, unknown reason
  injection, unsupported Float/Horn, guard undecided no equations, scope
  sibling isolation, bottom-post exclusion and first-counterexample lazy
  stop. Focused Python reference 39 passed (native refinement recursion,
  division-by-zero and array-refinement contracts). Exact Z3 build,
  all-target/all-feature tests, fmt and Clippy passed. Native connected
  controls executed without Python on PATH.
- Next: native Real/Float semantics (source literal-only Python vs Z3
  coercion), complete datatype/scalar/opaque sorts, exact constructors
  selectors/recognizers and recursive measures, abstract set macro
  expansion, then whole-constraint Horn assignment before splitting and
  recursor reachability. Wire actual solver into entailment and driver
  preconditions before refinement evaluation/folding; preserve #444
  native return-contract positive and branch/circular negatives as well
  as unknown vs SAT vs unsupported. Check proof schemes/artifacts and
  execution afterwards; never infer import trust or synthesis acceptance
  from the isolated solver. Python remains authoritative.
- Full differential gate: **58,111 requests, zero mismatches** (4,870
  added), exit 0 in 5m58.323s. The growing corpus is now streamed in
  256-request native transport batches, preserving all request generators,
  oracle comparisons and the denominator while bounding outstanding
  serialized input/output and mismatches retained. Previous all-at-once
  attempt was killed with no result when local static Z3 build artifacts
  filled the cloud computer's 4.9 GB tmpfs; that run is not counted.
  Preserved the exact verified native probe, removed only generated build
  artifacts after build/test/clippy, then ran pre-commit sequentially
  (all hooks green) and the bounded full differential gate. Use a
  disk-backed CARGO_TARGET_DIR for future local builds. All three native
  generation checks passed. Previous-head Rust and Docs CI passed;
  separate Python application CI failed. Independent Python source
  product/dependencies remain unchanged.

## Checkpoint 24 — native Float/Real verification and exact decimal coercion

- `smt_numeric.rs` ports the actual source numeric boundary (`smt.py`
  `_translate_liq`, `_coerce_numeric`, `base_functions`): raw Int/Float
  remain host BigInt/f64 until the source crosses into Z3. Host-only
  arithmetic and comparison keep Python's rounding (notably
  `0.1 + 0.2 != 0.3`), while symbolic `x = 0.1` establishes
  `x + 0.2 = 0.3`. Division/modulo explicitly coerce first;
  signed integer division/modulo unchanged, Real division fractional,
  modulo on Real unsupported. Exact mixed int/Float comparisons do not
  round the integer; int-to-float overflow and non-finite coercion remain
  unsupported, while host-only NaN/infinity comparisons are evaluated.
  Raw integer arithmetic has a conservative million-bit result bound.
- Shortest-roundtrip decimal mantissa/exponent becomes arbitrary-precision
  rational, matching `RealVal(str(f64))`. Select nearest coefficient at
  formatter precision, ties to even, but retain the known roundtripping
  coefficient if the nearer candidate leaves the IEEE interval. This
  matters at asymmetric power-of-two boundaries: the initial test exposed
  that 2^-1017 (`7.120236347223045e-307`) would otherwise be encoded as
  `7.120236347223044e-307`. The exact source equality was valid and the
  pre-fix Rust proof invalid; now pinned as a native unit and differential
  regression, with all similarly characterized asymmetric powers and
  sampled adjacent floats. No binary IEEE ratio is used as the SMT literal.
- `smt_solver.rs`: one Real carrier for Float variables, first-order
  signatures, Float sequence elements, mixed symbolic Int-to-Real
  promotion, typed ite and division. Actual source #234 regression gate:
  the original `normal_below_7_good.ae` and `normal_below_7_bad.ae` with
  `open Array` and `open Math`, and `fracBelow : Array Float -> Float ->
  Float`, reach actual SMT: original good accepted, original bad rejected.
  A source literal-table element has already crossed the Z3 coercion
  boundary, so reading `0.1` from a Float array and adding `0.2` uses Real,
  not f64. Literal array metadata is `Rc<Vec<Value>>` within its one native
  context; bounded concatenation metadata falls back to exact `Seq.nth`,
  no proof by resource assumption. No z3_api/version change.
- The full imported Math definition spine overflowed the default native
  debug main stack. The probe now uses an explicit bounded 64 MiB stack;
  both exact original examples run, including without Python on PATH.
  This is a probe harness resource budget, not a claim that the eventual
  production driver has stack-safe recursive traversals.
- Add 1,035 direct independent source-translation/Z3 comparisons and 15
  connected programs. The connected stage reaches actual SMT in 13 (7
  valid, 6 invalid): all four frozen Float division cases, refined
  arithmetic, literal fractional division, zero divisor, and the original
  good/bad probabilistic pair. Two actual packaged Array Float types
  classify 12 raw candidate payloads (4 valid, 4 invalid, 4 type errors).
  Characterization includes exact decimal coefficient/denominator proofs
  from Python `Decimal(str(value))`, subnormals, maximum finite float,
  signed zero, non-finite coercion, mixed large ints, ULP neighbors,
  uninterpreted functions, symbolic arrays and host-to-SMT transitions.
  Python oracle classifies actual integer conversion `OverflowError` as
  an unsupported translation, not a proof.
- Next: native custom/opaque sort identities and exact inductive datatypes,
  explicit sort-directed constructor translation (same nil object used at
  List Int and List Bool, both orders), recursive measures only from the
  checked registry, abstract set macros. Then whole-constraint Horn
  solving, auxiliary recursor entailment, driver precondition-first
  evaluation and checked artifacts/proofs. #698's Real-model-to-Float
  conversion (tiny positive numbers, subnormals, large rational components,
  algebraics, checked candidates) belongs to later native synthesis, not
  this proof translation. Python compiler remains authoritative.
- Verified final full differential gate: **59,161 requests, zero mismatches**
  (1,050 added; 5m20.357s). Focused new corpus: 512 valid, 506 invalid,
  17 unsupported low-level proof translations plus 15 connected programs;
  all 1,050 agreed. 145 native unit tests; all-target/all-feature build,
  Clippy with warnings denied, fmt, all three generation checks, and
  PATH-absent connected Float corpus passed. The earlier preliminary
  aggregate was interrupted after a newly discovered asymmetric rounding
  boundary warranted a fix; it is not counted. Prior-head Rust and Docs
  CI succeeded; independent Python application CI failed separately.
  Frozen Python reference tests `smt_modulo_runtime_test.py` and
  `division_by_zero_test.py`: **61 passed** in 11.41s (six warnings).

## Checkpoint 25 — native exact datatypes, nominal opaque carriers and structural measures

- `smt_carriers.rs`: actual context-local sort table. Source primitive
  mapping (Float remains Real), explicit scope sorts, Unicode 15 uppercase
  check (generated ranges, including version boundary U+1C89), nominal
  name and parametric mangling, lower/nonuppercase fallback Int,
  opaque under-applied and raw-TypeVar-open instantiations; exact-data
  logical sort names remove head binder id and primitive argument ids,
  retain nonprimitive nested mangling. Actual Z3 DatatypeBuilder validates
  constructor declarations, field skeletons and recursive placeholders.
  Same-head field is recursive; another nominal field whose builder is
  open uses the source's opaque forward sort, not invented mutual recursion.
  Bounded carrier construction, type nesting and constructor/field counts;
  malformed or non-well-founded native sorts are unsupported.
- `smt_solver.rs`: source referenced variable/signature materialization
  before translating either side, explicit scope sorts, actual typed
  constructors as constants and applications, sort-directed `term_at`
  for equality, function domains and recursive constructor arguments,
  typed tester/selector applications by registry order and actual argument
  datatype. Shared nil is not resolved through identity-only memo;
  inspect single object at List Int, List Bool, List Float, both orders,
  and different head ids. Exact scalar constructor-name shadows use
  declared Int/Unit values. Native theory supplies constructor
  distinctness/injectivity; source opaque distinctness uses only
  referenced registry constants not represented by exact datatype
  constructors. Actual carrier mismatch is not repaired with a guessed
  proof symbol. Missing monomorphic carrier evidence is explicit; no
  source-session hidden cache in the target.
- Structural recursive measures are native Z3 RecFuncDecl only with
  registry-validated constructor equations (zero for nullary, one plus
  each recursive same-head field for others). Matching actual sort is
  required, and no free UFD replacement for a real recursive measure
  on a mismatched sort. Custom declared measure named size does not
  gain structural semantics by spelling. The source's real checked
  size/cardinality vs leaf=1 / increment=2 custom Counter declarations
  all have paired connected valid and invalid witnesses, 4 valid and
  4 invalid. Actual packaged List (Int and Bool) programs reach the
  partial SMT seam but both sides report unsupported; source inspection
  identifies unresolved Horn `match_predicate` at clause 7. Do not claim
  full List or driver verification until whole-constraint Horn solving.
- Guarded native reflection now resolves real datatype recognizers and
  selectors, including paired recursive count and nonrecursive
  branch-specific results over ground and premise-bound Nat values.
  Incorrect constructor/measure claims return SAT; unknown or unsupported
  remain unproved. No induction or execution claim based on this seam.
- Added 514 independent direct requests (218 valid, 268 invalid,
  24 unsupported, 4 actual shared-object sort checks) and 13 connected
  programs (4 valid, 4 invalid, 5 explicitly unsupported). Exact source
  Z3 tests cover Nat, Tree, List/Pair parameter field sorts; both nil orders,
  constructor-name lexical shadows, opaque type and nested name
  identities, Unicode upper boundary, well-foundedness errors, custom
  measure negative controls, structural multi-field count, guarded
  reflection, and first-order calls. Four shared-sort requests decode
  exactly one term object and use one source/native context/memo, rather
  than distinct JSON-decoded nil nodes. Focused 527 comparisons: zero
  divergences. Earlier 2,235-request focused old/new solver regression
  corpus also passed (before 31 additional datatype controls).
- Exact checkpoint 24 GitHub Rust build failed before tests on the
  pinned z3-sys official release API HTTP 403 (not established that
  it was a rate limit; source code confirmed response check). Docs passed,
  separate Python application failed. Local direct official asset checked
  against the pinned checksum and static build still passes. Workflow
  now supplies the Actions job's existing **contents: read** token to
  the crate's supported READ_ONLY_GITHUB_TOKEN only during Cargo
  build/test/clippy, not to the probe or Python toolchain; no broader
  scope or personal credential, no change to Z3 5.4.1. New CI must verify
  the fix, not assumed successful.
- Next: actual abstract-set macro expansion before native proof, typed
  opaque membership and extensional comparisons at the source shared
  skolem; retain concrete Int/Bool set behavior and #720 Snoc/Reverse
  checked witness and identity-negative controls (not synthesis results).
  Whole-constraint Horn assignment before splitting; auxiliary recursor
  entailment; precondition-first driver, checked imports/artifacts,
  proofs, runtime, native synthesis, LLVM, CLI/LSP. No change to Python
  default or product source.
- Initial verified full differential gate: 59,688 requests, zero
  mismatches (527 added, 6m58.901s). Subsequent source characterization
  found an existing concrete-carrier parity gap: despite the documentation,
  frozen Python `get_sort(Set Bool)` and `get_sort(Set Int)` both return
  `Array(Int, Bool)`; actual Bool-valued membership/singleton raise Z3
  domain errors. Align the native sort identity and pin 18 direct
  comparisons (same-set alias, integer membership/subset, Bool rejected),
  plus a native unit. No Python source behavior change. Typed abstract
  Float singleton/membership macro and concrete Float-to-Int coercion
  need to be implemented together in the next macro slice; do not
  silently make a typed abstract Float set into a concrete Int set.
- Native PATH-absent smoke: 17 responses, four shared-object typed
  sort checks, 4 valid Counter programs, 4 invalid, 5 explicitly
  unsupported List programs; no dynamic libz3 dependency. Frozen
  focused Python datatype/reflection suite: **21 passed**.
- **Final checked head:** 59,706 differential requests, zero mismatches
  (545 additional: 532 direct, 224 valid, 274 invalid, 30 unsupported,
  4 shared-object typed sort inspections; 13 connected). Actual final
  aggregate elapsed 5m50.995s. 148 native unit tests; all-target/all-feature
  native build, formatting, Clippy -D warnings and all three generated
  table checks passed. Frozen focused Python: 21 datatype/reflection
  tests plus 7 concrete set tests.

## Checkpoint 26 — abstract set macros and actual typed set membership

- `smt_set_macros.rs`: port the actual source
  `verification/set_macros.py` algorithm. Source limited type environment
  strips refinement/polymorphism, exact/stripped/base-name lookup,
  first-binding type-variable unification, exact arity, constructor
  argument substitution with retained predicates. No invented literal
  types; source set builders choose first abstract or first concrete
  operand, untyped singleton defaults to bare Set. Actual macro AST
  empty/singleton/cup/cap/dif membership and equality/inequality at one
  shared skolem, selected from the original terms in the source
  last-first walk. Preserve fixed skolem name/extra-sort override and
  original unchanged object, including source mixed-sort and name
  collision behavior; no general quantified set-theory soundness
  claim. Generated leaf membership is not recursively re-expanded.
  Native bounded depth/work and typed-env memo ensure resource limits
  fail explicitly. Probe compares actual rewritten premise, conclusion
  and extra-variable type (including location metadata), not a regex
  surrogate; direct source oracle runs actual macro implementation.
- `smt_carriers.rs` materializes the source opaque abstract Set token
  `AeonSet_<element base name>`, preserving source identity behavior
  across nested/id-bearing elements. `smt_solver.rs` runs the real
  macro before reference/sort materialization at each canonical leaf,
  including guarded solver decisions. Actual binary uninterpreted
  membership declarations keyed by the actual source SMT sort names
  and actual carrier signatures; no new membership axioms.
  Source requires both abstract-member inputs to have a Z3 sort:
  retain raw host numeric/Boolean literals and raw host comparisons,
  reject their unsupported abstract membership instead of silently
  coercing them. Ordinary symbolic Bool AST and numeric AST membership
  remain supported where source translator supports them. Source pure
  host Boolean verdict skips constructor distinctness after evaluating
  both query sides. No guessed proof on unsupported/unresolved Horn.
- Concrete Set boundary keeps previous confirmed Bool/Int alias to
  one Int carrier, Bool actual membership/singleton rejected; actual
  Z3Py Real-to-Int cast uses ToInt (floor) in SetAdd and IsMember only
  once abstract macro processing is complete. Typed abstract Float
  singleton/member reduces to exact Real equality (so 0.1 ≠ 0.2);
  untyped literal Float singleton retains the source integer-set
  representation (including -0.2 mapping to -1); this is a source
  behavior characterization, not a change to Python or a recommendation
  to model fractional sets as integer sets. `Set_sub` on opaque set
  remains explicitly unsupported, as source.
- **2,753 new requests:** 2,002 direct source macro expansions including
  concrete and abstract type branches, non-atomic set trees,
  equality/disequality, scoped generic function substitution, fixed
  skolem/mixed types and raw literal cases; 737 actual source/native
  SMT verdicts (279 valid, 346 invalid, 112 unsupported); 14 actual
  connected programs (10 valid, 4 invalid).
  Six exact original concrete-set programs in `tests/smt_sets_test.py`,
  four small connected Token/Float examples, and **the exact #720
  List-Snoc and List-Reverse benchmark templates with the checked
  original explicit witnesses and their return-input/identity
  replacements**. All 14 actually reach native SMT, including both
  correct witnesses accepted and both identity replacements rejected
  (no Horn or datatype-elaboration placeholder at that seam). This
  is native check of explicit witnesses, not synthesis. Source and
  native actual proof verdicts agree. Direct initial complete new
  focused corpus 2,753 comparisons zero divergences. PATH-absent
  native connected 14 smoke reproduced 10 valid / 4 invalid and exact
  witness pair; pinned Z3 still statically linked. Two native unit
  tests pin shared skolem macro shape/unchanged concrete object and
  Float macro-vs-Int coercion.
- Remote checkpoint25 exact head Rust job 52364289301 **passed**
  all steps including build/test/clippy, Python-absent static-Z3
  smoke and full differential. Docs 52364289307 passed; separate
  Python application failed. This supersedes previous native release
  API HTTP403 dependency fetch failure, with the already-existing
  contents-read token and pinned solver unchanged. No rerun needed.
- Next: actual whole-constraint Horn assignment before splitting,
  source qualifier vocabulary generation and adaptation (including
  scoped abstract predicates, not runtime Bool functions), one
  monotone common assignment, independent-obligation early rejection
  and whole-constraint validation of True-assignment shortcut. Use
  frozen #518 positive/negative 8-player tournament, one shared K
  seed/consumer rejection and accepted nonnegative control, real List
  programs with unresolved match_predicate. Then auxiliary recursor
  entailment, actual driver preconditions before refinement evaluation,
  module/artifact/proof checking, runtime, native synthesis, LLVM,
  CLI/LSP. Python source compiler remains authoritative.
- Final full differential gate: **62,459 requests, zero mismatches**
  (2,753 additional, 6m2.942s). Final focused combined old/new SMT
  regression: 5,013 requests, zero differences. Native all-target and
  all-feature build, 150 unit tests, formatting and Clippy -D warnings
  passed, all three generation checks passed. Native PATH-absent
  smoke 14 connected programs, 10 valid / 4 invalid, original Synquid
  witness pair exact, static native Z3 without Python.
  Frozen Python set and Synquid witness regression tests: **16 passed**.

## Checkpoint 27 — typed predicate abstraction and one global Horn solution

- `horn_solver.rs` ports the actual source `verification/horn.py`
  vocabulary and fixpoint. Retain the ordered prelude including exact
  unresolved TypeVar name; deduplicated slot/True/False/0/1 atom pool,
  typed Cartesian product with first formal varying fastest, permissive
  preliminary type-variable/numeric compatibility followed by actual
  liquid sort inference/checking. Non-Bool uninterpreted/abstract
  measures become single application atoms, Bool measures direct
  qualifiers, no arbitrary nesting. Ordinary program functions and
  reflected functions are excluded from generated measure vocabulary.
  Source lowering functions are available for adapted explicit atoms;
  prelude wins over scope. Adapt actual variable slots sequentially;
  reject nonvariable slots or remaining out-of-scope variables, check
  Bool with genuine logical context. Keep source full Name identity;
  candidate set key ignores locations and normalizes signed zero,
  retaining arity (no legacy prefix comparator as a proof key).
  Extract source context atoms using the actual 512-atom default cap.
  Source accepts candidates as hypotheses only, never proof.
- Scoped initial assignment follows occurrence order/premise before
  consequent, first occurrence per hole defines vocabulary. Locally
  quantified abstract predicates enter descendant scope only when
  `is_refinement`, not ordinary UFDs or reflection. Preserve this
  marker through splitting/rewrapping. Source whole-assignment
  application merges candidate conjunctions and substitutes actual
  slots sequentially, including premises and reflected bodies;
  empty candidates mean True only for inference variables.
- Source `flat` splits conjunctions under exact lexical wrappers,
  simplifies only contiguous initial implications with combined
  premise on the final binder, preserves locations. Weakening extracts
  declaration bindings and premise, applies the current global
  assignment to premise once; each candidate is checked by the real
  native Z3 backend under reconstructed source bindings (reflected
  declaration becomes ordinary signature in the weakening obligation).
  Restart after first changed head; finite monotone weakening. The
  initial empty assignment is not accepted unless the full VC is
  actually proved, and an independent unproved non-Horn clause
  blocks inference. A single inferred assignment is then applied to
  the merged consumer obligations and checked with native SMT.
  Unproved candidates do not survive, but the eventual head and
  consumer proofs must really succeed. On uncertainty, native retains
  explicit Unknown/Unsupported statuses; no unchanged-assignment
  infinite loop, no success from a failed auxiliary query, no cache
  of source alpha keys taken as proof identity. Bounds: one million
  candidate enumeration/constraint traversal operations, 4,096
  hypotheses per hole, 100,000 whole SMT verification calls, explicit unsupported on
  exhaustion, no successful timeout.
- Direct probe compares whole logical candidate ASTs including full
  IDs/argument arity but excluding locations and source unordered
  qualifier order; actual Python `build_initial_assignment`,
  `horn_assignment`, and `solve` are the oracle. **142 new requests:
  84 vocabulary comparisons, 51 direct solved-constraint comparisons,
  seven connected programs; 21 valid and 37 invalid actual proof
  outcomes (including connected cases)**. Includes Int/Bool/Float/
  String/type variable/nominal/sets, nonvariable/repeated slots, custom
  measure required in a proof, scoped abstract predicates vs runtime
  functions, bound >=7/>=42 explicit qualifier and missing/out-of-scope
  control, shared-hole conflicting seed versus satisfiable consumer,
  two coupled heads in both orders, independent false and True shortcut.
  Exact #518 tournament winner > 0 accepted and winner > 10 rejected
  at actual frontend/core-check/entailment/Horn/SMT seam. The five
  previously Horn-blocked imported List programs all reach actual
  native verification: three valid, two invalid. Seven connected
  cases are now also in the CI native Python-absent PATH smoke.
  Two native unit tests pin shared-head actual proof after global
  substitution and the True shortcut with invalid/unsupported controls.
  Existing raw SMT seam remains intentionally distinct for earlier
  unresolved-Horn characterization. No Python source/product edits.
- Next: actual auxiliary recursor branch reachability (obvious
  contradiction first, real native entailment otherwise, only proven
  impossibility rejects, failed auxiliary query leaves authoritative
  branch VC). Then actual driver preconditions before refinement
  execution/folding, driver ownership and termination/checking,
  global assignment before diagnostic dissection, proof completion,
  module/artifact trust, runtime/native synthesis, LLVM, CLI/LSP.
  Use original refined-match and LiquidHaskell controls, precondition
  diagnostics and higher-order refinement examples. No cutover.
- Prior exact checkpoint26 Rust CI 52372073986 and Docs CI
  52372073883 succeeded; independent Python 52372073866 failed.
  Local final full differential: **62,601 requests, zero mismatches**
  (142 additional, 5m46.401s). All-target/all-feature build, 152 native
  unit tests, formatting and Clippy -D warnings passed; three generated
  table checks passed. Native PATH-absent smoke seven connected cases
  (4 valid, 3 invalid); no dynamic libz3 dependency. Frozen Python
  Horn and tournament tests: **23 passed**. All pre-commit hooks passed.

## Checkpoint 28 — auxiliary entailment and driver precondition prefix

- `entailment.rs` adds actual native lexical projection followed by one
  whole-constraint Horn/SMT solution. Projection errors return Unsupported.
  `core_check.rs` carries a selectable native auxiliary verifier, distinct
  from the existing construction-only VC probe. `core_recursor.rs` uses the
  actual source `_check_recursor_branch` algorithm: existing narrow
  syntactic contradiction first, then native entailment of negated
  constructor fact under original lexical context, before field binders.
  Unreachable only on proof; exact handler location. Real invalid,
  unknown, unsupported/failure results fall through and the ordinary
  handler typecheck builds the authoritative VC with constructor fact and
  fields. Raw construction-only checker retains Deferred when an auxiliary
  query would be needed. Connected Horn modes now enable the actual
  auxiliary query; no hidden Python verification. One native injected
  unit tests valid, invalid, unknown, and unsupported verdicts with both
  correct and bad handlers and actual final native proof/rejection;
  another native unit tests real projection failure is not proof.
- Seven new connected source refined-match comparisons, all reach the
  real core checker. The exact original refined List.size > 0 branch
  rejection and unrefined accepted case, plus two source-confirmed
  SMT-only impossibilities (>= 1 and size + 1 > 1), reject at the exact
  handler span with an actual true auxiliary proof event. Size >= 0
  positive control, invalid nil handler and invalid cons handler each
  produce two unproved auxiliary events; the correct source verifies
  and both bad handlers fail the authoritative final SMT obligation.
  The new trace seam compares actual source auxiliary calls
  (instrumentation wraps genuine `entailment`, not a stub) and
  native events, preserving exact error locations. Prior seven Horn
  tournament/List controls still agree.
- `preconditions.rs` ports the actual source
  `verification/preconditions.py` prefix. Build dependency closure of
  caller's actual precondition from original exact-name typing
  bindings and TypeBinder/TypeConstructorBinder metadata; strip outer
  foralls, lower function signatures with refinements, erase only
  locally abstract predicate applications and collect dependent
  domain/result facts with formal names excluded. Prior formal
  substitutions are sequential; guard assumptions use actual logical
  implication. Nested first-order calls visited bottom-up, ite
  branches under condition/negation and -->/&& right under left;
  unknown name or unproved SMT verdict rejects. Result being checked
  does not provide its own postcondition. Explicit error retains full
  Name, failing Liquid AST, location, and native verdict. No success
  from a failed SMT judgment.
- Surface traversal preserves source needs-check identity memo
  (Arc-owned memo keys), representable-refinement stripping for
  computational types, nested first-order calls in nonliquid
  higher-order predicates, type domain/result scopes, type/refinement
  abstraction substitutions, actual applied datatype relation slots,
  local lets/synthesized type with opened existential witnesses,
  expected lambda domains from actual bound core inference, and
  source conditional guard contexts. Source authored SRec signature/
  body scope is checked only at matching source location (<stdin>
  special case); traverse imported definitions' spine but do not
  pretend their bodies are authored again. Normalize existing and
  missing-buffer paths, preserve exact supplied source spans. Resource
  bounds are explicit, not successful proofs. Actual precheck is
  invoked immediately after elaboration/first lowered context and
  before any core term lowering or evaluation. No refinement execution
  implemented in this checkpoint.
- **61 actual connected source precondition stage cases: 34 valid,
  27 rejected; exact diagnostic AST/location/function Name equality
  on rejected calls.** Frozen source closed 0/-1 and positive
  controls; symbolic no-own-result assumption; the original higher-order
  List.all bad inner call and good control; dependent curried formals;
  ite, implication and conjunction guards vs disjunction/unsafe
  alternatives; let-bound values, expected lambda domains, nested
  value and type annotations, explicit abstract predicate forall;
  six actual scoped unary/binary datatype predicate calls with positive,
  negative and guarded alternatives. Verified primitive division/modulo
  examples including zero preserve actual source prepass's existing
  acceptance behavior (source prelude typing lacks these formal
  refinements at this seam; subsequent core checks remain needed).
  Likewise source term-level guard dependency projection can omit a
  guard even for a true then branch, and inferred let arithmetic may
  lack needed evidence; these source rejections are preserved and
  tracked as limitations, not silently improved during a port.
  Native unit tests pin dependency projection excluding unrelated false
  binder, guard proof and unbound query rejection, and authored versus
  imported recursive definition plus lexical nonexistent-file paths.
- Native PATH-absent smoke now covers all 75 connected programs:
  previous 7 Horn plus new 7 reachability and 61 preconditions.
  Local focused comparison on all 75 matched actual Python exactly
  before final error-representation boxing/format; native all-target
  build, 156 tests (four new), source focused refined-match/
  precondition-diagnostics/refinement-exec 26 passed and
  existential-preconditions/division-by-zero 18 passed.
  Prior exact checkpoint27 Rust CI 52382524531 and Docs 52382524535
  succeeded; independent Python 52382524549 failed.
- Next: actual pure runtime evaluator and source refinement folding
  before final core lowering (source execution rejects user holes,
  no default Python eval fallback), generated constructor/recursor
  execution and primitive semantics; then checked module/adapted native
  runtime boundary, proofs, whole-driver diagnostics, full ownership/
  termination integration, synthesis, LLVM, CLI and LSP. Frozen
  refinement_exec tests verify closed computations and partial
  reductions; List.all is a concrete higher-order acceptance gate.
  Do not fold a failed precondition, turn an unsupported external
  native expression into executed success or claim compiler parity
  from this prefix. Python remains authoritative.
- Final full differential: **62,669 requests, zero mismatches** (68
  additional, 7m34.708s); all-target/all-feature build, 156 native unit
  tests, formatting and Clippy -D warnings passed. Independent actual
  source focused tests: **44 passed** across the two runs. Final native
  PATH-absent smoke passed all 75 connected programs, native Z3 remains
  statically linked, and all three generated-table checks passed.
  All pre-commit hooks passed.

## Checkpoint 29: native operational interpreter and refinement execution

- Ported `aeon/backend/evaluator.py` pure operational path and the
  `aeon/prelude/prelude.py` supported primitive operations in `runtime.rs`.
  Exact Name-keyed lexical snapshots (newest same-ID binding); ordered
  bare-name lookup only for generated native operations. Arena environment
  handles avoid recursive-closure reference cycles: ordinary recursive
  lambdas tie self at call time, non-lambda recursion patches a shared cell,
  contiguous mutually recursive groups share their environment. Eager
  applications, chosen conditional branches, M0 initializer erasure,
  type/refinement wrapper erasure and reject-holes behavior are operational,
  not a substitute for static verification. Optional first-argument Rec
  call trace matches actual source parent links, including failed calls
  and curried functions that return callable results.
- Source runtime scalars distinct from logical SMT values: arbitrary
  signed integers and floor quotient/remainder, IEEE Float operations and
  overflow/zero-division, exact mixed numeric comparison, Python truthiness,
  curried operators, Unicode scalar indexing, arrays, tagged tuples, sets
  (including equal representatives such as signed zeros), functional
  application and captured exact deterministic stdout. Identity shortcut
  for elements within source containers; no structural Eq/Hash substituted
  for Python runtime equality. Native tuples use the exact source-generated
  registered constructor shapes; recursor dispatch checks the canonical
  generated conditional expression and invokes actual field handlers.
  Generated typeclass dictionary projection and explicit curried field
  calls are a narrow registry-validated ABI, not general Python eval.
  Verified actual Copy.duplicate, Eq default/self-referential dictionary
  methods and override, higher-kinded Functor and List length/map/sum/all/
  reversed, as well as mutual recursion and ordinary recursive GCD.
- Explicit limits: no arbitrary Python native expression/import execution,
  Array/Math foreign-runtime integration, address-dependent callable repr
  or arbitrary set print repr, Python-specific string formatting or dynamic
  host object protocols. Native errors/resource limits never count as a
  successful result. Remaining work includes tighter aggregate execution
  resource accounting, full source Float display characterization, external
  interop/trust decisions, runtime contracts and accelerated backend paths.
  Source runtime fixtures are independent actual execution, not just AST
  similarity; direct and connected interpreter tests do not imply source
  program acceptance.
- `refinement_exec.rs` ports the actual source fold pass: free variables
  with exact binder scope and source operator exclusions; same base-name
  binder exclusion; available prelude/spine/dependency names; no arbitrary
  lexical value invented as closed. Per-pass memo of erased original terms/
  types and immutable lowered definition spine; fresh evaluator on each
  execution (no cached live context or evaluated predicate). Erase refinements
  including datatype predicate args for evaluation only; preserve them in
  the returned typed syntax. Closed Bool predicate, then bottom-up partial
  scalar reduction; leave unresolvable terms, failures, Unit/arrays/tuples/
  callables nonfolded; do not reduce inside let/rec subexpressions. Retain
  source traversal quirks for type/refinement abstractions, locations,
  multiplicities, metrics, mutual groups, companions and dependency linking.
  Unsupported native runtime execution is expressly deferred, never proof.
- Connected refinement stage runs actual preconditions first, then source
  main-program hole policy, actual folding and second context/term lowering
  with bound IDs and mutual companions. Compare complete folded surface AST,
  exact stdout, bound core/context, and exact failing precondition fields.
  True/false closed List.all, true equality with closed List.all, partial
  `a>1+2` and equality become 3; divide-by-zero remains an unexecuted term.
  Rejection for bad call even with unrelated synthesis hole; valid call
  plus unrelated hole skips the whole fold (no print effect), no-hole
  control actually prints 7. Direct fold rejects a user hole. Authored
  `?main` retains source fold-guard exemption; later CLI/synthesis must
  distinguish a genuine user target from the synthetic entrypoint.
- Native PATH-absent smoke covers 21 actual connected interpreter programs
  and 17 connected refinement/precondition programs (14 enter the fold
  stage, including two open-hole skips; 3 reject preconditions). Together
  with the earlier 75 native verifier-prefix controls, these are 113 actual
  connected native smoke programs. Native static Z3 remains pinned.
- Next: actual whole-constraint/type and ownership diagnostic aggregation
  after the fold/second lowering; theorem completion and residual library
  holes, exact link/interface/artifact trust, false-parameter and decidability
  diagnostics, standalone outside-checkout `--check` with no runtime/LLVM
  or synthesis initialization. Then full execution/runtime contracts,
  synthesis, LLVM/GPU, packaging and public CLI/LSP parity. No cutover,
  merge, hidden Python fallback or claim of full native compiler acceptance.
- Verification: **63,405 aggregate comparisons, zero mismatches**
  (7m37.865s) plus a final focused native PATH-absent comparison of all
  **756** new runtime/refinement requests, zero mismatches. The latter
  includes 20 extra signed-zero and mixed-number set representative controls
  added after the aggregate corpus was loaded: **63,425 distinct requests
  across the aggregate and final focused runs**, with 63,425 in final CI
  corpus. Native all-target/all-feature build, 161 unit tests, fmt and
  Clippy -D warnings passed. Actual frozen focused Python suites
  (refinement execution, preconditions, mutual recursion, recursion,
  typeclasses/higher kinds and runtime modulo) **111 passed**. All three
  generated-table checks and both PATH-absent smoke scripts passed; no
  dynamic libz3 or Python library linked. Exact prior revision Rust and
  Docs workflows passed (52392862006, 52392861999); independent Python
  workflow 52392861991 failed.

## Checkpoint 30: aggregate core verification and source warnings

- `verification_driver.rs` ports the actual source whole-core checker
  sequence from `aeon/typechecking/typeinfer.py::check_type_errors`:
  expected-type well-formedness, native core constraint construction with
  real auxiliary entailment, full lexical projection, contextual qualifier
  extraction and whole Horn solve, then ownership aggregation. A core
  exception returns immediately; failed refinement obligations precede
  ownership errors. The native checker records the deepest failing term
  (expected type span for well-formedness); unreachable match handlers retain
  their explicit location. Full invalid source remains invalid even if
  diagnostic localization fails. Unknown/unsupported/resource failure never
  turns into success or a fabricated counterexample.
- On actual invalid whole proof, construct the source's second projected
  VC with the same fresh supply; compute one global Horn assignment and
  apply it to the whole projected constraint before CNF splitting. Rebuild
  exact lexical wrappers, drop literal-true conclusions, split only
  conclusion conjunctions (including the source one-conjunct rule), check
  the resulting mandatory parts under actual scopes and report real failure
  verdicts. If no culprit is found or bounded diagnostic work runs out,
  retain an error for the whole obligation. Bound lexical spine duplication,
  reconstruction and actual query count separately. Do not attach a model
  from an earlier fresh-name projection to a changed diagnostic VC.
- The diagnostic structures include original scoped obligations (not
  display-simplified proof text), real solver verdicts, prioritized source
  positions, exact ownership payloads and strict warning information.
  Source-equivalent VC display simplification, source excerpts, full core
  error type payloads, counterexample rendering and synthetic-only fallback
  location parity are unfinished; do not infer them from matching
  diagnostic classes and real authored spans.
- `refinement_warnings.rs` ports `decidability.py` and
  `false_parameters.py` with the actual term/type field traversal order,
  including distinct annotation/type-application ordering, nested
  existential/forall/refinement traversal, defensively constructed
  exponentiation and quantifier names, holes and Horn applications counted as variable-bearing
  and exact source text. False parameters inherit the nearest authored
  term span if their type's span is synthetic; warning path normalization
  accepts existing/missing paths, excludes imported and synthesized spans.
  Preserve the distinct source de-duplication keys. Strict mode turns every
  decidability warning into its corresponding rejection only after a
  successful core check; false parameter warnings remain nonfatal even
  with strict mode enabled. An earlier check error suppresses both scans.
- Actual focused comparisons in the new corpus: 62 connected source
  programs after real preconditions/folding/second lowering/binding,
  plus 109 direct requests (96 predicate classifications, four raw
  warning scans and nine raw whole-core checks). All fifteen frozen
  LiquidJava-style Lock, Reader, Email and Downloader source test inputs
  (including the actual examples) agree; whole tests include invalid
  disjunction vs conjunction, multiple invalid functions, invalid
  refinement plus unused linear binding, actual zero-divisor rejection,
  folded true and false List.all, false parameter warnings, default vs
  strict nonlinear multiplication/division/modulo, source-open hole
  behavior and precondition-before-fold rejection. Seven actual
  reachability and seven Horn/tournament/List cases now also use the
  whole checker, plus an unreachable match with unrelated ownership
  violation which must return only the core error and a Boolean false
  value (not an impossible parameter). The direct oracle independently
  calls actual `check_type_errors`, `classify_refinement`, and the two
  warning collectors; compares ordered classes, exact diagnostic
  positions, exact ownership payloads and all warning fields.
- Native PATH-absent smoke checks these 62 actual connected programs
  with explicit acceptance and rejection controls. The current seam is
  a checked-core library API, not a fully linked file compiler. The
  remaining main-driver integration must include real theorem completion,
  residual library holes, dependency contexts and checked artifact
  trust, source warnings after the complete program check, and real
  outside-checkout `--check` with no Python/runtime/synthesis initialization.
  No cutover/merge. Python implementation remains authoritative.
- Verification: **63,596 aggregate differential requests, zero mismatches**
  (7m1.749s), including all 171 new comparisons. Earlier focused
  PATH-absent 171 requests also matched independently. Native
  all-target/all-feature build, **164 unit tests**, fmt and Clippy
  -D warnings passed. The frozen original Python protocol, decidability,
  precondition, refinement-execution, division-by-zero and refined-match
  suites passed **78 tests**. All three generated-table checks and all
  three native PATH-absent smoke scripts passed (175 connected programs);
  no dynamic libz3 or Python library linked. All pre-commit hooks passed.
  Previous exact checkpoint 29 Rust and Docs workflows succeeded
  (52402900310, 52402900047); independent Python application workflow
  52402900063 failed. No source production Python files changed.

## Checkpoint 31 — theorem completion, refined hole identification and two explicit tactics

- New native `theorem_completion.rs` ports `compilation/proofs.py`,
  the refined branch of `synthesis/identification.py`, and the actual
  root-closing `assumption` and `apply?` tactics. The source's exact
  explicit-hole walk includes decreasing metrics but ignores implicit
  refinement placeholders, type fields, without treating any base spelling as synthetic:
  an authored `?main` is a real hole. Native reference collection
  walks the same direct dataclass and immediate list fields, not nested
  existential/Horn pairs or LiquidPredicate wrappers. Completed local
  definitions preserve reflection evidence; incomplete definitions remain
  opaque. The dependent hole judgments use actual synthesis, term/type/
  refinement substitutions and full lexical contexts (including companions,
  erased predicate binders and type-variable scopes); missing judgments
  fail explicitly. Hole scans and reference walks share a bounded work
  budget; deep judgment recursion is bounded.
- Iterate the top-level Rec spine without recursive spine growth,
  select theorem names with the source export prefix, use the actual
  metadata script by hole spelling, reject direct/transitive unfinished
  dependencies in expressions and declared types, and perform exact term
  replacement. Check constants in reverse spine order after completion of
  their suffix, with preceding context only, as the source does; a constant
  cannot use its own proposition. Full check after completion remains
  authoritative, including actual resource/ownership rejection. The
  connected seam also applies the source pre-/post-fold library hole
  guards, including residual ordinary holes alongside completed theorems.
  No linking or independently checked dependency artifacts claimed.
- Explicit assumption/forward application consult source concrete vars
  under lexical shadow, exclude the source prelude helpers/operators,
  run actual well-formedness + subtyping + full native entailment (both
  directions only for assumption), test annotated candidate QTT feasibility
  and validate the term using a fresh actual check and entailment. The
  script checks all tactic names up front, stops on a closed goal, and
  returns explicit unsupported for the other five registered tactics if
  reached. No fabricated witness or source runtime involved. The general
  partial-term tactic state, constructor/inst/split/by_cases/choose_literal,
  synthesis and module linking remain subsequent work.
- **103 focused differential requests** (46 connected source programs,
  57 direct explicit-hole, refined-judgment and candidate requests) matched
  independently, including actual source arithmetic have/calc/exact,
  false constant/function/calc, self-reference and bad termination,
  complete and incomplete namespaced and prefixed library theorems,
  direct/transitive and refinement-only unfinished dependencies, actual
  source assumption/apply? through theorem bodies and within a have,
  statement holes and later failure ordering, real erased and unused
  linear parameter rejection after successful candidate selection,
  and ordinary main holes versus residual library holes. The local
  polymorphic Nat induction negative controls reach the actual checker
  or unfinished-goal gate; the two original List induction requests
  still fail during the pre-link import preparation seam on both sides
  (not evidence of successful imported induction). Direct cases include
  explicit/implicit holes, same spelling distinct identities, metrics,
  typed application/let/rec/type abstraction/refinement judgments and
  completed local reflection, concrete-variable shadow and exclusions,
  and exact source candidates on genuinely refined prelude contexts:
  stronger x rejected by assumption but selected by apply?, matching y
  selected by assumption. Only actual Python module outcomes form the
  differential oracle; PATH-absent smoke checks pinned source outcomes.
- The frozen source theorem syntax, tactic synthesis and tactic QTT
  suites passed **65 tests**. Native unit tests include exact hole order,
  candidate shadowing/unsupported tactic rejection, and rejecting a
  circular constant without self proposition. Python production unchanged.
- Final verification: **63,699 aggregate requests, zero mismatches**
  (6m13.303s), all 103 new comparisons included. Native all-target and
  all-feature build, **167 unit tests**, fmt and Clippy -D warnings passed;
  all three generated-table checks and four PATH-absent smoke scripts
  passed (221 connected source requests, including the 46 new ones, and
  57 direct proof requests). No linked dynamic Z3 or Python library.
  Source focused pytest 65 passed, all pre-commit hooks passed. Exact
  prior checkpoint 30 Rust and Docs workflows succeeded
  (52412022712 and 52412022742); the independent Python application
  workflow 52412022707 failed (existing dependency drift).
  Draft migration remains separate; no merge or cutover.

## Checkpoint 32 — partial tactic state, constructor, inst, split and by_cases

- `tactic_state.rs` ports the distinct actual `synthesis/tactics/holes.py`
  partial judgment and focal edit helpers, `TacticState`, and the
  full supported explicit-script control flow. Compare every typed
  scoped judgment with the original, including refined/unrefined mode,
  lambda dependent substitution, application with an open function vs
  actual synthesized arrow, condition/branch, Rec value vs body, explicit
  type/refinement application, repeated hole ID overwrites, ignored metrics,
  and source unsupported shapes. Unlike theorem identification, partial
  judgments do not skip every hole-free subtree or reflect completed Rec
  bindings. Focal edits retain outer annotations, authored positions,
  Rec companions and metrics, and ignore refinement arguments, as source.
- Assumption/apply? now operate on any focal hole, preserving general
  term substitution and inspecting whole-sketch QTT, including source
  callback seam for an enclosing typed sketch. The six supported tactics
  recompute actual hole judgments, choose lexicographically by name then
  numeric ID, and independently check the final candidate against the
  original target. An unsupported/unresolved or hidden explicit hole
  cannot establish a completed theorem. The source final validation
  rejects weakened or unclosed goals even when an intermediate tactic
  succeeds. No synthesized code is accepted solely on shape matching.
- Split accepts only exact binary conjunction and changes only the
  nearest annotation. By_cases creates then/else annotated holes,
  chooses an actual compatible Boolean value with whole-sketch QTT and
  follows source focal ordering (_else before _then). Inst uses actual
  concrete types/order/kinds, source type substitution, stripped focal
  annotation and current-goal rewrite, not the original final check.
  Constructor introduces a fresh dependent arrow binder or uses the
  actual component-producing search over the scoped component library.
- `tactic_components.rs` ports source term/logical grammar scopes,
  class dictionary exclusion, concrete and in-scope type-variable
  instantiation, actual goal-driven exact refined type argument matching,
  type/refinement polymorphic applications, implicit _pred for
  unconstrained relation and actual retained predicate position/identity
  match. Build explicit retained relation arguments via native lifting,
  elaboration and lowering of the source logical context, including
  arithmetic type applications. Source prelude exclusions remain intact.
  Strip type shape only for production selection; primary return-base
  bucket before wildcard, source grammar order, bind dependent sibling
  argument witnesses via lexical Rec with original multiplicity and
  dependent substitution. Any unavailable class-specific evidence in the
  retained-predicate elaboration remains an error, not an accepted proof.
- Weak lexical context identity, distinct on extension and shared by
  snapshots, supports the component library's source identity cache
  within each proof engine. Canonicalize base goal types and predicate
  variables in source order without a solver/cache of verification
  results. A real multiple-constructor script initially found an exact
  source divergence: Python reuses the same generated implicit predicate
  identity twice, while rebuilding the Rust library generated distinct
  names. The verified native cache now reproduces source reuse, without
  aliasing an extended lexical scope. Cache keys are structurally
  canonical native types rather than Python repr strings, never used
  as a proof or trust key.
- **127 new differential requests** (114 direct and 13 connected),
  including exact typed partial-state, rewrite, QTT, and candidate ASTs
  from source. Direct tests include erased hypothesis/function/condition
  avoidance, actual branch use and external enclosing sketch duplicate
  budget rejection, arrow introduction, multi-argument and dependent
  constructor with lexical _arg, type/refinement polymorphism, retained
  explicit arithmetic/true predicates versus implicit predicate
  arguments (including complete checked candidates with either retained or
  implicit relation, and an unclosed negative), exact refined type-argument matching, nearest-binding
  and class-dictionary exclusions, inst/focal annotation behavior,
  split and failed final validation, _else before _then with different
  branch tactics, and repeated native component cache predicate identity.
  Genuine surface theorem scripts exercise constructor/assumption,
  by_cases with both branches, split and final false conjunction rejection,
  unsolved and inapplicable tactics, tactics nested in have, linear and
  erased parameters. Original frozen theorem/tactic/QTT suite passed
  **65 tests**. Source Python production untouched. Native unit tests
  include canonicalized goal names vs distinct contracts, component
  identity scoped to context, partial linear/erased hypothesis and
  distinct focal annotation rewrite.
- The one remaining explicit tactic is model-backed `choose_literal`
  (explicit unsupported when reached). Next: actual typed SMT model
  query/extraction, including joint/dependent witnesses and Float
  conversion/rechecking, then actual module linking, standalone check
  driver and general search/runtime/backend interfaces. Still a draft,
  no cutover or merger. No Python delegation from Rust.
- Final verification: **63,826 aggregate requests, zero mismatches**
  (6m9.971s), including all 127 new comparisons. Earlier independent
  focused PATH-absent direct and connected comparisons matched; native
  all-target/all-feature build, **171 unit tests**, fmt and Clippy
  -D warnings passed. All three generated-table checks and five native
  PATH-absent smoke scripts passed (234 connected programs and 171 direct
  theorem/tactic requests); no dynamic Python or Z3 library linked.
  Frozen focused Python pytest **65 passed**, all precommit hooks passed.
  Exact prior checkpoint 31 Rust and Docs workflows succeeded
  (52419533913 and 52419533896); independent Python application workflow
  52419533944 failed separately. No production Python changes, merger or
  default cutover.

## Checkpoint 33 — native scalar model queries and choose_literal

- `literal_models.rs` ports the real existential query encoding from
  `tdsyn/constraints.py` and the first-query ordered atom/selector path
  from `tdsyn/incremental.py`: shared prior witness bindings, path guards,
  substituted refinements, source overlap/function-type fallback, actual
  lexical projection and counterexample-formula leaves with false
  conclusions. Prepare each emitted clause in source order using the
  actual specialization/reflection and return-contract code, rather than
  fabricated facts. Retain the source no-query rule for unrefined leaves.
  Deduplicate complete logical shapes (the legacy prefix-comparator bug
  is not a sound set key). An empty flattened formula is false.
- `smt_solver.rs` factors the actual counterexample translation from
  proof discharge, preserving all earlier verification behavior. The
  model query uses one native Z3 solver with actual assumption selectors
  and a shared SortTable/data-constructor identity across atoms; each
  atom resolves its own lexical declarations and clears expression
  caches. Actual source-ordered model completion, exact typed tuple
  blocking, no blocker leakage across independent queries, and
  existential `feasible` prunes only UNSAT. Unknown/unsupported and an
  expired query retain candidates for full checking. Native query count,
  clauses, witness values and per-check timeout are bounded. The source
  cross-query incremental context cache, generation invalidation and
  shared synthesis deadline/rlimit remain future work; a fresh query
  may pick a different valid model from a reused source search solver.
- `smt_model_values.rs` uses directly pinned `z3-sys` typed numeral and
  string-code APIs alongside the existing native Z3 crate. A narrowly
  documented raw API wrapper obtains the numeral string only from a live
  actual numeral AST; not a textual proof model. Arbitrary precision Int,
  Bool, Unicode String character codes and exact Real rational/algebraic
  conversion (normal/subnormal signed nearest-even binary64, arbitrary
  size numerator/denominator, finite range, refined algebraic bounds).
  Stop enumeration on non-concrete/unsupported values; preserve models
  already successfully extracted. No host Python runtime or dynamic Z3.
- `tactic_state.rs`: the seventh explicit tactic `choose_literal` now
  calls the actual typed model query. Only Int/Bool/Float; default
  0/true/0.0 only for plain or true-refined goals with no model.
  Nontrivial unsatisfiable/untranslatable goals reject, and existing
  annotations, whole-sketch QTT and original target verification remain
  required. `literal_satisfies` independently checks a closed substituted
  literal refinement using the native solver; actual scripts validate the
  original goal even when the exact Real model rounded to a Float that
  cannot establish it. Updated earlier explicit-Unsupported regression
  to assert actual plain default and unsatisfiable rejection.
- Added 187 source/native comparisons (179 direct model, feasibility,
  literal and tactic requests plus eight actual connected source
  theorem programs). Tests include Unicode with embedded NUL and Z3
  ASCII escape behavior, arbitrary-width signed Int, free Bool model
  completion and blocking, repeated hole names, guarded and dependent
  witness constraints, lexical and formal-name overlap fallback, outer
  context contradictions, unsupported/unsupported-domain queries,
  independent closed literal checking. Exact Float bits at both
  subnormal signs, narrow nonzero interval and huge finite range,
  algebraic positive/negative sqrt(2), huge numerator/denominator and
  70 additional edge/random ratios up to 1100 bits incl. overflow and
  nearest-even ties. Actual cross-atom List constructor/selector/measure
  models and two incompatible constructor restrictions, distinct
  parametric List Int/Bool, Nat measure and actual guarded recursive
  reflection (three valid and three contradictory pairs), arrays and
  ordinary nominal uninterpreted signature constraints. Direct native
  unit tests include nearest-even/subnormal/overflow math, model
  completion/blocking isolation, actual independently rechecked tiny
  Real witnesses and UNSAT-only pruning. Connected surface examples
  accepted five and rejected three (including impossible Float square
  root and unsolved scripts); no general synthesis backend or whole
  standalone compilation claim.
- Next: actual recursive module source loading/linking and verified
  artifact path, standalone outside-checkout `--check` with imports
  and no initialisation of runtime/LLVM/general synthesis. Then native
  general worklist expansion/search algorithms/candidate validation,
  runtime contracts/interop, LLVM/GPU, remaining diagnostic renderer,
  public CLI/LSP/packaging. Python remains authoritative.
- Final verification: **64,013 aggregate requests, zero mismatches**
  (6m29.829s), including all 187 additional comparisons. Native
  all-target/all-feature build, **175 unit tests**, fmt and Clippy
  -D warnings passed. All three generation checks and six native
  PATH-absent smoke scripts passed (242 connected programs and 350
  direct theorem/tactic/model requests); ldd showed no dynamic Python
  or Z3 library. Frozen focused Python pytest (Float models, theorem
  syntax, tactics and QTT) **75 passed**, six existing warnings
  (12.25s). All precommit hooks passed. Exact prior checkpoint 32 Rust and Docs workflows succeeded
  (52428063851 and 52428063860); independent Python application workflow
  52428063827 failed separately. No production Python changes, merger
  or default cutover.

## Checkpoint 34 — actual source module compilation, linker and installed check CLI

- `compilation.rs`: real in-memory native source-unit compiler/session.
  Parse actual files/overrides, resolve all direct imports, recursive
  LIFO dependency compilation and declaration-order error reporting.
  Canonical source/module identity and actual SHA-256, ordered
  dependency-source records, unchanged-unit reuse and transitive
  hash/path/overlay invalidation. Reuse actual pre-existing frontend,
  elaboration (production entry, not probe-only metadata), refinement
  precheck/folding, lower/bind, ownership, theorem completion and actual
  checking. Capture source sugar types before elaboration. Ordinary
  libraries defer body checking as source; main inlines and checks
  imported bodies exactly once. Native recursive-import cycles and
  resource limits fail explicitly. Main holes are allowed by check-only
  as source; library residual holes reject. Keep real source metadata
  and registry, never invent a verified module. Native artifacts on disk
  and complete core decorator execution are not yet implemented.
- `module_interface.rs` ports actual interface.py source exports:
  exact bound core Rec and pre-elaboration sugar type, name-prefix
  rules, native imports, ADT constructor/measure aliases, separate
  uninterpreted entries, private and selected export filters, canonical
  dotted scope and reexports. `module_link.rs` ports provider-first
  grafting, exact lexical free runtime Name reconciliation, source
  wrapper spans, untouched types/metrics/companions; preserves first
  equal binder and distinct same-name bindings, fresh entry structure,
  local duplicate filtering, last metadata. Contexts are not trusted
  merely because they contain an export.
- **Conservative known source difference:** theorem library imported a
  false ordinary library contract. Source accepts the library due to
  trusted dependency names skipping body checks; native independently
  checks actual dependency bodies and rejects the bad original provider.
  Verified actual source behavior on both a bogus theorem and a theorem
  independent of the bad contract, native specific located refinement
  rejection. One explicit native-only safety regression + source
  acceptance characterization outside the matching corpus; not a claim
  that source behavior was equivalent. No source production changes.
- Native runtime provider seam needed by actual file compilation:
  `native_import "math"` and `"functools"` represent actual typed,
  distinct provider handles, not Unit or arbitrary Python objects.
  Math's four top-level constants use exact binary64 values, source
  lexical shadowing and evaluator-local provider state, direct supported
  ASCII non-keyword identifiers recover existing lexical values.
  Source process-global host import leakage is not carried into
  independent native evaluators. Actual Math source unit and import
  now compile; actual probabilistic good/bad full compilation passes
  with native math/functools module identity. No claim to implement
  arbitrary foreign math/functools/Array calls, stochastic execution,
  runtime contracts or accelerated backends.
- Standalone draft `aeon-native` binary implements actual check-only
  file path, `--no-main/-n`, `--strict-decidable`, packaged libraries
  and AEONPATH, with actual native diagnostics and source exit classes.
  Copy executable to PREFIX/bin/aeon-native and actual stdlib .ae files
  to PREFIX/share/aeon/libraries; or set AEON_NATIVE_LIBRARIES to the
  actual resource directory. Test outside checkout with PATH absent,
  not a JSON probe, no runtime/LLVM/general synthesis initialization;
  real source theorem checks do run. Strict policy preserves source-unit
  exports while reporting error 15. Detailed native core failures use
  actual failing VC/model, not a fabricated diagnosis; display parity
  remains incomplete. Non-check modes are explicitly rejected.
- Added real recursive compilation requests and direct source link
  cases: library exports, actual core/sugar types and IDs, actual
  private/explicit exports and reexports, alias/selective/qualified
  imports, dotted module paths, shared diamond, duplicate-name
  rejection, mixed imported failures and ordered diagnostics,
  unchanged and transitive changed/retyped/repaired overlays, real
  linked interpretation of simple imported main programs, packaged
  Math/List/Array/Copy/Testing/String/Refinement/Num/Denser, original
  imported List induction positive and negative (previous prep block
  resolved), actual DENSER three tasks, Array ownership positive and
  negative, original probabilistic Array+Math good and bad. Native
  direct graft/reconcile exact ASTs and source context merge/first
  binder distinct type and imported filtering; actual host math values
  and provider identity, no arbitrary Python delegation. Separate
  native unit tests cycle, identity reuse/transitive invalidation/stale
  linkage, actual unchecked-provider rejection, main not grafted
  twice, provider shadowing and no cross-evaluator leakage.
- Next: native validated artifact format/source/cache invalidation
  across processes (no loading unsafe Python pickle), remaining core
  decorators and diagnostic display, actual runtime contracts and
  foreign interop, LLVM/GPU, general native search/worklists/validation,
  full public CLI and LSP/packaging. Python remains authoritative.
- Final verification: **64,108 aggregate requests, zero mismatches**
  (7m39.729s), including **95 new** actual source/native requests
  (67 compiler requests including two cache sequences, 21 direct
  linking/context requests, 7 actual scalar provider/runtime queries).
  Separate actual source-accepted/native-rejected unchecked-provider
  safety gate passed, not counted as a matching request.
  Native all-target/all-feature build, **181 unit tests**, fmt and
  Clippy -D warnings passed. All three generator checks and seven
  PATH-absent smoke scripts passed (prior 242 connected and 350 direct
  proof/model cases, plus 67 compiler and 21 raw link requests).
  The final actual installed **25 --check file invocations** matched
  source exit classes and failure headers; 18 stream comparisons
  passed (17 exact; one normalized actual installed search root),
  no mismatches. Original imported List induction, DENSER and
  Array/Math check cases reached actual source compilation, not a
  metadata probe; no source Python runtime delegated to. ldd showed
  no dynamic Python or Z3 for either binary. Frozen focused Python
  tests of compilation units/session, link contexts, diamond imports,
  DENSER and theorem syntax **68 passed**, six existing warnings
  (24.27s). All precommit hooks passed. Prior exact checkpoint 33 Rust and Docs workflows succeeded
  (52436767658 and 52436767659); independent Python application
  52436767633 failed separately. No production Python changes, merger
  or default cutover.

### 35. Native source-unit artifact persistence

- Ported the source `compilation/serialize.py` / compilation-session
  behavior to `compilation_artifact.rs`, with an explicitly different
  **authenticated typed native** format (`.aen`, format 2), independent
  of and never reading/writing Python's pickled AEC v14. Unix-only
  opt-in `aeon-native --check --cache-dir DIR --cache-stats` (or
  library `ArtifactStore`); no implicit project-side lookup/writes.
- The cache serializes the real bound core, source spans/IDs, exact
  ordered scope and reconstructed shared binder/name cells, actual sugar
  and core exports, declarations, registries and metadata, dependency
  paths/source digests/order and local output. No proof results/trusted
  names or checked-body field. Exact compiler/build/solver identity,
  canonical path/module/source hash, options and allocation/constructor
  state are required; advance the real fresh counter to the saved end.
  Build identity hashes the native implementation and tables, Cargo
  lock/manifest, build script and toolchain/target/config, and includes
  the actual linked solver version at runtime, avoiding hashing the
  whole debug executable for every check.
- Genuine cold-to-warm reuse skips parsing for ordinary leaf units;
  dependent ordinary units always parse source and run actual import
  resolution/compilation first. Match the exact current ordered
  dependency dictionary, including source identities and bounded
  structural fingerprints of complete current bound units, and the
  post-dependency allocation and registry state. A hit therefore skips
  importer elaboration/lowering, not source dependency validation.
  Direct/transitive changes, retyping, deletion and path resolution
  change invalidate actual cached inputs. Cold and warm native paths
  still use actual main/theorem body checking. Ordinary modules with
  theorem/decorator in their graph, main units, overlays, in-memory
  source, package-only imports and no-cache requests do not persist.
  Unsupported/deep/unserializable data recompiles source.
- Explicit local trust store: current-user-owned directory and files
  with no group/other access, held directory descriptor, no-follow
  regular file opens with bounded reads, locally generated random key,
  HMAC-SHA256 over magic/slot/payload before decoding. Private exclusive
  temp files, atomic publication/replacement and file sync. Corruption,
  unauthenticated/other-store/other-slot objects, incompatible build,
  version, invalid wire/allocator/dependency inputs all become misses.
  Authenticated data is not a proof: the restored ordinary body remains
  unchecked. The local key is not protection against arbitrary
  same-user code that already controls the chosen store; no untrusted
  artifact import. One stable slot per path/module/format; no whole
  store deletion/retention policy or non-Unix implementation yet.
- Added real cold/warm file compilation differential corpus: exact
  bound scalar/refined/polymorphic definitions, private/explicit
  exports, inductive declarations/measure aliases, dotted names,
  actual linked main and library runtime values, reexports, invalid
  provider check, real three-deep dependency chain and diamond, actual
  List standard-library path. All requests require actual native disk
  hits and exact cold/warm observable output before comparing to the
  independent source compiler.
- Unit regression tests cover full scope graph aliasing across all
  binder variants, fresh count and AST/interface equality; explicit
  disabled/overlay modes; transitive runtime value 42 -> 43 with
  actual cache invalidation; source resolution change; cached unchecked
  bad provider cannot prove a false theorem; authenticated malformed
  version/build/shape/allocator data and oversized file miss.
  Installed CLI test uses real separate native OS processes with
  Python absent from PATH, a private store, actual dependency graph
  changes, invalid provider and excluded decorator/theorem cases,
  truncation, tampering, cross-store/slot and symlink protection,
  concurrent setup, non-private initialization failure and actual
  independent Python source comparisons.
- Next: actual core decorator execution and diagnostic rendering,
  cross-unit output, native runtime contracts and provider interop,
  LLVM/GPU, general native synthesis worklist/search orchestration and
  validation, full product CLI/LSP/packaging. Native artifact storage
  remains opt-in and not an artifact interchange format or cutover.
- Final verification: **64,123 aggregate differential requests, zero
  mismatches** (6m49.076s), including **15 new actual cold/warm native
  artifact comparisons** with real cache hits and independent source
  execution. All-target/all-feature build, **186 Rust tests**, fmt and
  Clippy -D warnings passed. All seven existing PATH-absent smoke
  scripts passed (242 connected and 350 direct requests, 67 actual
  compiler and 21 raw linker requests, plus the separate unsafe
  provider gate). All three native grammar/Unicode generation checks
  passed. The installed native cache test passed **44 real process
  invocations, 12 independent source comparisons**, zero mismatches;
  existing installed --check test passed 25 invocations/18 stream
  comparisons (17 exact; one installed search path normalized),
  zero mismatches. Neither binary dynamically links Python or Z3.
  Frozen Python focused compilation/cache/link/import/theorem plus
  core decorator reference tests **76 passed** (six warnings,
  20.91s); core decorators remain the next native action, not a
  claimed port. Linux process and filesystem tests passed; the Unix
  implementation has not been run on macOS and is explicitly
  unavailable on non-Unix. All precommit hooks passed. Git ignore
  guards cover the native artifact extension and local key; this is
  not a substitute for a private trusted directory. Prior exact
  checkpoint 34 CI Rust 52447621022 and Docs 52447620847 succeeded;
  Python application 52447620844 failed separately (full suite 32
  failed, 7,551 passed, 302 skipped, and optional RL_MCTS cvc5 failure),
  consistent with the previously diagnosed fresh dependency API drift.
  No production Python changes, merger or default cutover.

### 36. Actual core metadata, diagnostic display and recursive compilation output

- Ported the source `apply_core_decorators_phase` and exactly three
  registered pure hooks (`after_typecheck`, LLVM/GPU option metadata).
  Source literal values, ordering, aliases, defaults, repeated action
  reset, unknown/nonliteral/extra arguments, and source shallow-snapshot
  function-record alias effect are explicitly represented. Core-only
  fresh entries don't appear in source metadata; existing sugar records
  acquire the action fields. Main applies following actual successful
  verification, ordinary library/failed main compile unit retains
  source queue and empty final metadata, actual main linking/tooling
  phase recomputes from source metadata. Actual check CLI invokes that
  link phase and rejects malformed `after_typecheck` with source exit 1
  and assertion message, not a Python traceback. No LLVM/GPU backend
  execution is implied. Actual independent direct/compiled source cases
  include default/options/overrides/repeated, real implicit Gpu module,
  prefixed imports, library and error-path metadata, strict policy/hole.
- New non-authoritative `vc_display.rs` ports source simplify_expr,
  variable and term equality substitution/location propagation,
  constraint fixpoint, contradiction/inert preconditions and unrelated
  context removal, preserve-goal rules, source CNF rendering, tabbed
  assumptions and history labels. Exact direct source wire/locations
  and fresh IDs, Unicode source excerpt and clipping. Intentionally
  retain source display-only prefix comparison, integer quotient/
  remainder truncation and context pruning quirks. Iterative structural
  preflight depth bound, expanded work and constant size limits, raw
  fallback for over-limit/unsupported display. Authoritative raw VCs,
  proof verdicts and proof allocator never depend on presentation.
- Actual invalid proof diagnostic capture in `verify_diagnostic`
  obtains live scoped arity-zero interpretations from the exact SAT
  model before leaving the native solver context (no parsing model
  text, completion, or extra solve of a display-rewritten condition).
  In error presentation select actual binder interpretations still
  visible in the displayed VC; exact unbounded Int and Real rational
  text, Boolean and actual other AST values; strip binder superscript
  IDs for assignments as in source. Preserve actual raw model/VC when
  display fails, never manufacture witnesses for unknown/unverified
  results. File checker attaches real tracked-source Unicode scalar
  excerpt, preserves failed comparison even constant false, emits
  source-like assumptions and compact actual witness. Native symbolic
  binder allocation IDs can differ from source, and an authoritative
  raw-model witness need not equal a separately re-solved source display
  model. Explicit symbolic installed comparisons normalize only
  repeated binder IDs; direct typed helper comparisons retain them.
- `Folder::run_observed`, compilation-session output buffer and CLI
  report now carry actual compile-time fold stdout across recursive
  imports (in source traversal order), including later-failing checked
  core/metadata; no replay of a cached unit's old local effects. Cold
  A/B graph prints 7,7,8; warm same-session and real authenticated cache
  graph prints 7,8, matching original source cold and independently
  seeded warm AEC process. Also compared reversed import order, source
  precondition-before-fold no-output guard and later hook assertion.
  Session bound is explicit resource failure not silently successful
  dropped output. Unit local output is still available.
- Next: actual native normal CLI execution and runtime contracts/
  provider interop, LLVM/GPU compilation and execution, general
  synthesis worklist/search orchestration and full CLI/LSP/packaging.
  Check-only remains a real native stage; source Python is still
  authoritative and unchanged during migration.
- Final verification: **64,762 aggregate differential requests, zero
  mismatches** (6m45.843s), including **639 new independent actual core
  metadata, display/excerpt and compile-output comparisons** (48 direct
  metadata, 28 actual compiled metadata, 554 display/excerpt and nine
  actual compile-output cases). All-target/all-feature build,
  **193 Rust tests**, fmt and Clippy -D warnings passed. All seven
  previous PATH-absent smoke scripts, the new 639-case native smoke
  and all three grammar/Unicode generation checks passed. Installed
  native check CLI: **43 file invocations, 30 exact stream comparisons,
  three binder-only normalized and three assertion-message
  comparisons**, zero mismatches; installed cache CLI: **46 native OS
  invocations, 14 independent source comparisons**, zero mismatches.
  Neither native binary dynamically links Python or Z3. Frozen focused
  source compilation/link/import/theorems/decorators/display and
  counterexample/precondition tests **175 passed** (six warnings,
  37.37s); all precommit hooks passed. Prior exact checkpoint 35 CI
  Rust 52452492229 and Docs 52452492227 succeeded; independent Python
  application 52452492226 failed (32 failed, 7,551 passed, 302 skipped;
  RL_MCTS 1 failed, 42 passed), consistent with the previously diagnosed
  fresh cvc5 and scikit-learn dependency drift. No production Python
  change, merge, or cutover.

### 37. Native normal CLI execution and bundled Array ABI

- The installed native entry point now runs actual checked-and-linked
  concrete source without `--check`. The real compiler and link metadata
  must succeed first. It invokes the native evaluator with the exact
  compiled constructor registry and linked core. The already-ported
  source main selection applies authored `main` to Int 1 even under
  `--no-main`; without an authored main, `--no-main` leaves the final
  literal 1. The source CLI discards the returned value: only actual
  compile-time and runtime stdout are printed, in order. Runtime output
  preceding failure is retained, and the actual exception category
  maps to exit 1 without a host-Python traceback. Explicit unsupported
  or resource-limited execution returns 16 rather than false success.
  Static errors never execute the program.
- Backend discovery/selection now follows the source
  `MultiBackendPipeline` top-level Let/Rec spine and ordered metadata
  base-name matching, with exact-name then first base-name record for
  resolution. Source literal truthiness covers zero, empty strings,
  Unit and non-finite float flags. A target discovered via another
  same-name record can still select CPU even when the exact record has
  no active flag. Active LLVM/GPU targets are explicitly deferred
  before evaluation, with no silent interpreter substitute. Falsy
  flags allow real normal execution. Actual `--check` still does not
  prepare runtime or backends. Runtime verification flags
  `--runtime-verification`/`--contracts` are recognized but normal
  execution explicitly refuses until the contract layer is implemented;
  check-only accepts them as the source does. Open holes, general
  synthesis and other unported mode flags explicitly fail.
- Native runtime representation now has actual shared mutable Array
  storage. `Array.set` updates the same backing list, not a copied
  substitute, while `Array.copy` returns the original and a distinct
  shallow copy. The exact fixed source expressions in `Array.ae`
  implement the bundled list constructors (1/2/4/8/16/32), length,
  repeat/concat/dispose, borrowed get/take/head, wrappers and both
  curried continuation fields, update, reverse, map/filter/owned map,
  imap, zip-with, count, right fold, sum (arbitrary Int), Float mean
  (Python 3.12 compensated summation), scale/vadd and consume. Actual
  callback order and failures flow through the native evaluator, with
  the source `functools` import identity/lexical shadow rule for the
  right fold. The exact generated/native ABI forms are recognized,
  not arbitrary Python expression evaluation. Wrong trusted foreign
  values outside the typed numeric ABI explicitly fail rather than
  approximate unsupported Python values. Normal source-linear arrays
  cannot cycle; a forged cyclic array insertion explicitly refuses
  before mutation. Array length/allocation, runtime fuel, output size
  and expanded shared-value representation have actual resource bounds.
  The source typed ownership check is still authoritative for allowed
  moves and scopes; callbacks on actual arrays traverse a snapshot of
  references under that discipline. No claim for arbitrary Python
  aliasing outside the implemented ABI.
- Source comparisons include 160 actual direct Array runtime operations
  (including direct untyped alias controls for true mutation versus
  copy-on-write, copy independence, runtime index errors, callback
  effects and order, exact huge Int and compensated Float results).
  Installed native normal source cases cover main selection/ignored
  value, side effects, erasure and recursion, imports/List/class
  dictionaries/Math constants, real checked Array programs, disabled
  metadata flags, rejected core and prior runtime stdout on actual
  division failure. Resource/unsupported/backends/holes are explicit
  gates, not classified as successful parity. Native authenticated
  warm artifact case still runs the actual imported runtime initializer
  on every execution; this is distinct from compile-time output.
- Next: actual runtime contract checking (including curried/callback
  blame and captured lexical predicates), additional native providers,
  LLVM/GPU compilation/execution, general synthesis/search validation,
  full CLI/LSP/packaging. Default Python remains authoritative.
- Final verification: **64,922 aggregate differential requests, zero
  mismatches** (11m8.060s while the separate next-stage build was
  running); 160 new independent direct Array runtime comparisons,
  zero mismatches. **197 Rust tests**, all-target/all-feature build,
  fmt and Clippy -D warnings passed. All eight previous native
  PATH-absent smoke scripts and the new 160-case Array smoke passed;
  all three native grammar/Unicode generation checks passed. Installed
  normal CLI **53 native invocations**: 43 exact stream/exit, one
  runtime error-class comparison, seven explicit unsupported gates
  (six independent source reference checks), two real cache
  invocations, with **52 independent source invocations** in total,
  zero mismatches within those explicitly stated comparison/gate
  contracts. Existing installed --check 43 file invocations (30 exact
  stream, three binder-only normalized and three assertion-message
  comparisons; zero mismatches), including actual normal print
  tripwire, and cache CLI **46 native OS invocations/14 independent
  source comparisons**, zero mismatches. No dynamic Python or Z3
  linkage. Frozen focused Python Array/ownership/recursion/typeclass
  reference tests **174 passed** (six warnings, 226.29s), including the
  isolated type-directed synthesis linking test mentioned below;
  precommit passed. Prior exact checkpoint 36 Rust CI 52460811330 and
  Docs 52460811241 succeeded. Independent Python application
  52460811257 failed: 33 failures, 7,549 passed, 303 skipped; 31 cvc5 API
  failures, sklearn PassiveAggressiveClassifier import failure, and one
  additional source TDSyn budget-exhaustion failure in
  test_imported_class_identity_survives_linking (passed locally in the
  frozen focused suite; underlying reason for CI search exhaustion
  is not established). Optional RL_MCTS 1 failure/42 passed, cvc5 API.
  No production Python change, merge, or cutover.

### 38. Runtime refinement contracts and restricted native scalar expressions

- Actual opt-in `--runtime-verification` (and `--contracts` alias)
  now creates a per-program native contract state from the real linked
  typing context and callable prelude. The existing actual evaluator
  checks non-erased recursive value bindings, annotations and wrapped
  recursive/callback functions. Source exact lexical Name identity takes
  precedence over later callable registrations, which are updated on
  real context extension. Dependent return/parameter checks retain
  captured lexical values, with independent environments for each
  curried partial application. An ordinary recursive lambda ties its
  self-reference to the actual wrapper (not an unchecked inner
  callback); mutual recursion retains the source shared group and
  snapshot locations. A function argument crosses the boundary in the
  opposite direction, swapping positive/negative blame, including
  higher-order callbacks that themselves accept a callback.
- The liquid runtime evaluator uses source ID-zero builtin recognition
  and exact Name lookup, eagerly evaluates builtin operands, converts
  logical results to Bool, permits only integral division/modulo in
  the liquid builtin layer, and evaluates captured native closures
  through the real evaluator. The reference intentionally skips
  uninterpreted predicates and unevaluable fragments (unbound liquid
  variables/heads, unsupported liquid forms, type/zero division/
  overflow conditions). Keep that partial-contract rule. Actual
  unported native runtime effects, resource limits or nested contract
  violations propagate, rather than silently report a successful
  observation. Charge captured contract environments to the existing
  binding budget, bound expanded predicate depth/work before recursive
  substitution/evaluation. A real failure produces the source
  ContractViolationError category, actual blame, callee, predicate and
  location, and exit 16. The normal CLI preserves actual prior stdout
  and emits the same source header/hint; generated binder suffixes may
  differ and are normalized only in selected installed comparisons.
  The static verifier remains independent, and --check never enables
  runtime contracts or executes the program. LLVM/GPU execution is
  still explicitly unavailable, including annotated contract cases.
- A restricted native scalar expression ABI now evaluates actual
  bounded Python-shaped expressions from the source with the existing
  RustPython **syntax parser only**, no Python runtime/eval, host
  attributes, host globals/builtin lookup, imports, comprehension or
  arbitrary code execution. Validate the entire supported AST shape
  before effects; use actual lexical names and one-argument curried
  callbacks, exact integer arithmetic, Python-shaped integer floor
  division, remainder, nonnegative Int power and correctly rounded
  Int/Int true division (distinct from Aeon's integral prelude /).
  Also scalar constants, signed float values, unary operations, short
  circuit and/or, comparisons and conditional expressions. Keep
  guarded unsupported cases such as host globals (abs in a plain
  native call), arbitrary calls, float floor division, negative/float
  exponentiation, and general FFI. Existing exact Array and generated
  constructor/typeclass operations remain ahead of scalar parsing.
  Compiler-side folding can now evaluate supported scalar forms like
  native "True"; the existing unsupported-native tripwire uses the
  unported safe expression native "bool(1)" instead. No unported host
  expression is treated as a verified refinement.
- Actual independently evaluated direct typed-core contracts exercise
  caller/callee, return/argument, lexical/dependent/partial, value
  and annotation checks, uninterpreted/unknown/zero/Float division
  skips, callback/recursive wrapper behavior and exact predicate
  identity. Actual independently compiled installed files include
  dishonest explicit native signatures with runtime rejection, the
  matching disabled contract paths, previous effects before failure,
  source-compatible blame and nested predicate failure propagation.
  An unported global called by a predicate must explicitly fail the
  native runtime, not be mislabeled as checked.
- Next: further native library/foreign provider interop and actual
  LLVM/GPU compilation/execution; complete general native synthesis
  worklist/search orchestration and validation, public CLI/LSP/
  packaging. Python remains authoritative and unchanged.
- Final verification: **65,113 aggregate native/source differential
  requests, zero mismatches** (7m50.854s), including **191 new direct
  independent comparisons** (155 scalar native expressions, 36 actual
  runtime contract core requests with exact typed predicate, location,
  blame and trace). **198 Rust tests** passed; all-target/all-feature
  build, fmt and Clippy -D warnings passed. All eight previous native
  PATH-absent smoke scripts, the 160-case Array smoke and new 191-case
  scalar/contract smoke passed; all three generation checks passed.
  Installed runtime-contract parity **40 native and 40 independent
  source invocations**: ten exact successes, 15 actual violations
  (location/message/blame/predicate retained; fresh binder IDs only
  normalized), 14 disabled counterparts and one explicitly unsupported
  predicate provider with independent successful source control;
  zero mismatches in stated comparison/gate contract. Existing installed
  normal CLI **53 native/52 independent source invocations** (44 exact,
  one runtime class, six unsupported gates, two runtime cache), check
  CLI **43 file invocations** (30 exact streams, three binder-only
  normalized, three assertion-message cases), authenticated cache
  **46 native OS invocations/14 independent reference comparisons**,
  all zero mismatches. Neither executable dynamically links Python or
  Z3. Frozen focused Python contract/callback/native constant/Array
  reference tests **52 passed** (six warnings, 61.51s). All precommit
  hooks passed. Prior exact checkpoint 37 Docs 52469843933 green;
  Rust 52469843921 and independent Python 52469843955 still running
  at publication. Last completed checkpoint 36 Rust CI 52460811330
  and Docs 52460811241 green; its independent Python application
  52460811257 had 33 failures (cvc5/sklearn API drift and one source
  TDSyn search-budget exhaustion; see stage 37). No source Python
  production change, default switch or merge.

### 39. Actual scalar LLVM CPU machine-code backend

- **Native boundary:** `llvm_cpu.rs` generates verified typed IR only from
  checked scalar terms; `llvm_cpu/engine.rs` loads LLVM 19.1's C API on
  Linux x86_64 and invokes MCJIT through fixed scalar slot trampolines.
  Module verification, compiled address resolution and machine-code
  invocation are real; the interpreter does not implement compiled calls.
  The native probe records actual engine invocation counts, independently
  compared to the frozen Python llvmlite backend's actual engine.
  No Python runtime is required for native execution; LLVM is a new
  optional **system shared-library** dependency only when selected.
  The LLVM C API ownership and ABI follow the
  [LLVM 19.1.7 API headers](https://github.com/llvm/llvm-project/tree/llvmorg-19.1.7/llvm/include/llvm-c);
  the reference uses LLVM 22.1.0, so version-specific optimizer
  equivalence beyond the stated cases is not assumed.
- **Semantics:** concrete scalar signatures, constant getters, let/if,
  direct calls, ordinary recursion, curried host calls and selected
  linked imports. i32/i64 integer and f32/f64 floating ABI slots,
  i64 arithmetic intermediates, i1 Bool, casts at argument/result/phi
  boundaries, signed floor division and divisor-signed remainder.
  Compiled argument contract violations retain caller blame and perform
  zero machine calls. Actual native resource guards cover division by
  zero, signed minimum/-1, call depth/fuel and bounded IR construction.
  No arbitrary native source or host provider is inferred; unsupported
  selected targets refuse without falling back. No unsound unbounded
  mathematical refinement facts are emitted as machine-width attributes
  or assumes; port those separately with overflow-aware proofs.
- **Prior CI:** Exact checkpoint 38 Rust CI 52471369878 and Docs
  52471369882 succeeded. Independent Python application run 52471369850
  completed with 32 failures / 7,551 passed / 302 skipped, all observed
  failures from cvc5 API incompatibility (31) or sklearn removed
  `PassiveAggressiveClassifier` (1); optional RL_MCTS had one cvc5
  failure and 42 passed. No source production changes in this checkpoint.
  Remaining LLVM work includes full array/vector/ADT/higher-order lowering,
  safe optimization hints, GPU and broader native providers; synthesis,
  LSP, packaging and end-to-end product parity continue separately.
- **Validation:** 65,192 aggregate independent differential requests,
  zero mismatches; 79 new real checked scalar LLVM comparisons
  (LLVM 19.1.7 vs source 22.1.0), including actual engine calls,
  i32/f32 width distinctions, signed division/remainder, recursion,
  selected and linked calls, constant getters, partial application, and
  caller blame before execution. **201 Rust tests** with LLVM required;
  all-target/all-feature build, fmt and Clippy -D warnings passed.
  All ten existing PATH-absent smokes and three generation checks passed.
  Installed machine-code CLI: 19 exact successes, one real contract
  violation, three unsupported-feature gates, three native resource
  guards, three missing-library/control gates. Installed normal CLI:
  53 native/52 source invocations (45 exact, one runtime exception class,
  five guards, two cache cases). Check CLI 43 file invocations (30 exact,
  three binder-only normalized, three assertion-message cases).
  Runtime contract CLI 40 native/40 source; artifact CLI 46 native/14
  independent source comparisons. All zero mismatches under their
  stated contracts. Frozen reference LLVM end-to-end, optimization
  safety, decorators and runtime contracts: **65 passed**, six
  warnings in 22.40s. Neither native executable directly links Python
  or Z3; selected scalar LLVM executes through the separately installed
  LLVM library. No default switch or merge.

### 40. Machine-safe scalar LLVM refinement hints and actual O3

- **Source boundary:** `aeon/llvm/refinements.py` (parameter facts,
  representable signed intervals, signed predicate emission),
  `aeon/llvm/safety.py` (module-wide mathematical-to-machine overflow
  guard), `cpu/lowerer.py`'s typed local value and annotation lowering,
  `cpu/converter.py`'s assume/fresh call-range scope, and
  `aeon/llvm/optimization.py` / CPU executor's actual module pass
  pipeline. Native `llvm_cpu/refinements.rs` contains bounded direct
  integer fact extraction and intervals. The raw read-only source
  range helper's name-spelling/conjunction behavior is kept separately
  from exact-primitive-identity checked code generation. Dependent
  signature binders map to actual flattened lambda parameter identities.
- **Safety and execution:** native range analysis distinguishes source
  logical i32/i64 and actual SSA i64 intermediates; tracks representable
  literal, let, arithmetic, phi/cast and selected call ranges.
  Module-wide possible source-width overflow/unsafe division disables
  all hints; no unsigned or unbounded mathematical claim is inferred
  from wrapping arithmetic. Parameter comparisons are executed on
  the actual machine values, and only the taken positive guard
  dominates `llvm.assume` and the specialized compiled code. Generic
  compiled code remains for failed guards; never a source interpreter
  substitute. Proven nonnegative power-of-two division and modulo
  specialize to shift/mask. An explicit typed local scalar `Rec`
  keeps the actual SSA width (no self/higher-order local function
  support); annotation hints require an actual machine proof.
  Direct conditional comparisons refine only their taken branch.
  Fresh call `!range` is permitted only from an independent plain
  all-machine-input analysis with no parameter/callee hints, including
  zero for early resource/failure returns. A safe range conditional on
  a caller hypothesis is not unconditionally attached; a declared
  range excluding actual early zero is not attached. This is intentionally
  more conservative than source hint placement and does not emit
  unguarded parameter range attributes. Large/unsupported predicates
  lose hints rather than causing undefined behavior.
- **Actual optimizer:** LLVM19.1 C API `LLVMGetTargetFromTriple`,
  `LLVMCreateTargetMachine`, data-layout copy, `LLVMRunPasses`
  with `default<O3>`, separate error-message ownership and target/
  pass-option disposal, then LLVM verification again before MCJIT
  owns the exact optimized module. Checked official
  [LLVM 19.1.7 C headers](https://github.com/llvm/llvm-project/tree/llvmorg-19.1.7/llvm/include/llvm-c)
  and [Target.cpp data-layout copy](https://github.com/llvm/llvm-project/blob/llvmorg-19.1.7/llvm/lib/Target/Target.cpp).
  Post-pass logical shift diagnostic reads the actual optimized module;
  no emitted text stands in for execution or a successful optimizer.
  LLVM22 reference uses its own O3 pass manager; no exact IR or machine
  speed claim across versions.
- **Characterization:** direct source `integer_range` contrasts reversed,
  shadowed, unsupported, contradictory and out-of-width predicates
  across 8/16/32/64 bits. Actual independent LLVM source files include
  positive nonnegative and bounded arithmetic hints, dependent arguments,
  typed locals with wide intermediate, signed floor/modulo, positive
  fresh call range, branch scope, unsupported/floating/OR predicates,
  and source #519's overflow and module-wide negative controls.
  Raw native verified LLVM tests exercise incorrect machine-boundary
  arguments through the generic compiled path, and reject conditional-only
  and zero-excluding return-range metadata. Such undefined source
  inputs are not used in source execution comparisons.
- **Validation:** **66,178 aggregate independent differential requests,
  zero mismatches** (9m55s). 920 new source interval-helper comparisons
  and 66 actual checked source/LLVM comparisons: 38 positive assume
  controls, 11 logical-shift controls and six fresh call-range controls,
  real post-O3 logical shift observed on the first positive program.
  All previous 79 actual scalar LLVM comparisons passed. **204 native Rust
  tests** with LLVM required, including machine-code raw ABI guards
  and metadata negative controls. All-target/all-feature build, fmt,
  Clippy -D warnings, ten prior native PATH-absent smoke scripts,
  three generated-table checks and precommit passed. Installed LLVM
  scalar CLI 26 exact independent native/source successes plus one
  contract, three unsupported, three resource and three library gates
  (rerun on final binary). Normal CLI 53 native/52 source (45 exact,
  one runtime class, five guard, two cache); check 43 file invocations
  (30 exact, three binder-only normalized, three assertion-message);
  contract 40/40, artifact 46/14. All zero mismatches under the
  respective stated comparison/gate contract. Frozen original LLVM
  e2e/refinement/decorator/contract tests 65 passed (six warnings),
  separately repeated source TDSyn imported-class identity test passed
  (one test, six warnings, 9.62s). Neither native executable directly
  links Python/Z3; selected LLVM uses system LLVM.
- **Prior CI:** Exact checkpoint 39 Rust 52478761505 and Docs
  52478761546 succeeded. Independent Python application 52478761522
  full-suite had 33 failures / 7,549 passed / 303 skipped (31 cvc5
  API errors, one sklearn removed classifier, one TDSyn synthesis
  search-budget exhaustion; separate frozen local TDSyn case passed,
  CI cause not independently established). Optional RL_MCTS had one
  cvc5 failure / 42 passed. No source production changes or merge.
  Next: actual managed CPU Array bridge and loop kernels, then remaining
  aggregate/vector/ADT/higher-order/NDArray, GPU, native providers,
  synthesis and LSP/product parity. Python remains authoritative.

### 41. Concrete CPU Array staging, real indexed access and reduction/count

- **Source boundary:** `aeon/llvm/cpu/executor.py` stages ctypes list
  buffers and only registers actual ManagedArray instances for
  write-back/identity. `aeon/llvm/pipeline.py` wraps ordinary lists only
  for CUDA. `_infer_result_size` uses the last original host integer or
  first list length for the ordinary pointer-copy result.
  `cpu/converter.py` returns the input buffer from indexed stores,
  allocates a distinct output for vector map, and emits sequential
  loops for reduce/count. An independent source executor witness
  verifies plain list [1,2,3] stays unchanged while returned
  [1,42,3] is a new object; actual ManagedArray is updated and returned
  by identity. The current native Array models a plain list, so
  ManagedArray parity is **not** claimed from the host Rc type.
- **Native boundary:** `llvm_cpu/arrays.rs` stages bounded aligned
  i32/f32 buffers and passes pointer/actual length in separate private
  fixed slots, retaining source currying arity. Internal IR descriptors
  carry real extents through selected calls and typed conditional
  joins; only real staged input pointers can yield copied host results.
  No unowned pointer is dereferenced. The raw entry call is now unsafe
  internally with explicit buffer validity requirements; only the
  checked typed bridge supplies those pointers. Distinct empty inputs
  have real separate backing addresses. Ordinary list copy/prefix
  semantics and independent host storage are preserved, with explicit
  native IndexError for oversized/negative historical result extents.
- **Actual machine code:** exact linked native operation bodies and
  lambda identities (not arbitrary suffix matching) identify indexed
  get/set and monomorphic selected reduce/count kernels. Bounds and
  first-failure checks dominate every memory operation. The native
  `Array.get` static-evidence erasure is witnessed separately because
  the frozen checked source fails LLVM generation at Array_get.
  Source widened integer store generation can also fail; native casts
  at the machine store ABI, so these failures are not counted as exact
  reference successes. No unproved memory refinement metadata.
  Reduce Int/Float and count Int use real machine-code loop PHIs,
  callback signatures, shared fuel/depth/error state and actual loads.
  Callback failures stop the loop; empty reduction retains the initial
  value, empty count returns zero; raw native tests guard negative and
  oversized counts and indices without executing unsafe source cases.
  ArrayKernels requires the native NumPy provider identity when linked;
  its NumPy operations/conversions remain explicitly unsupported.
- **Remaining:** source map allocates distinct output, so the next
  slice needs actual bounded native allocation and verified result
  extents, then map/zip/filter (including source filter's separate
  selected count and ownership), ManagedArray/ReadOnlyBuffer/NDArray,
  general aggregates, higher-order calls, GPU and other providers.
  No production Python changes, automatic merge or default switch.
- **Validation:** **66,212 aggregate independent differential requests,
  zero mismatches** on the final widened-index guarded executable,
  including 34 new actual source/native LLVM Array requests. Separate
  PATH-absent smoke repeats the 34 and explicitly witnesses native
  evidence-erased get against a known source generation failure and
  source ordinary-list versus ManagedArray storage identity, outside
  the exact differential denominator. **207 Rust tests** with LLVM
  required, including real JIT bounds, widened i64 index that must not
  be truncated back into bounds, invalid inferred extent, callback
  failure, copy/identity and exact linked intrinsic identity.
  Frozen source LLVM end-to-end, refinements, decorators, Array/DataFrame
  integration and borrowing: 106 passed, six warnings. Installed LLVM
  CLI 29 exact native/source successes plus one contract and three
  resource, three unsupported and three library gates. Normal CLI
  53/52, check 43 invocations, contract 40/40, artifact 46/14; zero
  mismatches within stated contracts. All-target/all-feature build,
  fmt, Clippy -D warnings, prior native PATH-absent smoke suite, three
  generator checks and precommit passed. Native Z3 5.4.1.0; actual
  selected LLVM 19.1.7 versus reference LLVM 22.1.0. No direct Python
  or Z3 shared-library link in either native executable.
- **Prior exact CI:** checkpoint 40 Rust 52485915384 and Docs
  52485915312 completed successfully. Independent Python application
  52485915366 full-suite: 32 failed / 7,550 passed / 303 skipped
  (31 cvc5 API incompatibilities, one removed sklearn classifier);
  optional RL_MCTS one cvc5 failure / 42 passed. No source production
  changes; #746 is a separate task.

## 42. CPU LLVM fresh allocating map and zip

- **Native machine code:** exact linked monomorphic Int/Float map
  and Int zipWith callbacks, LLVM loops with real loads, calls and
  stores, new output each time. The ordinary source list is unchanged.
  Nested selected calls and map-to-reduce compose; signed overflow
  and f32 follow the actual machine behavior.
- **Storage seam:** bounded invocation-owned u32 arena, initialized
  and aligned; six-slot shared state carries base/capacity/used as
  well as existing error/fuel/depth. Each independent allocation
  reserves a length header and at least one cell. Actual widened
  count checked against every input, real available capacity checked
  before pointer arithmetic. Callback failure stops writes. Explicit
  resource error if the arena fills; no raw host dereferences of
  returned machine addresses. The result descriptor and used extent
  allow checking exact owned allocation starts and lengths, then
  copying through safe slices with the legacy inferred result size.
- **Characterization:** actual source CPU map/zip return fresh
  ordinary lists, both original inputs unchanged. Separately,
  direct selected filter compacts and returns the original owner
  with dynamic length, not a fresh map or legacy length. The
  source CPU generator has a special `__filter` wrapper only
  for a selected top-level filter with direct vector/size args
  or literal count; nested expressions use different allocation.
- **Remaining:** direct and nested filter, distinct managed/read-only
  and NDArray storage, broader element types, LLVM aggregates and
  general higher-order lowering, GPU, native providers, synthesis,
  LSP/full CLI/package parity. Python remains authoritative.
- **Validation:** **66,231 aggregate independent requests, zero
  mismatches**; 53 actual checked Array LLVM requests (19 new),
  repeated with Python absent from PATH; separate source identity
  witnesses outside the denominator. **209 Rust tests** required
  real LLVM, including bounded arena exhaustion, unknown/interior
  pointer rejection, first callback error, exact header extent,
  distinct empty allocations and composition. Focused source
  LLVM/refinements/decorators/Array borrowing and DataFrame integration
  106 passed, six warnings. Installed LLVM CLI 31 exact successes,
  one contract, three resource, three unsupported, three library
  guards. Normal CLI 53/52, check 43, contract 40/40, artifacts 46/14;
  zero mismatches under stated contracts. All-target/all-feature
  build, fmt, Clippy -D warnings, twelve previous PATH-absent
  smoke suites, three generators and precommit passed. Actual
  LLVM 19.1.7 versus reference LLVM 22.1.0; native Z3 5.4.1.0.
- **Prior exact CI:** checkpoint 41 Rust 52495889142 and Docs
  52495888858 succeeded. Independent Python application full suite
  52495888874 job 162405329924: 32 failed / 7,551 passed / 302
  skipped (31 cvc5 API incompatibilities, one removed sklearn
  classifier); optional RL_MCTS job 162405329850 one cvc5 failure /
  42 passed. No source production changes; #746 remains separate.

## 43. CPU LLVM Filter ownership and direct host branch plan

- **Native machine code:** exact linked monomorphic Int/Float filter,
  static selected Bool callback, stable-order read and conditional
  write, selected index no greater than the original read index.
  Count guarded before GEP, and prior failure and callback error stop
  before writes. The owning direct wrapper is distinct from the normal
  allocating function; the latter is used for internal selected calls.
- **Host/source seam:** direct vector parameter + direct count
  parameter/literal selects the special entry. Check original host
  count before machine narrowing (reject bool, negative, oversized,
  huge) with source ValueError category. Validate selected pointer
  and selected count against the requested prefix, not merely
  backing capacity. Copy staged selected prefix back into exact
  original ordinary Array and return the same owner, only on success.
  Normal nested allocation uses separate capacity/logical-length
  headers, initialized selected prefix and fresh result; a legacy
  inferred extent beyond that logical prefix fails rather than
  replicating source undefined reads.
- **Source ArrayPlan:** genuine source branch control was observed,
  not a fallback. Added a narrow host dispatch for a Bool parameter
  selecting direct filter or unchanged Array parameter. The untouched
  arm is returned unchanged with zero machine calls, and an inactive
  filter count is not validated. The selected arm uses an owning
  native machine entry and true selected count, unrelated last Int
  notwithstanding. Internal machine calls still use their normal
  compiled conditional. General normalization/inlining/fusion and
  collective stage/NDArray plan orchestration are separate.
- **Remaining:** distinct ManagedArray, ReadOnlyBuffer/BorrowedBuffer,
  NDArray and storage providers/ownership transfer; broader
  LLVM element/aggregate/ADT/higher-order lowering and general array
  plans, GPU, broader native providers, native synthesis, full public
  CLI/LSP/packaging. Python remains authoritative.
- **Validation:** **66,247 aggregate independent requests, zero
  mismatches**; 69 checked Array comparisons including 67 actual
  machine and two host-only branch controls (16 new: 14 actual
  machine, two host-only). Repeated PATH-absent Array smoke, separate
  source direct filter and conditional raw prefix/identity witnesses.
  **211 Rust tests** required actual LLVM; real JIT and host control
  tests cover retained identity, original requested prefix, negative/
  bool/oversized/wide counts, callback failure, exact output pointer/
  count confirmation, separate capacity/logical length and untouched
  host branch (no engine call). Focused source LLVM, refinements,
  decorators, Array borrowing and DataFrame integration 106 passed,
  six warnings. Installed LLVM CLI 32 exact successes, one contract,
  three resource, three unsupported, three library guards. Normal
  CLI 53/52, check 43, contract 40/40, artifacts 46/14;
  zero mismatches under stated contracts. All-target/all-feature
  build, fmt, Clippy -D warnings, twelve prior native PATH-absent
  smoke suites, three generators and precommit passed. Actual
  LLVM 19.1.7 versus reference 22.1.0; native Z3 5.4.1.0.
- **Prior exact CI:** checkpoint 42 Rust 52504855305 and Docs
  52504855239 succeeded. Independent Python application full suite
  52504855258 job 162435743196: 32 failed/7,550 passed/303 skipped
  (31 cvc5 API incompatibilities, one removed sklearn classifier);
  optional RL_MCTS job 162435743205 one cvc5 failure/42 passed.
  No source production changes; #746 remains separate.

## 44. Native NDArray host storage and scoped iteration

- **Native storage:** distinguish ordinary Array from a consuming
  NDArray handle over the same list. Validate ranks 1–3, dimensions,
  product, suffix strides (including zero axes), index and ownership
  before access. Reshape transfers shared storage without copying;
  Array bridge returns exact original owner. Invalid reshape retains
  ownership. Runtime take matches original get semantics; set/fill
  mutate underlying list, track versions, preserve equal elements and
  positive-zero marker. Native allocation budget is explicit.
- **Host operations:** exact NDArray.ae constructors, conversions,
  dimension/count/get/take/set/fill/discard, map/filter/reduce/scans/
  zipWith/map_rows, plus alternating two-buffer iterate and exact
  ReadOnly.read. Curried native callbacks run without Python.
  Iteration validates shape and destination storage identity, expires
  the view even on error (including retained closure read/truth tests) and discards unused ownership. map_rows
  commits earlier rows before a later callback failure; elementwise
  operations publish after successful callbacks. Native guards reject
  forged cyclic insertions. Arbitrary host Python and generic raw
  alias side effects are not being added.
- **Remaining:** ManagedArray and persistent ReadOnlyBuffer/snapshot,
  reduce_axis (source returns ManagedArray), host-device storage
  coherency, native CPU NDArray descriptors and real machine
  execution, full collective normalization/plan and GPU, broader
  providers, synthesis, LSP and packaging. No device or LLVM NDArray
  parity claimed. Python remains authoritative.
- **Validation:** **66,396 aggregate independent requests, zero
  mismatches**; 149 exact independent direct core comparisons,
  zero mismatches; PATH-absent smoke with source identity/version/
  zero-stride/borrow-expiry witnesses outside denominator. 215 Rust
  tests with real LLVM required, 27 focused source tests passed (six
  warnings), three real checked-source CLI NDArray programs (6,
  117 and 6 exact output respectively). Normal CLI 56 invocations
  (48 exact, one error class, five guard, two cache); LLVM CLI 32
  exact, one contract, three each unsupported/resource/library
  guards; check 43 invocations (30 exact, three binder and three
  assertion-message); artifact 46/14; runtime contract 40/40.
  All-target/all-feature build, fmt, Clippy -D warnings, 13 prior
  PATH-absent smoke suites, three generator checks and precommit
  passed. Actual LLVM 19.1.7 vs source 22.1.0; native Z3 5.4.1.0.
- **Prior exact CI:** checkpoint 43 Rust 52515644839 and Docs
  52515644810 passed. Python application 52515644854 full-suite job
  162472069196: 32 failed / 7,551 passed / 302 skipped, with 31
  established cvc5 API incompatibilities and one sklearn-removed classifier; optional RL_MCTS 162472069152
  one cvc5 failure / 42 passed. No source production changes.

## 45. ManagedArray, persistent snapshot, axis fold and managed CPU stage

- **Storage seam:** managed list cells hold shared metadata separately
  from any owning NDArray, so the source self-reference is not an Rc
  cycle. Multiple NDArray wrappers over one managed host share metadata
  identity; reshape/to_array retain exact owner. Managed list mutations
  and equal storage writes have distinct source version rules, including
  invalid managed assignment. Bundled list operations preserve managed
  or plain result subtype as source. No generic Python list API.
- **Host operations:** reduce_axis retains rank and returns a fresh
  managed list; row-major left-fold and zero-axis cases independently
  tested. Managed map_rows uses managed row slices and source version
  increments. Persistent snapshot consumes NDArray, shares storage with
  original host alias, does not expire. Read-only indexing/list equality
  and errors (including nested sequence comparison) propagate natively.
- **Real CPU Array bridge:** managed argument staging writes back all
  managed buffers after successful execution, including a scalar/fresh
  result. Matching managed result pointer preserves original identity
  before ordinary extent inference. Direct selected managed filter
  writes full staged buffer then truncates to validated prefix, retaining
  separate version increment. Read-only views stage a plain copy with no
  managed registration; owned filters reject views. Unsafe raw pointer
  behavior remains explicitly guarded. Actual checked-source ordinary
  NDArray axis reduction supplies managed input to real Int/Float Array
  LLVM machine calls; no native NDArray LLVM descriptor or GPU claim.
- **Validation:** **66,590 aggregate independent requests, zero
  mismatches**; 183 new direct host comparisons (332 total NDArray
  host requests); 11 actual checked-source machine comparisons (80
  total Array cases: 78 real machine, two host-only branch controls). Separate reference and native witnesses include managed
  storage metadata sharing, rank/shape, raw invalid mutation, alias and
  snapshot identity, callback order, scalar write-back, selected filter
  version and unmanaged snapshot staging. 218 Rust tests with LLVM
  required; 42 focused source tests passed (six warnings). Interpreted
  original array_pipeline (decorators removed as in source test) prints
  15426 natively and in Python. Normal CLI 57 invocations (49 exact,
  one error class, five guards, two cache); LLVM CLI 32 exact successes,
  one contract, three each unsupported/resource/library guard; check
  43 invocations (30 exact, three normalized binder, three assertion
  message); artifact 46/14, contracts 40/40. All-target/all-feature build,
  fmt, Clippy -D warnings, 13 prior PATH-absent smoke suites, three
  generator checks and precommit pass. Actual LLVM 19.1.7 vs source
  22.1.0; native Z3 5.4.1.0.
- **Prior exact CI:** checkpoint 44 Rust 52525663640 and Docs
  52525663658 passed. Python application 52525663588 full-suite job
  162506014674: 32 failed/7,551 passed/302 skipped (31 known cvc5 API
  incompatibilities, one sklearn-removed classifier); optional RL_MCTS
  162506014891 one cvc5 failure/42 passed. No source production changes.
- **Remaining:** actual CPU NDArray descriptors and machine operations,
  general collective normalization/fusion/plan, host-device storage
  coherency and GPU, broader providers, native synthesis and full
  public CLI/LSP/packaging. Python remains authoritative.

### Checkpoint 46: real CPU NDArray descriptors and scalar operations

- **Source seam:** `aeon/llvm/ndarray.py`, `cpu/executor.py`,
  `aeon/libraries/NDArray.ae`, `aeon/bindings/ndarray.py`.
  `llvm_cpu/ndarrays.rs` stages rank 1–3 concrete arrays (Int, Float,
  Long, Double and Bool), using the 80-byte C descriptor with padded
  shape/strides and actual length. Typed trampolines accept and return
  only descriptor addresses known to the staging owner.
- **Machine lowering:** exact linked native bodies for get/take/set,
  count, dimension, fill and reshape emit real LLVM. Bounds and shared
  failure guards dominate all descriptor-dependent loads and element
  stores; reshape checks every unsigned overflow and total size before
  mutating metadata. No interpreter fallback or fabricated success.
- **Ownership:** all descriptor data validly published in argument
  order; same-shape result preserves the original owner. Changed shape
  transfers that owner's storage. A scalar result after reshape keeps
  the original host shape. Existing plain/managed version/equality
  rules remain in force. Raw invalid shape/count or result pointer
  is rejected. First-failure guard suppresses later operations on
  invalid inputs; raw unchecked partial side effects beyond the
  characterized source argument-order witness are not guaranteed.
- **Tests:** source raw CPU tests exercise bounds, reshape, descriptor
  layout, staged identity and scalar-width fills. Rust real-machine
  tests reproduce these, including ordered partial write-back and
  scalar shape preservation. Checked surface witnesses exercise actual
  CPU calls including Copy get evidence, identity, rank/shape,
  zero dimensions, reshape plus fill and Int/Float/Bool. Long and
  Double are tested at raw machine seam only. Installed CPU versions
  of the original zero_matrix_2d and zero_volume_3d programs exercise
  the bundled library.
- **Prior exact CI:** checkpoint 45 Rust 52536044463 and Docs
  52536044347 passed. Python application 52536044354 full-suite job
  162541501255: 32 failed/7,551 passed/302 skipped (31 pre-existing cvc5
  API errors, one sklearn-removed classifier); optional RL_MCTS
  162541501538 one cvc5 failure/42 passed. No source production changes.
- **Remaining:** Unit/discard and runtime rank witnesses where
  applicable, callback/row subdescriptor lowering, NDArray
  collectives, general ArrayPlan normalization/fusion and execution,
  host-device storage coherence and GPU, broader native providers,
  native synthesis, public CLI/LSP/packaging. Python remains
  authoritative; no merge or cutover.

Validation: **41 additional actual checked-source CPU descriptor
comparisons, zero mismatches**; 223 Rust tests with LLVM required;
27 focused Python CPU/descriptor tests passed (four warnings).
Raw reference and native witnesses are separate from that denominator.
LLVM 19.1.7 vs reference 22.1.0. All-target/all-feature build, formatting,
Clippy -D warnings passed. Installed CPU CLI previous 32 exact
comparisons and contract/resource/library/unsupported controls passed;
two new exact original example outputs (matrix 0, volume 0.0).

Final aggregate: **66,631 independent comparisons, zero mismatches**
(66,590 prior corpus re-run plus the new 41 actual machine comparisons).
Final installed CLI 34 exact native-only successes; 34 independently
compared across the prior CLI and two new CPU examples. Contract and
three each of unsupported/resource/library controls passed. Six
relevant previous PATH-absent smoke suites and three generator checks
passed; precommit passed. CI includes new NDArray smoke and corpus.

### Checkpoint 47: real CPU private NDArray row callbacks

- **Source seam:** `aeon/llvm/cpu/lowerer.py` and
  `aeon/llvm/ndarray.py` lower `map_rows` using an inline two-argument
  callback over an indexed private rank-one descriptor. Native lookup
  requires the exact linked `arr.map_rows(f)` body and binder
  identities, with optional erased static Copy evidence.
- **Machine lowering:** a per-call-site fixed-size descriptor allocated
  in the function entry is initialized each iteration from the actual
  matrix data pointer, offset and width. Its index is Int, rank one,
  and contiguous unit stride. Inline callback lexical scope preserves
  scalar captures and excludes outer owned NDArrays. The callback
  result must be the identical local descriptor with the original
  data pointer, offset, width, rank and stride; never dereference an
  unknown result address. Return the original matrix descriptor.
  Fuel is charged per row, including empty-width matrices, to bound
  zero-storage work. Nested map_rows and reshape preserve the parent
  offset, including fill which now indexes relative to it.
- **Failure:** bounds errors propagate from the private row to the
  parent descriptor with the shared first-error state; invalid
  returned metadata rejects the result. Resource exhaustion is
  explicit, and the same staged host writeback checks apply. No
  unverified partial effects after a failed raw callback are promised.
- **Tests:** actual source CPU focused row tests encompass disjoint
  updates, zero axes, scalar capture, float/double/bool widths, bad
  column and rejection of owned captures. Native raw tests mirror
  these and verify original owner identity, all five scalar widths,
  nested private subdescriptors with nonzero parent offset and explicit
  fuel exhaustion. Separate actual source nested-row witness confirms
  the nested shape/offset behavior. Fourteen new checked surface
  witnesses exercise scalar capture, conditional callback CFGs, zero
  axes, shapes spanning the source CUDA block boundary (CPU execution
  only), Float/Bool and disjoint indexed updates. No CUDA execution
  is claimed. Installed CLI also exercises the row callback path.
- **Prior exact CI:** checkpoint 46 Rust 52545419001 and Docs
  52545418971 passed. Python application 52545419031 full-suite job
  162573750680: 32 failed/7,551 passed/302 skipped (31 pre-existing cvc5
  API errors, one sklearn-removed classifier); optional RL_MCTS
  162573751145 one cvc5 failure/42 passed. No source production changes.
- **Remaining:** Unit/discard and runtime rank witnesses;
  NDArray scalar reduction and filter, general collective ArrayPlan
  normalization/fusion and execution, host-device coherence and GPU,
  broader providers, native synthesis, full public CLI/LSP/packaging.
  Python remains authoritative; no merge or cutover.

Validation: **66,645 independent requests, zero mismatches** (66,631
prior corpus re-run + 14 new checked-source actual machine row
comparisons). The NDArray PATH-absent smoke covers 55 exact actual
machine comparisons, including the 14 new row cases, plus independent
raw nested row/descriptor witnesses. 227 Rust tests passed with LLVM
required; 12 focused Python CPU row tests passed (four warnings).
Installed CLI 35 exact comparisons and 35 native-only successes, one
contract and three each unsupported/resource/library guard controls.
All-target/all-feature build, formatting, Clippy -D warnings, three
generator checks and precommit pass. Actual LLVM 19.1.7 vs source 22.1.0.
No Python runtime dependency in the native executable.

### Checkpoint 48: CPU NDArray sequential reduction and stable filter

- **Source seam:** `aeon/llvm/cpu/lowerer.py`, `cpu/converter.py`,
  `llvm/filter.py`, `cpu/executor.py` and
  `aeon/bindings/ndarray.py finish_filter`. Match the exact linked
  native bodies `arr.reduce(f, z)` and `arr.filter(f)` with optional
  erased Copy evidence, rather than recognizing arbitrary function
  names or evaluating native Python.
- **Machine lowering:** real row-major sequential fold of a fixed
  validated descriptor extent, evaluating the initial value first as
  the CPU converter does, retaining the nonidentity seed exactly
  once. Empty input returns that seed. Filter compacts the same
  element buffer stably, selected index never exceeds the examined
  input index. Both use the descriptor's base offset, concrete
  scalar-width loads/stores and inline lexical callbacks or selected
  compiled functions with the exact scalar signature. A guarded latch
  independent of callback control flow checks shared failure state;
  explicit per-element fuel bounds execution. Nested reduction inside
  map_rows respects the private subdescriptor's offset.
- **Host filter launch:** structural selection of direct input
  parameter, actual original extent and separate selected compiled
  entry. A dedicated trampoline count slot reports the selected
  prefix without changing the full input descriptor. Check exact
  registered descriptor and element type and bounded count before
  publication; normal ordered descriptor writeback precedes logical
  trim. The original owner and backing storage are retained,
  shape/strides become rank1 (count)/(1), and storage version
  increments for the final trim, even on all-keep or empty input.
  Raw ordinary inner filter matches descriptor compaction, but
  smaller descriptor counts cannot cross the full-storage host
  validator. General nested ArrayPlan extraction is still absent.
- **Provider:** narrowly support the actual bundled
  reductions/filter examples' exact
  `NDArray(list(range(n)), (n,))` native constructor. This checks
  dimensions and explicit allocation limits before constructing
  original plain storage, preserving normal and characterized
  error cases; no arbitrary Python import or runtime is involved.
- **Tests:** source CPU reduction/filter tests run with CPU fixture
  only; actual checked surface programs separately exercise rank
  1–3, zero axes, non-associative source CPU left fold, capture,
  named callbacks and stable nonuniform compaction, row subview
  reduction, and two separately compiled filter/reduce invocations.
  Real machine raw tests include every scalar width, exact owner
  and managed version behavior, and guard against foreign returned
  descriptor or excessive count. Separate source raw witness confirms
  same owner, managed host and version. Seven original runtime
  requests characterize range constructor values and invalid
  dimensions/types. Two original source examples with @llvm replacing
  @gpu run through the installed CPU CLI. No CUDA execution claimed.
- **Prior exact CI:** checkpoint 47 Rust 52556913513 and Docs
  52556913517 passed. Python application 52556913544 full-suite job
  162613683964: 32 failed/7,550 passed/303 skipped (31 pre-existing
  cvc5 API incompatibilities, one sklearn-removed classifier);
  optional RL_MCTS 162613683881 one cvc5 failure/42 passed. No source
  production changes.
- **Remaining:** Unit/discard, runtime ghost rank/extent operations;
  collective ArrayPlan (map, zipWith, scan, reduce_axis),
  normalization/fusion, host-device coherence and GPU, broader
  providers, native synthesis, full public CLI/LSP/packaging. Python
  remains authoritative; no merge or cutover.

Final validation: **66,686 independent requests, zero mismatches**
(66,645 previous complete corpus plus 34 new checked-source actual
CPU and seven range-constructor runtime requests). A first expanded
256-request transport batch exceeded its 180-second ceiling; all
89 individual NDArray checked-machine comparisons passed and the
entire unchanged corpus was then re-run using batches of 64 with
the same transport ceiling, not weakened per-case expectations.
232 Rust tests passed with LLVM required; 66 focused Python CPU
tests passed (four warnings). The PATH-absent 89-case NDArray
smoke also included separate raw reference filter identity/version
and nested offset witnesses. Installed CLI 37 exact independent
comparisons and 37 native-only successes (including both original
CPU reduction/filter examples), contract1, unsupported3, resource3,
library3. All-target/all-feature build, fmt, Clippy -D warnings,
three generator checks and precommit pass. LLVM 19.1.7 vs source
22.1.0; no linked Python runtime.

### Checkpoint 49: direct CPU destination-buffer map and zipWith plans

- **Source seam:** `aeon/llvm/array_plan.py` extracts a single
  collective stage even for direct map and zipWith. Match only exact
  linked native `arr.map(f)` / `arr.zipWith(other, f)` bodies, with their
  optional static Copy evidence. Require source/other parameters of
  concrete rank and an inline scalar callback or exactly selected
  scalar helper. Capture only scalar lexical variables used by the
  callback, in first occurrence order; reject owned captures.
- **Distinct stage ABI:** the public selected target keeps its checked
  original argument signature. The actual LLVM stage receives source,
  optional other, used scalar captures, and a separate destination
  descriptor. The source and other are ordered by the operation, not
  public parameter order. Ordinary selected machine calls to planned
  targets are rejected until general normalization/inlining exists.
- **Machine execution:** verify matching ranks and shapes before any
  element access and use validated destination count and relative
  descriptor offsets. Stage each input with its actual element
  representation, invoke a concrete scalar callback, and store the
  result using the declared output representation including i8 Bool.
  The guarded write latch is independent of callback CFG; a shared
  first error prevents later stores, and fuel bounds per-element work.
  All computation occurs in actual LLVM CPU code.
- **Host ownership:** verify zip shape equality before launch. The
  same-type destination is the exact original first source owner;
  a changed output element type receives a fresh managed zero-filled
  NDArray of the same shape. Check the allocation bound first. CPU
  staging allocates separate aligned input/output buffers even for the
  same logical owner, as in the reference. Require the exact returned
  destination address and element type before writeback. Write back
  in stage argument order with destination last and preserve logical
  owner, storage, shape, and managed version semantics. No publication
  of partially computed output after a failed raw callback is claimed.
- **Tests:** checked surface map/zip cases use concrete rank/shape
  information and test ranks 1–3, zero axes, capture and branch
  control flow, Bool and Float, changed output type and named helpers.
  Raw native tests additionally cover all five widths, mixed-element
  zip, original/fresh owner identity, managed version increments,
  reversed public argument order and mismatched shapes before any
  engine launch; ordinary machine calls to planned functions fail.
  Independent reference CPU stage witnesses verify actual plan
  count, identity, shapes, version and changed element type. Keep
  source operator precedence as observed: write `(x+bias)-y` when
  that is the intended association; do not silently fix the parser.
- **Remaining:** direct scan/exclusive scan and axis reduction,
  nested collective normalization, fusion and general branch/stage
  scheduling, Unit/discard, runtime ghost rank/extent operations,
  host-device coherence/GPU, broader providers, native synthesis,
  full public CLI/LSP/packaging. Python remains authoritative.
  No merge or cutover.

Prior exact CI: checkpoint 48 Docs 52572283407 passed. Rust job
162667229969 (run 52572283399) completed build, tests, Clippy, all
standalone smoke steps and installed CLI checks; the remaining
full differential step was cancelled at the job's 30-minute limit
(17:13:41–17:43:55 UTC, differential step started 17:36:08).
Extend only the migration job's overall budget to 60 minutes,
leaving the full corpus, case expectations, transport batch size
and per-request timeout unchanged.
Python application run 52572283536 full-suite job 162667232592:
32 failed, 7,550 passed, 303 skipped (31 pre-existing cvc5 API
incompatibilities, one sklearn-removed classifier). Optional RL_MCTS
job 162667232678 reports one cvc5 failure and 42 passed.
No production Python files changed.

Final validation: **66,704 independent requests, zero mismatches**
(66,686 prior corpus plus 18 new actual checked-source machine
comparisons). The PATH-absent 107-case NDArray smoke passed
including its independent raw destination-plan witness. An initial
smoke run's raw witness import of the non-installed repository tests
package was corrected to exercise the reference planner/CPU engine
directly; the entire smoke was re-run and passed. 236 Rust tests
passed with LLVM required; 43 focused original Python CPU pipeline
tests passed (54 deselected, six warnings), including original
reference operations not yet ported. Installed CLI 39 exact
comparisons and 39 native-only successes, one contract, three each
unsupported/resource/library guard controls. All-target/all-feature
build, formatting, Clippy -D warnings, three generator checks and
precommit passed. Actual LLVM 19.1.7 vs source 22.1.0; no linked
Python runtime.

### Checkpoint 50: direct native CPU prefix scans and axis reduction

- **Source seam:** `aeon/llvm/array_plan.py`,
  `aeon/llvm/cpu/lowerer.py`, `aeon/llvm/array_kernels.py` and
  `aeon/bindings/ndarray.py dimension`. Match exact linked
  `arr.scan(f, z)`, `arr.scan(f, z, exclusive=True)` and
  `arr.reduce_axis(axis, f, z)` bodies, with optional erased Copy
  evidence. Direct leaf literal or parameter seeds and axes are
  supported; a computed scalar operand in the source is a distinct
  stage, and remains explicitly unsupported here rather than
  reporting an incorrect fused invocation count.
- **Plan ABI:** extend the original separate public/stage
  signature with a concrete scan/axis plan kind. Stage arguments
  follow operation order: source, optional axis parameter, lexical
  scalar captures, seed if a parameter, then distinct destination.
  A captured scalar already in the stage is not duplicated. Named
  callbacks must match both concrete input elements and result.
- **Machine scan:** evaluate/cast the seed once and use a left
  fold over row-major source elements, including non-associative
  source CPU behavior. Inclusive writes the newly combined result;
  exclusive writes the preceding accumulator. Keep machine width
  throughout, including Float and Double bit representations.
  Empty input returns the identical empty owner without loop work.
- **Machine axis:** validate actual descriptor rank and destination
  shape (only the selected extent is one) before loading elements.
  With source axis length and stride, the row-major starting index
  is `(i/stride)*length*stride+i%stride`, then `j*stride` plus the
  source descriptor's base offset. Reset the accumulator to the
  initial seed for each output. A zero-length reduced axis emits
  the seed for each survivor; if any nonreduced axis is empty there
  are no outputs or divisions. Guard the positive suffix stride
  before division and check shared first-error state before each
  inner callback write or later element load. Bound both the outer
  output and inner reduction iterations with shared fuel.
- **Host ownership:** a scan reuses the exact source owner. Axis
  reduction validates the original host Int before narrowing,
  allocation or launch; negative, out-of-range, very wide, Bool
  and non-Int axes return IndexError like the reference. Allocate a
  fresh managed destination with selected extent one, even when
  that extent was already one. Check allocation bound before
  preparing buffers: an empty source does not imply a small output.
  Use separate CPU staging, exact destination pointer/type and
  source-before-destination writeback as in checkpoint 49.
- **Tests:** source checked rank 1–3, zero axes, both scan variants,
  changing values, nonidentity seed, noncommutative order, variable
  and literal axis/seed, scalar capture, conditional and selected
  named callbacks, Int, Float and Bool. Raw tests additionally
  exercise all five widths, nonzero signed seed bit patterns,
  original/fresh owner, managed version changes, invalid host
  axes before launch, empty-source huge-destination resource guard,
  and explicit non-leaf seed rejection. Independent reference
  witnesses execute real CPU plan stages. No GPU execution claimed.
- **Remaining:** general collective normalization/inlining/fusion,
  multi-stage and branch scheduling, Unit/discard, runtime ghost
  rank/extent operations, host-device coherence/GPU, more providers,
  native synthesis and full public CLI/LSP/packaging. Python remains
  authoritative; no merge or cutover.

Prior exact CI: checkpoint 49 Rust 52581045493 and Docs 52581045506
passed, including the complete expanded differential job within the
60-minute overall budget. Python application 52581045514 full-suite
job 162697741485: 32 failed/7,550 passed/303 skipped (31 pre-existing
cvc5 API incompatibilities, one sklearn-removed classifier);
optional RL_MCTS 162697741491 one cvc5 failure/42 passed.
No production Python changes.

Final validation: **66,735 independent requests, zero mismatches**
(66,704 prior full corpus plus 31 actual checked-source machine
comparisons). The PATH-absent 138-case NDArray machine smoke
passed with independent raw source prefix/axis owner/version and
invalid-axis witnesses. 240 Rust tests passed with LLVM required;
43 focused original Python CPU pipeline tests (54 deselected, six
warnings). Installed CLI 42 exact independent comparisons and 42
native-only successes; one contract, three each unsupported,
resource and library guard controls. All-target/all-feature build,
fmt, Clippy -D warnings, three generator checks and precommit
passed. Actual LLVM 19.1.7 vs source 22.1.0; no linked Python
runtime. No CUDA execution claimed.

### Checkpoint 51: fuse map chains and map after zipWith

- **Plan selection:** factor exact linked application extraction
  into a bounded reusable helper. Recognize a chain composed only
  of inline map callbacks following an inline map or zipWith.
  Consume linear NDArray lets in reverse lexical order along the
  single array operand. Do not duplicate or substitute arbitrary
  ASTs across binders. Any unconsumed alias, capture of an eliminated
  owner, distinct unsupported operation or named/unknown callback
  in a fused chain is rejected instead of masquerading as one
  machine launch.
- **Machine:** retain the existing public/stage ABI split, with
  array operands first and actual used scalar captures afterward.
  Inline each callback with its own exact Name identities. Match
  the source lowerer's inferred intermediate callback return
  scalar type and cast at every eliminated boundary (not to the
  final output type); preserve machine-width Int wrap and Float
  precision. Guard shared error status between callbacks and
  before the final destination store. Existing descriptor checks,
  fuel, ownership and staging ordering remain in force. Fusing
  a type-changing intermediate back to the original element type
  can reuse the original owner because there is no intermediate
  allocation. Unchanged final shape and element type determine
  actual reuse. Do not allocate a disposable intermediate NDArray.
- **Characterization:** 21 new actual checked-source cases include
  direct nested maps, a three-operation linear-let zip/map/map
  chain, mixed Int/Bool zip, rank 1–3 and empty extents, Bool
  intermediate returning Int or Bool, signed overflow at the
  intermediate Int boundary, Float rounding at 2^24, branch and
  scalar-let callbacks. The independent Python oracle counts
  real CPU executor invocations (one per fused entry); the
  native probe counts actual engine calls. Distinct raw owner
  and managed-version witnesses use the actual reference planner
  and CPU execution engine and native Rust tests. Installed CLI
  adds wrapping and Float-rounding cases with native PATH absent.
- **Not yet ported:** arbitrary function bindings, selected
  collective helper inlining, non-fused multi-stage schedules,
  branch scheduling and computed scalar inputs, broader product
  parity. No GPU execution, no change to the Python reference or
  default compiler.

Prior exact CI: checkpoint 50 Rust 52592183515 and Docs
52592183541 completed successfully. Python application
52592183545 full-suite job 162736252789: 32 failed/7,551 passed/
302 skipped (31 pre-existing cvc5 API incompatibilities, one
scikit-learn removed classifier); optional RL_MCTS job
162736252559 one cvc5 failure/42 passed. No source production
code changed in this slice.

Final validation: **66,756 independent requests, zero mismatches**
(66,735 prior full corpus plus 21 actual checked-source fused CPU
cases). All 159 PATH-absent checked NDArray machine comparisons
passed, with separate real reference planner/engine fusion
owner, call-count, managed-version and scalar-rounding witnesses.
242 Rust tests with LLVM required; 43 focused original Python
CPU pipeline tests (54 deselected, six warnings). Installed CLI
44 exact source comparisons and 44 native-only successes, one
contract, three each unsupported/resource/library guard controls.
All-target/all-feature build, fmt, Clippy -D warnings, three
generator checks and precommit pass. Actual LLVM 19.1.7 vs source
22.1.0; no linked Python or CUDA execution claim.

### Checkpoint 52: typed multi-stage host dispatch

- **Source seam:** aeon/llvm/array_plan.py collects runtime variables
  into stage signatures, invokes machine functions through the host,
  and keeps each actual result as the next input. Native
  llvm_cpu/schedule.rs provides a bounded equivalent for one dependency
  chain of map, zipWith, scan, scan_exclusive, reduce_axis and filter.
  Parse exact linked applications and optional erased Copy evidence.
  Determine intermediate type from concrete checked type arguments,
  validate source and second-operand rank/element, and set filter result
  rank one. Cover inline callbacks, lexical linear aliases and captures.
- **Dispatch:** preserve public signature and exact target name while
  replacing its machine entry with the first private stage and appending
  further entries. A typed definition per stage has only its actual
  runtime free-variable parameters; the host schedule stores parameter
  and previous-result slot indices. Exclude all private stage names
  from ordinary machine calls. Public lookup/arity and internal machine
  invocation are distinct, including unchanged ordinary targets at
  subsequent public indices. Limit 64 stages per schedule, 256 machine
  entries per module and bounded original expression traversal.
- **Ownership and errors:** reuse the existing PlanEntry and FilterEntry
  destination/compaction validators per step, preserving owner, shape,
  managed version, error and actual launch count. Scalar seed/axis
  expressions are themselves typed native machine stages, not computed
  by the host. A failed later stage must not launch after invalid host
  axis/shape; earlier completed writes remain published as in source.
  Stage functions discard eliminated local refinement facts.
- **Explicit partiality:** reject independent linear-let chains before
  choosing lexical execution order (source normalizes into dependency
  order), nested inline-map fusion within otherwise multiple stages,
  non-inline callbacks, arbitrary scalar/array expression scheduling,
  branch and scalar-result composition. Existing direct fused path
  remains unchanged. Broader normalization, helper/function binding
  inlining, reduction/Unit/discard, GPU, synthesis and public LSP/CLI
  product parity are not claimed. Python remains untouched.
- **Characterization:** 35 independent checked surface cases exercise
  two-/three-stage chains, empty rank 1–3 shapes, computed scalar seed
  and axis, map-to-Bool scan then map back to Int (fresh managed owner
  rather than the original), Float-width rounding, mixed zip, map/filter
  and filter/scan compaction, scan/axis. Source raw four-stage
  map/seed/scan/filter witness verifies actual launch count, owner and
  managed version; downstream invalid axis verifies partial publication
  and absence of a later launch. Native raw counterpart also tests
  ordinary/public indices and private index rejection. Tests reject
  unsupported internal fusion and independent-let ordering rather than
  fake extra launches. Installed CLI adds compaction and type-change
  examples.

Prior exact CI: checkpoint 51 Rust 52601591403 and Docs
52601591357 passed. Python application 52601591258 full-suite
job 162768605731: 33 failed/7,549 passed/303 skipped. 31
failures retain the pre-existing cvc5 API incompatibility, one
is the removed scikit-learn classifier, and one is
test_imported_class_identity_survives_linking exhausting its
TDSynSynthesizer budget. This last test passed in isolation locally
(1 passed, six warnings), which is evidence of a budget-dependent
failure, not proof of its cause. Optional RL_MCTS job 162768605748
one cvc5 failure/42 passed. The Python production implementation
remains untouched in this stage.

Final validation: **66,791 independent requests, zero mismatches**
(66,756 prior full corpus plus 35 actual checked-source multi-stage
CPU cases). All 194 PATH-absent checked NDArray machine comparisons
passed, with separate real reference planner/engine call-count,
owner/version, compaction and invalid-axis failure-order witnesses.
245 Rust tests with LLVM required; 43 focused original Python
CPU pipeline tests (54 deselected, six warnings). Installed CLI
46 exact source comparisons and 46 native-only successes, one
contract, three each unsupported/resource/library guard controls.
All-target/all-feature build, fmt, Clippy -D warnings, three
generator checks and precommit pass. Actual LLVM 19.1.7 vs source
22.1.0; no linked Python or CUDA execution claim.

## Checkpoint 53 — normalized dependency order and internal fused CPU stages

- **Source correspondence:** `aeon/llvm/array_plan.py` normalizes
  single-consumer NDArray aliases before lowering. Native
  `llvm_cpu/schedule.rs` now builds a bounded, typed dependency
  tree, consuming exact-name linear array aliases once, without
  launching their values eagerly. Operand order determines the
  actual stage order, including independent left/right dependencies.
  Checked operation/type applications are retained until stage lowering;
  stage boundaries do not retain refinement facts about eliminated locals.
  Unused/multiply consumed bindings, non-linear lets and array alias
  capture by scalar operands/callbacks are rejected rather than silently
  discarded or duplicated.
- **Internal fusion:** recursively construct one stage body for inline
  map-after-map or map-after-zip, scheduling any nonfused preceding
  dependencies first. The existing destination planner emits a single
  LLVM loop with intermediate callback width/rounding and error guards,
  and chooses owner reuse according to the final result's type/shape.
  No intermediate buffer or machine launch is invented. Existing direct
  wrappers and public entry signatures remain unchanged.
- **Characterization:** 24 additional independently checked surface
  programs compare real engine invocation counts, values and compilation
  status: nested and let-bound map chains before/after scan, rank 1–3
  including empty shapes, Bool/Int changes, Float intermediate rounding,
  Int wrap before a following callback, zipped map then filter, and
  independent reversed let chains. Rust and source raw witnesses check
  two launches for fused-map/scan, same owner and version +2, operand
  order for independent scans zipped into the second lexical input,
  publication of both scans before a failed zip shape validation,
  and invalid axis in the first dependency before the lexically prior
  map executes. Raw duplicate/unused aliases are rejected. Added
  installed native CLI controls for Float fusion and reordered lets.
- **Boundaries:** only supported straight-line collective operations with
  inline callbacks and checked concrete type applications are included.
  The broader source normalizer supports arbitrary function bindings,
  selected helper inlining, shared scalar lets, branch scheduling,
  additional collectives, scalar result and Unit/discard composition;
  these remain partial. GPU, synthesis and public LSP/CLI full parity
  remain unclaimed. The Python production implementation is untouched.

Prior exact CI: checkpoint 52 Rust run 52613630150 and Docs
52613630258 passed. Python application 52613630187 full-suite job
162809937716 recorded 32 failed/7,551 passed/302 skipped (31 pre-existing
cvc5 API incompatibilities, one removed scikit-learn classifier).
The checkpoint 51 isolated synthesis budget failure did not recur in
this full suite. Optional RL_MCTS job 162809937846: one cvc5 failure,
42 passed. Example shard 10 job 162809938744: 252 passed, the reference
checker on rubikscube.ae reached its existing 600-second limit (no
native Rust execution; cause not independently established).

Final validation: **66,815 independent requests, zero mismatches**
(66,791 prior full corpus plus 24 actual checked-source normalized
schedule CPU cases). All 218 PATH-absent checked NDArray machine
comparisons passed; independent raw owner/version and actual launch
and failure-order witnesses passed. 247 Rust tests with LLVM required;
43 focused original Python CPU pipeline tests (54 deselected, six
warnings). Installed CLI 48 exact source comparisons and 48 native-only
successes, one contract, three each unsupported/resource/library guard
controls. All-target/all-feature build, fmt, Clippy -D warnings, three
generator checks and precommit pass. Actual LLVM 19.1.7 vs source 22.1.0.
Next: conditional host schedules with taken-only steps, then selected
helper/function binding normalization, scalar-result/Unit composition,
additional collectives and backends, synthesis and public LSP/CLI.

## Checkpoint 54 — conditional host schedules and isolated branch slots

- **Source correspondence:** `aeon/llvm/array_plan.py` normalizes
  branches, then lowers their conditions and separate step lists; the
  runtime executes only the selected branch and resolves its result.
  Native normalization now accepts array-result conditionals with
  equal concrete NDArray element type/rank and branch-local single-use
  array aliases. Outer array binding substitution across branches is
  deliberately rejected: source occurrence counting spans both arms,
  and an eager retained binding must not be duplicated or moved.
- **Host schedule representation:** private machine entries are
  allocated deterministically, with bounded nested Launch/Branch steps
  and globally unique fixed output slots. Each arm gets its own lexical
  stage scope. Values are optional until a step actually executes;
  branching resolves only the selected join slot and retains the
  original Rc owner. Literal and Bool parameter conditions require
  no launch; a computed scalar condition is an actual typed native
  LLVM stage. A zero-launch identity arm is valid. An untaken arm
  never allocates its runtime destination or alters its owner.
  Existing scalar LLVM conditionals and direct array entry ABIs remain
  unchanged. Noncollective array conditionals and unsupported array
  captures in scalar conditions are not silently treated as collectives.
- **Characterization:** 32 additional independently checked programs
  compare actual machine calls and results: both outcomes of map/scan
  branches; identity versus fused map inside a following scan; ranks
  1–3 and zero extents; nested condition with computed Bool, taken-only
  scalar condition evaluation; fresh axis-reduced shape and type-changing
  Int-to-Bool destinations. Raw Python and native LLVM witnesses check
  zero-launch identity, one- versus two-launch computed/literal nested
  conditions, two-launch fused map/scan in selected arm, owner/version,
  invalid selected axis with no downstream invocation, and skipping
  invalid unselected axis while publishing the selected arm.
  Installed CLI adds conditional fused and skipped-arm programs.
- **Boundaries:** only supported array-result collectives with inline
  callbacks and checked concrete types; no shared outer array alias
  across conditional arms, arbitrary scalar-result conditionals with
  collectives, function binding inlining, shared scalar lets, scalar
  reduction composition or Unit/discard here. GPU, synthesis and full
  public LSP/CLI parity remain unclaimed. Python production unchanged.

Prior exact CI: checkpoint 53 Rust workflow 52623993257 and Docs
52623993107 passed. Python application 52623993156 full-suite job
162845355069: 32 failed/7,550 passed/303 skipped (31 pre-existing cvc5
API incompatibilities and one removed scikit-learn classifier).
Optional RL_MCTS job 162845355099: one cvc5 failure/42 passed. No
Python production changes are included.

Final validation: **66,847 independent requests, zero mismatches**
(66,815 prior full corpus plus 32 actual checked-source conditional
CPU cases). All 250 PATH-absent checked NDArray machine comparisons
passed, and independent raw branch/owner/version/launch witnesses
passed. 250 Rust tests with LLVM required; 43 focused original Python
CPU pipeline tests (54 deselected, six warnings). Installed CLI 50
exact source comparisons and 50 native-only successes, one contract,
three each unsupported/resource/library guard controls. All-target/
all-feature build, fmt, Clippy -D warnings, three generator checks
and precommit pass. Actual LLVM 19.1.7 vs source 22.1.0.
Next: exact selected collective helper and function-binding inlining
with recursive pipeline rejection, shared scalar lets, scalar-result
reduction composition/Unit/discard, more providers/backends, synthesis
and public LSP/CLI.

## Checkpoint 55 — inline exact selected NDArray helpers before scheduling

- **Source correspondence:** `aeon/llvm/array_plan.py::normalize`,
  `has_collective`, and `tests/cuda_array_pipeline_test.py::test_composition_through_helper_and_branch`.
  `llvm_cpu/schedule.rs` resolves fully applied selected definitions by
  exact linked identity, not pretty spelling. A callee must have a supported
  collective outside its callback lambdas, concrete matching result and
  argument representations, and a single runtime occurrence of each array
  formal. Scalar arguments in this slice are only typed variables or
  literals, not computed expressions; ordinary scalar callback calls remain
  ordinary machine calls.
- Simultaneous bounded substitution retains concrete type instantiations and
  omits eliminated refinement wrappers. It rejects formal/caller binder
  collisions in raw core, checks linear consumption and exact argument
  arity/result, and detects recursive collective expansion through the
  active callee stack. The normalized array tree reuses existing fusion,
  branch and descriptor paths. A single-stage inlined helper receives a
  schedule even when no other stage is needed, preserving the public
  selected definition's original arity. Existing direct entries remain
  unchanged. No helper interpreter or Python execution is introduced.
- **Characterization:** 34 additional independently checked programs
  compare actual source and native machine execution. These cover rank
  1–3, zero extents, scalar literal and variable capture, helper→map fusion,
  nested argument fusion, taken-only helper invocation, map→scan and
  scan→filter→map, and nested exact selected collective definitions.
  Separate raw reference/native witnesses verify one launch for direct
  helper, two versus one launch for a fused helper conditional followed
  by scan, same owner and exact managed-storage version delta.
  Native negative controls reject wrong same-spelling identity, partial
  application and recursive collective body; an installed CLI program
  exercises a fused selected helper.
- **Boundaries:** local function-value binding/anonymous callee substitution,
  computed scalar actuals (source substitutes them rather than narrowing
  through a call ABI), helpers consuming an array formal in multiple
  syntactic branch positions, whole shared scalar lets, unsupported
  collectives, scalar-result reductions and Unit/discard remain future
  work. No change to source Python production code; no GPU, synthesis,
  LSP or full product parity claim.

Prior exact CI: checkpoint 54 Docs workflow 52632353379 passed. Python
application 52632353366 full-suite job 162873658702: 32 failed/7,551
passed/302 skipped (31 pre-existing cvc5 API incompatibilities and one
removed scikit-learn classifier); optional RL_MCTS job 162873659302
failed one cvc5 test (42 passed). All other observed jobs passed.
Rust workflow 52632353367 passed.

Final validation: **66,881 independent requests, zero mismatches**
(66,847 previous full corpus plus 34 checked-source selected-helper
programs). 284 PATH-absent checked NDArray machine comparisons passed;
separate raw source and native helper/owner/version/launch witnesses
passed. 251 Rust tests with LLVM required; 43 focused original Python
CPU pipeline tests (54 deselected, six warnings). Installed CLI 51 exact
source comparisons and 51 native-only successes, one contract, three
each unsupported/resource/library guards. All-target/all-feature build,
fmt, Clippy -D warnings, three generator checks and precommit pass.
Actual LLVM 19.1.7 vs source 22.1.0.
Next: scoped local function-value binding/direct collective callee
normalization, computed scalar actuals, shared scalar lets, scalar-result
reduction composition/Unit/discard, wider providers/backends, synthesis
and public LSP/CLI.

## Checkpoint 56 — computed scalar actuals in selected collective helpers

- **Source correspondence:** the source CPU lowerer constructs ordinary
  LLVMCall arguments as expressions; array_plan.normalize substitutes them
  into the selected collective callee body before staging/fusion. The
  native `llvm_cpu/schedule.rs` helper path now recognizes exact typed
  pure scalar primitive expressions and scalar conditionals. Its bounded
  logical-type walk accepts only concrete caller scalar variables/literals,
  same-type supported arithmetic and comparisons, Boolean logical
  operations and typed branches, with the exact primitive identity.
  No arbitrary selected scalar calls, array capture, local function
  bindings or unknown effects are accepted as scalar actuals in this slice.
- Preserve the expression at its use sites; no ordinary helper-argument
  width narrowing or premature scalar launch. An Int `bias+1` substituted
  inside the callback before division preserves the source widened i64 SSA
  value, while a scalar conditional's result retains its own PHI width.
  Repeated or unused actuals follow expression substitution rather than
  shared eager evaluation. The existing typed scheduler places a computed
  seed or axis operand in its own real scalar machine stage, then validates
  axis before allocating/launching the destination. Existing exact helper
  identity, single-use array formal, capture and recursive limits hold;
  raw binders cannot shadow the substituted primitive names.
- **Characterization:** 27 extra checked-source examples cover ranks 1–2,
  empty extents, widened Int arithmetic and wrapping, conditional width,
  repeated/unused actuals, scan seeds, Bool predicates, Float rounding
  and nested helper fusion followed by scan. Source and native raw
  witnesses independently compare the one-launch wide Int callback
  result, two-launch scalar seed + scan and version/owner deltas; a
  computed axis actual with invalid resulting axis performs only its scalar
  launch, leaves the input unchanged, then the valid control uses a fresh
  rank-preserving destination. Negative native controls reject mismatched
  scalar type and same-spelling non-primitive. Installed CLI includes the
  widened computed-helper case.
- **Boundaries:** arbitrary scalar function applications passed as helper
  arguments, scalar actuals with local binders, local function-valued
  binding/direct anonymous collective normalization, shared scalar lets,
  multiple array-formal occurrences across branches, scalar-result
  reduction composition and Unit/discard remain future work; wider
  providers/GPU, synthesis and full public product coverage unclaimed.
  Python production unchanged.

Prior exact CI: checkpoint 55 Rust workflow 52641453642 and Docs
52641453661 passed. Python application 52641453650 full-suite job
162904029301: 32 failed/7,550 passed/303 skipped (31 pre-existing cvc5
API incompatibilities and one removed scikit-learn classifier).
Optional RL_MCTS job 162904029784 failed one cvc5 test (42 passed);
all other observed jobs passed.

Final validation: **66,908 independent requests, zero mismatches**
(66,881 prior full corpus plus 27 new checked-source computed-helper
programs). One aggregate execution was interrupted during tool/session
detachment; the complete unmodified aggregate was rerun from the start
and passed. 311 PATH-absent checked NDArray machine comparisons passed;
separate raw source and native computed-helper/seed/axis owner/version/
launch witnesses passed. 253 Rust tests with LLVM required; 43 focused
original Python CPU tests (54 deselected, six warnings). Installed CLI
52 exact source comparisons and 52 native-only successes, one contract,
three each unsupported/resource/library guards. All-target/all-feature
build, fmt, Clippy -D warnings, three generator checks and precommit pass.
Actual LLVM 19.1.7 vs source 22.1.0.
Next: scoped typed local function-value binding/direct collective callee
normalization, shared scalar lets, scalar-result reduction composition/
Unit/discard, wider providers/backends, synthesis and public LSP/CLI.

## Checkpoint 57 — scoped typed local collective function values

- **Source correspondence:** CPU lowerer `_lower_rec` flattens the
  declared type and lowers the local function, then puts its exact
  identity in the lexical environment. `array_plan.normalize` eliminates
  the resulting LLVMFunction-valued LLVMLet and substitutes applied
  collective functions. The native normalizer now extracts concrete
  signatures and flattened lambdas from checked local typed Rec
  bindings with array-result collective bodies, scoped by exact linked
  name. Only caller scalar captures are admitted: owned array/alias
  captures, recursive or captured local function values, erased/mutual/
  unsupported multiplicities and escaping/partial calls are rejected.
  The existing native substitution and private stage paths implement
  exact full applications, including computed scalar actuals. No new
  machine function ABI or interpreted closure is introduced.
- Deleting an unused supported local lambda has no launch; its body
  is never executed. Distinct same-spelling checked local names retain
  lexical scopes. Exact primitive/operation/formal/root name collisions
  in raw input are rejected. The active callee stack now includes
  normalization of inline actuals: the source rejects a directly
  nested same-helper application as recursive, but accepts that
  helper applied to an already normalized linear-let result. Preserve
  that distinction rather than widening the source accepted subset.
- **Characterization:** 32 additional independently checked programs
  compare actual source/native machine results and launch counts
  across rank 1–3, zero extents, outer scalar capture, typed explicit
  scalar formal with computed wide actual, one-stage fusion, unused
  local lambda, repeated calls through a linear let, branch-local
  binding, same-spelling lexical shadowing, multi-stage scan/filter and
  independent two-array zip. Source raw witnesses demonstrate the
  single fused launch retaining the owner/version, reuse through the
  linear let and nested-direct source recursion rejection. Native raw
  witnesses confirm actual owner/version, one-stage fusion, unused
  elimination, lexical shadowing and negative controls for exact-name,
  owned capture, escape and recursion. Installed CLI tests a local
  captured helper fused with a following map.
- **Boundaries:** untyped abstraction synthesis is not assumed to be
  accepted (the source checked untyped local fixture raises an
  assertion); direct anonymous typed callee normalization, nested local
  function captures, arbitrary scalar call actuals, shared scalar lets,
  scalar-result reduction composition and Unit/discard remain future
  work. No changes to Python production or broader provider/GPU,
  synthesis or public product parity claims.

Prior exact CI: checkpoint 56 Docs workflow 52653882207 passed.
Python application 52653882080 full-suite job 162945493525:
32 failed/7,551 passed/302 skipped (31 pre-existing cvc5 API
incompatibilities and one removed scikit-learn classifier); optional
RL_MCTS job 162945494362 failed one cvc5 test (42 passed). All other
observed Python jobs passed. Rust workflow 52653882088 had passed
build, fmt, unit tests, Clippy and all individual native smoke/install
steps, with aggregate differential still in progress when last checked.

Final validation: **66,940 independent requests, zero mismatches**
(66,908 previous full corpus plus 32 checked-source local-function
programs). 343 PATH-absent checked NDArray machine comparisons passed.
The expanded standalone smoke's first all-at-once 600-second
subprocess transport expired; the smoke now uses the aggregate's
64-request/180-second transport batches, preserving all requests,
actual execution, and individual-program limits. A full rerun passed;
the timeout is not counted as success. Separate raw source and native
local-function/owner/version/launch witnesses passed. 254 Rust tests
with LLVM required; 43 focused original Python CPU tests (54
deselected, six warnings). Installed CLI 53 exact source comparisons
and 53 native-only successes, one contract, three each unsupported/
resource/library guards. All-target/all-feature build, fmt, Clippy
-D warnings, three generator checks and final precommit pass. Actual
LLVM 19.1.7 vs source 22.1.0.
Next: shared scalar lets (stage return-width and evaluation-order
parity), direct typed anonymous collective callee, scalar-result
reduction composition/Unit/discard, wider providers/backends,
synthesis and public LSP/CLI.

## Checkpoint 58 — shared scalar lets in native collective schedules

- **Source correspondence:** `aeon/llvm/array_plan.py::normalize`
  keeps scalar LLVMLet values shared, unlike single-use owned array
  lets and function-value bindings. `build_plans::lower` lowers
  the RHS before substituting the resulting variable/literal in the
  body. A computed scalar RHS is a real typed machine stage with an
  ordinary result-width boundary; literal and variable aliases add
  no launch. Even an unused computed binding is evaluated. The
  native normalizer retains typed and untyped scalar lets in the
  normalized array tree, checks their concrete pure scalar types in
  lexical scope (including active scalar locals), and allows typed
  local collective functions to capture those scalars. Typed scalar
  Rec is handled only with supported multiplicity and nonmutual,
  nonrecursive scalar RHS. Ownership captures and unmatched names
  remain rejected.
- The private builder lowers the scalar RHS once, then substitutes
  its resolved stage slot or literal (not the original computation)
  into the normalized body, preserving checked concrete type
  instantiations and lexical scope. This preserves the staged Int
  return-width distinction: a shared `bias+1` at Int max wraps to a
  narrowed negative value before the callback division, unlike a
  directly inlined actual from checkpoint 56. Literal/alias bindings
  do not create an artificial launch. Scalar lets inside array
  dependency expressions remain separate from adjacent map fusion;
  outer scalar lets run before branching, whereas branch-local lets
  execute only in their selected arm.
- **Characterization:** 43 additional checked source/native actual
  machine programs compare rank 1–3, zero extents, widened result
  narrowing, untyped/typed scalar lets, shared scan and callback
  capture, unused computed binding, literal/slot alias, nested and
  shadowed scalar bindings, branch conditions, local typed helper
  capture and scalar let in its body, inner array let and Float
  rounding. Separate actual source/native raw witnesses verify
  computed versus literal/alias launch and owner version, outer versus
  selected-arm scalar computation (including zero-launch identity
  arm), invalid axis after scalar stage then upstream map (the
  successful mutation remains published). Raw native wrong declared
  scalar type is rejected. Installed CLI demonstrates the narrowed
  shared scalar width rather than the inlined-actual result.
- **Boundaries:** arbitrary scalar selected calls or array-dependent
  RHS, scalar let values with nested local binders outside the
  supported primitive/If grammar, direct typed anonymous collective
  normalization, shared owned array bindings crossing branches,
  scalar-result reduction composition and Unit/discard remain future
  work; broader provider/GPU/synthesis/public product parity unclaimed.
  Python production unchanged.
- **Validation:** 66,983 aggregate differential requests, zero
  mismatches (+43 actual checked-source machine programs); 386
  standalone PATH-absent checked NDArray machine comparisons, zero
  mismatches. 256 Rust tests with LLVM required, 43 focused original
  Python CPU tests (54 deselected, six warnings). Installed CLI:
  54 exact source comparisons and 54 native-only successes, one
  contract and three each unsupported/resource/library guards in
  each run. All-target/all-feature build, fmt, Clippy -D warnings,
  three generator checks passed. LLVM 19.1.7 vs source 22.1.0.
  Previous checkpoint 57 hosted Rust and Docs workflows passed;
  Python application full suite had 32 known dependency failures
  (31 cvc5 API construction, one scikit-learn removed classifier;
  7,551 passed) and the existing cvc5 failure in rl_mcts optional job.
  Unchanged Python production; these failures remain separate.
- **Next:** scalar-result reduction composition and terminal Unit/
  discard (checked source reduce-borrow, map-reduce, filter-reduce,
  discard and nested reduction probes all use actual machine stages);
  direct typed anonymous collective callee, wider providers/GPU,
  synthesis and LSP/public CLI.

## Checkpoint 59 — terminal scalar reduction and Unit/discard plans

- **Source correspondence:** `aeon/llvm/array_plan.py::normalize`
  preserves a shared NDArray let instead of duplicating computation
  when the binding is both borrowed by reduce and consumed by discard.
  `build_plans::lower` lowers reduction source then seed, invokes a
  direct machine stage, and resolves a terminal literal directly on
  the host. Native normalization now recognizes exact linked reduce
  and discard applications and preserves the supported shared binding
  (straight-line exact reduction borrows followed by one discard).
  Single-use array aliases retain the prior substitution/fusion order.
  Refuse general shared owned uses, callback captures and crossing
  branches, use after discard, and raw name collisions.
- **Lowering and ABI:** typed scalar results now compose with array
  producer stages without a destination ABI for the borrowed reduce.
  Keep the original actual native reduction loop, one concrete
  NDArray descriptor and typed seed; seed expression is a separate
  scalar launch when required. Source discard emits a void no-op
  after evaluating its operand. Native returns a canonical zero byte
  in the private Unit ABI, validates it and converts to RuntimeValue::Unit;
  Unit is distinct from Bool and never a numeric type. The normal host
  descriptor staging/writeback still occurs; no interpreter disposal
  or extra stage. Terminal literal resolves in a host plan slot using
  the source value (e.g. 2147483648 or 0.1), not a narrowed machine ABI
  return. Retained scalar/Unit and shared array bindings execute once
  in order; selected-arm scalar/Unit join slots are supported.
- **Characterization:** 56 additional exact actual source/native
  machine programs cover ranks 1–3 and empty extents, map/reduce,
  filter/reduce, scan/reduce, typed reduction bindings, reduce-borrow,
  repeated reduction borrows/discard, terminal Unit, host literal
  results (including Int width and Float bits), scalar/Unit branches,
  computed seed width, Float/Bool elements and direct discard. The
  independent raw witnesses verify map/reduce/discard owner/version,
  filter compaction/version, terminal literal no extra launch, and an
  invalid computed axis before reduction while upstream map remains
  published. Raw use after discard and duplicated owned aliases stay
  rejected. Source Float syntax with no spaces around the decimal
  addition triggered a source elaboration assertion; spaced operands
  were characterized and are the actual corpus, not the failed probes.
- **Boundaries:** arbitrary collective-in-scalar-expression, nested
  collective condition/seed, scalar or Unit selected/local helper
  inlining, direct typed anonymous callee, shared owned let outside
  the narrow borrow/discard pattern, arbitrary callback/provider/GPU,
  synthesis and broader public LSP/CLI are still future work. Python
  production remains unchanged.
- **Unit parameter boundary:** independent source probes for public
  `(u:Unit) -> Int` and `(u:Unit) -> Unit` fail the ctypes argument
  ABI (TypeError, "has no from_param method"). Do not expand source
  acceptance; native signature selection explicitly rejects public
  Unit parameters. Unit is a supported result/private slot, not a
  newly supported public argument. Source direct `unit` literal
  expression through an unresolved linked variable also failed
  LLVM generation; the verified Unit cases use actual discard.
- **Validation:** 67,039 aggregate differential requests, zero
  mismatches (+56 actual checked machine programs); 442 standalone
  PATH-absent checked NDArray machine comparisons, zero mismatches;
  259 Rust tests with LLVM required; 43 original Python CPU tests
  passed (54 deselected, six warnings). Installed CLI 57 exact
  source comparisons and 57 native-only successes, one contract,
  three each unsupported/resource/library guard in each run.
  Actual LLVM 19.1.7 vs source 22.1.0; all-target/all-feature build,
  fmt, Clippy -D warnings, three generator checks passed. Initial
  aggregate/standalone/CLI runs were deliberately interrupted after
  source characterization revealed the Unit argument boundary;
  the complete final reruns against the guarded build passed.
  No partial comparison counts are credited.
- Previous checkpoint 58 hosted Docs and all individual Rust build,
  test, lint, smoke and installed CLI steps passed. The final Rust
  aggregate step was cancelled under the 60-minute job envelope
  (no conclusive cancellation reason exposed in logs). The CI
  workflow now has a 90-minute outer job cap for headroom as the
  corpus grows; every comparison and existing per-program and
  transport time limit remains unchanged. Python hosted full suite
  32 known dependency failures (31 cvc5 construction, one removed
  sklearn classifier), 7,551 passed/302 skipped; optional rl_mcts
  1 known cvc5 failure/42 passed. No Python production changes.
- **Next:** scalar primitive expressions and conditions with nested
  collectives (source actual map/reduce/add, predicate and selected
  scalar branch characterized), typed anonymous collective callees
  and scalar/Unit helper inlining; broader backend/provider/GPU,
  synthesis and LSP/public CLI.

## Checkpoint 60 — scalar primitive composition across collective stages

- **Source correspondence:** `aeon/llvm/array_plan.py::normalize` and
  `build_plans::lower` preserve the concrete LLVMCall argument list:
  with a collective descendant, lower every immediate operand in
  source order, then stage the rebuilt call; a pure scalar subtree
  remains one normal machine stage, rather than being split into
  individual arithmetic nodes. Native normalization flattens the
  curried core primitive into the same exact ordered arguments,
  preserves the checked builtin identity and concrete equal operand
  types, then rebuilds the primitive after lowering its dependencies.
  Retain ordinary direct scalar evaluation where no collective exists.
- **Width and selected paths:** the real scalar LLVM entry consumes
  the stage results, so a widened Int SSA operation within a pure
  sibling is not prematurely narrowed; a completed scalar stage
  crosses its normal ABI boundary. The collective condition is
  evaluated before the host branch. Both arms are compiled but
  only the selected machine stages run. A literal or existing
  value in both arms is valid; the terminal literal result remains
  a host value, including Int values outside i32 and Float bits.
  No interpreter computation substitutes for a machine stage.
- **Characterization:** 45 added checked source machine programs
  exercise arithmetic/predicates, two independent reductions in
  immediate operand order, retained scalar results, boolean
  conjunction/negation, nested scalar conditionals and branch
  literals, signed Int width boundaries and Float/Bool scalar
  results. Reference raw witnesses and native actual machine tests
  compare width, launch count, owner/version, and a bad right-hand
  axis after the left map/reduce; reversing the operands prevents
  that earlier publication. Division/modulo by an unproven reduction
  and nested collective scan/reduce seeds failed independent surface
  checking in exploratory probes; they are not credited as accepted
  programs. Nested collective seeds/axes, arbitrary scalar calls
  containing collectives and array captures remain separate scope.
- **Validation:** 67,084 aggregate differential requests, zero
  mismatches (+45 actual checked-source machine programs); 487
  standalone PATH-absent checked NDArray machine comparisons, zero
  mismatches. 261 Rust tests with LLVM required; 43 original Python
  CPU tests passed (54 deselected, six warnings). Installed CLI:
  59 exact source comparisons and 59 native-only successes, one
  contract and three each unsupported/resource/library guard in
  each run. Actual LLVM 19.1.7 vs source 22.1.0; all-target/
  all-feature build, fmt, Clippy -D warnings and all three generator
  checks passed. The formatting-only Python corpus change was checked
  against all 45 original characterized source strings, byte-for-byte.
- Previous checkpoint 59 hosted Docs passed, Rust workflow remains
  in progress. Python full suite: 32 existing dependency failures
  (31 cvc5 construction, one removed sklearn classifier), 7,550
  passed/303 skipped; optional rl_mcts 1 known cvc5 failure/42
  passed. The Python production baseline is unchanged.
- **Next:** typed anonymous collective callees, scalar/Unit helper
  inlining with exact signatures and capture checks; additional
  CPU provider/array forms, GPU, synthesis and LSP/public CLI.

## Checkpoint 61 — concrete anonymous and scalar/Unit collective helpers

- **Source correspondence:** the source CPU lowerer turns a checked
  annotation on a concrete lambda into its flattened LLVMFunction.
  `aeon/llvm/array_plan.py::normalize` substitutes actuals into a
  callable's body before planning and fusing collectives. Native
  normalization retains the concrete function annotation (not
  eliminated refinement facts) through lexical substitution, checks
  the exact full signature, arity, binder identity and allowed scalar
  captures, and shares the existing simultaneous substitution and
  array formal occurrence checks for anonymous, lexical named and
  selected helpers. Extend helper returns to concrete scalar and
  Unit values, not just NDArray results. Preserve the active callee
  stack: anonymous source LLVMFunction names are None, so nesting
  a direct anonymous collective call in an anonymous collective
  actual fails the source recursion guard. No arbitrary higher-order
  callable or escaping or owned-array capture is introduced.
- **Plan selection:** inspect the normalized scalar/Unit body for
  actual collectives instead of requiring a visible operation in
  the original call syntax. Recognize an exact known collective
  helper in a branch condition before planning the condition.
  Preserve the source's terminal standalone reduce entry ABI:
  a normalized direct borrowed reduction still needs no host plan,
  unlike map/reduce or map/discard. The source ordinary LLVMCall
  lowers arguments at the real call boundary and coerces them to
  the function signature; in-plan substituted pure scalar actuals
  retain their use-site width. Do not silently substitute one for
  the other. The actual source accepts direct borrowed-reduction
  local/anonymous helper calls (one machine call, result 10 in the
  probes); their ordinary higher-order machine lowering remains
  outstanding, separate from the verified planned helper cases.
- **Characterization:** 61 actual checked source programs cover rank
  1–3 and empty extents, anonymous fusion, computed scalar actuals
  vs retained shared scalar lets, local/anonymous/selected
  scalar and Unit results, typed Float and Bool, scalar arithmetic,
  helper condition and branch selection. Paired source raw and
  native actual machine witnesses cover owner/version, fusion,
  scalar/Unit return, and launch count. Explicit wrong/missing
  anonymous signatures and owned captures remain rejected; a source
  condition consuming an owned array in only one arm was rejected
  by the checker, not counted as an accepted benchmark. Nested
  anonymous direct calls fail the source's recursive pipeline guard.
- **Validation:** 67,145 aggregate differential requests, zero
  mismatches (+61 actual checked-source machine programs); 548
  standalone PATH-absent checked NDArray machine comparisons, zero
  mismatches. 262 Rust tests with LLVM required; 43 original Python
  CPU tests passed (54 deselected, six warnings). Installed CLI:
  62 exact source comparisons and 62 native-only successes, one
  contract and three each unsupported/resource/library guard in
  each run. Actual LLVM 19.1.7 vs source 22.1.0; all-target/
  all-feature build, fmt, Clippy -D warnings and all three generator
  checks passed. All 61 new corpus source strings were checked
  byte-for-byte against the independently characterized programs
  after formatting.
- Checkpoint 59 hosted Rust and Docs workflows passed after the
  90-minute outer CI envelope adjustment. Checkpoint 60 hosted
  Docs passed, Rust remains in progress; Python full suite 32 known
  dependency failures (31 cvc5 construction, one removed sklearn
  classifier), 7,551 passed/302 skipped; optional rl_mcts 1 known
  cvc5 failure/42 passed. No Python production changes.
- **Next:** ordinary typed nonescaping machine-call lowering
  distinct from normalized plan substitution (direct borrowed
  terminal reduction helpers); wider CPU providers and other
  backend/GPU forms, native synthesis and public LSP/CLI.

## Checkpoint 62 — ordinary typed internal machine calls

- **Source correspondence:** when the normalized expression is a
  direct borrowed reduction (or has no collective), the source
  array planner emits the original definition. The source CPU
  converter creates an actual internal function and coerces each
  ordered actual to its declared parameter ABI before issuing the
  call. Native `llvm_cpu::ordinary` lifts a capture-free, typed
  concrete terminal anonymous/lexical call into a real private LLVM
  function. The existing ordinary call emitter evaluates each actual
  once, enforces the concrete logical type, then coerces to the
  machine parameter width. The callee shares the caller's existing
  execution state, fuel and depth. Lifted definitions have no public
  lookup index or host trampoline and do not create an extra host
  launch. Host descriptor staging and read-only owner/version
  semantics are unchanged.
- **Scope:** only fully applied terminal calls, pure scalar bodies
  or a single exact borrowed reduction of a formal descriptor with
  typed pure scalar seed and callback; the callback may reference
  declared scalar formals, not the caller's outer SSA. Do not lift
  arbitrary provider bodies whose source requires a plan. Exact
  scalar actuals and direct descriptor formals are checked, and
  ordinary ABI narrowing is deliberately different from a
  collective plan's substitution at use sites. No guessed
  signatures, captures, partial calls, recursion, escape, untyped
  lambdas, or general higher-order lowering. The source accepted
  named borrowed-first helpers and anonymous scalar-first helpers,
  but rejected borrowed-first multiargument anonymous closures in
  the checker. Source ordinary closure capturing an outer scalar
  failed actual LLVM IR verification (undefined SSA); preserve
  that boundary instead of closure-converting to additional captures.
- **Characterization:** 52 additional actual checked machine programs
  (40 borrowed NDArray cases and 12 pure scalar helper cases) cover
  rank 1–3, empty/odd extents, local/anonymous signatures, integer
  width and sign, Float and Bool, multiple actuals and scalar
  conditionals. Odd element counts distinguish correct narrowing
  before the callback from a widened inline actual. Source raw
  witness confirms no plan, one ordinary call and unchanged owner,
  data and version; native checks actual internal-call IR, no host
  entry for the lifted definition, returned value and owner/version.
  Scope guards reject missing annotations, invalid arity/capture.
- **Validation:** 67,197 aggregate differential requests, zero
  mismatches (+52 checked-source machine programs); 588 standalone
  PATH-absent checked NDArray machine comparisons, zero mismatches.
  263 Rust tests with LLVM required; 43 original Python CPU tests
  passed (54 deselected, six warnings). Installed CLI: 65 exact
  source comparisons and 65 native-only successes, one contract
  and three each unsupported/resource/library guard in each run.
  Actual LLVM 19.1.7 vs source 22.1.0; all-target/all-feature build,
  fmt, Clippy -D warnings and all three generator checks passed.
  All 52 new corpus source strings were confirmed byte-for-byte
  after formatting against independently characterized inputs.
- Checkpoint 60 hosted Rust and Docs workflows passed. Checkpoint
  61 hosted Docs passed, Rust remained in progress at check time;
  Python full suite 32 known dependency failures (31 cvc5 construction,
  one removed sklearn classifier), 7,550 passed/303 skipped; optional
  rl_mcts 1 known cvc5 failure/42 passed. No Python production changes.
- **Next:** begin native general synthesis problem construction from
  existing checked hole judgments and VCs, preserving shared logical
  unknowns, whole-program scope and validation. Ordinary calls beyond
  the terminal subset, broader CPU providers/GPU, synthesis search
  and public LSP/CLI remain outstanding.

## Checkpoint 63 — native shared synthesis problem construction

- **Source correspondence:** `aeon/synthesis/entrypoint.py` and
  `solver_problem.py::build_solver_problem` are now represented by
  `synthesis_problem.rs`. Retain the checked refined hole judgments,
  source target order (first hole occurrence, last owner if repeated)
  and exact synthetic `?main` tail removal; do not erase a user hole.
  Construct a fresh shared logical function symbol per hole from
  its concrete Int/Bool/Float lexical inputs and formal abstractions,
  with the source dummy Int argument for a constant hole. Retain the
  lexical-only distinction for excluding globals. Substitute those
  exact symbols, not completed terms or unconstrained independently
  inferred types. A colliding generated identity fails explicitly.
- **Whole-program obligations:** strengthen property/example Bool
  return contracts, populate mutual companions, run the actual native
  checker with exact application identities on each typed top-level
  definition under the sequential context, retaining prior reflected
  functions and scalar value equality plus declared refinement.
  Separately re-check each original hole contract against its full
  lexical scope with all unknown declarations, not specialized to a
  chosen global value. Use the existing native entailment, flattening,
  specialization, acyclic PLE and simplification. Keep ordered
  nontrivial clauses and sorted bound variables; reject unsupported
  predicate operators and guarded reflection explicitly. Neither
  obligation construction nor the presence of a satisfiable-looking
  schema is a solver result, proof, completed program, or permission
  to evaluate unfinished candidates.
- **Actual integration:** `CompilationSession::synthesis_problem`
  obtains the linked checked main unit, its actual metadata and
  registry, and uses the session's fresh allocator. The test-only
  probe independently compares the actual Python source builder with
  native construction for 31 typed-core and 19 checked-source
  programs, including dependent functions, earlier global values,
  existential shared unknowns, relational examples/properties,
  lexical input selection, nested holes/conditionals, function-valued
  holes, and untranslatable native properties or String/Unit goals.
  At this logical seam only clause-bound alpha IDs and generated
  shared symbol IDs are canonicalized; input hole/formal identities,
  exact type shapes and logical AST/order are preserved. Synthetic
  formula source locations are not diagnostic locations. 45
  constructed problems, 61 schemas and 92 ordered clauses, plus
  five matching source rejection cases, are independently exercised.
- **Validation throughput:** the differential harness has an optional
  `--llvm-jobs` mode for concurrently running only isolated actual
  LLVM file-fixture batches with distinct temporary directories.
  One parent generates every request once; each same 64-request batch
  retains its existing 180-second transport deadline and independent
  source/native oracle. Conflicting directories are never processed
  concurrently, all other batches remain in the original sequential
  order, and default execution remains serial. No shorter per-case
  solver budgets, excluded corpus cases, or partial results credited.
- Checkpoint 61 hosted Docs passed, all individual Rust build,
  test, lint, smoke and installed CLI steps passed, but the
  final aggregate step was cancelled (no conclusive cancellation
  reason exposed). CI now requests two isolated LLVM workers for
  the aggregate, using the new bounded mode verified locally
  with three; keep the outer 90-minute job envelope and all
  per-case and transport deadlines. Checkpoint 62 hosted Docs
  passed, Rust remained in progress at check time; Python full
  suite 32 known dependency failures (31 cvc5 construction, one
  removed sklearn classifier), 7,551 passed/302 skipped; optional
  rl_mcts 1 known cvc5 failure/42 passed. No Python production
  changes.
- **Validation:** 67,247 aggregate differential requests, zero
  mismatches (+50 synthesis problem characterizations; all 45
  successful source problems and five explicit rejections matched),
  588 standalone PATH-absent checked NDArray machine comparisons,
  zero mismatches; 265 Rust tests with LLVM required. Original
  Python joint-solver Z3 tests: 15 passed/15 deselected/six warnings.
  Installed CLI: 65 exact source comparisons and 65 native-only
  successes, one contract and three each unsupported/resource/
  library guard in each run. LLVM 19.1.7 vs source 22.1.0; build,
  fmt, Clippy -D warnings and all three generator checks passed.
  Initial aggregate/smoke/CLI runs deliberately stopped after
  Clippy required packaging two options together; complete final
  reruns performed against the finished code. Full aggregate
  with three isolated workers completed in about 28 minutes; all
  50 new fixture inputs confirmed identical after formatting.
- **Next:** actual native shared-function SMT model construction
  and decoding, followed by independent whole-program checking
  and validation before any fitness/runtime use. General synthesis
  search, guarded joint reflection, ordinary callable/provider/GPU
  and full public CLI/LSP remain outstanding.

## Checkpoint 64 — native shared SMT model search and candidate checking

- **Native existential function search:** one Z3 solver owns all shared
  schemas; each ordered logical clause becomes its universally quantified
  implication. Reuse the native scalar translator and pinned Z3 context;
  typed Int/Bool/Real domains and results, including the source dummy Int
  argument for nullary holes. Keep exact distinct fresh logical symbols and
  avoid redeclaring sorts per clause. No separate per-hole solver.
- Read actual live function models, instantiate else values by ordered
  de Bruijn substitution, build finite table-entry ITEs, and close model
  helpers without assigning formal inputs arbitrary concrete values.
  Emit source-shaped literals (including arbitrary-size Ints, negative
  subtraction and rational Float division), formal variables, typed
  arithmetic/comparison/logical expressions and ifs, and wrap original
  abstractions. Block complete interpreted function tuples with existential
  semantic inequality; do not block solver internals. Distinguish model
  count limit, genuine unsatisfiable, time/resource limits, unknown and
  unsupported result operators. Bounded model expansion rejects recursive
  helpers or unsupported shapes rather than inventing a candidate.
- **Actual checked program boundary:** the native CompilationSession can
  build a shared problem, search and independently check each decoded
  complete assignment. Apply source substitution to the original linked
  program, reject incomplete/wrong-arity/duplicate hole maps and open
  candidates, remove only the synthetic main tail, rebuild companions
  and run the actual whole-program refinement and ownership checker.
  The original sketch is preserved. Raw model search and independent
  checker outcomes are separate; an accepted type/ownership report is
  not a runtime specification or a fitness result. No candidate is
  executed or sent to fitness at this boundary, and default CLI/backend
  behavior is unchanged.
- **Independent source characterization:** 73 requests covering raw typed
  core and actual checked source, including both lexical-only and
  nonlexical (the default source SMT solver mode), shared relational
  examples/properties, global scalar dependencies, function-valued holes,
  multiple arguments, finite model enumeration, Int/Bool/Float, large and
  negative numerals, conditionals, five unsatisfiable queries, and seven
  explicit construction rejections. Compare the source problem plus
  the actual source Z3 enumerator's counts/end category and independent
  logical witness validation: every one of 63 emitted native product
  candidates satisfies the actual source clauses, independently passes
  source and native whole-program refinement/ownership checking, and
  enumerated models are extensionally distinct. Arbitrary solver-selected
  values need not have identical text. A direct native actual two-formal
  function-model test checks finite entries; mutated false, incomplete
  and open assignments are independently rejected, and early
  limit/timeout/resource/unsat categories are distinguishable.
- **Validation throughput:** optional isolated worker mode for the
  standalone PATH-absent NDArray machine comparisons, preserving every
  checked-source request, all 64-request/180-second transport batches,
  the initial LLVM version witness, and separate raw owner/descriptor
  witnesses; only disjoint fixture directories are concurrent, default
  serial. CI requests two workers. Independent new source/native joint
  solver smoke runs with Python absent from native PATH and also forms
  part of the aggregate corpus.
- **Hosted checkpoint 63:** Rust and Docs workflows succeeded; Python
  full suite still reports 32 established dependency-drift failures
  (31 cvc5 construction, one removed sklearn classifier),
  7,551 passed/302 skipped; optional rl_mcts still one cvc5 failure/42
  passed. No source production changes.
- **Local validation:** 268 Rust tests with LLVM required, all-targets
  all-features build, fmt, Clippy -D warnings and the three generated table
  checks passed. Original Python joint Z3 subset: 15 passed/15 deselected,
  six warnings. The standalone new model/validation corpus passes all
  73 comparisons with PATH absent; pre-commit's initial Python formatting
  edits were independently confirmed AST-equivalent, and the complete 73
  comparisons re-run after formatting. Installed CLI 65 exact source
  checks and 65 native-only checks, with one refinement contract and
  three each unsupported/resource/library guard in each run, zero
  mismatches. Complete aggregate differential: **67,320 requests,
  zero mismatches** (+73 actual joint model comparisons), with three
  isolated LLVM workers. Separate standalone PATH-absent NDArray: **588
  actual checked-source machine comparisons, zero mismatches**, LLVM
  19.1.7, including reference descriptor/owner witnesses. Final
  aggregate took about 28 minutes; standalone NDArray about 18 minutes
  with three workers during overlapping checks. No membership or budget
  reductions.
- **Next:** independently validate decoded logical clauses natively,
  then implement actual runtime example/property/require (and additional
  specification) checks and joint solver orchestration. Do not equate
  typechecking with satisfying runtime-only specifications. General
  search, guarded joint reflection, ordinary callable/provider/GPU, and
  full public CLI/LSP remain outstanding.

### Checkpoint 65 — independent native decoded-model witness validation

- `joint_witness.rs` adds a fresh-context native validity check separate
  from `joint_smt.rs` model construction. It decodes only the exact
  abstraction sequence in the schema, verifies that every body is a
  closed, well-sorted first-order function of its exact formal names,
  and checks all schemas even if the clause list is empty. Explicit holes,
  wrong lambda identity/arity/sort, duplicate schema symbols or hole
  names, unbound variables and unknown calls fail. Zero-formal functions
  retain the checked Int dummy argument. No search solver, previous model,
  fallback uninterpreted function or implicit guessed variable participates.
- Native `core_liquid::liquefy` supplies actual source-shaped predicates.
  The native primitive SMT translator evaluates them in exact-name
  environments; each joint function application binds all formal arguments
  simultaneously to actual values and admits only the closed candidate
  definition. Each ordered clause is checked as an independent negated
  implication with free symbolic inputs, equivalent to falsifying universal
  validity. A SAT result retains the first failing clause index and live
  counterexample model; unknown, timeout, resource, and unsupported remain
  separate. The combined deadline and traversal limits do not silently
  skip clauses. A fresh context prevents accidentally proving the
  candidate using the search model's constraints.
- Actual source comparison in `joint_smt_differential.py` now requires all
  emitted decoded candidates to pass native and independently translated
  **source** logical clauses as well as native and actual source
  refinement/ownership checks. `CheckedSearch` retains each ordinary
  compiler check, each independent witness result and a combined
  `logical_and_type_checked` flag. This flag is not an accepted synthesis
  result. Runtime example/require/CSV/property, bounded-CNF, fitness and
  optimization checks remain pending.
- New `joint_witness_differential.py` exercises preselected model products
  instead of only solver-selected examples: 35 direct queries against the
  real source liquid translator and Z3 falsifiers (15 valid, 15 invalid,
  four malformed candidate rejections and one explicit zero-budget
  timeout). Cases include negative/unbounded Int, Bool, rational Float,
  exact lambda and captured inputs, argument-order changes, multiple
  interacting functions/clauses, conditional implication, branch and
  vacuous-clause controls. Native-only guards additionally reject malformed
  exact symbols, wrong formal IDs, unbound/unused body, wrong sort, duplicate
  hole, wrong call arity and resource limits. The focused PATH-absent
  smoke now covers these 35 direct and all 73 actual checked-source search
  comparisons (63 decoded products, five unsatisfiable, seven construction
  rejections); recomputed after AST-equivalent formatting, zero differences.
- Hosted checkpoint 64 Rust and Docs workflows passed. Python full suite
  failed 33 tests (31 established cvc5 construction API failures, one
  sklearn removed classifier, one additional imported-class typeclass
  synthesis budget exhaustion), 7549 passed, 303 skipped, 30 subtests
  passed. The Python source and original tests are unchanged since
  checkpoint 63; the extra budget-exhaustion result was reproduced once
  under concurrent local validation, not classified as a compiler-port
  regression or claimed fixed. Optional RL-MCTS: same cvc5 API failure,
  42 passed. No Python production changes.
- Verified 270 Rust tests with LLVM required, all-targets/all-features
  build, fmt, Clippy -D warnings and all three generated tables. Focused
  original Python joint SMT suite: 15 passed/15 deselected/six warnings.
  Installed CLI: 65 exact comparisons and 65 native-only checks, with one
  contract and three each unsupported/resource/library guard in each run,
  zero mismatches. Standalone NDArray PATH-absent smoke: 588 actual
  checked-source comparisons, zero mismatches, LLVM 19.1.7; raw
  descriptor and owner/version witness checks executed.
- Initial concurrent complete runs of the aggregate and NDArray smoke
  each hit the unchanged 180-second transport deadline in a batch.
  The retry uses optional smaller isolated LLVM-only transport batches
  (16 locally, three workers); 64 remains the default. Neither
  per-program time limits, fixture membership, comparison logic, nor
  the transport deadline changed. Non-LLVM aggregate batches retain
  their original 64 requests and sequential execution. The standalone
  retry passed in about 20 minutes, including the independent source
  owner/version witness checks.
- Complete aggregate retry succeeded: **67,355 requests, zero
  mismatches** (+35 independent decoded witness requests), about 32
  minutes with three isolated workers and 16-request LLVM transports.
  Initial transport failures are not counted as completed comparisons.
- **Next:** actual runtime satisfaction gate and generated helper
  evaluation for scalar `@example` and `@require`, including dependency
  slicing, shared candidate bindings and distinction between false
  specifications and failures/timeouts. Native sampled property,
  bounded-CNF, full joint search/archive orchestration, other backends,
  and public CLI/LSP remain outstanding. Python remains authoritative.

### Checkpoint 66 — actual scalar example and requirement runtime validation

- `synthesis_problem.rs` refactors exact complete-candidate substitution
  into a private helper. `CandidateCheck` retains actual whole-program and
  independent decoded-witness reports plus runtime evidence, and calls the
  runtime seam only when both compiler checks pass. The actual checked
  linked source session passes metadata and constructor registry; the
  direct source-candidate probe also checks explicitly supplied terms
  against that same program. Unverified candidates never execute, even
  if their runtime requirements would have passed. No public backend
  result or search-to-fitness cutover is implied.
- `synthesis_runtime.rs` implements actual source `@require` and scalar
  `@example` semantics through the real native `Evaluator`. Exact
  candidate-local dependencies (including lexical host reads in the
  supported RustPython scalar grammar) are evaluated once, maintaining
  bound identities and source metadata order. Static prefix before the
  first hole-bearing binding is evaluated first. When a requirement is
  present, a transitive dependency slice and shared binding cache prevent
  evaluation of unrelated helpers; requirements run first, contribute
  zero objective dimensions and stop on nonzero. Without requires,
  source's complete suffix walk collects examples. The native interpreter
  has a candidate-specific monotonic timeout plus existing fuel and
  binding limits; actual timeout/error/resource/unsupported is distinct
  from observed nonzero helper. Retain the actual generated Int results,
  output, binding evaluation inventory and terminal outcome.
- This is a deliberately bounded stage: exact runtime source syntax
  outside the supported scalar native ABI and mutual dependency groups
  are explicitly unsupported; bounded-CNF declarations block execution
  pending structural checking. CSV, general fitness, sampled property,
  size/time/energy and other objective kinds remain explicit deferrals,
  not zero scores. Preserve the actual source metadata and exact
  generated helper identities. Runtime check reports are separate from
  any final backend acceptance.
- Actual differential source oracle uses original compiler and joint
  problem, source type/refinement and independent logic, and the original
  `fitness_eval.make_bundled_fitness_evaluator` with its real
  `CandidateEvaluationCache`. It counts actual shared bindings, compares
  each generated helper score, actual output in side-effect controls and
  underlying execution error categories. A concrete proven-logic but
  rejected-runtime control uses exact Real expressions 1/10 and 1/5,
  with the example sum equal to 0.3: source and native IEEE Float
  execution both produce a failure score of 1 after successful logic
  and whole-program checks. The exact 1/4 + 1/4 control passes. This
  demonstrates why native model/whole-program checks do not imply
  runtime satisfaction.
- Focused PATH-absent runtime smoke runs **48 fixed actual checked-source
  candidate comparisons** (19 passed, 16 observed rejected, seven skipped,
  two explicitly deferred, three execution errors and one construction
  rejection) and **seven actual joint searches / 14 model candidates**
  (eight passed, five observed rejected, one execution error); all
  agree with the independent source. Tests exercise source false
  requirements, invalid/missing/open candidates not executing, shared
  bindings across requires and examples, native scalar lexical reads,
  first-target static prefix, unrelated failing objective isolation,
  actual division-by-zero error, Bool/Float checks, proof-valid Float
  mismatch, and observable print counted once. Native guards include
  explicit zero runtime deadline, exhausted fuel, duplicate helper,
  bounded-CNF unavailable, unsupported goals, exact lexical shadowing
  and unsupported native dependency syntax. Three additional Rust tests.
- Final aggregate differential: **67,410 requests, zero mismatches**
  (+48 direct runtime candidate checks and seven search comparisons);
  previous 35+73 joint witness/model focused smoke also passed. All
  final verification used the actual final native build and independent
  source. Three workers with 16-request isolated LLVM transports, about
  40 minutes; unchanged per-program, transport, 64-request default and
  non-LLVM corpus contract. Separate standalone PATH-absent NDArray:
  **588** actual checked-source machine comparisons /0, LLVM 19.1.7,
  source raw descriptor and owner/version witnesses, about 26 minutes.
  Installed CLI: 65 exact/65 native-only, each one contract and three
  each unsupported/resource/library guard, zero differences.
- 273 Rust tests with LLVM required; all-targets/all-features build,
  Clippy -D warnings, fmt and the three generated table checks passed.
  Original source focused joint Z3 tests: 15 passed/15 deselected/six
  warnings; original source requirement/shared-cache subset: 10
  passed/28 deselected/six warnings. Aggregate dispatch was also
  independently verified on the 90 direct joint-witness and new runtime
  requests. Preliminary checks stopped to correct test routing and
  refinement dependency traversal are not counted. Initial pre-commit
  formatting changes were AST-equivalent, focused smoke rerun; final
  pre-commit passed. CI includes the new native PATH-absent runtime smoke.
- Exact checkpoint 65 hosted Docs passed, Rust still running at this
  publication check; Python full suite had the established 32 failures
  (31 cvc5 construction API, one removed sklearn classifier), 7550 pass,
  303 skipped, 30 subtests; optional RL-MCTS one cvc5 failure/42 passes.
  Prior additional imported-class typeclass synthesis budget exhaustion,
  `test_imported_class_identity_survives_linking`, did not recur in
  checkpoint 65 hosted full suite; no claim of a fix. No Python
  production source or original test changes.
- **Next:** actual independent bounded-CNF structural contract and CSV
  exact-fit observations, then native sampled property corpus generation,
  candidate archive/optimization, additional synthesis backends and
  remaining public CLI/LSP/GPU. Python remains authoritative.

### Checkpoint 67 — independent structural CNF gate and CSV runtime observations

- `bounded_cnf.rs` ports the source's separate structural contract
  (`aeon/synthesis/bounded_cnf.py`), not the neural or SAT enumeration
  templates. Use immutable alias chains capturing defining lexical
  environments, exact binder identity, only unrestricted Boolean
  literal/variable negation, conjunction and disjunction of actual terms.
  Retain source normalization semantics: validate even unused aliases and
  both sides of false/true compositions, flatten without distributing,
  remove duplicate/tautological clauses, true zero clauses, false one
  empty clause. Sort literals by exact text/numeric binder ID/polarity
  and clauses lexicographically by those entries. Match the source
  10,000-visit default; explicit native bounded recursion/wrapper and
  spine limits reject rather than silently accepting a larger term.
- Inspect every metadata bound in the original completed program's
  definition spine; unrestricted Boolean input abstractions and Boolean
  result mandatory. Bound is an arbitrary-precision integer, not
  truncated to host word size. Report canonical clause evidence, invalid
  syntax/missing definition/out-of-bound and resource categories.
  `CandidateCheck` and `CheckedSearch` now retain this independent
  structural gate as well as native logical and actual whole-program
  checks. Invalid/inconclusive structural candidates do not reach
  runtime, even if a generated CSV/require helper would otherwise pass.
  No conclusion about bounded solver infeasibility from these rejections.
- Extend real native scalar runtime satisfaction to CSV: execute the
  actual generated sum-of-squared-error or mismatch-count helper,
  retain Int/Float bits, then apply the same finite Float vector
  conversion as source `as_objective_vector`. The source's zero-score
  semantics, including floating underflow, are preserved; an unequal
  row that underflows its squared error to zero is a witnessed source
  behaviour, not a new equivalence claim. Overflowing integer-to-Float
  conversion and nonfinite scores remain errors rather than observed
  counterexamples or successful exact fits. Require still precedes every
  other helper, and all supported numerical helpers are collected
  before conversion, with one candidate-local dependency cache.
- New PATH-absent structural smoke compares 185 actual independent
  Python `normalize`/`check_program` results (113 passed, 46 whole
  program structural rejects, 18 invalid syntax, 8 visit resource limits).
  Tests cover exact IDs, same-spelled shadowed inputs, alias captures,
  unrestricted/multiplicity mismatch, unused invalid initializer,
  annotations, tautology, duplicate and empty clauses, non-CNF
  conditions/negation, malformed operations, max-node boundary,
  missing declarations, different bounds including arbitrary-width
  integers. Successful programs compare exact normalized clauses and
  counts, not merely booleans. Native-specific guard unit tests also
  exercise alias capture and false-conjunction syntax checks.
- Extended actual source runtime smoke now compares **76 fixed source
  candidate checks** (30 passed, 28 observed rejected, 10 skipped,
  2 deferred, 5 errors, 1 construction rejection) and **11 actual joint
  searches / 22 candidates** (12 passed, 8 rejected, 1 error, 1 skipped).
  Direct and search evidence includes actual CNF gate success and
  rejection, wrong-shaped logical witness blocked before runtime,
  scalar Int/Float/Bool CSV data and CSV file fixture, zero/nonzero
  and conflicting rows, Float underflow/overflow and unbounded Int
  conversion, require-before-CSV and sharing. All compare the original
  source's structural checker and bundled runtime evaluator including
  actual generated helper values and underlying failure categories;
  no generated score substitutes for execution. Three added native
  unit tests, including nonfinite CSV scores and conversion overflow.
- Complete aggregate: **67,627 requests, zero mismatches** (+185
  structural contract comparisons, +28 direct runtime and +4 actual
  search requests). Aggregate dispatch independently verified 307
  direct/connected requests; focused CNF and runtime rerun after
  independently AST-equivalent formatting changes. Previous joint
  witness/model focused smoke (35+73) also passed. All final checks used
  the final native implementation. Aggregate took about 38 minutes,
  three isolated workers, 16-request LLVM transport batches; default
  64 and per-case/180s transport budgets unchanged. Standalone
  PATH-absent NDArray: **588 actual checked-source machine comparisons,
  zero mismatches**, LLVM 19.1.7, including reference descriptor and
  owner/version witnesses; about 24 minutes. Installed CLI 65 exact
  and 65 native-only, each one contract and three each unsupported,
  resource and library guard, zero differences.
- 276 Rust tests with LLVM required; all-targets/all-features build,
  strict Clippy, fmt, three generated table checks and final precommit
  passed. Original Python focused joint Z3: 15 passed/15 deselected/six
  warnings; original source Boolean-bounded contract and runtime
  specification adapter subset: 24 passed/5 skipped/19 deselected/six
  warnings. No Python production or original test changes. Hosted
  checkpoint 66 exact-head Rust and Docs workflows passed; full Python
  suite had the established 32 failures (31 cvc5 construction API,
  1 removed sklearn classifier), 7550 passed, 303 skipped, 30 subtests,
  optional RL-MCTS one established cvc5 failure/42 passes. Earlier
  imported-class budget exhaustion absent again, no claim of fix.
- **Next:** actual deterministic sampled property selection/corpus
  generation/checking, with independent source RNG/input and runtime
  comparisons. Group relevance and unimplemented dependent/ADT inputs,
  general archive/optimization, other synthesis backends and remaining
  public CLI/LSP/GPU still pending. Python remains authoritative.

### Checkpoint 68 — deterministic scalar property corpus and actual property runtime

- `property_sampling.rs` adds actual fixed corpus preparation on the
  original checked sketch, using the source's text-based property
  metadata matching and exact transitive references to hole-bearing
  definitions. Unrelated properties are not checked/deferrals, relevant
  malformed polymorphic/non-Bool properties explicitly fail, and
  relevant unsupported refined/dependent/ADT input types block
  preparation. Only the source's minimal-context unrefined scalar
  random-search generator is currently ported; no invented substitution
  for other domains or alternate synthesis backends.
- Actual source `TypeSampler` revealed the initial unrefined scalar
  leaf has no SMT completions; the real closed terminal order is Int
  -2..10, Bool True/False, Float -1/-0.5/0/0.5/1/2, String empty/a/b/
  hello/space. Native CPython integer-seeded MT19937 implements the
  exact unsigned choice stream including singleton-hole draws, positive/
  negative and multi-word seeds. Use source default count 100 for
  falsy metadata, per-argument seed index*7919, separate evolving
  streams, and fixed per-shape corpus cache. Each distinct closed
  literal is independently checked by the actual native compiler and
  evaluated by the native runtime input-validator construction. Same
  literal/goal/context verification can be reused; no open candidate
  input dependencies. Native explicit bounds cover count, total
  cells, traversal, attempts, solver and wall-time resource limits.
- Source checked-source session and raw SMT search now prepare this
  corpus once and reuse it across model candidates. The actual
  runtime checks require logical/refinement/ownership and bounded-CNF
  success. Separate scalar observations and sampled property reports
  remain distinct, including preparation, each actual trial outcome,
  output, complete source failure count, and combined satisfaction
  evidence. The actual interpreter prebinds static prefix once per
  property and then evaluates the whole candidate suffix for every
  prebuilt source-shaped call. No stale result cache across cases or
  candidates. Preserve true/false/nonBoolean, underlying execution
  exceptions (counted as failures by source), resource/timeout/
  unsupported as distinct outcomes. Only a complete zero-failure
  sampled check passes, not proof for unsampled values. Requirements
  still short-circuit; finite example/CSV failure does not suppress
  separate property checking. Unsupported preparation blocks execution.
- New PATH-absent scalar smoke: **89 comparisons / 2,080 independently
  checked literal samples**, 86 ready sequences including zero-count
  and a stream crossing MT state boundary, two explicit unsupported
  domains and one native sample resource guard. Exact oracle is
  source `TypeSampler.sample`, with actual source literal terminal
  order independently checked, not a reconstruction of expected
  random draws. Runtime smoke extends to 90 fixed source candidate
  checks and 13 actual searches /26 candidates (153 property trials),
  using actual source `property_corpora_for_targets` and
  `make_property_fitness`, source compiler/witness/source structural
  and runtime gates. Compare actual selected names, typed cases,
  each observed outcome, source failure count and output, plus
  ordinary scalar runtime evidence. Tests cover relevant and irrelevant
  properties, helper reachability, relational/multiple arguments,
  independently cached same-shape corpus, nullary, falsy default
  100 and Boolean sample counts, refined input explicitly deferred,
  require rejection preventing sampled checking, plus a proof-valid
  exact Real expression whose IEEE Float runtime property actually
  fails. Native-only tests also exercise seeded RNG and actual
  runtime trial exception/failure count and zero-deadline partial
  outcome. Exploratory second relational-model request hit native
  solver timeout; source iterator did not give an independently
  comparable termination reason. This new runtime fixture checks
  one relational candidate, while multi-model fixed corpus reuse is
  covered by the finite three-model scalar search. No existing
  corpus cases/budgets removed; no timeout counted as success.
- Final complete aggregate: **67,732 requests, zero mismatches**
  (+89 scalar sampling, +14 direct and +2 search-runtime comparisons);
  aggregate direct dispatch independently verified 412 requests. Full
  aggregate about 28 minutes, three isolated workers, 16-request LLVM
  transport batches; unchanged per-case limits, 180-second transport
  guard and default64. Final PATH-absent scalar/runtime smoke rerun
  after independently AST-equivalent formatting changes; 2,080 source
  literal samples and 153 property trials matched, including observed
  proof-valid runtime property rejection. Existing 185 CNF and 35+73
  joint SMT focused comparisons also passed. Separate standalone
  PATH-absent NDArray: **588 actual checked-source machine comparisons,
  zero mismatches**, LLVM19.1.7, including reference descriptor and
  owner/version witnesses; about 17 minutes. Installed CLI 65 exact
  and 65 native-only, each one contract and three each unsupported,
  resource and library guard, zero differences.
- 278 Rust tests with LLVM required; all-targets/all-features build,
  strict Clippy, fmt, three generated table checks and final precommit
  passed. Original Python focused joint Z3 subset 15 passed/15
  deselected/six warnings; original source property-fitness suite nine
  passed/six warnings. No Python production or original test changes.
  Exact checkpoint 67 hosted Docs passed, Rust running at publication
  check; Python full suite established 32 failures (31 cvc5 construction
  API, one removed sklearn classifier), 7551 passed, 302 skipped, 30
  subtests; optional RL-MCTS one established cvc5 failure/42 passes.
- **Next:** actual refined/dependent scalar corpus generation using
  native literal models and exact dependent type substitution; then
  ADT/other source grammar generation and full archive/optimization,
  other backends, remaining public CLI/LSP/GPU. Explicit unported
  domains remain preparation blockers, Python authoritative.

## Checkpoint 69 — native refined and dependent scalar property samples

- Source `aeon/synthesis/pbt/generators.py::TypeSampler`,
  `native_search.py::sample_one/literal_completions`, and
  `tdsyn/smt_solve.py::solve_literals` → actual native
  `property_sampling.rs::ScalarSampler`, using the existing scalar
  `literal_models.rs` solver and the minimal context. A refined goal
  first tries the actual shared existential query, limiting to five
  decoded scalar models, and consumes only the single source random
  choice for the nonempty list. Keep the stream per typed hole; the
  query runs on each proposal. A logically true refinement uses the
  original closed grammar and singleton-hole draw. A decoded candidate
  keeps its actual base literal type; independently check the whole
  proposal against its refined expected type using the ordinary
  compiler, then evaluate the actual closed input Let validator.
  Cache accepted literal evidence only within that exact specialised
  type/context. Do not equate solving an existential model with a
  universally verified input.
- Source `pbt/runner.py::_generate_property_cases` → actual native
  preparation, drawing arguments left-to-right with
  `core_value_substitute::substitution_in_type` of each prior
  concrete term and exact binder identity. Seed each argument's sampler
  with index*7919; retain its stream and validation cache keyed by
  argument position and exact specialised type. The fixed corpus
  stores actual specialised types alongside terms and remains reused
  across candidates. No fake passing empty corpus or arbitrary
  replacement inputs: if no decoded literal model is available for a
  nontrivial refinement, source can attempt ordinary grammar growth,
  which is explicitly unsupported in this stage. ADT/function/other
  grammar and multiple generator backends remain unported; rotation
  across multiple backends is not claimed.
- PATH-absent direct smoke: 108 comparisons / 2,204 independently
  checked scalar values. Exact unrefined cases, true refinement
  and singleton Int (including outside terminal range), Bool, Float
  and Unicode String domains, using actual source TypeSampler with
  separate minimal generation and declared validation context.
  Unsatisfiable domain source fails generation, native explicitly
  blocks fallback; resource guard and non-scalar guard remain explicit.
  Two nonunique finite-domain streams were independently selected by
  source Z3 and native Z3; both sequences differed. Independently
  source-check all 24 native samples and compare count, not equality
  of arbitrarily chosen solver models. This is semantic validity and
  downstream-runtime evidence, not exact sequence/statistical parity.
- Actual source-shaped runtime smoke: 96 fixed candidate checks and
  13 searches / 26 solver-selected candidates, 206 actual property
  applications. Previously deferred positive refined inputs now
  prepare. Exact typed equalities with dependent Int/Bool and chained
  args (actual repeated and negative upstream seed choices), bounded
  dependent range and original strict below-domain `i<n`. Compare
  original arg types, actual specialised case types, literal count,
  execution and score. For independent nonunique property model
  choices, generate source corpus first and report actual observed
  choice differences (two of three corpora differed in the focused
  run), independently source-check every concrete native input (40
  values across the three corpora) and run the actual source input
  validator and property fitness on that identical native corpus.
  Preserve exact comparisons for all other cases. No sample-score
  pass constitutes a proof for unsampled values, and no source
  runtime failure or incomplete preparation is counted as a pass.
- Final complete aggregate: **67,757 requests, zero mismatches under
  the stated comparison contracts** (+19 scalar sample and +6 actual
  runtime candidate requests; the five explicitly nonunique
  solver-choice requests have the separate independent typed-input and
  identical-corpus runtime comparison described above). Full run
  about 30 minutes, three isolated LLVM workers with 16-request
  transport batches; unchanged per-case limits and 180-second
  transport guard, default 64. Final focused smokes rerun after
  AST-equivalent formatting and a counter type annotation; same
  2,204 values / 206 property trials and observed model-choice counts.
  Existing 35+73 joint SMT and 185 bounded-CNF focused comparisons
  passed. Separate PATH-absent NDArray: **588 actual checked-source
  machine comparisons, zero mismatches**, LLVM 19.1.7, including
  separate reference descriptor and owner/version witnesses; about
  19 minutes. Installed CLI 65 exact and 65 native-only, each one
  contract and three each unsupported, resource and library guard.
- **278 Rust tests** with LLVM required; all-targets/all-features
  build, strict Clippy, fmt, three generated table checks and final
  precommit passed. Original source PBT scalar subset five passed / five deselected,
  joint Z3 subset 15 passed / 15 deselected, property-fitness suite
  nine passed (six warnings per suite). Exact prior checkpoint 68
  hosted Rust and Docs passed; independent Python full suite
  7,551 passed / 302 skipped / 30 subtests, 32 established failures
  (31 cvc5 construction API, one removed sklearn classifier),
  optional RL-MCTS one established cvc5 failure / 42 passed. No
  production Python or original source-test edits.
- **Next:** actual scalar grammar fallback and cheap source symbolic
  equality-conflict pruning, typed partial expansion and ADT/native
  grammar generation; then full archive/optimization, other backends,
  remaining public CLI/LSP/GPU. Python authoritative; no cutover.

## Checkpoint 70 — actual typed search worklist and closed scalar fallback

- `aeon/synthesis/grammar/constant_constraints.py` →
  `search_worklist.rs::conflicting_integer_equalities` performs
  source necessary-condition pruning: exact integer constants,
  arbitrary-size integers, opaque symbolic application keys,
  union-find propagation through conjunction with exact function and
  binder identities. No flattening disjunction, implication, malformed
  arity or nonzero-identity spelling; no arithmetic or SMT assumption.
  Reuse canonical immutable keys ignoring locations and normalizing
  signed floating zero; source legacy application prefix comparator
  is not a valid Rust equality/hash key. Unknown theory is not a
  rejection. Native work/depth exhaustion stays explicit.
- Source `tdsyn/worklist.py::locate_holes/substitute_at/
  substitute_holes_map/scoped_children/expand_at_hole` and
  `tdsyn/constraints.py::obligations/candidate_feasible` →
  actual native typed `Partial` / `TypedHole`. Carry exact hole
  names and zipper paths through supported core term shapes,
  preserving untouched subtrees and source locations. Replacement
  is path-local; child path relocation and sibling constraints are
  copied, never mutated across branches. Conditional branch contracts
  are guarded (including negated otherwise), and logical expression
  holes do not add runtime witness obligations. Collect actual
  inferred or supplied result contract and symbolic expression
  equality, except runtime-only polymorphic applications as in
  source. Retain ordered bindings, deduplicate predicates and apply
  necessary cheap consistency before optional actual existential SMT
  feasibility. Check complete partial annotation with real native
  linearity; this is the common lexical-context worklist subset, not
  the yet-unported linked sketch callback or context-changing lambda
  grammar. Reject malformed zipper paths and bound traversal.
- Source `tdsyn/actions.py::backward_lit_candidates`,
  `native_search.py::expansions_for_hole/sample_one` → actual
  ordered scalar terminal productions, deferred candidate-feasibility
  (no unnecessary SMT on unchosen terminal alternatives), placed
  partial and QTT check. Scalar property preparation now tries these
  actual closed alternatives when minimal-context SMT cannot decode
  a model, using the original singleton-hole and terminal RNG choices.
  Actual whole source-shaped input checking and runtime validator
  remain mandatory before corpus use, including resampling failed
  proposals. Nonterminal search and ADT/backend rotation remain
  explicit unsupported rather than partial-success claims.
- Cache evidence for the same fixed typed hole only: native solver
  now exposes actual first status and actual exhaustion (UNSAT after
  blocking all returned model values), distinct from cap, timeout,
  unsupported and extraction failure. Reuse an actual zero/single
  witness only when proved, and reuse a rejected closed literal only
  for an actual falsified ordinary checker obligation in that exact
  specialized type/context. Each rejected draw still consumes the
  source choice RNG; never cache incomplete or nonunique model lists
  as a unique answer. Initial empty-domain attempts hit the existing
  native one-second guard before this optimization; an exploratory
  concurrent chained-singleton runtime run also timed out. Proof
  evidence reuse resolves these without altering attempt counts,
  fixture inputs or budgets. Restarted full validation from final
  binary; stopped earlier partial exploratory run, not counted.
- PATH-absent direct worklist smoke: **116 source comparisons**,
  70 equality requests/39 conflicts, 13 source terminal lists/92
  actual closed alternatives, 33 typed expansion requests/26 feasible.
  Exact source `conflicting_integer_equalities`,
  `expansions_for_hole`, `obligations`, `candidate_feasible` and
  `expand_at_hole` invoked independently. Compare ordered terms,
  actual typed siblings, relocated paths, bindings and guarded
  predicates, qtt status; test nested conjunction, opaque application
  and exact-name controls, guarded condition and unselected branch,
  eager-vs-deferred check, logical domain, runtime polymorphism.
  Four additional Rust tests cover conflict controls, malformed
  path/sibling identity, resource bound and actual blocking-UNSAT
  exhaustion versus one-model cap/zero timeout.
- Native scalar property smoke: **111 comparisons / 2,231 independently
  checked values**. Three seeds, 27 additional exact source fallback
  values with a reflected predicate available only in the full
  validation context; source actual `literal_completions` is empty,
  and ordinary source validator rejects nonpositive grammar proposals.
  Native matches the entire source accepted sequence. Actual empty
  domain source fails generation, native rejects exhausted attempts;
  no false empty corpus. Prior two nonunique direct ranges still
  differ from independent source selections; validate all 24 native
  values. Actual fixed runtime 96 candidate checks +13 searches/26
  models, 206 property trials and actual specialised types rechecked;
  prior 2/3 nonunique corpora differ, check all 40 native values and
  independent source fitness on identical native corpus. Prior
  sampling/solver-choice contracts unchanged.
- Separate standalone PATH-absent NDArray: **588 actual checked-source
  machine comparisons, zero mismatches**, LLVM 19.1.7, including
  existing independent reference descriptor/owner/version witnesses.
  Installed CLI 65 exact and 65 native-only, each one contract and
  three each unsupported/resource/library guard. Existing 35+73 joint
  SMT/witness and 185 bounded-CNF focused comparisons passed.
  Original source targeted PBT failure/empty-domain/ordinary checking
  four passed; joint Z3 subset 15 passed/15 deselected; property
  fitness nine passed (six warnings per suite). Broader exploratory
  ADT validation started seven tests successfully, but was stopped
  at a slow unrelated ADT fixture; no full run claimed.
- **282 Rust tests** with actual LLVM required; all-target/all-feature
  build, strict Clippy, fmt and generated table checks passed. Exact
  prior checkpoint 69 hosted Rust and Docs passed; independent Python
  full suite 7,551 passed/302 skipped/30 subtests, 32 established
  dependency failures (31 cvc5 construction API, one removed sklearn
  classifier); optional RL-MCTS one established cvc5 failure/42 passed.
  No Python production or original source-test edits.
- Final complete aggregate: **67,876 requests, zero mismatches under
  the stated comparison contracts** (+116 actual worklist and +3
  exact reflected-domain scalar sample requests). The five prior
  expressly nonunique solver-choice requests retain independent
  validation/identical-corpus runtime comparison, not exact sequence
  identity. Full run about 30 minutes, three isolated LLVM workers
  with 16-request transport batches; unchanged per-case limits and
  180-second transport guard, default 64. Final focused smokes
  passed after AST-equivalent test formatting and proof-evidence
  caching (no altered input or per-case budget); separate LLVM
  NDArray run about 17 minutes. Final precommit passed.
- **Next:** actual ordered component library, typed constructor and
  close/application productions, dependent child propagation and
  source lazy ADT generation. Then archive/optimization, backend
  orchestration, remaining public CLI/LSP/GPU. Explicitly defer
  unsupported grammar; Python remains authoritative.

## Checkpoint 71 — native ordered grammar components and constructor productions

- Source `tdsyn/library.py::get_component_library/_build_library`,
  `grammar/nonterminals.py::GrammarScope` and
  `tdsyn/helpers.py::monomorphize/goal_instantiations/result_predicate`
  → `search_components.rs::ComponentLibrary/LibraryCache`,
  factoring the already native `tactic_components.rs` specialization
  implementation instead of duplicating it. Preserve nearest lexical
  declaration order across runtime and logical domains (a logical
  declaration can shadow an earlier runtime declaration), source
  self-recursion and excluded-name policy, exact unavailable names,
  typeclass dictionary exclusions, numerical/equality/set operator
  sort restrictions, exact datatype and retained relation
  specialization, and actual nullary instantiated values. The authored
  proof tactic keeps its original exclusions and function-only
  selection; prior source tactic comparisons remain intact. Weak live
  context, canonical instantiated goal and expression-domain key,
  explicit skip policy and constructor registry prevent stale reuse.
  Ordered return/first-argument/value buckets retain primary then
  non-base order, non-base lookup returns all in source order.
- Source `tdsyn/actions.py::_build_application`,
  `iter_forward_close_candidates/iter_backward_app_candidates/
  iter_forward_candidates` → actual native individual typed
  productions, retaining ordered source library inputs before
  feasibility. Freshen every dependent parameter to an exact child
  hole, substitute into remaining parameter/result types, propagate
  the actual guarded deferred result contract and symbolic expression
  to every child via the preceding worklist. Forward close supplies
  the actual value signature, forward application checks the source
  base and deferred shape or eager ordinary subtype, then substitutes
  the actual in-scope first variable before adding further children.
  Source subtype cache is not claimed (actual eager checks are
  recomputed); no shape or existential check is an accepted proof.
  Constructor-only selection recognises registered names through
  application, annotation and type/refinement instantiation; no
  stringly fabricated constructor by type name.
- Actual connected native `CompilationSession::synthesis_constructor_sites`
  compiles and links the file, retrieves the ordinary native lexical
  hole goals/owner contexts, builds the actual components using
  compiled metadata and registry, and returns real constructor-only
  worklist expansions with QTT checks. No Python execution on the
  native side. Actual source oracle independently compiles the
  same files and invokes source `get_holes_info`, component library,
  forward-close/backward-application iterator and `expand_at_hole`
  plus actual source partial QTT. Source examples include constructor
  argument Box (deferred and eager), recursive PosList with refined
  head, measured Nat at an exact size, and a type with no constructors.
  The empty production list is not a successful synthesis result.
- Direct PATH-absent grammar smoke: **54 comparisons**: 29 actual
  ordered libraries, 480 function and 192 value entries, 200
  indexed query triples, 20 actual production queries (19
  backward applications, 27 closes, 18 forward applications), five
  source-compiled constructor sites (four applications and one
  close). Compare actual ordered terms/types, slot/guard/binding
  state, children and exact lexical identifiers, normalising only
  synthetic internal grammar hole/predicate/guard IDs by first
  occurrence. Includes context shadows, exact skip policies,
  numeric/equality/set restrictions, class exclusion, refined
  datatype argument and retained direct/eta abstract predicate
  instances (including nullary), actual source forward
  supplied-argument type feasibility and dependent contract
  propagation. All actual source comparisons match.
- Three additional Rust tests check cache lifetime, context/domain/
  policy/registry isolation and scalar key reuse, registered head
  classification through wrappers, and exact dependent child
  identity/contract propagation and polymorphic nullary values.
  Existing native property scalar worklist and actual runtime
  contracts unchanged. This stage supplies the real constructor
  production family for the next source lazy ADT walk; it does not
  pretend to generate full ADT samples or select a finished backend
  result. Random ordering/lazy scheduler, lexical context-changing
  productions and linked sketch QTT validator remain explicit next
  work.
- Final local build, all-target/all-feature tests (285 Rust tests,
  LLVM required), formatter, all-target/all-feature Clippy with
  warnings denied, generated table checks and focused source regressions
  passed. The independent installed native LLVM CLI checks repeated
  both modes: each 65 exact results, one contract guard, three unsupported,
  three resource guards and three library guards; zero mismatches.
  Independent native LLVM NDArray CPU smoke: 588 actual checked-source
  machine comparisons, zero mismatches (LLVM 19.1.7).
- Preceding checkpoint hosted Python full-suite: 7,551 passed, 302
  skipped, 30 subtests passed and the same 32 dependency failures
  (31 cvc5 construction API failures and one scikit-learn
  PassiveAggressiveClassifier import failure); optional RL-MCTS job
  repeats that cvc5 failure (42 passed, one failed). Docs built;
  these are preceding-checkpoint results, not current-head CI evidence.
- Full native differential run: **67,930 actual requests, zero
  mismatches**, including all 54 new indexed-library/production and
  compiled-site comparisons. Original focused Python suites passed
  (13 library/constructor/existential, 15 joint synthesis and nine
  property-fitness tests). No cutover: Python remains the reference.

### Checkpoint 72: actual seeded lazy grammar walk and joint leaf completion

- Source `native_search.literal_completions` → actual scalar term-only
  leaf eligibility check, shared `solve_literals` over the ordered
  pending holes and joint guards/bindings/constraints, exact
  `substitute_holes_map`, whole-partial root QTT filter. Query uses
  the first hole's actual lexical context, not a flattened or
  unrelated scope. The source's no-query/no-model fallback remains;
  do not call failed decoding a proof.
- Source `TDSynSynthesizer._walk_expansions/_iter_expansions`,
  `actions.iter_backward_candidates`, `iter_forward_candidates`,
  `native_search.sample_one(lazy=True)` → native `search_walk`.
  Preserve source 53-bit MT random probability, Fisher–Yates
  getrandbits rejection sampling, shuffle of two constructor
  generator descriptions (including empty buckets), then shuffle
  actual full indexed buckets before constructor/shape filtering.
  The consumer stops at the first viable expansion; later sibling
  descriptions do not allocate holes, ask SMT or consume RNG.
  General route opens the actual abstraction first, or shuffles
  literal/close/application/conditional generator descriptions,
  and only then the actual variable list and each accepting bucket
  for independent forward search. Source literal descriptions are
  shared with the existing ordered scalar path, whose RNG/behavior
  is unchanged. Unrefined three-hole conditional uses previous
  typed worklist guards; forward application at the depth bound
  can close with a supplied variable. Optional eager/deferred
  feasibility keeps source candidate checks distinct from proof.
- Source `GrammarScope.bind/open_abstraction` → actual fresh
  lexical binder and dependent result substitution. Match the
  ordered binder level and distinct printable name rule; retain
  per-hole scope across new children and sibling selections.
  Whole-partial QTT uses the original root context; joint literal
  solve uses first pending hole's scope. Repeated walks start from
  the original partial but retain RNG/cache, even after genuine
  failed attempts. Unported potential recursive folds and
  refined branch abduction stop explicitly rather than
  disappearing from the search. No linked sketch callback or
  accepted PBT generation claim yet.
- Actual connected `CompilationSession::synthesis_lazy_walk_sites`
  compiles and links the source, uses ordinary hole judgments
  and metadata, executes the typed native walk, and returns
  proposals or genuine stuck outcomes. Seven source-compiled
  sites in ordinary Box, Choice and recursive Nat declarations;
  seven completed including constructed scalar payloads, nullary
  constructors and recursive successor spines. Actual independent
  source `sample_one` and `_walk_expansions` are the oracle;
  instrument only the selected yields, never reproduce the
  source search algorithm in the Python harness.
- PATH-absent smoke **147 comparisons**: 46 focal expansions,
  114 complete walk attempts (94 completed proposals and 20
  stuck; includes 30 repeated attempts on continuing streams),
  246 selected worklist steps, 12 joint leaf-completion queries
  with seven nonempty completions, seven compiled source sites.
  Eight real production families: 56 ordinary conditionals,
  96 literals, 50 constructor closes, 27 constructor applications,
  23 general closes, two general applications, eight forward
  applications and 30 abstractions. Compare actual ordered
  paths/slot/binding/guard state and final candidate plus the
  next random value (nonconsuming witness); preserve actual
  lexical and fresh generated lambda binder identities; normalize
  only synthetic internal hole/guard/predicate IDs. Includes
  exact unique dependent scalar models, rejected literal
  completion that drops a linear binder, linear/erased
  abstraction ownership, nested/shadowing binders, mixed
  constructor/nonconstructor buckets and no-viable depth
  controls. All 147 compared successfully.
- Four new Rust tests: exact mixed Python random/shuffle stream;
  guard abduction explicitly unsupported; timeout/resource gates;
  persistent RNG across attempts. Native 289 Rust tests passed
  (required LLVM), all-target/all-feature build, strict Clippy/fmt
  and focused original Python tests (44) passed. This is native
  proposal generation in supported source grammar routes, not
  whole-program validation, complete backend parity or cutover.
- Prior exact checkpoint 71 hosted Rust and Docs workflows passed.
  Hosted Python full-suite again reports 7,551 passed, 302 skipped,
  30 subtests and the same 32 dependency failures (31 cvc5
  construction failures, one removed sklearn classifier); optional
  RL-MCTS repeats the cvc5 failure (42 passed, one failed). The
  actual native code and original Python application are distinct;
  these are preceding-checkpoint hosted results, not current-head CI.
- Prior native source production/worklist, scalar sampling, runtime
  specification, theorem/tactic, joint SMT and CNF focused regressions
  remain passing. The nonunique-model stream comparison remains the
  documented independent validation contract, not exact equality:
  two direct streams differ (24 values) and two of three property
  corpora differ (40 native values), with same-corpus source runtime
  comparisons and 206 actual property trials.
- Independent PATH-absent LLVM NDArray smoke: 588 actual checked-source
  machine comparisons, zero mismatches (LLVM 19.1.7). Both installed
  native LLVM CLI modes: 65 exact results each, one contract guard,
  three unsupported, three resource guards and three library guards;
  zero mismatches. All focused source and native checks unchanged.
- Full native differential run: **68,077 actual requests, zero
  mismatches**, including all 147 new source lazy walk and joint leaf
  comparisons. Source baseline and default compiler remain unchanged.

### Checkpoint 73: decreasing recursive context and actual branch-first guard inference

- Source `synquid/functions.recursive_context/weaken` and TDSyn
  `prepare_context` → actual source owner lookup, type/refinement and
  lambda formal alignment, fresh callee names and dependent substitution,
  nonnegativity and lexicographic order at the last admissible parameter,
  distinct caller metrics, mutual sibling metric arity/availability.
  Exact binding replacement preserves lexical order and trusted context;
  source explicit no-metric fallback erases return contracts and
  ordinary TDSyn preparation leaves nonmetric context/skip unchanged.
  Connected native compiled lazy hole sites now prepare the actual
  recursive owner when a declared metric exists. Missing comparable
  companion source value remains unsupported rather than treated as a
  total recursive hypothesis.
- Source `tdsyn/actions.recursive_fold_candidates` → actual registered
  constructor/decreasing non-eliminator selection, source nearest tail
  first then distinct datatype argument names, scalar reuse, dependent
  substitutions, four recursive calls/eight feasible fold limit;
  source eager fold list precedes random general production descriptions.
  Actual whole-partial QTT filters folds when yielded. Native
  `search_walk` consumes these rather than gating the family. Direct
  source comparisons include recursor exclusion, missing vars, excluded
  function/constructors, eager/deferred feasibility, wrong datatype
  argument, logical domain, explicit source wellformedness failure
  and QTT-rejected versus actual chosen fold. Four real lazy selections
  choose the closed fold; no synthesized proof claim.
- Source `synquid/qualifiers.vocabulary/condition_vocabulary`,
  `guards.bool_terms_from_qualifier_atoms`, pair/triple/quad fallback,
  `realize` and TDSyn `_compile_guard` → actual finite harvested
  templates and subformula substitution, source sort checking, scoped
  lexical identities, ordered integer operands/relational templates,
  registered datatype exclusion from condition vocabulary, real
  measure signature polymorphic instantiation and integer addition
  fallback only for an already-inferred condition. Guard vocabulary
  is a set; actual executable guard and conjunction order compared.
- Source `synquid/solver.weakest_assignments` and `minimal_subsets`
  → actual separate native weakest solver, True/seed initial valuations,
  finite exact canonical qualifiers, creation-scope nonemptiness,
  source split and frozen head, strengthen only actual negative
  predicates. Native Z3 tracked assumptions, actual unsat cores,
  MARCO subset/superset blocking, premise consistency check, semantic
  minimization of entire conjunctions and partitioned unknowns.
  Source status preserved independently from solutions: exhausted,
  unknown, unsupported and valid. Definite concrete validity cache
  uses exact structure in this solve, not source session alpha-cache
  or claimed identical solver performance. Shared nominal SMT
  carriers within actual counterexample formula transactions, fresh
  solver contexts between transactions. No reuse of an unproved
  predicate solution for a full verification result.
- Source `synquid/abduction.abduce/branch_environment` → real
  branch-local predicate, actual nonempty witness and core checker
  constraints, weakest assignment inference and semantic guard
  minimization, executable realization and explicit unsupported
  logical-only conditions. Source `tdsyn/actions.abduced_if_candidates`
  consumes actual source close/literal/forward then-arms, max eight
  distinct branches, actual one-second subdeadline, real else hole
  and negated guard via typed worklist. Native lazy scheduler now
  reaches this route; genuine exhausted/inconclusive branch inference
  enables ordinary three-hole conditional, not a fabricated or skipped
  abduction. Whole candidate validation remains separate.
- **157 focused actual source comparisons** (PATH absent on native
  side): 57 recursive cases (26 fold queries/48 actual folds,
  two matching explicit errors, 16 lazy selections including four
  recursive fold selections, 10 direct context queries with mutual
  and polymorphic binders, five compiled source contexts); 36 guard
  cases (19 ordered guard queries, 232 singles/264 pairs/176 triples/
  55 quads, 171 direct/195 compiled guard realizations, 17 actual
  finite vocabulary queries/89 atoms and 87 condition atoms);
  23 weakest queries (14 valid, four exhausted, four unknown, one
  unsupported; 19 exact retained assignments, 72 actual native
  unsat cores and 247 solver queries). 41 branch/abduction cases
  (17 direct abductions, 12 actual conditions/10 realized guards,
  nine valid/two exhausted/two unknown/three unsupported/one
  inconsistent; eight actual branch production queries/four
  inferred branches, 13 lazy selections/two abduced conditional
  selections, three actual checked source maximum sites/three
  complete proposals). All match source under the documented
  ordered production/finite set contracts. Existing 147 walk
  comparisons remain intact. Three new Rust tests check actual
  weakening identities, visible guard operand order and actual MUS
  alternatives/budget gates; prior gate test now checks the actual
  ordinary fallback. 292 native tests pass with required LLVM,
  38 focused original source tests pass. No Python production
  changes; no full backend cutover or accepted PBT corpus claim.
- Original source List-Null and List-Append enumerative regression tests
  both passed, in addition to the 38 focused abduction, incremental
  solver, guard and recursive TDSyn source tests. Existing native
  147 walk/54 components/116 worklist comparisons, 111 scalar
  sampling/2,231 independently checked values, 96 runtime candidates,
  13 searches/26 candidates/206 property trials, theorem/tactic,
  35+73 joint SMT and 185 bounded CNF regressions pass. Previous
  nonunique model streams remain independently validated rather
  than claimed identical (two direct streams differing /24 values,
  two of three property corpora differing /40 values).
- Final all-target/all-feature build, 292 required-LLVM Rust tests,
  strict Clippy/fmt and all three generated checks pass. Both
  installed native LLVM CLI modes: 65 exact results each, one
  contract guard, three unsupported, three resource guards and
  three library guards; zero mismatches.
- Independent PATH-absent LLVM NDArray smoke: 588 actual checked-source
  machine comparisons, zero mismatches (LLVM 19.1.7). Prior exact
  checkpoint 72 hosted Docs workflow passed; Python full-suite
  completed with 7,550 passed, 303 skipped, 30 subtests and the same
  32 established dependency failures (31 cvc5 construction, one
  removed sklearn classifier). Optional RL-MCTS repeats the cvc5
  failure (42 passed, one failed). One extra skip in this hosted
  run is reported as observed, not counted as a pass. These are
  preceding-head results.
- Prior exact checkpoint 72 hosted Rust workflow still in progress
  when this checkpoint's local validation completed; do not claim
  a hosted result for either the current head or unfinished run.
- Full native differential run: **68,234 actual requests, zero
  mismatches**, including all 157 new recursive/guard/weakest/IFAB
  requests. Default Python compiler remains authoritative; no cutover.

## 74. Ordered eager search and checked ADT property inputs

- Port source `tdsyn/actions.backward_candidates` and
  `native_search.expansions_for_hole` to an actual ordered native
  expansion list. For refined goals allocate the backward applications
  before the first matching in-scope scrutinee elimination; keep the
  remaining dependent handler obligations, then folds, literal, close,
  abduced condition, applications and ordinary fallback iff inference
  returned no branch. For unrefined goals preserve the historical fold,
  literal, close, application, conditional order. Forward generation
  consumes the actual ordered concrete-variable and accepting buckets
  separately. Depth/root-partial QTT filters happen after each source
  family generates its list. Abstraction is the sole backward family
  for function goals, but forward remains independent. Each successful
  option retains the lexical child context until it is chosen.
- Source `native_search.sample_one(lazy=False)`: try actual joint leaf
  completion first; otherwise select the hole, enumerate actual ordered
  expansions with expensive eager SMT pruning disabled (the equality
  conflict check remains), filter to options with fewer holes when
  `prefer_closed` and any exist, consume one CPython random choice.
  Ordered expansion itself consumes no RNG draws. Preserve the lazy
  route and its separate demand-driven shuffle behavior. Port
  `peel_abstractions` / `initial_partial`: preopen leading arrows at
  depth zero, substitute actual dependent binders and carry their
  lexical scopes and initial hole across retries. The compiled-source
  walk entry now supports both paths without changing the prior lazy
  interface. Resource limits/deadlines remain explicit.
- Source `pbt/generators.TypeSampler` default random-search ADT path:
  fixed original initial partial and seeded walker/context per
  specialised argument type, up to 64 actual lazy attempts then 64
  prefer-closed eager attempts; no reset of the RNG between retries.
  No open term is accepted. Verify every completed proposal against
  the actual specialised type and full available validation context
  through the native whole-term checker, then validate actual input
  construction in the native evaluator. Invalid, unsupported, unknown,
  timeout and fuel-exhausted candidates are not successful inputs.
  Preserve the previous scalar stream/caching behavior; no other
  PBT backend or backend rotation is claimed.
- Source `property_corpora_for_targets`: derive unavailable forward
  dependency closure of unfinished Rec bindings, remove only exact
  unavailable executable variable binders, retain trusted names and
  logical declarations, append actual available top-level typed Rec
  bindings in order when not already known. Exclude logical-only names
  from executable ADT grammar. Each ADT property owns its sampler(s);
  preserve left-to-right dependent substitution and same seed/argument
  index reuse. The source joint target route does not share ADT corpora
  across properties. The existing scalar-only cache remains confined
  to closed scalar literals.
- Source `pbt/runner._input_validator`: transitive exact-reference slice
  of top-level Let/Rec/Annotation chain, rebuild the original binding
  nodes (including mutual companions and termination metadata) around
  the actual input and true. Use native evaluator with an input-specific
  five-second deadline bounded by the preparation deadline. An unrelated
  open/throwing declaration is not evaluated to construct the input.
  Cache completed runtime validity by exact term; resource/timeout
  failures are not reused as a proof of permanent invalidity.
- New actual linked-source property-plan entry is independent of the
  joint SMT problem construction; this allows checking fixed refined
  ADT input corpora even where a different solver backend cannot
  encode the full joint program. This does not claim that backend
  accepts those goals. The source differential oracle now activates
  the actual driver compilation session for synthesis problem and
  property checks; the constructor/measure registry is session-local
  and running the source with its default empty registry would change
  both the grammar and refinement checking. No Python production
  source is changed.
- PATH-absent focused validation: **226 source walk/completion
  comparisons** (147 existing + 79 new); 46 lazy first-expansions,
  27 eager expansion lists, 341 selected walk steps, 170 complete
  and 21 stuck walks, 11 linked source sites, 12 leaf queries/seven
  completions. Actual new eager options include three scrutinee
  eliminators, four abduced conditionals and eight recursive folds.
  The original 147 cases are unchanged. Explicit independent
  root-arrow opening, repeated seeded attempts, QTT, dependent
  obligations, depth-bound and ordinary fallback cases included.
- **Seven actual linked property-plan comparisons**, six ready
  plans with 38 accepted values (ordinary, recursive, refined-field,
  measured/dependent, mixed scalar+ADT, unavailable/logical-only
  controls), one empty ADT whose source and native samplers exhaust
  128 attempts explicitly. Three solver-choice property corpora/
  12 values independently source type- and runtime-validated; one
  stream differs. Exact scalar regression remains 111 queries/
  2,231 independently checked samples (two nonunique streams/
  24 values differ and remain separately validated).
- **104 actual linked candidate runtime checks** (96 existing + eight
  new, including seven ADT-property paths and one separate joint
  solver-rejected measure goal) and 13 joint search queries/26
  independently verified candidates. 247 actual property trials
  (previously 206), including five refined constructor-field trials
  on the same native corpus through the source runtime. Four
  nonunique property corpora/45 values checked against source type
  and runtime; three streams differ. Source ordinary exact streams
  are compared directly. Existing runtime/spec checks and prior
  source logical/ownership checks remain separate gates.
- Three new Rust tests check actual ordered expansion/depth/RNG,
  exact executable/logical declaration filtering, and real runtime
  dependency-slice acceptance/rejection. **295 required-LLVM Rust
  tests** pass; 155 focused original source PBT validation,
  PBT backend and TDSyn direction tests pass. All-target/all-feature
  native build, strict Clippy/fmt, generated checks and pre-commit
  pass. Independent native LLVM NDArray smoke: 588 actual
  checked-source machine comparisons / zero mismatches (LLVM
  19.1.7). Both installed LLVM CLI modes: 65 exact results each,
  one contract guard, three unsupported, three resource guards,
  three library guards, zero mismatches.
- Concurrent high-load stress exposed deadline-sensitive variation:
  a native eager maximum guard query used the actual ordinary
  three-hole fallback under its one-second inference subdeadline
  while the source found an abduced branch. A separate
  scalar empty-domain stress run timed out rather than reporting
  source exhaustion. No inference or successful input is claimed
  from those runs. With other heavy checks finished, the unchanged
  focused 226 + 118 + 117 comparisons above passed exactly under
  their stated contracts. Native source-shaped wall deadlines are
  retained; source-identical solver timing is not claimed. Source
  session-wide alpha-cache/incremental solver optimization remains
  an open follow-up; no fixture or deadline was removed or relaxed.
- Prior exact checkpoint 72 hosted Rust and Docs workflows passed.
  Checkpoint 73 Docs passed; its exact Python full-suite failure
  is the established dependency drift: 7,551 passed, 302 skipped,
  30 subtests; 31 cvc5 construction failures and one sklearn
  removed `PassiveAggressiveClassifier` import failure. Optional
  RL-MCTS repeats the cvc5 failure (42 passed, one failed).
  The migration does not change this separate dependency issue.
- Final full native differential regression: **68,328 actual
  requests, zero mismatches**, including all 94 new eager walk,
  ADT property-plan and candidate runtime requests. No corpus
  thinning, no source production or default compiler change. This
  is staged behavioral evidence, not full backend parity or cutover.

## Checkpoint 75 — resumable native BFS, random products, and PBT rotation

- Factor resumable accepted partials into `search_walk::WalkInitial`
  with explicit per-hole lexical context snapshots. Share the actual
  expansion and simultaneous SMT leaf paths across random and
  enumerative streams. `EnumerativeStream` ports
  `enumerative.iter_candidates`: preserve FIFO order, terminal-first
  append, pause/resume at each yield, then expand the original partial
  even if models were found. Count incomplete expansions and check
  worklist limits after append; distinguish normal bounded stopping
  from native timeout/resource failure. `RandomStream` ports
  `random_search.iter_random_candidates`, retaining one initial and
  one CPython RNG across attempts, including failed walks, without
  deduplication. Source comparison ignores term location and annotation
  type where appropriate; no claim about malformed unequal-arity
  constructor hash quirks outside the typed grammar.
- Port the source whole-sketch QTT callback. `linked_feasible` uses
  actual native exact-ID simultaneous hole replacement and original
  program root ownership context. The callback replaces the fragment
  annotation check (the source does not additionally reject a fragment
  based only on signatures). Linked random product uses checked
  lexical scopes prepared from the actual source unit, one shared RNG,
  and restarts **all** siblings after failed walks. It returns grammar
  proposals, not validated fitness or a final selected program.
  The actual Python source product generator was observed through its
  real `synthesize_joint` stream, including a two-hole annotated
  linear-resource fixture with a failed first allocation and restart.
- Connect the persistent native FIFO to selectable PBT input generation
  via `prepare_with_backends` and the real linked property-plan seam.
  The `random_search` and `enumerative` backends advance independently
  per exact specialised argument type; backend choice is by trial, not
  sampler lifetime. The enumerative stream uses the actual source
  4096/4096 limits, whole-type validation, and dependency-sliced runtime
  input execution. Nondefault stream selection does not use the
  previous literal-only property corpus cache. Unsupported backend
  modes are not accepted as aliases; TDSyn modes, named one-step
  actions and full synthesis fitness/optimization/public CLI remain.
- Focused validation: 294 actual lazy/eager/stream/product requests
  (226 earlier + 60 standalone streams + 8 real linked products).
  Of those, two deliberately nonunique refined inactive-branch solver
  streams differ (17 distinct native terms versus 12 source terms).
  Both preserve actual FIFO/expansion/leaf/model-row counts and unique
  first result; every term on both sides passes independent source
  typechecking and evaluates to the expected 37. These two are
  solver-choice comparisons, not exact equality. All other stream
  cases compare exact candidate sequence, ending, counters and RNG
  continuation. The real annotated linear-resource product observes
  16 attempts for 15 products, including one failed allocation,
  followed by whole-product restart. 15 actual linked property
  plans pass, including seven new ready backend-selection/rotation
  plans with 38 cases/48 argument values and one uninhabited
  enumerative domain reporting bounded exhaustion. Same source
  backend configuration and real source type/runtime gate are used.
- PATH-absent smoke: 38 FIFO and 22 random candidate streams,
  272 native terms, 55 stopped streams, 8 actual linked product
  streams/38 products/39 attempts. 15 actual source property plans
  (13 ready, 86 inputs; two bounded exhaustion results); 111 scalar
  sampling queries/2,231 independently checked values and the
  previous separate nonunique scalar/property evidence retained.
  Both updated smoke scripts pass. All-target/all-feature build,
  **298 required-LLVM Rust tests**, strict Clippy/fmt, three generated
  table checks and pre-commit pass. 182 focused original source
  enumerative/random, native QTT, PBT and TDSyn direction tests pass.
  Independent PATH-absent checked-source LLVM NDArray smoke: 588 actual
  machine comparisons, zero mismatches (LLVM 19.1.7). Both installed
  CLI modes: 65 exact results each, one contract guard, three
  unsupported, three resource guards, three library guards, zero
  mismatches in the stated contracts.
- Hosted checkpoint 73 Rust and Docs workflows passed. Checkpoint 74
  Docs passed; its exact Python full-suite run reported 33 failed,
  7,549 passed, 303 skipped, 30 subtests: the known 31 cvc5 construction
  failures and one sklearn removed `PassiveAggressiveClassifier`
  import, plus one source TDSyn imported-class identity search that
  found no candidate inside its budget. The latter passes when run
  locally on the frozen reference (1/1); do not infer its precise
  cause from that one rerun. Optional RL-MCTS repeats the cvc5 error
  (42 passed, one failed). The migration changes no Python production
  code and does not fix those separate issues.
- Final full native differential regression: **68,404 requests,
  zero mismatches under the declared comparison contracts** (+76
  actual requests). The two separately reported nonunique stream
  cases retain their distinct sequences; neither is counted as
  exact model equality. All original corpus entries and unchanged
  solver bounds are retained. The draft stays nondefault and unmerged.

## Checkpoint 76 — TDSyn input backend streams and property rotation

- Port the actual bounded `TDSynSynthesizer.iter_input_candidates`
  separately from ordinary enumeration. In TDSyn BFS every pop
  counts against the bound. Solve/emit the pop before expansion,
  then inspect its ordered eager children one at a time: emit the
  terminal/model children immediately, and enqueue incomplete
  children only if no models were found. Check the worklist after
  each append, retain the paused sibling/model position and use
  source-comparison deduplication. No expansion at a zero pop
  allowance. Both-direction and backward-only modes use the actual
  shared grammar. Root matching-input guidance orders the five
  source lanes using exact free variable identity, the placed
  replacement and constructor registry, not a heuristic on names.
- Random TDSyn input attempts restart the same initialized partial
  at depth zero; use joint SMT completion before uniformly choosing
  the hole and one eager expansion, without terminal preference.
  A failed walk yields an observable `None` and consumes the
  attempt; only stream exhaustion ends the iteration. Preserve the
  actual CPython RNG continuation and source ownership gate. Native
  time/resource exhaustion remains an explicit error. This is not
  the source's full iterative-budget TDSyn synthesis search.
- The linked property-plan seam now accepts `tdsyn`,
  `tdsyn_enumerative`, `tdsyn_backward`, `tdsyn_random`, alongside
  ordinary `enumerative` and `random_search`. Each exact argument
  position, specialised type and configured backend has its own
  persistent stream, including the two equivalent source aliases.
  Trial rotation never resets another backend's stream. Failed
  random attempts count against the same source attempt bounds,
  and every accepted input passes the actual whole-type and
  dependency-sliced executable validation gate. Named one-action
  PBT continuations, public one-step synthesis, lazy input mode,
  full iterative constructor lanes/fitness orchestration and
  public product backend scheduling remain separate stages.
- PATH-absent focused differential: **404 actual source search
  comparisons** (294 earlier + 110 TDSyn input streams): 28
  `tdsyn`, 26 `tdsyn_enumerative`, 28 `tdsyn_backward`, 28
  `tdsyn_random`. All 110 new streams compare exact ordered
  terms/failed attempts, stop state and RNG witness. Across the
  ordinary and TDSyn streams there are 586 candidate terms and 73
  explicit failed random pulls, 140 stopped streams. Existing 8
  real joint streams yield 38 products in 39 attempts. The earlier
  two independent nonunique SMT sequences (17 native versus 12
  source terms) retain their separate source type/runtime checks
  rather than being reported as exact equality.
- **33 actual linked property plans** (18 new, 31 ready, 206
  checked argument values, two bounded exhaustion results); 120
  additional checked argument values including alias-specific
  rotation and all six configured backend names. The 111 scalar
  sampling queries/2,231 independently checked values and prior
  nonunique scalar/property evidence remain. Both final PATH-absent
  smoke scripts pass. **301 required-LLVM Rust tests** pass
  (three new: distinct pop bound, observable random failure, exact
  root eliminator identity); all-target/all-feature build, strict
  Clippy/fmt pass. Both boxed stream states keep the sampler enum
  small without changing behavior. **235 focused frozen-source
  Python tests** pass (enumerative/random, native QTT, PBT backend
  and validation, TDSyn direction, expansion and candidate dedup).
- Hosted exact checkpoints 74 and 75: Rust and Docs workflows
  passed. Checkpoint 75 Python run 52840419453: 32 failed, 7,550
  passed, 303 skipped, 30 subtests; 31 cvc5 1.5.0 construction
  failures and one scikit-learn 1.10.0 removed
  `PassiveAggressiveClassifier` import failure. The checkpoint
  74 imported-class identity failure did not recur; optional
  RL-MCTS repeats the cvc5 failure (42 passed, one failed).
  The source example shard 5 separately timed out on
  `examples/benchmarks/hakank/catalogue/wordsquare.ae`
  (600.4 seconds, exit None, 252 other examples passed).
  The exact PR base `bec02f84e8492746bb16374dd6a0e058bf59140e`
  and checkpoint 75 have identical `aeon/` tree, that example,
  Python lockfile, examples, pyproject and example runner; no
  Python code or example change in this checkpoint either. The
  timeout's precise cause is unverified and is not reported as a
  successful source check. This draft does not fix those separate
  source dependency or example issues.
- Final native machine smoke without Python in the native PATH:
  588 actual checked-source LLVM NDArray comparisons, zero
  mismatches (LLVM 19.1.7). Both installed LLVM CLI modes: 65
  exact results each, one contract guard, three unsupported,
  three resource guards and three library guards, zero mismatches
  in their stated contracts. All three generated table checks
  pass. Pre-commit passes on the final code, fixtures and
  documentation.
- Final full native differential regression: **68,532 requests,
  zero mismatches under the declared comparison contracts** (+128
  actual requests). The final aggregate ran on the boxed,
  all-feature native binary with unchanged corpus and solver
  bounds; the two prior independently validated nonunique
  streams retain their distinct sequences. No default compiler
  change, release, or merge.

## Checkpoint 77 — named one-step actions, PBT continuations and checked linked selection

- Port all twelve source named productions (`backward` plus the
  eleven source PBT action IDs) instead of aliasing the combined
  TDSyn list. Individual backward literal/close/app/abs/ordinary
  conditional and forward close reuse the actual shared family
  generation without allocating unrelated candidates. Forward
  let app/if/tapp/abs/tabs produce typed nonrecursive Rec bindings
  with the source multiplicity, original goal constraints and
  value-then-goal child order. Let-app ascribes the goal type,
  not an open formal result type. Separate lexical scope for the
  abstraction/type-abstraction value hole and the renewed goal
  keeps value formals out of the goal and the let variable out of
  the value. Reuse collision-safe GrammarScope binding; use
  exact Python 3.12 Unicode 15 identifier and source infix-name
  selection for forward type-application, instantiate each
  selected polymorphic declaration with existing concrete type
  universe/restricted prelude/retained-predicate logic. No
  unrelated full-library allocation or fallback.
- Native PBT `OneStepInputStream` consumes the source's one eagerly
  generated list in order. Raw initial hole for backward_abs,
  leading abstracts preopened otherwise. Expand each sibling
  only after the previous bounded TDSyn continuation is exhausted;
  preserve initial action depth, exact scopes and constraints,
  independent per-sibling dedup and pop/worklist bounds, and one
  native hard deadline. All eleven named input backends have
  independent persistent streams under the same argument
  specialization, rotation, attempt budget and actual whole-type
  and executable dependency-slice acceptance gate. Exhausted
  directions, including scalar context with no usable values,
  cannot silently switch backend or accept a partial input.
- Separate the public demonstrative one-step consumer. Check the
  surrounding/root ownership gate, scan the action's actual ordered
  list for a validated complete candidate, otherwise retain the first
  feasible partial and rename its remaining holes in source order
  to `<function>_goal_<index>` using identity zero. Do not start
  any continuation for that public operation. The native
  `CompilationSession::synthesis_one_step_site` seam validates the
  actual single linked ordinary hole through whole enclosing QTT,
  bounded CNF and whole-program checking. The full public product
  still needs typeclass component expansion, validation constructor
  sharing, optimization/fitness and CLI/LSP orchestration; this
  single-site seam is not a claim of full backend cutover.
- Focused PATH-absent search/walk/joint differential: **551 requests**
  (404 previous + 99 exact named continuations + 39 distinct public
  single-step selections + 9 actual linked single-site selections).
  The named streams emitted 147 candidate terms, with positive
  output in every named family. Public direct: 11 complete, 20
  renamed partial, eight no-candidate outcomes. Linked single site:
  four complete, three partial, two no-candidate outcomes. Total
  input candidate terms 733, 73 observable failed random pulls,
  215 stopped streams; existing eight real joint products requests
  still yield 38 products/39 attempts. Previous nonunique SMT
  comparison (two streams, 17 native versus 12 source terms)
  retains independent source type/runtime checks, not exact order
  equality.
- **56 actual linked property plans** (23 new, 45 ready, 246
  independently checked argument values, 11 explicit unsupported/
  exhausted results). New actual source-backed cases include
  function-valued backward_abs, forward let type application on
  real ADT inputs, alias/mixed-backend rotation, and the explicit
  bounded exhaustion of backward_lit on a refinement outside the
  literal family and forward_let_app in tested ADT contexts.
  Retain earlier 111 scalar queries/2,231 values and independent
  nonunique scalar/property evidence. All 23 new plans compare
  the actual source result, not a substituted backend. Both final
  PATH-absent smoke scripts pass.
- **305 required-LLVM Rust tests** pass (four additional tests:
  value/goal scope separation, independent per-production count,
  actual public validator selection, and partial renaming without
  continuation plus printable identifier filtering). All-target/
  all-feature build, strict Clippy/fmt pass. 235 focused independent
  frozen-source Python tests pass (enumerative/random, native QTT,
  PBT validation/backends, TDSyn direction/expansion/dedup).
- Independent native checked-source LLVM NDArray smoke: 588 actual
  machine comparisons, zero mismatches (LLVM 19.1.7). Both installed
  LLVM CLI modes: 65 exact results each, one contract guard, three
  unsupported, three resource guards and three library guards, zero
  mismatches under the declared contracts. All three native generated
  table checks pass, including the expanded Unicode identifier table.
  Pre-commit passes on the final code, differential fixtures and
  documentation.
- Exact hosted checkpoint 76 Rust and Docs workflows succeeded. Python run 52851802785
  completed with the same 32 failures, 7,550 passes, 303 skips and
  30 subtests: 31 cvc5 1.5.0 construction failures and one
  scikit-learn 1.10.0 removed classifier import, plus the separate
  optional RL-MCTS job (same cvc5 failure, 42 passes). All source
  example shards succeeded, including the shard that previously
  timed out on wordsquare.ae; the earlier timeout cause is still
  unverified. These remain source CI issues separate from the
  migration. Checkpoint 77 changes no Python production implementation,
  default compiler, dependency lock, or source examples.
- Final full native differential regression: **68,702 requests,
  zero mismatches under the declared comparison contracts** (+170
  actual requests). The two previously separately characterized
  nonunique sequences retain their distinct model choices, not
  ordered model equality. All original corpus entries and unchanged
  solver bounds are retained. The draft stays nondefault and unmerged.

## Checkpoint 78 — native complete assessment, static fitness and full TDSyn search

- Port source constructor sharing and validation-only recursive
  preparation. Only pure registry-recognized data trees share
  intermediate constructor values; name an already applied
  curried head before a nested constructor argument, preserve
  exact evaluation order and original locations/metadata, use
  fresh unrestricted lets and keep original Arc if unchanged.
  Recursive validation copies keep sharing inside original
  branches, abstractions and binding value/body scopes. Root
  sharing in TDSyn complete assessment is the actual offered
  candidate, as in the source; check the surrounding QTT gate
  before and after the changed root.
- Native complete assessment uses the typed immutable source
  cache key, removing locations only and preserving annotation
  types, exact identities, bit-exact float values, bool/int
  distinction, refinements, multiplicities and recursion
  metadata. Bounded key construction bypasses rather than
  rejects a candidate. Problem-local bounded LRU refreshes
  duplicate keys, caches definitive accepted scores and
  rejected ownership/validation, retries inconclusive queries
  or worker/evaluation failures, and captures key before
  sharing. A first valid no-objective result returns without
  remembering its key. Separate hard timeout/resource errors.
  Not a claim of full source session-wide proof memoization.
- Shared strict mixed-direction Pareto archive preserves order
  and first duplicate score, rejects nonfinite scores, handles
  dimension mismatch, and uses the actual seeded CPython RNG
  to pick a member. Source ordinary `drive_candidates` assesses
  the first pull even at zero budget, first valid with no
  objectives, otherwise returns the archive selection. Static
  size fitness counts expression occurrences including wrappers,
  not types/metrics/metadata; captures actual original hole
  paths in each owning definition and measures only replacements.
  No user-code execution for static size.
- Full source eager TDSyn enumeration now has the actual FIFO/
  deepest-constructor lane, visited ticket, alternating guided
  turns, suspended root refined eliminator siblings and recursive
  deeper case-arm guidance. Each restart increments source
  iteration and uses the five-lane ordering with correct
  eligible-lane shuffles. Structural hole selection gives
  arrows priority and otherwise last structural hole. Assess
  initial/child actual joint leaf models without suppressing the
  remaining productions or incomplete continuations. The
  separate full random eager/lazy loop uses source local
  CPython walk RNG and probabilistic restart, structural holes
  before scalar selection, eager assess-all before constructor-
  biased choice, and lazy one demanded actual production with
  failed complete walk restart. Neither full backend aliases
  bounded TDSyn PBT streams. Source wall-budget termination is
  distinct from explicit native hard cancellation/resource
  errors; full TDSyn zero budget starts no search.
- Actual compiled and linked single ordinary-site assessment
  and full eager enumeration/eager or lazy random search use
  enclosing QTT, bounded CNF, validation-only constructor
  sharing, actual whole-program verification and static size or
  no declared objectives. Return real candidate and archive
  outcomes, not a scalar SMT prerequisite. Other objective
  classes are explicit unavailable at this seam; runtime/energy/
  CPU/property objective evaluation, typeclass component
  expansion, lazy full enumerative production continuations,
  product driver/CLI/LSP and other backend scheduling remain
  separate stages.
- PATH-absent dedicated source assessment/search smoke:
  **148 new actual source requests, zero mismatches**. 29
  sharing, three typed-key class comparisons, 28 Pareto, two
  size, 20 assessment cache/ownership/uncertainty, 12 ordinary
  driver, 25 full eager source search, six full random eager,
  six full random lazy, four actual compiled source explicit
  assessments and 13 actual linked full source search requests.
  49 accepted search outcomes and one zero source-budget
  stop; native guided pops eight, suspended continuations 22,
  random attempts 1,016. Compare actual ordered source complete
  assessments, invalid/duplicate/incomplete outcomes, selected
  terms, Pareto fronts, source guided heap-pops and both RNG
  witnesses where applicable. Direct linked tests cover ordinary
  refinement, linear ownership and ADT search. Earlier 551-case
  PATH-absent search smoke passes unchanged. The new dedicated
  smoke is included in the draft Rust CI workflow and full
  aggregate.
- **310 required-LLVM Rust tests** pass (five additional direct
  tests: semantic typed identity, source curried constructor
  evaluation order, mixed Pareto duplicate behavior, original
  size path, conclusive versus inconclusive cache). All-target/
  all-feature build, strict Clippy/fmt pass. 195 focused frozen
  Python tests pass (constructor validation, typecheck cache,
  TDSyn complete dedup, minimize-size, Pareto UI, TDSyn direction
  and expansion). No Python production or dependency changes.
- Final exact aggregate: **68,850 actual source differential
  requests, zero mismatches** (68,702 + 148). Two existing
  nonunique SMT sequences (17 native / 12 source distinct
  terms) independently source-type/runtime validated; not an
  assertion of ordered model identity. Independent PATH-absent
  native LLVM NDArray CPU: 588 actual machine comparisons,
  zero mismatches, LLVM 19.1.7. Installed LLVM CLI in both
  reference and native modes: each 65 exact results, one
  contract, three unsupported, three resource and three library
  guards, zero mismatches; source generator check passes.
  Prior checkpoint 77 hosted Docs passed; Rust differential
  still running when checked; Python application retained the
  32 known upstream dependency failures (31 cvc5 API, one
  scikit-learn removed class) and optional RL MCTS failure.
  No claim of full application parity or cutover readiness.

### Checkpoint 79: deterministic lazy full TDSyn enumeration

- The full source enumerator now selects the real deterministic
  lazy generator when requested, not eager expansion and not
  the already-ported randomized lazy walk. A resumable native
  cursor retains the focal original scoped sketch and owned
  production descriptions. The source-exclusive abstraction,
  eager fold list, literal descriptions, indexed closes and
  applications, delayed abduction or ordinary conditional,
  and independent forward variable/function-pair iterator
  execute in source demand order. Later siblings neither
  allocate new holes nor perform candidate checking/Horn
  inference until demanded; ordinary unsupported action
  errors isolate the affected direction, while native hard
  resource/timeout status stays explicit.
- The full fair loop enqueues the pending lazy cursor using
  the original constructive flag at each yielded child, before
  complete/SMT assessment and ordinary/guided child insertion.
  Resume exactly one child per turn. Source eager suspension of
  root eliminator or recursive incomplete siblings is not
  applied in lazy mode. The shared FIFO/constructor heap,
  visited tickets, scoped QTT, source hole selection and
  typed complete assessment cache remain in use. No RNG draw
  or expansion shuffle in deterministic lazy mode. The linked
  real single ordinary-site compiler seam now respects lazy
  enumerative mode with actual native whole-program checking.
- Existing PATH-absent assessment/search smoke expanded:
  **210 actual source requests, zero mismatches**, 62 new:
  30 direct lazy-prefix observations (limit zero, first,
  several, exhaustion, both/backward; Bool, Int and recursive
  constructor components) including exact fresh allocator
  deltas, term/depth/hole count and unchanged RNG; 25 full
  deterministic lazy fair-search requests, including source
  zero budget; seven actual compiled linked lazy enumerations.
  Across all search modes 80 accepted and two source-budget
  stops, 16 guided heap pops, 22 eager suspensions, 1,016
  random attempts; lazy itself adds eight guided pops and
  zero eager suspensions. Full linked cases include scalar
  refinement, linear variables, ADTs and recursive metadata.
- **312 required-LLVM Rust tests** pass (two new direct tests:
  first demand leaves later sibling allocations untouched,
  abstraction is the exclusive backward production). 154
  focused original Python tests pass (TD search expansion,
  direction, typed cache, recursion/abduction, two long list
  or Synquid tests deselected). No Python production or
  dependency changes. Full aggregate in progress at writing.
  Runtime numeric/mandatory/property and resource fitness,
  typeclass expansion, joint candidate products/backend
  scheduling and public product integration remain.
- Final exact full differential: **68,912 actual requests,
  zero mismatches** (68,850 + 62); two existing nonunique
  SMT streams independently validated (17 native / 12 source
  distinct terms, not ordered equality). Independent machine
  smoke: 588 actual checked-source NDArray CPU calls, zero
  mismatches, LLVM 19.1.7. Installed LLVM CLI reference and
  native-only modes each 65 exact results, one contract, three
  unsupported, three resource and three library guards, zero
  mismatches. Previous 551-case PATH-absent grammar/walk
  smoke passes unchanged. All-target/all-feature build,
  strict Clippy/fmt, generated-table checks and pre-commit
  pass. Preceding checkpoint 78 hosted Rust and Docs workflows
  passed; Python full suite retained 32 upstream dependency
  failures (31 cvc5 construction API, one scikit-learn removed
  class; 7,551 passed, 302 skipped, 30 subtests) and optional
  RL MCTS the same cvc5 failure. No Python source change or
  claim of complete product migration.

## Checkpoint 80 — native bundled numeric and mandatory runtime fitness

- Replace the linked single ordinary-site size-only scorer with the
  actual native bundled source runtime objective plan. Retain the
  previous whole-QTT/CNF and verification-only constructor-sharing
  validator, actual complete-assessment cache, and all four TDSyn
  search modes. Numeric expression/example/CSV/constraint metadata
  and mixed static size are scored; property and CPU/energy
  objectives stay explicitly unavailable, not approximated. The
  source strict satisfaction-only runtime/property gate is unchanged.
- Problem-local evaluator prebinds the original exact target prefix
  once before assessing candidates and retains actual closure
  environment IDs and shared mutable arrays. An earlier open
  prefix defers prebinding to each complete candidate; size-only
  or no objectives do not evaluate even a failing prefix.
  Runtime binding budget remains a native hard guard across
  retained frames; no source memory or timing equivalence claim.
- Mandatory requirements first, raw comparison to zero and
  zero vector dimensions. Dependency slicing and most-recent
  source-equal program cache share actual computed bindings or
  ordinary helper failures through requirements/objectives; do
  not reuse candidate values across different programs. With no
  requirement the source entire suffix is walked before conversion,
  including unrelated failures. Finite nonzero error objectives
  are genuine scores, not hard specification rejection. Metadata
  vector order, actual scalar/sequence conversion and normal
  rejection vs unsupported/timeout/resource distinction retained.
- Python 3.12 numeric conversion tests preserve exact float bits,
  finite signed zero and huge-integer overflow, list/tuple dimension
  and singleton rules, malformed numbers, underscores, Unicode 15.0
  decimal digits, and actual list subclass vs custom NDArray/view
  identity. No fabricated NumPy/scoring behavior. Restricted native
  scalar expression AST supports real list and numeric tuple
  displays with lexical dependency reads; string-tagged tuple
  displays, including computed tags, cannot bypass the registry
  checked constructor ABI. No arbitrary Python execution.
- Dedicated PATH-absent assessment/search smoke **454 actual
  source requests, zero mismatches**: 244 new including 179
  real CPython scalar/vector conversions (all Unicode 15.0
  decimal-zero blocks), 53 actual repeated bundled evaluations
  (exact result bits, prefix/suffix output and binding order,
  requirement-first rejection, failing prefix, shared alias
  mutation, source cache, dynamic prefix, invalid dimensions,
  actual managed Array vs NDArray/read-only views); 12 actual
  checked-source linked numeric/mandatory mixed-objective
  assessments (expression/min/max, examples, CSV, size,
  require-only, multi-objective Array/native literal, require
  plus vector). Source constraint metadata directly scored as
  expression without claiming additional decorator/backend coverage.
  315 required-LLVM Rust tests pass (three new direct tests)
  and restored constructor registry guard including dynamic tag.
  63 original focused Python tests passed, five skipped; prior
  strict scalar runtime specification and native execution
  smokes pass. Final full aggregate in progress at writing.
  No Python production or dependency changes.
- Final exact full differential: **69,156 actual requests,
  zero mismatches** (68,912 + 244). Two existing nonunique
  SMT streams independently validated (17 native / 12 source
  terms, not ordered equality). Independent machine smoke:
  588 actual checked-source NDArray CPU calls, zero mismatches,
  LLVM 19.1.7. Installed LLVM CLI reference and native-only
  modes each 65 exact results, one contract, three unsupported,
  three resource and three library guards, zero mismatches.
  Installed normal CLI: 49 exact, one error class, five guards
  and two cache cases, zero mismatches. Required LLVM tests,
  all-target/all-feature build, strict Clippy/fmt, generated
  tables and final pre-commit pass. Prior checkpoint 79 hosted
  Rust and Docs workflows passed. Python full suite retained
  32 known upstream dependency failures (31 cvc5 construction
  API, one scikit-learn removed class; 7,551 passed/302 skipped/
  30 subtests), optional RL MCTS same cvc5 failure. Example
  shard 5 again timed out checking wordsquare.ae (600.4 seconds,
  252 passed), as previously observed in checkpoint 75.
  Python production remains unchanged; no merge or cutover.

## Checkpoint 81 — native fixed property fitness at a linked site

- The actual single-hole linked assessment constructs the deterministic
  native property sampling plan once, selects only relevant properties
  reaching the open function, and appends minimized failure-count goals
  in source order without modifying the metadata used for QTT/CNF or
  whole-program validation. A property unrelated to the target does not
  block assessment. Preparation failure, unsupported input and hard
  resource/timeout states remain explicit.
- Source correspondence: `property_corpora_for_target` and
  `make_property_fitness` in `aeon/synthesis/pbt/runner.py`;
  `entrypoint.py` appends synthesis-local goals, and
  `fitness_eval.make_bundled_fitness_evaluator` scores the ordered
  vector after mandatory checks and numeric helper collection.
  Call spines are prepared once; the actual prefix is evaluated anew
  per property and candidate (not the cached problem-level numeric
  prefix), then each case executes the full suffix. Property-only
  scoring does not prebind the numeric prefix. False, non-Bool and
  ordinary per-case errors contribute finite counts. Hard native
  faults remain unscored, prefix exceptions invalidate the candidate,
  and strict property satisfaction retains per-case observations and
  ordinary error outcomes separately. No fake satisfaction gate,
  duplicate CPU measurement or Python runtime path.
- Source characterization: 16 new repeated fixed corpus requests
  (five candidate invocations each) use actual source
  `make_property_fitness`, checking scores, printed effects, exact
  prefix binding order, mixed numeric/size/mandatory goals, repeated
  candidates, ordinary exceptions and non-Bool returns. Eight new
  actual linked source requests use actual source
  `property_corpora_for_target` and `make_property_fitness`, including
  Bool/Int and refined inputs, multiple relevant properties, irrelevant
  properties (also unavailable input type), mixed and mandatory goals.
  Source runtime sampler and strict gate remain independently tested.
  The dedicated PATH-absent assessment/search smoke has **478
  requests, zero mismatches** (454 + 24). Required LLVM Rust suite:
  **316 tests passed**, including a new hard-fault/prefix distinction
  test. 91 focused original Python tests passed, one skipped.
  Existing strict scalar runtime specifications (104 actual checked
  source candidates) and solver-selected runtime checks (13 queries,
  26 candidates) passed, as did 21 runtime and 17 refinement/precheck
  native execution smokes. Independent LLVM machine smoke: 588 actual
  NDArray checked-source calls, zero mismatches, LLVM 19.1.7.
  Both native installed LLVM CLI modes: 65 exact results each plus
  contract/unsupported/resource/library guards. Normal installed CLI:
  49 exact, one error class, five guards and two cache cases.
  Strict all-target/all-feature build, required LLVM tests, Clippy,
  format, generated tables and pre-commit passed. No Python
  production/dependency changes. Remaining: real resource objectives,
  typeclasses, joint products/backends and product CLI/LSP/GPU/public
  integration; no merge or cutover.
- Checkpoint 80 hosted Docs and all example shards (including shard 5)
  succeeded; Python full-suite remained at 32 known upstream
  dependency failures (31 cvc5 construction API and one removed
  scikit-learn class; 7,551 passed/302 skipped/30 subtests);
  optional RL MCTS had the same cvc5 failure and 42 passing tests.
  Rust hosted workflow still running at 02:56 UTC.
- Final exact full differential: **69,180 actual requests, zero
  mismatches** (69,156 + 24). Two existing nonunique SMT streams
  independently source-validated (17 native / 12 source terms),
  not ordered equality. Full aggregate completed 03:01 UTC.

## Checkpoint 82 — native CPU-time and energy fitness

- Source correspondence: `aeon/synthesis/resource_meters.py`
  and `fitness_eval._eval_goal` / `make_bundled_fitness_evaluator`.
  The CPU meter observes real process CPU time around one completed
  native evaluator thunk; no wall-time/count substitute. POSIX
  process clock on Linux/macOS, Linux actually verified here,
  unsupported elsewhere until ported. Process-wide energy backend
  selection is cached: readable immediate Linux `intel-rapl:*`
  `energy_uj` files, otherwise the source 15-W CPU-time proxy.
  Real RAPL deltas are package-wide, not attributable per process;
  negative individual deltas clamp to zero, no wrap correction.
  A selected powercap backend reenumerates paths for each measure,
  reads the same paths before and after the thunk, then sums. A
  later read failure cannot trigger fallback or rerun. Read-only
  host access, no elevation. Here the host powercap directory is
  absent; real proxy executed, not hardware energy measurement.
- Native resource goals execute the full fresh suffix using the
  actual cached/dynamic lexical prefix and helper tail, not
  previous cached numeric helper results. Mandatory checks and
  expression collection retain source order, resource goals retain
  their positions in the objective vector, and real evaluation
  exceptions/hard native faults do not become scores. The single
  linked-site preparation also merges non-size objectives on
  separate benchmark functions in source metadata order, exactly
  deduplicating goals without changing the verifier metadata.
- Independent source comparisons now distinguish exact deterministic
  results from genuine nondeterministic measurement observations.
  32 new requests: 13 controlled temporary powercap/proxy fixtures
  (actual source/native counter reads, selection, clamped sums,
  missing/malformed counters, pre/post failures, one invocation or
  no invocation, large counters); one real host CPU and energy
  backend observation; nine direct repeated bundled resource
  scenarios (mandatory order, numeric/size mixing, effect order,
  duplicate candidate remeasurement, invalid dimensions, ordinary
  exceptions); nine actual single-candidate compiled linked source
  assessments (including external benchmark and property objective).
  Independent real resource values must be finite and nonnegative,
  while deterministic score bits, effect/binding order, structure,
  dimensions and rejection class are compared exactly. No claim
  of identical CPU or energy bits or multi-candidate noisy Pareto
  ranking. Dedicated PATH-absent smoke **510 requests, zero
  comparison-contract mismatches** (478 + 32). 317 required LLVM
  Rust tests passed, including real clock/busy work and exception
  propagation. 29 focused original Python tests passed, 10 skipped.
  Existing runtime specification smokes unchanged: 247 actual
  property trials, 104 scalar checks, 26 solver-selected candidate
  checks (13 queries); runtime/precheck 21 + 17.
- Normal installed CLI 49 exact, one error class, five guard and
  two cache cases; both LLVM CLI modes 65 exact results each plus
  contract/unsupported/resource/library guards. Strict all-target/
  all-feature build, required LLVM tests, Clippy, formatting,
  generated tables and pre-commit passed. No Python production
  or dependency changes. Full deterministic-budget product mode
  is still not ported (source rejects resource objectives in that
  mode); typeclass component expansion, joint products/backends
  and product CLI/LSP/GPU/public integration remain.
- Checkpoint 80 hosted Rust and Docs succeeded. Checkpoint 81
  hosted Docs and all example shards succeeded, Python full
  suite remained at the known 32 dependency failures (31 cvc5
  constructor API, one removed scikit-learn class, 7,551 passed,
  302 skipped, 30 subtests), optional RL MCTS same cvc5 failure
  and 42 passing tests; hosted Rust still running at 03:45 UTC.
- Final full differential: **69,212 actual requests, zero comparison-
  contract mismatches** (69,180 + 32, including the explicitly
  nondeterministic measurement invariants detailed above). Two
  existing nonunique SMT streams independently validated (17 native /
  12 source terms), not ordered equality. Independent LLVM machine
  smoke: 588 actual checked-source NDArray calls, zero mismatches,
  LLVM 19.1.7. Full aggregate completed 04:04 UTC.

### Checkpoint 83 — native synthesis typeclass universe and dictionary resolution

- Ported the backend-independent evidence-selection portion of
  `aeon/synthesis/typeclasses.py` to `synthesis_typeclasses.rs`: ordered
  finite type universe (scoped variables first, goal, reverse concrete
  lexical bindings, primitive types, declaration order; every mentioned
  constructor prefix and nested argument), recursive refinement/abstract
  predicate erasure, preserved multiplicities and function binders; the
  source scoped kind check. Rigid names, repeated matches, higher-kinded
  constructor head/suffix matches, kind variance, and ordered partial
  substitutions retain source behavior. The exact core alpha comparator
  is shared with the existing tactic implementation, not Rust Eq/Hash.
- Dictionary classes come only from actual typeclass declarations, with
  registered dictionary-constructor spellings and excluded owners removed
  from admissible evidence. Reverse lexical value precedence, given-only
  projection before global resolution, forward provider declaration order,
  ordered remaining type arguments from the finite universe, recursive
  prerequisites, same-goal trail, nondecreasing repeated-provider guard,
  and success caching are native. Actual checked terms use the source
  lightweight `check_type` sequence (wellformedness, core checker, whole
  native entailment), not a shape test or the separate diagnostic/QTT
  driver. Source deadline expiry returns no evidence; native solver
  unknown/deferred and explicit resolution resource/depth limits are
  unverified errors rather than false success. Native cache keys preserve
  source stable repr distinctions; unstable placeholder identity is not a
  claimed equivalence (not present in this corpus).
- Added `synthesis_typeclasses_differential.py` to the full differential
  and the dedicated PATH-absent CI smoke. 80 actual independent Python
  requests: 27 ordered universe comparisons (including lexical shadowing,
  missing kind variables, function types/locations, partial applications);
  26 matcher comparisons (success and partial failure substitutions);
  27 repeated dictionary sequences with **49 resolved and 169 unresolved
  goals** (including local projection versus global value, two-level
  recursive prerequisites, unconstrained remaining type arguments, growing
  and cyclic requirements, malformed/non-class targets, constructor
  exclusion, owner exclusion, refined dictionary rejection, cache hits
  and expired deadline). Exact types, terms, locations, identifiers,
  substitution order and fresh-count deltas matched; zero mismatches.
  319 required LLVM Rust tests passed (including two new native
  unit tests); 87 focused original Python typeclass/synthesis tests passed.
- This is the evidence-selection leaf, not yet native method alias
  publication or full native typeclass synthesis. Next: port actual
  `prepare_typeclass_components` specialization (early constraint failure,
  dictionary discharge, ordinary binding and calls on original values),
  source alias IDs/order, and expansion before candidate QTT, validation,
  assessment/runtime/evaluation and return. Integrate with real compiled
  contexts and single-site TDSyn; joint per-hole expansion follows.
  Joint products/backends, deterministic-budget product mode and public
  integration remain. No Python production or dependency edits.
- Final full differential: **69,292 actual requests, zero comparison-
  contract mismatches** (69,212 + 80; the two pre-existing nonunique
  SMT streams independently validated, 17 native / 12 source terms).
  Independent PATH-absent typeclass smoke matched all 80. Normal installed
  CLI: 49 exact, one error class, five guard, two cache; both LLVM CLI
  modes: 65 exact results each plus contract/unsupported/resource/library
  guards. Independent LLVM machine smoke: 588 actual checked-source
  NDArray calls, zero mismatches, LLVM 19.1.7. Strict all-target and
  all-feature build, required LLVM tests, Clippy, formatting, generated
  tables and final pre-commit passed. Full aggregate completed 04:56 UTC.
- Checkpoint 81 hosted Rust and Docs succeeded. Checkpoint 82 hosted
  Docs and all 16 example shards succeeded, Python full suite had the
  same 32 dependency API failures (31 cvc5 construction, one removed
  scikit-learn class; 7,550 passed, 303 skipped, 30 subtests);
  optional RL MCTS had the same cvc5 failure and 42 passing tests.
  Checkpoint 82 hosted Rust was still in progress at 04:56 UTC.

### Checkpoint 84 — native typeclass method specialization and linked synthesis

- Completed the source method component preparation and alias-expansion
  layer in `synthesis_typeclasses.rs`: owner-specific local givens and
  explicit exclusion set, finite ordered type arguments, earliest
  well-kinded dictionary pruning, recursive checked discharge through
  actual dependent substitution, ordinary alias bindings with exact
  fresh IDs, and fully applied calls drawn solely from the original
  concrete variables. Publish each alias and check available calls
  before the next type instantiation (source generator/freshness order).
  Empty/expired/missing-class contexts remain unchanged. Exact sequential
  source term substitution respects scope and holes. The final source
  Boolean-identity simplifier preserves bindings, source fields,
  nonidentity branches and refinement argument; no evaluation or inlining.
- Connected prepared grammar scopes to actual `CompilationSession`
  single-site full eager/lazy enumerative/random search and linked fixed
  candidate assessment. Typeclass preparation uses the source wall
  budget and subtracts elapsed time before search. Raw aliases remain
  in backend cache/event/archive evidence. Their expanded Core reaches
  original whole-program QTT feasibility, final verifier, bounded CNF,
  runtime mandatory/numeric/property/resource/size fitness; the selected
  result expands, is checked against the original program again, and
  is simplified. Inconclusive native final validation is explicit error.
  No alias is returned as the selected expression.
- Added 30 actual source preparation requests to the existing dedicated
  PATH-absent typeclass smoke and aggregate (110 total): **67 aliases,
  268 expanded terms, 201 simplification outputs**, with exact definition
  and context order, type/term/location/binder IDs, fresh increments and
  scope behavior. Missing or excluded dictionaries/owners, lexical
  shadowing, repeated and multiple arguments, recursive prerequisites,
  superclass evidence, unrelated type arguments, higher kinds and
  partial constructors, time expiry, and non-class declarations.
- Added eight actual compiled linked source/backend requests to the
  existing PATH-absent assessment smoke (518 total): generic Convert
  eager/lazy enumerative/random selection (4), higher-kinded Pointed Box
  eager/lazy (2), a refined Squares alias with actual numerical/size
  fitness (49 and 6 exactly; invalid/score/duplicate events), and a
  linear Combine alias that uses one linear argument twice (ownership
  rejection) followed by a valid two-distinct-argument alias. The source
  differential directly invokes the actual Python preparation, backend
  search, whole validator and bundled evaluator; exact alias IDs and
  lexical IDs, search summaries, scores, and expanded selected result
  matched. The test deliberately distinguishes raw backend evidence
  from returned expanded terms. 320 required LLVM Rust tests and 87
  focused original Python tests passed.
- This connects the single-site native backend seams, not yet the whole
  public product entrypoint: source fitness-helper shadowing and excluded
  intrinsics scope preprocessing, joint per-hole typeclass preparation/
  expansion and atomic products, other backends, output/PBE hooks,
  deterministic-budget product mode and public CLI/LSP/GPU remain.
  No Python production or dependency changes.
- Final full differential: **69,330 actual requests, zero comparison-
  contract mismatches** (69,292 + 38, including the 30 preparation and
  eight compiled linked requests). Two pre-existing nonunique SMT streams
  independently validated (17 native / 12 source terms). Finalized
  PATH-absent typeclass and assessment smokes: 110 and 518 respectively,
  zero mismatches; explicit final no-alias, expected score and QTT
  outcomes asserted for all eight linked fixtures. Normal installed CLI:
  49 exact, one error class, five guard, two cache; both LLVM CLI modes:
  65 exact results each plus contract/unsupported/resource/library guards.
  Independent LLVM machine smoke: 588 actual checked-source NDArray
  calls, zero mismatches, LLVM 19.1.7. Strict all-target and all-feature
  build, required LLVM tests, Clippy, formatting, generated tables and
  final pre-commit passed. Full aggregate completed 06:08 UTC.
- Checkpoints 82 and 83 hosted Rust and Docs succeeded. Checkpoint 83
  hosted Python: all 16 example shards and 28/30 jobs successful; full
  suite had the same 32 dependency API failures (31 cvc5 construction
  and one removed scikit-learn class; 7,551 passed/302 skipped/30 subtests).
  Optional RL MCTS had the same cvc5 failure and 42 passing tests.

### Checkpoint 85 — native source scope preprocessing and joint typeclass proposals

- Ported `aeon/synthesis/scope.py` in `synthesis_scope.rs`. All non-size
  goal function names, example helpers and cluster names contribute by
  source spelling, deduplicated and sorted; only present variable,
  uninterpreted and reflected bindings receive ordinary appended
  zero-ID `Unit` shadows (no fresh allocations). Excluded executable
  names are exactly `native`, `native_import`, `print`, `$`, and
  `__index__`, only for the same three binder categories. Logical
  refinement/typevar/constructor entries and original scope remain
  intact. Unchanged context retains cache identity, changed scope preserves
  trusted names. Applied scope preprocessing to linked single-site
  fixed candidate assessment and full search before typeclass preparation;
  validation and fitness still use the original whole linked context.
- Added 30 actual source scope requests (10 cases in shadow/exclusion/
  combined modes), comparing exact sorted helper sets, original
  and derived ordered context rows including reflection bodies, constructor
  flags and arguments/kinds/refinement foralls, ordinary concrete and
  variable ordering. 615 original and 574 resulting rows matched, including
  hidden/absent/size-only helpers, mixed metadata, Unicode sorting, duplicate
  source spellings, and logical/type binders sharing intrinsic spellings.
  Dedicated PATH-absent typeclass/scope smoke **140 comparisons, zero
  mismatches** (110 + 30). The eight linked single-site typeclass
  fixtures now explicitly invoke source shadowing/filtering too; complete
  518-request PATH-absent assessment/search smoke still matches.
- Joint random products: all actual linked hole specs prepared in source
  target order, using all open owners as the exclusion set, explicit
  per-hole owner, original source scope preprocessing, single preparation
  deadline and fresh allocator, before recursive backend context prep.
  Preparation charges the proposal seam's separate hard timeout. Each
  partial and complete product expands every sibling using its own
  definition set, then sequentially substitutes in original program order
  and runs whole-program QTT. Returned `products` are expanded ownership-
  feasible proposals; `raw_products` are the original grammar trace.
  Wrong arity is explicit failure. Failed walks still restart the entire
  product, not reuse failed siblings.
- Four new actual compiled linked source joint requests (two seeds for
  generic Convert, linear Combine and two Consume holes sharing one
  linear argument); independent source actual typeclass preparation and
  joint random iterator, exact expanded and raw terms, lexical/alias IDs
  and attempts. 16 products, 32 terms, 24 raw alias occurrences; all
  products have no aliases, Convert and Combine use the distinct local
  dictionaries, shared Consume products use exactly one linear `x` over
  both holes. All 12 joint streams (54 products/55 attempts) and entire
  PATH-absent walk/stream smoke **555 comparisons, zero mismatches**.
  322 required LLVM Rust tests and 131 focused original Python tests passed.
- Joint proposal scope/QTT is not a final joint solution or score: source
  derived joint property-goal metadata (including its helper shadowing),
  complete atomic whole validator, typed-program cache, bundled
  joint/runtime/Pareto driver and result revalidation are next. Other
  backend scheduling/product deterministic-budget mode and public
  entrypoint/CLI/LSP/GPU/output/PBE remain separate. No Python production
  or dependency edits.
- Final full differential: **69,364 actual requests, zero comparison-
  contract mismatches** (69,330 + 34: 30 source scope plus four linked
  joint typeclass streams). Two pre-existing nonunique SMT sequences
  independently validated (17 native / 12 source terms). Finalized
  PATH-absent typeclass/scope, walk/stream, and assessment smokes 140,
  555 and 518 respectively, zero mismatches; explicit raw-alias and
  expanded/no-alias/local-evidence/linear-use assertions on all four
  new joint streams. Normal installed CLI: 49 exact, one error class,
  five guard, two cache; both LLVM CLI modes: 65 exact results each plus
  contract/unsupported/resource/library guards. Independent LLVM machine
  smoke: 588 actual checked-source NDArray calls, zero mismatches,
  LLVM 19.1.7. Strict all-target and all-feature build, required LLVM
  tests, Clippy, formatting, generated tables and final pre-commit
  passed. Full aggregate completed 07:01 UTC.
- Checkpoint 84 hosted Rust and Docs succeeded. Hosted Python: all 16
  example shards and 28/30 jobs successful; actual full suite logs
  confirm same 32 dependency API failures (31 cvc5 construction, one
  removed scikit-learn class; 7,551 passed/302 skipped/30 subtests).
  Optional RL MCTS had same cvc5 failure and 42 passing tests.

## Checkpoint 86 — native atomic joint validation and bundled assessment

- Implemented `joint_assessment.rs` and linked
  `CompilationSession::synthesis_assess_joint_candidates` for a fixed finite
  stream of raw products. Use original complete linked hole inventory/order,
  original verifier context/program, combined deduplicated metadata goals
  (including per-owner size), relevant fixed property corpus goals once,
  derived `$joint` helper-shadow scope, all open owners excluded and
  separately prepared per-hole evidence. Whole runtime anchor is the
  earliest hole-bearing definition; no pre-evaluation of siblings. This is
  the optimizing native search boundary, not the solver-specific lexical
  problem or satisfaction-only backend driver.
- Atomic checks reject wrong arity, any remaining program holes, illegal
  linear uses and invalid bounded CNF before proof/fitness. Per-hole
  component expansion and sequential substitution reproduce the actual
  whole linked source program. Validation-only constructor sharing is
  performed on raw elements before expansion, not on the runtime/size
  candidate. Problem-local 256-entry LRU proof cache snapshots the entire
  unprepared expanded typed program with locations erased only; context,
  expected type, registry and timeout configuration remain fixed.
  Inconclusive results are neither accepted nor cached. Cache unit test
  exercises positive/negative reuse, eviction, bypass and inconclusive
  results. Bounded CNF resource limits are explicit, not ordinary rejection.
- Mandatory checks run before admission even if there are no Pareto
  dimensions; reuse bundled runtime's last-candidate dependency cache.
  Guarded scoring performs the second whole validation as source does.
  Finite nonzero optimizing CSV/example/property observations remain
  scores. Every repeated product calls validation again, even when its
  proof or numeric score is reusable. Generic native Pareto archive holds
  products directly, not synthetic Aeon term encodings. Fixed stream
  returns first valid with no objectives, otherwise seeded Pareto member.
  Final complete candidate is revalidated, raw terms simplified, and each
  expanded in its own local scope for the returned product.
- Raw fitness cache retains exact typed candidate snapshots with a bounded
  64 MiB key budget; unlike the source pool structural equality/hash
  behavior, it never conflates types. Exact pool memoization/equality
  quirks, worker static-prefix/mandatory effects and deadline scheduling
  remain unclaimed. Native timeout/resource/unsupported results are hard
  faults rather than verified outcomes. Fixed input stream is not the
  real joint random or enumerative product scheduler.
- Added 20 actual compiled source requests through original
  `_synthesize_joint`, real EvaluationPool and `native_search.drive_candidates`
  (only the supplied candidate iterator is fixed); compare raw terms,
  actual UI events/score bits and archive, expanded chosen product,
  ordered hole names/goals and actual full typechecking-cache counters.
  89 joint events (30 rejected, 59 valid). Explicit fixtures exercise
  incorrect arity/open/refinement/type, duplicate and absent linear
  consumption, per-owner generic Convert alias scope (cross-use rejected),
  shared Consume and actual size, bounded CNF with guarded scoring,
  constructor validation-only sharing without changing size, distinct typed
  annotations, per-owner size Pareto, coupled numeric min/max, relational
  property, require-only and require-plus-optimization, and finite nonzero
  CSV/examples. Dedicated PATH-absent assessment smoke **538 requests,
  zero mismatches** (518 + 20); 323 required LLVM Rust tests;
  117 focused original Python tests passed, three skipped.
- Full differential **69,384 actual requests, zero comparison-contract
  mismatches** (69,364 + 20); two pre-existing nonunique SMT sequences
  validated independently (17 native / 12 source terms). Independent
  LLVM machine smoke 588 actual checked-source NDArray calls, zero
  mismatches, LLVM 19.1.7. Both installed LLVM CLI modes: 65 exact results
  each plus guards; installed normal CLI 49 exact plus error class,
  five guards and two cache checks. Strict locked all-target/all-feature
  build, required LLVM tests, Clippy, formatting, table generation and
  pre-commit passed. Full aggregate completed 07:54 UTC.
- Checkpoint 85 hosted Rust and Docs succeeded. Python: 28/30 jobs,
  all 16 example shards; full-suite logs confirm the same 32 pre-existing
  dependency API failures (31 cvc5 construction, one removed sklearn
  PassiveAggressiveClassifier; 7,551 passed / 302 skipped / 30 subtests).
  Optional RL MCTS had same cvc5 failure/42 passes. No Python production
  or dependency edits.
- Next: use the actual native random product iterator with this atomic
  driver and source wall-budget/always-first contract, then enumerative
  product scheduling, other backends and public entrypoint. Shared
  proposal/assessment component preparation must include derived joint
  property-helper metadata. Keep validation interleaved with pulls and
  test source identity/fresh ordering. Public deterministic-budget mode,
  one-step scope/aliases, output/PBE, external backend dispatch,
  CLI/LSP/GPU/public interfaces still separate. No default switch or merge.

### Checkpoint 87 — actual joint random search and whole-program assessment

- Implemented `CompilationSession::synthesis_joint_random_search`: linked
  atomic preparation and the actual native random product iterator feed a
  single resumable whole-program assessor. The fixed product seam uses the
  same driver. Generation and assessment are interleaved using the same
  fresh allocator; no candidate list is generated ahead of validation.
  Use derived joint property-helper metadata, exact per-hole typeclass
  aliases and original lexical context, without adding TDSyn recursive
  guidance absent from the source joint random backend.
- One RNG across sites, whole-product restart after failed walks, partial
  QTT including per-site expansion and full QTT/CNF/type/require/fitness
  validation, exact typed bounded raw score cache, seeded Pareto and final
  selected product gate. Preserve prior source proof cache behavior.
  Preparation charges source allowance; source iterator checks deadline
  before site sampling; a pulled candidate is assessed even after expiry.
  Hard generation/verification/fitness limits and explicit 4096
  attempt/prefix bounds are separate; report first-valid, prefix, attempt
  or budget end without claiming the search language was exhausted.
- Added 12 actual linked source random differential requests through
  `_synthesize_joint` and actual `RandomSearchSynthesizer.synthesize_joint`
  with real source EvaluationPool, property sampling, cache and
  `native_search.drive_candidates`; only instrument site pulls and cap
  the product prefix with `islice`. Compare exact raw/expanded terms,
  goals, scores, UI events, archive, final selection, cache and attempts.
  50 events (6 invalid, 44 valid), 52 attempts including one empty
  zero-budget attempt and a failed linear-ownership walk restarted from
  scratch. Source fixture includes mandatory requirement rejection and
  success, coupled objectives, property fitness, independent sizes,
  refined literals and Boolean, per-hole Convert evidence, shared linear
  Consume, constructors and zero budget/empty prefix. All 12 targeted
  PATH-absent real source comparisons passed. New Rust test exercises
  native attempt/prefix upper bounds, zero budget and first-valid mode.
  Required LLVM Rust tests **324 passed**; 118 focused original Python
  tests passed, three skipped.
- Full aggregate **69,396 actual requests, zero comparison-contract
  mismatches** (69,384 + 12), completed 09:13 UTC. The two pre-existing
  nonunique SMT sequences were independently validated (17 native / 12
  source terms). Dedicated PATH-absent assessment smoke **550 requests,
  zero mismatches** (538 + 12). Independent LLVM machine smoke 588 actual
  checked-source NDArray calls, zero mismatches, LLVM 19.1.7. Both installed
  LLVM CLI modes: 65 exact results each plus guards; installed normal CLI:
  49 exact plus error class, five guards and two cache checks. Locked
  all-target/all-feature build, required LLVM tests, strict Clippy,
  formatting, table generation and pre-commit passed. Exact wall-time
  trace/worker scheduling and raw source structural equality/hash quirks
  remain unclaimed.
- Checkpoint 86 hosted Rust and Docs succeeded, Python 28/30 and all
  16 example shards; actual logs still 32 known dependency failures (31 cvc5
  constructor API, one missing sklearn PassiveAggressiveClassifier;
  7,551 passed / 302 skipped / 30 subtests) and optional RL MCTS same
  cvc5 failure/42 passes. No Python production or dependency edits.
- Next: connect actual ordinary single-site random and FIFO enumerative
  backends to their source `drive_candidates` contract (not TDSyn's fair
  search). The ordinary EnumerativeSynthesizer is not a JointSynthesizer
  in this source; do not invent product enumeration or silently change
  backend partitioning. Then native public dispatch and result substitution,
  product deterministic-budget mode, one-step scope/aliases, output/PBE,
  remaining backend and CLI/LSP/GPU interfaces. No default switch or merge.

### Checkpoint 88 — actual ordinary single-site random and FIFO search

- Added `CompilationSession::synthesis_single_search` for the actual
  non-TDSyn RandomSearchSynthesizer and EnumerativeSynthesizer drivers. A
  single-site stream shares the whole linked program validator, bounded
  typed proof/result caches and seeded Pareto driver with the joint path,
  but preserves the ordinary source wrapper's different contracts.
  Generation and assessment are interleaved using the same fresh allocator.
  No recursive TDSyn guidance or invented joint FIFO backend.
- Ordinary enumeration merges other functions' non-size goals onto the
  owner (source public single-site dispatch); ordinary random with external
  goals explicitly requires joint dispatch. Shadow fitness helpers before
  local derived property goals, expand the site's typeclass aliases before
  constructor sharing/proof and raw fitness cache, use original lexical
  QTT/CNF/type/require gates, and simplify the expanded chosen term.
  Validate the selected candidate again only where the actual single-site
  wrapper does (bounded CNF, required specifications, or aliases). Do not
  conflate mandatory checks with optional finite nonzero objective scores.
  Explicit tactic scripts and unsupported hard constraint goals remain
  separate backends.
- Lazy initialization means a prefix of zero pulls nothing. Source ordinary
  random starts its deadline before sampling and may yield nothing at zero
  budget; FIFO enumeration permits its first candidate, including during
  zero budget. Distinct native attempt, expansion, worklist, prefix and
  hard timeout guards do not assert exhaustion of the search language.
  Real wall-clock traces, source process-worker scheduling/cache effects and
  deterministic Python opcode accounting are not claimed equivalent.
- 27 new linked comparisons go through actual source public
  `synthesize_holes` and its `_synthesize_one`, original source random/FIFO
  generators, real EvaluationPool and native_search.drive_candidates.
  Instrument only the source sample/expansion count and cap the actual
  iterator with islice. Exact goal sequence, raw terms/UI scores, cache
  counters, Pareto archive, selected expanded term and termination:
  142 events (107 valid, 35 invalid), 71 actual random attempts and 1,793
  FIFO expansions. Fixtures cover refined first-valid, numeric and size
  objectives, require-only and require-plus-optimization rejection and
  success, nonzero property/example scores, generic Convert aliases,
  linear Consume, nested constructors, bounded CNF repeated validation,
  both zero-budget behaviors, empty prefixes and external goal merge.
  Initial combined smoke had a missing-report response; isolated batch
  returned all 27 reports. Increased the independent test-probe hard
  timeout to 60 s for these finite prefixes under concurrent CI and
  added an explicit diagnostic assertion; retained all cases. Product
  timeout remains a caller-provided independent bound.
- Final dedicated PATH-absent assessment smoke **577 requests, zero
  mismatches** (550 + 27); full differential **69,423 actual requests,
  zero comparison-contract mismatches** (69,396 + 27), completed 10:06 UTC.
  The two pre-existing nonunique SMT sequences were independently
  validated (17 native / 12 source terms). Required LLVM Rust tests
  **325 passed**; 93 focused original Python tests passed, one skipped.
  Independent LLVM machine smoke 588 actual checked-source NDArray calls,
  zero mismatches, LLVM 19.1.7. Both installed LLVM CLI modes: 65 exact
  results each plus guards; installed ordinary CLI 49 exact plus error
  class, five guards and two cache checks. Locked all-target/all-feature
  build, required LLVM tests, strict Clippy, formatting, table generation
  and final pre-commit passed. Existing CI smoke and aggregate include all
  new requests.
- Checkpoint 87 hosted Docs succeeded; Rust workflow was still running
  at 10:06 UTC. Python 28/30 and all 16 example shards succeeded; actual
  logs still report the same 32 pre-existing dependency API failures
  (31 cvc5 construction, one removed sklearn PassiveAggressiveClassifier;
  7,551 passed / 302 skipped / 30 subtests) and optional RL MCTS same
  cvc5 failure/42 passes. No Python production or dependency edits.
- Next: actual public dispatch and checked result substitution/lifting
  for explicitly selected ordinary random/FIFO (including joint random
  dispatch for multi-site or external goals), then TDSyn, other supported
  synthesizers and full source dispatch policy. Source synthesis CLI
  **prints** synthesized holes and the lifted program, rather than running
  the synthesized program by default; preserve that distinction. Verify
  the original whole linked program with exact sequential substitutions
  and distinguish the synthetic unused main tail from real open holes.
  Product deterministic-budget mode, one-step scope/aliases, output/PBE,
  remaining backend, LSP/GPU/public interfaces still separate. No default
  switch or merge.

## Checkpoint 89 — actual public ordinary synthesis and CLI

- Add `synthesis_public::synthesize`, accepting an actual accepted
  `CompileOutcome`. Extract raw top-level hole targets without consuming
  a second set of fresh names, preserve first-occurrence order and the
  original owners, dispatch ordinary random jointly for more than one
  distinct hole or goals on a separate owner, otherwise use the actual
  single-site random/FIFO source wrapper. No invented multi-site FIFO,
  tactics, hard constraints, default TDSyn, or other backend substitution.
  Distinguish source budget termination from the explicit native finite
  attempt/worklist/expansion/prefix and hard timeout guards.
- Substitute every selected expanded term sequentially into the original
  full linked program; keep only the exact synthetic main tail in the
  printed program. Independently validate the final actual substituted core
  (not a constructor-shared proof surrogate) with original context and
  registry, whole QTT/type/refinements, strict mode and bounded CNF.
  Residual user holes, unverified/unknown evidence, and native hard
  bounds cannot be successful public synthesis. Do not mark the input
  compiled artifact complete, execute the result, or change defaults.
- Actual installed CLI now supports explicit `-s random_search` and
  `-s enumerative`, budget seconds, signed arbitrary integer seed, default
  and ASCII-escaped ordered JSON hole mapping, source result display
  `Synthesized:`, `#str`, `#pprint`. No-hole and unfinished-hole failures
  have source exit 2, check mode takes precedence, equals-form synthesizer
  alone does not request synthesis for a concrete program. The default
  TDSyn and synthesis with runtime refinement contracts are not yet
  implemented and explicitly rejected. Normal concrete execution unchanged.
- Installed source CLI initially differed by exactly four fresh identifiers
  (including generated dictionary names). Used an independent source
  import trace to identify four actual `base_angle_refined_t` allocations
  while parsing the prelude `$` signature. Native
  `CompilationSession::new_cli` now parses the actual native prelude
  signatures once against its initial allocator, preserving source CLI
  raw print/alias identities. Subsequent desugar prelude parsing retains
  its independent counter; direct compiler/probe seam remains zero-seeded
  (as the leaf source oracle explicitly resets to zero).
- New installed CLI CI test, outside checkout with Python absent from
  native PATH: **21 exact source process comparisons and seven explicit
  native-unsupported guards**, zero comparison-contract mismatches.
  Compare complete result mapping, raw lifted string, pretty output,
  exit and stderr; omit only source terminal timing progress lines.
  Fixtures include first-valid random and FIFO, negative and zero
  budget, named user `?main` success/failure, synthetic main/no-main,
  actual main prints *not executed*, joint random and joint zero budget,
  external benchmark required goal and rejection, imported program,
  expanded typeclass alias, Unicode JSON, arbitrary negative big seed,
  explicit no-hole and check-mode precedence. Guard unsupported default,
  unsupported backend, multi-FIFO, runtime contracts, invalid budget and
  format, and deterministic opcode mode.
- Initial finite acceptance smoke under concurrent load reached the
  deterministic fifth Box term natively while actual source's 5 s wall
  guard ended after the fourth. Increased the positive source and target
  finite-trace test allowance to 60 s without changing callback, cases,
  or comparison. Explicit zero-budget cases unchanged. Final PATH-absent
  assessment smoke **577 requests, zero mismatches** (86 full-search
  accepted, 2 zero-budget; 1,018 random attempts). Restarted initial
  aggregate after the fixture change, and restarted the next aggregate
  when final CLI-only guard rebuild changed binary hash; final aggregate
  uses the exact verified final probe. No product timeout change.
- Locked all-target/all-feature build, strict Clippy and fmt, source
  generated tables and pre-commit passed. Required LLVM Rust tests
  **325 library + 1 CLI unit passed** with two test threads, after one
  initial concurrent hard timeout of a pre-existing recursive abduction
  test. Independent actual machine smoke **588** checked-source LLVM
  NDArray comparisons, zero mismatches (LLVM 19.1.7). Source-comparing
  and native-only installed LLVM CLI each passed 65 exact results plus
  contract/unsupported/resource/library guards. Existing installed
  normal CLI 49 exact, error class, five guards and two cache checks;
  check CLI 43 invocations (30 exact streams, 3 binder-only normalized,
  3 assertion-message comparisons); runtime-contract CLI 10 exact
  successes, 15 blame, 14 disabled, one unsupported; artifact 46 native
  invocations including 14 independent source comparisons; all passed.
- Hosted checkpoint 88 Python CI had 28/30 successes, all 16 example
  shards; actual logs retain 32 known dependency failures (31 cvc5
  1.5.0 constructor API, one scikit-learn 1.10.0 removed
  PassiveAggressiveClassifier; 7,550 passed / 303 skipped / 30 subtests).
  Optional MCTS same cvc5 constructor failure / 42 passed. Checkpoint 87
  hosted Rust and Docs success, checkpoint 88 Docs success; no Python
  production source or existing source test edits.
- Final full aggregate finished at **11:19 UTC: 69,423 actual requests,
  zero comparison-contract mismatches** (separate 21 CLI comparisons above
  are not double-counted). Two pre-existing nonunique SMT sequences
  independently validated (17 native / 12 source terms). Final probe
  checksum verified before and after the aggregate. Focused original
  Python tests: 111 passed in the full selected run with two source-only
  wall-budget failures under load (SyGuS joint optimization and imported
  typeclass TDSyn); both passed in the isolated retry after aggregate
  completion. Thus 113 original cases passed across runs; no source
  test or production dependency changes to resolve the timing failures.
- Next: actual public single-site TDSyn wrapper, including source
  recursion-context-before-typeclass preparation, real mandatory runtime
  gates and guarded revalidation (including require-only zero-dimensional
  TDSyn archive behavior), expanded final simplification and no-main
  inventory, then supported explicit/default public TDSyn variants.
  Characterize the actual source public entrypoint, not only the manually
  assembled prior linked search fixture. Partial/mutual scheduling,
  deterministic opcode budget, additional backends/PBE and full public
  API, LSP and GPU still incomplete. No merge or cutover.

## Checkpoint 90: actual public single-site TDSyn

- Added the source public single-site TDSyn wrapper, distinct from the
  earlier isolated full-search probe. Actual linked raw hole inventory
  tolerates the unused synthetic main tail and obtains the checked real
  site once. Recursive context weakening precedes typeclass aliases, as
  it does in the public source entrypoint, and alias preparation charges
  the search budget. The prior manually composed characterization
  continues to run with its original ordering.
- Whole expanded QTT/CNF check and a problem-local 256-entry exact typed
  whole-program proof cache precede actual bundled mandatory evaluation.
  The cache shares the existing bounded native typing-cache machinery;
  unknown proofs are not definitive hits. Ordinary nonzero requirement
  is definitive rejection; evaluator ERROR is inconclusive (matching
  source EvaluationPool's error accounting), not a completed-cache
  rejection. Hard native timeout/resource/unsupported evidence aborts.
  Scoring revalidates guarded candidates, source require-only retains
  the zero-dimensional Pareto archive (not ordinary first-valid), and
  bounded/require/alias selection is checked again. Expand and simplify
  Boolean conditionals even with no aliases. The final public whole raw
  QTT, type/refinement and CNF check remains independent; result is
  displayed, never evaluated or promoted to an accepted cached artifact.
- Native CLI dispatches actual TDSyn for the implicit default/--budget,
  explicit tdsyn_enumerative and tdsyn, tdsyn_random and tdsyn_backward
  with eager or lazy expansion. Keep source factory AEON_SEED for the
  persistent expansion RNG distinct from configured --seed passed by
  AeonDriver to the separate walk/Pareto RNG. Source TDSyn empty archive
  budget exhaustion is exit 2 with the source message. The earlier
  ordinary random/joint and FIFO paths remain separate; no fallback to
  Python or FIFO for TDSyn.
- Actual installed source process oracle exercises AeonDriver.synth,
  synthesize_holes, _synthesize_one, original TDSyn and EvaluationPool.
  New cases have exact stable solution mapping, linked #str, #pprint,
  stderr and exit comparisons for implicit/explicit variants and
  expansion strategies, synthetic/no-main/imports, linear and recursive
  scopes, generic typeclass expansion, factory seed, source budget
  zero/negative, bounded CNF, required acceptance, search, rejection
  and evaluator error. Actual source fixed-result size, Boolean CNF,
  require-only, nonzero property and example archive vectors are
  separately asserted; the CLI comparator omits terminal progress
  lines, not semantic output. Wall-dependent search counts and
  different timing-dependent Pareto trajectories are not asserted equal.
  Native unit tests separately check required empty-vector archive
  (no first-valid event) and repeated actual compiled native evaluator
  error (nondefinitive rejection). The intentional unsupported
  multi-site TDSyn guard replaces the old "ordinary hole unsupported"
  runtime fixture. Multi-owner/per-function first-hole scheduling,
  partial/mutual search, explicit tactics, cluster/hard constraints,
  runtime verification, deterministic opcode budgets, full PBE and
  remaining backends/public API/LSP remain explicit incomplete paths.
  Exact source per-worker isolation, worker timeout behavior, adaptation
  costs and resource/elapsed-time accounting are not claimed equivalent.
- Final exact installed native synthesis CLI: **46 source process
  comparisons (25 new TDSyn; 21 previous ordinary) and eight native
  guards, zero comparison-contract mismatches**. Native binary
  checksum verified before/after. One intermediate aggregate was
  deliberately interrupted after review found an ordinary evaluator
  error must be inconclusive rather than definitive rejection; both
  Rust wrapper and tests amended, rebuilt, and the aggregate restarted
  from the beginning with a new verified exact probe. No source test
  or production Python edits. Locked all-target/all-feature build,
  strict Clippy and fmt, generated source tables, and required LLVM
  Rust tests **327 library + 1 CLI** passed. On that same final CLI
  binary: normal 49 exact, error class, five native guards and two
  cache checks; both source-comparing and native-only LLVM modes
  65 exact results each plus contract/unsupported/resource/library
  guards; --check 43 invocations (30 exact streams, 3 binder-only
  normalized and 3 assertion-message comparisons); runtime contracts
  10 exact successes, 15 blame, 14 disabled, one unsupported; artifact
  test 46 native invocations, including 14 source comparisons. All
  passed; binary checksums verified. Pre-commit first reformatted the
  new CLI fixture only; re-staged and reran successfully.
- Hosted checkpoint 89 Docs successful and Python 28/30 successes,
  including all 16 example shards and synthesis-examples. Actual
  failing logs retain the known 32 dependency failures (31 cvc5
  1.5.0 constructor API, one scikit-learn 1.10.0 removed
  PassiveAggressiveClassifier; 7,551 passed / 302 skipped / 30
  subtests). Optional MCTS same cvc5 constructor failure / 42 passed.
  No dependency or Python production fixes under this migration.
- Independent exact final native LLVM NDArray smoke: **588 actual
  checked-source machine comparisons, zero mismatches**, LLVM 19.1.7.
  The initial independent machine run on the intermediate build was
  interrupted, and this one was completed on the verified final hash.
  Focused original Python suites: **147 passed across runs, 3 skipped**.
  The sole initially failing original imported-class TDSyn test
  exhausted its unchanged 5 s source wall budget under concurrent
  load, and passed on retry after independent machine tests finished.
  No modification of that source test or its budget.
- Dedicated PATH-absent assessment/search smoke on exact final probe:
  **577 actual requests, zero mismatches** (86 full-search first-valid
  and two budget results, 1,018 random attempts; 92 accepted, 120
  scored, 225 invalid, 71 joint invalid and 211 joint valid events).
  The previous typed/linked full-search, ordinary and joint search
  comparisons remain intact. Newly exercised installed process cases
  are separate from the probe denominator.
- Final full aggregate finished at **12:19 UTC: 69,423 actual requests,
  zero comparison-contract mismatches**. Two pre-existing nonunique
  SMT model sequences independently validated (17 native / 12 source
  terms). Verified the final probe checksum before and after the
  full run. The separate 46 installed synthesis CLI comparisons are
  not double-counted. The old Python baseline remains authoritative.
- Next: actual native non-joint independent per-function first-hole
  scheduling, retaining the original whole linked source program,
  single shared refined judgment inventory and backend RNG state.
  Characterize the exact source incomplete mapping/error when later
  holes remain, distinguish mutual/partial co-synthesis and preserve
  unsupported objective constraints on independent open sites.
  Then remaining backends/tactics, PBE/deterministic budgets, public
  API, LSP versioned apply-or-discard, and GPU. No merge or cutover.

## Checkpoint 91: public independent multi-hole scheduling

- Native public non-joint TDSyn and FIFO now implement the independent
  per-function route of actual source synthesize_holes. Compute one
  real refined hole-judgment inventory for the original linked
  program; search only each owner's first listed hole against that
  original program and scope. No eager sequential filling of earlier
  independent owners during search. Preserve actual target identity
  separately from printed name, source target order, and the source
  ungrouped-then-singleton-mutual-group ordering. Real multiple-open
  member mutual groups remain explicitly unsupported; a truly
  repeated hole identity across distinct owners is also guarded.
- Refactored the linked TDSyn scheduler so one factory-seeded
  LazyWalker persists across independent sites while clearing its
  per-problem component cache; keep separate configured walk/Pareto
  seed and per-site validation/cache/allowance. This is observable:
  actual source factory seed 4, configured seed 7, three Choice holes
  yields Choice_b / f / Choice_a; a source control constructing a new
  factory TDSyn per owner with the same original judgment inventory
  yields Choice_b / Choice_c / Choice_c. The installed actual public
  source/native fixture tests the shared-RNG result, not the control.
- The objective-free independent FIFO validator allows only the exact
  original unrelated hole inventory to remain, preserving original
  full-sketch QTT/type/refinement validation and alias expansion.
  Ordinary full single/joint and product validators still require
  complete programs. Native require/fitness is not evaluated over open
  sibling sketches. Source multi-open independent objective/property
  and multiple bounded-CNF rejection messages/exit 2 are ported.
  Joint RandomSearch remains on its original dispatch.
- The native independent driver returns a source-ordered optional
  mapping (ordinary FIFO failure is None, and later owners still
  search). TDSyn no-valid-candidate exhaustion still raises its
  distinct source error. Apply non-None terms to the original linked
  program only after the schedule is finished. Exact residual source
  names, including binder IDs, appear in exit 2 if not all real holes
  are filled; no partial display as complete, no executable/artifact
  promotion. Preserve independent final raw linked QTT/type/CNF proof.
- New actual installed-process corpus compares the original
  AeonDriver/synthesize_holes against native for implicit TDSyn,
  explicit random/backward and eager/lazy variants, FIFO including
  zero budget, real/synthetic/no-main, same text distinct identities
  and JSON overwrite order, typeclass aliases, linear contexts,
  multi-owner partials, failed first FIFO followed by successful
  second, singleton mutual-group ordering, objective/require/property
  and bounded-CNF errors, and a discriminating shared RNG ADT case.
  Source progress rows are omitted under the prior CLI comparison
  contract; source fixture checks which owners are visited and their
  order on partial/failure/singleton-mutual cases. Two native tests
  on actual compiled source check mapping leaves original sketch
  unchanged and retains later successful mapping after first None.
  True multi-open-member mutual-group guards replace obsolete
  "multi-hole independent unsupported" guards. No source production
  or test edits. Remaining mutual/relational co-synthesis, other
  backends/explicit tactics, PBE/deterministic opcode budgets, public
  API, LSP and GPU still separate.
- A first CLI test run compared the actual source and native output
  for two linear sites successfully, but its additional fixture
  assertion incorrectly expected the second body to be just y.
  Actual source and native both choose f y, retaining the original
  in-scope first function while consuming y once. Corrected that
  test assertion from actual source evidence, kept exact stdout,
  stderr and exit comparisons unchanged. No production rebuild or
  modification to the regression probe was needed.
- Locked all-target/all-feature build, strict Clippy/fmt, source
  generated-table checks and required LLVM Rust tests **329 library
  + 1 CLI** passed. Focused original Python **117 passed** (mutual,
  joint, ordinary enumerative, typeclass, scope, specification tests).
  Dedicated PATH-absent assessment/search smoke **577 requests,
  zero mismatches** (86 first-valid and two budget results, 1,018
  random attempts; 92 accepted, 120 scored, 225 invalid, 71 joint
  invalid and 211 joint valid events). Final native normal CLI 49
  exact, error class, five guards and two cache checks; both LLVM
  source-comparing/native-only modes 65 exact results each plus
  contract/unsupported/resource/library guards. Check mode 43
  invocations (30 exact streams, 3 binder-only normalized and 3
  assertion-message comparisons), runtime contracts 10 exact successes,
  15 blame, 14 disabled, one unsupported, artifact test 46 native
  invocations including 14 independent source comparisons; all pass
  with final native binary checksums verified.
- Final exact installed native synthesis CLI **77 source process
  comparisons (31 new independent-site cases, 46 earlier ordinary
  and single-site TDSyn) and eight native guards, zero
  comparison-contract mismatches**. Test runs compared source
  and native as installed processes outside checkout with Python
  absent from native PATH; final fixture has the actual source
  linear second body f y. Full CLI mapping, linked display,
  stderr and exit code matched. Objective/require/property and
  bounded-CNF rejections are genuine source errors (exit 2);
  actual multi-member mutual remains a native guard (exit 16),
  not source parity. Fixture-only formatting and expected literal
  corrected without altering the production code or probe.
- Independent exact final native LLVM NDArray smoke: **588 actual
  checked-source machine comparisons, zero mismatches**, LLVM
  19.1.7; probe checksum verified before/after. Prior checkpoint 89
  hosted Rust migration and Docs completed successfully. Checkpoint
  90 hosted Docs, all 16 example shards and synthesis-examples
  succeeded. Optional RL MCTS failure again matches the known cvc5
  1.5.0 constructor API break (42 passed); separate from this native
  change. No Python production or dependency edits.
- Previous checkpoint 90 hosted Python finished 28/30 successes,
  including all 16 example shards and synthesis-examples. Actual
  full-suite log: **33 failures, 7,549 passed / 303 skipped / 30
  subtests**. Of these, 31 are the established cvc5 1.5.0 constructor
  API issue, one is the established scikit-learn 1.10.0 removed
  PassiveAggressiveClassifier, and the additional source AFTA
  deterministic test hit its worker safety watchdog (not an
  assertion of a wrong native result). Re-ran that unchanged
  original test in the frozen local Python environment; **1 passed**
  in 2.83 seconds. Thus 118 focused original cases pass across
  suites/retry. Hosted checkpoint90 Rust workflow still in progress
  at this check. No source production/test/dependency edits to
  resolve these separate failures.
- Final full aggregate finished at **13:09 UTC: 69,423 actual requests,
  zero comparison-contract mismatches**. Two pre-existing nonunique
  SMT model sequences independently validated (17 native / 12 source
  terms). Exact final probe checksum verified before/after. The 77
  installed synthesis CLI comparisons are separate from this
  denominator. All staged changes are Rust plus native parity
  fixtures, documentation and CI label only.
- Next: actual source objective-free mutual-group co-synthesis. Port
  the three-round member schedule, temporary typed-carrier stubs,
  current sibling substitutions into the original program, common
  refined judgments and persistent backend RNG, per-member budget
  and genuine joint acceptance. Preserve source distinctions between
  unsuccessful member, returned None and real solution; never
  display a temporary stub as a solution. Then source relational
  example/property acceptance, trace-based obligation refinement,
  other backends/explicit tactics, PBE/deterministic budgets, public
  API, LSP versioned apply-or-discard, and GPU. No release, merge
  or cutover.

## Checkpoint 92: native objective-free mutual-group co-synthesis

- Port the real three-round source group schedule to the public ordinary
  TDSyn/FIFO entrypoint. Ungrouped owners and singleton groups precede true
  groups in their source insertion order; only the first hole per owner
  is searched. One original refined lexical judgment inventory, linked
  program and persistent expansion RNG cover independent and mutual owners.
  Factor the existing actual per-site TDSyn/FIFO search, rather than a
  separate approximation or Python callback.
- Each mutual member receives the source per-member budget
  max(total/(3*members),1.0 seconds), and a sketch from the original core
  with only its siblings' current fills substituted. For one peeled
  Int/Bool/Float/String refinement use the corresponding carrier literal
  as a temporary body stub; other carriers start without a stub. A returned
  None removes its previous stub; ordinary TDSyn exhaustion retains the
  previous sibling aid but clears its genuine-result marker. Hard faults
  remain explicit. A complete assignment is genuinely eligible for joint
  checking only when every result is synthesized and non-None; actual whole
  linked core verification runs with original context. Retry a conclusive
  rejection, never accept an inconclusive proof. After three rounds return
  only genuine fills; final raw ownership/type/refinement/CNF checks and
  residual-hole reporting remain independent. Relational example/property
  checks, trace-based obligation refinement, and unsupported backends are
  explicit guards, not claimed parity.
- Final installed synthesis CLI: **95 actual exact process comparisons
  (18 new mutual cases, 77 earlier) and 8 native guards**, zero
  comparison-contract mismatches, Python absent from native PATH. The
  source itself visits the invalid scalar-stub TDSyn group three rounds and
  leaves both holes, but FIFO returns None, removes the bad stub and
  recovers both bodies in its second round. Source and native also agree
  on zero-budget group successes, a residual second hole in a member,
  mixed independent/two mutual groups and fractional budget, an ADT
  without an initial stub, Float/String/Bool carriers, eager/lazy/random/
  backward TDSyn. Source progress assertions independently observe the
  member schedule; exact result mapping, core rendering, exit and error
  compared excluding time-dependent terminal progress rows. The normal
  native CLI obsolete mutual guard is now a relational-example guard;
  actual outcome and checked source guard verified.
- Exact locked build (all targets/features), strict Clippy, rustfmt,
  generated tables and all pre-commit hooks passed after fixture-only
  formatting; **330 library + 1 CLI Rust tests** passed including a new
  direct actual compiled-group stub failure/recovery test. Dedicated
  synthesis assessment 577/0, 1,018 random attempts, 86 first-valid and two
  budget outcomes, no mismatches. **117 original focused Python cases**
  passed across suites and one isolated retry; initial imported-class
  identity test exhausted a wall budget on the busy shared machine,
  unchanged retry passed in 6.29s. No production Python or dependency
  changes. Exact final executable/probe SHA verified before/after runs.
- Final normal CLI 49 exact, error class, five native guards, two cache
  checks; both LLVM source-comparing/native-only modes 65 exact results
  each plus guards; check mode 43 invocations (30 exact streams, 3
  binder-only normalized and 3 assertion-message comparisons); runtime
  contracts 10 exact successes, 15 blame, 14 disabled, one unsupported;
  artifact test 46 native invocations including 14 independent source
  comparisons. All pass. The final installed synthesis and normal CLI
  fixtures were rerun after formatter/obsolete guard changes; production
  Rust and exact probe were unchanged.
- Hosted checkpoint 91 completed Rust migration and Docs successfully.
  Python 28/30 successes, including all 16 example shards and
  synthesis-examples; actual full-suite CI logs show 32 failures,
  7,551 passed / 302 skipped / 30 subtests (31 cvc5 constructor API
  failures, one removed sklearn PassiveAggressiveClassifier). Optional RL
  MCTS: same cvc5 API failure, 42 passes. These are separate source
  dependency failures, not native migration regressions.
- Independent exact final native LLVM NDArray smoke: **588 actual
  checked-source comparisons, zero mismatches**, LLVM 19.1.7.
  Final full differential aggregate at **22:59 UTC 31 December:
  69,423 actual requests, zero comparison-contract mismatches**.
  Two pre-existing nonunique SMT sequences have independently validated
  different choices (17 native / 12 source terms). The installed
  synthesis CLI comparisons are a separate denominator; the exact
  aggregate probe and native CLI checksums are unchanged throughout.
- Next: port actual source trace accumulation and SMT unsat-core
  obligation refinement over real runtime calls, including only genuine
  parent/child tail edges and independently validated solver observations.
  Then integrate actual group relational examples/properties, accumulated
  per-member obligations and the Contata version-space fast path, additional
  backends and tactics, PBE/deterministic budgets, public API and LSP
  versioned apply-or-discard, and GPU. Python remains authoritative.
  No merge, release or cutover.

## Checkpoint 93: real native scalar Contata trace-guided refinement

- Port source trace accumulation and actual tracked UNSAT-core obligation
  derivation, not a reconstruction from synthetic expected outputs.
  Native evaluator trace records the real parent index, argument and result;
  preserve ordered finite scalar repr-shaped dedup by source function text,
  genuine parent-child equal-result edge semantics, and skip callable
  partial results. Distinguish Python numeric equality from representation
  identity (including signed zero). Invalid/incomplete traces and opaque
  non-scalar runtime values are explicit native guards.
- Build actual Z3 uninterpreted functions (Bool, unbounded Int,
  shortest-decimal Float Real; original opaque Val String/Unit constants).
  Source spec pins identical function/argument calls; track only unpinned
  observations, plus ground spec, declared-function structure and supported
  relational IR. A satisfiable or unknown query is not a proof of a group;
  only actual labeled unsat-core observation claims drive refinement.
  Independently solve the spec/structure/relations without observations,
  decode concrete model values without completion, filter to source
  members and changed outcomes, never invent opaque values. Unknown,
  contradictory spec, missing observation blame, no decoded obligation
  and resource/unsupported failures remain explicit. Source accepts
  nonunique arbitrary solver choices; native checks actual model evidence
  instead of treating arbitrary choice as forced truth.
- Actual `refine_obligations` accepts a filled native linked core and
  metadata, probes ordinary member IO example calls, evaluates unary Int
  property counterexamples at source 0..=8, translates actual concrete
  non-member expressions/member call arguments and symbolic supported
  operators, then executes each distinct member call in a fresh native
  traced evaluator. Only genuine trace facts/edges go to solver, and only
  new deduplicated scalar member obligations are appended to actual
  metadata. No runtime execution of a Python implementation. The full
  public mutual relational group acceptance/fitness route is still
  explicitly unsupported; this is the actual refinement phase, not a
  complete public relational synthesis claim.
- **107 new independent source comparisons** (6 accumulator, 96 actual
  tracked SMT, 5 actual compiled filled mutual groups) plus five native
  guard requests. The independent Python source spy records inputs to
  the original source solver without replacing it. Direct observations
  and source-rendered typed facts exact; the real property-guide case
  allows alternative core choice only when the actual source solver,
  given the real original spec/edges/relations and independently observed
  proposed blame claims, independently rederives the exact same
  obligation of equal count. First final dedicated run observed one
  such validated distinct choice; post-formatter exact run observed
  source's same choice. Both passed, zero comparison-contract mismatches.
  Native PATH excludes Python; CI dedicated smoke and general differential
  corpus extended. Guards directly exercise timeout, actual unknown
  resource-limited solver, malformed trace, non-finite scalar and
  incompatible argument sort. New Rust tests exercise the real solver,
  pinning/member scope, trace parent and signed zero semantics, opaque
  values and concrete relational IR.
- Exact locked build all targets/features, strict Clippy, rustfmt,
  generated tables and pre-commit all pass after fixture-only formatting.
  **336 library + 1 CLI Rust tests** pass; **117 original focused Python
  tests** pass across suites/retry. Initial original joint SyGuS
  optimization test hit its wall-time budget on a busy machine; unchanged
  isolated retry passed in 7.20s. Dedicated synthesis assessment 577/0,
  1,018 random attempts, 86 first-valid and two budget results.
  Native installed synthesis CLI 95 exact + eight guards, normal
  CLI/check/runtime contract/artifact and LLVM source-comparing/native-only
  sweeps retained. Exact executable and probe checksums recorded.
- Hosted checkpoint 92 Docs passed, all 16 example shards and
  synthesis-examples passed (Python 28/30 successes). Actual CI
  full-suite 32 failed/7,550 passed/303 skipped/30 subtests:
  30 cvc5 constructor API failures, one different specialized source
  SyGuS wall-budget exhaustion, one sklearn removed classifier. Optional
  RL MCTS same cvc5 API issue, 42 passed. The separate specialized
  source test also exhausted its budget in two unchanged frozen
  local retries (6.96s and 5.71s); no production Python/test/dependency
  edits to resolve
  any source failure. Prior Rust migration workflow still running at
  23:50 UTC.
- Final normal installed CLI 49 exact, error class, five native guards,
  two cache checks; both LLVM source-comparing/native-only modes 65
  exact results each plus contract/unsupported/resource/library guards;
  check mode 43 file invocations (30 exact streams, 3 binder-only
  normalized and 3 assertion-message comparisons); runtime contracts
  10 exact successes, 15 blame, 14 disabled, one unsupported; artifact
  test 46 native invocations including 14 independent source comparisons.
  All pass with final executable unchanged. Independent exact native
  LLVM NDArray smoke **588 actual checked-source machine comparisons,
  zero mismatches**, LLVM 19.1.7.
- Final full aggregate finished at **00:07 UTC 1 January 2027:
  69,530 actual requests, zero comparison-contract mismatches**.
  Existing two nonunique SMT sequences independently validated (17
  native / 12 source values); the new Contata property case had one
  different source core choice independently rederived by the original
  source solver. Dedicated smoke and aggregate are separate runs of
  the new cases, not extra aggregate requests. Final binary hashes
  were verified before/after all comparisons.
- Next: actual independent source-style joint acceptance for filled
  mutual groups using whole-program checked core, all generated
  examples and all property trials (not the existing open-target-only
  property selection on a completed program). Then integrate member
  fitness with original open-target relevance, actual mutual runtime,
  accumulated per-member obligations between rounds, genuine joint
  acceptance, and the Contata version-space fast path. Other backends,
  tactics, deterministic budgets, public API/LSP and GPU remain.
  Python remains authoritative; no merge/release/cutover.

## Checkpoint 94: actual Contata joint whole-program acceptance

- Port native `joint_acceptance::check`, the source _joint_accepts
  boundary after applying actual proposed fills. Require conclusive
  whole-program verification against Top; preserve explicit native SMT,
  unsupported and resource outcomes. The existing objective-free
  three-round mutual schedule now calls the same executable gate.
- For every metadata example, resolve the helper's textual name to the
  actual last top-level Rec identity. Preserve Rec/Let/Annotation spine,
  use fresh complete Evaluator for each helper and exact Boolean True;
  check all examples before deciding whether to start properties.
  Missing helper, False, non-Bool and ordinary runtime faults are not
  successful examples. No stub or stale prefix is accepted as evidence.
- Factor property preparation into OpenTargets (previous behavior) and
  All (actual source run_properties, including unrelated properties
  and completed programs with no holes). Use real input samplers
  (random search, seed 0, dependent specialized types, case reuse and
  native ADT/runtime input validation), source top-level Rec order and
  textual metadata rule; explicitly record source malformed property
  skips. Fresh full evaluator per trial preserves actual simultaneous
  closures. Stop each failing property's trial stream at first failure
  but still check subsequent properties. Shrinking is report-only,
  not claimed here. Unknown/unsupported/timeouts/shape or input bounds
  cannot count as satisfied properties.
- Native differential probe compiles actual source, applies actual
  proposed scalar fills by exact bound identity, independently verifies
  and executes all specs. Reference calls original _joint_accepts and
  wrappers around real run_examples/run_properties capture actual
  ordered outcomes/trial counts/skips. **18 new source comparisons**
  (accepted/rejected recursive group, actual scalar fills including
  refinement/type rejection, multiple example and property outcomes,
  failure gating, unrelated properties, Bool trial prefix, dependent
  and nullary, actual ADT corpus and explicit malformed skip).
  Dedicated native-PATH-absent smoke **125 comparisons** (6 accumulator,
  96 real solver, 5 compiled refinement, 18 joint-gate) plus **7 native
  guards**, zero mismatches; rerun after fixture formatting, same
  result. One different legitimate core choice independently rederived
  by actual source solver. Four new native unit tests cover actual
  example helper ID/missing binding, example failure before input
  generation, resource/deadline guards and exact-Bool annotation spine.
- Exact locked all-target/all-feature build, **340 library +1 CLI
  required-LLVM Rust tests**, strict Clippy/fmt/table/precommit all pass.
  All **117 original focused Python cases passed** in 83.46s without
  retries using frozen Python 3.12. Dedicated native synthesis
  assessment 577/0, 1,018 random attempts, 86 first-valid/2 budget.
- Hosted checkpoint 92 Rust and Docs successful. Checkpoint 93 Docs
  successful, Python 28/30 successes including all 16 example shards
  and synthesis-examples; actual full-suite logs 32 failed/7,551
  passed/302 skipped/30 subtests (31 cvc5 API construction failures,
  one removed sklearn classifier). Optional RL MCTS same cvc5 issue,
  42 passes. No source production/test/dependency edits to hide drift.
- Independent LLVM NDArray smoke **588 actual source machine
  comparisons / zero mismatches**, LLVM 19.1.7. Installed synthesis
  CLI **95 exact +8 guards**, normal 49 exact +error class, five native
  guards, two caches; check 43 invocations (30 exact streams, 3
  binder-only normalized, 3 assertion-message comparisons); runtime
  contracts 10 exact, 15 blame, 14 disabled, one unsupported; actual
  artifact 46 invocations incl14 independent source comparisons; LLVM
  source-comparing 65 exact results plus contract/resource/library
  guards. All pass on the same final executable.
  Both installed LLVM modes 65 exact results each, plus guards, passed.
- Final aggregate completed at **01:00 UTC 1 January 2027: 69,548
  actual differential requests, zero comparison-contract mismatches**.
  Two existing nonunique SMT sequences independently validated (17
  native / 12 source values); the Contata property case used the same
  source core choice in this aggregate (dedicated smoke independently
  checked a different choice). No double-counting the dedicated smokes.
  Exact final probe SHA256
  `e4ca84598f770c87dbaed643eb1c0df211011cd4049553cf7457b78c07f44020`;
  installed CLI SHA256
  `17369f085a4e93e8fa89d6f00c71d1663f99c281a6e7803b0dcc32621db1cc60`,
  independently rechecked after all final sweeps.
- Next: actual per-member property relevance using original open-target
  set even when siblings are temporarily filled, native mutual runtime
  fitness/dependency caches matching source prefix and requirement
  behavior, owner-specific goal selection and accumulated round-wise
  obligations. The public relational group path stays explicitly guarded
  until these are integrated with the new joint gate; later Contata
  version-space fast path, additional backends, tactics/deterministic
  budgets, public API and LSP, GPU. Python remains authoritative.

## Checkpoint 95: original member scope and real bundled mutual fitness

- Port native property selection over the current filled sketch and the
  original open-owner set, including actual Rec/Let dependencies,
  transitive unavailable owners, malformed relevant skips before
  cross-owner exclusion, and unchanged random-search input corpora.
  This distinguishes independent owner fitness from the all-property
  joint acceptance introduced at checkpoint 94. **21 new compiled
  source member-plan comparisons** exercise sibling substitutions,
  transitive and unrelated dependencies, frozen input-construction
  exclusions, and actual scalar/ADT property preparation.
- Preserve source-specific contiguous mutual Rec evaluation for
  mandatory requirement slices: reconstruct the entire suffix group
  once per not-yet-computed member in the same prior context, then
  extend the context together. Cache actual results only within the
  same candidate. Prebind/expression paths intentionally retain the
  source singleton Rec semantics, including the later-anchor missing
  sibling hazard. **27 new actual bundled runtime comparisons** cover
  real recursive closures, forward/backward dependencies, cache reuse,
  later anchors, mandatory/property/ordinary fitness, repeated effects,
  exact numeric score bits and ordinary runtime failures.
- Add **10 actual compiled source member-fitness comparisons** (60
  candidate checks) selecting genuine owner-local metadata goals and
  eligible corpora, applying sibling and candidate fills by exact bound
  identity, checking them with the source checker/native verifier and
  executing the original bundled fitness/native counterpart. Compare
  ordered objective kinds, corpus names, exact score bits, failure and
  output; no synthetic reward or injected expected term.
- Dedicated property smoke **111 scalar comparisons / 2,231 checked
  samples**, **77 real source ADT/backend/member cases** (62 prepared,
  15 explicitly unsupported; 372 values); assessment smoke **604
  actual requests** (1018 random attempts, 86 first-valid/2 budget),
  Contata smoke **135 actual comparisons +7 native guards** and runtime
  smoke 247 property trials, 104 scalar checks, 26 solver candidates.
  All passed, with one different valid Contata core independently
  rederived in the dedicated smoke. Two additional native unit tests.
- Exact locked all-target/all-feature build, **342 library +1 CLI
  required-LLVM Rust tests**, strict Clippy/fmt/table/precommit pass on
  the exact final code. The required suite's first contended run had one
  existing search timeout; the full unchanged rerun passed. Standalone
  LLVM NDArray smoke **588 actual source machine comparisons / zero
  mismatches**, LLVM 19.1.7; smaller isolated transport batches resolved
  a prior transport timeout without changing any program deadline.
- Installed CLI unchanged-scope tests passed: synthesis 95 exact +8
  guards; normal 49 exact plus error/cache/guards; check 43 invocations;
  runtime contracts 10 exact, 15 blame, 14 disabled, one unsupported;
  46 artifact invocations (14 independent source comparisons); both
  LLVM CLI modes 65 exact results each plus resource/library/contract
  guards. No default CLI cutover.
- All 131 original focused source test cases passed across the original
  run and unchanged retries (127 initially, one PBE retry, final three
  under idle in 15.79s); the earlier budget exhaustions are not silently
  recategorized or hidden.
- Hosted checkpoint 94 Rust and Docs workflows succeeded; the existing
  Python dependency drift remains separate (31 cvc5 construction
  API failures, one removed sklearn classifier; 7,550 passes, 303
  skips, 30 subtests; optional MCTS same API issue, 42 passes). No source
  production or dependency edits to mask this.
- Full aggregate on byte-for-byte identical locked binaries completed
  **04:22 UTC 1 January 2027: 69,606 actual differential requests,
  zero comparison-contract mismatches**. An earlier contended aggregate
  produced two mismatches in unchanged abduction-related queries
  (search_lazy_walk and search_abduced_branches), including nondeterministic
  fallback on isolated retry; the clean run used unchanged corpus,
  per-program deadlines and two isolated LLVM transport workers with
  batch size 16. Another interrupted run has no claimed result. Two
  preexisting nonunique stream model sequences were independently
  validated (17 native / 12 source values); the Contata property core
  matched in this aggregate. The exact final probe SHA256 is
  `3e86c4833cba34b1aadbadf390da2d918f1c4126f5635c2d8c7161d598e36aca`;
  installed CLI SHA256
  `24c3de72180b9c511dfe5d120c9bc776beb462ca9594949426cebdc7da77f902`.
- Next: actual source-style member constructor/adapter for IO examples,
  owner goals and backend search validators, then round-wise metadata
  refinement and whole-group gate. Keep public relational co-synthesis
  explicitly guarded until independently validated. Contata version-space
  fast path, additional backends/tactics/budgets, public API/LSP and GPU
  remain staged, not claimed complete; Python remains authoritative.

## Checkpoint 96: executable owner-local example adaptation

- Port source `adapt_example_metadata` for the non-example-required
  synthesis path: copy the current owner entry, append CSV, actual
  evaluated example helpers, then fixed sampled property equalities.
  Preserve exact bound target/arity, annotation/type/refinement wrappers,
  Let and sample substitution, unconditional conjunctions and both
  equality orientations. A prospective input or expected expression
  must be independently executable: traverse actual value references
  over current Let/Rec definitions, reject the target and current
  unfinished definitions transitively, and reconstruct only the source
  slice. A temporarily filled sibling may be used by an explicit
  example; relational property relevance still uses the original open
  owner set from checkpoint 95. No label is inferred from a relational,
  disjunctive or conditional assertion.
- Evaluate independent sides using the actual native evaluator under
  the bounded adapter and per-expression deadline. Do not invent rows
  after errors or evaluate unrelated helpers. Ordinary runtime errors
  and non-data results yield no label; unsupported native/resource
  outcomes and deadlines are explicit. Preserve exact scalar type,
  registered constructor shape/depth, separate constructor and recursively
  flattened legacy List IO (including nested lists), original metadata,
  source repr-style row deduplication (including signed zero, int/float/
  Bool distinctions, preserved contradictory observations), numeric-only
  training rows and exact owner parameters. Keep the 64-row cap per
  source derivation phase. Refinement-derived fallback for backends that
  require examples remains a distinct deferral.
- The current native independent owner constructor now prepares actual
  member corpora with the original open-owner set, applies the local
  adapter and reduces the available search budget by its elapsed time;
  its TDSyn and FIFO assessment constructors exclude other owners'
  benchmark goals. Ordinary single-target behavior remains unchanged.
  Shared metadata is preserved. Public objective-bearing mutual groups
  and unfinished-sibling runtime fitness remain explicitly guarded
  until genuine round-wise refinements, selected candidate validation,
  and joint acceptance are integrated end to end.
- **19 new actual compiled source member-adapter comparisons**, using
  the real source adapter and actual fixed corpora in the active
  compilation session (including ADT constructor-order semantics).
  Covered CSV, exact evaluated and property labels (8/22 real rows),
  equality orientation, Let and argument instantiation, contradictory
  labels, no-label assertions, cross-owner exclusions, current sibling
  fill vs open sibling, independent helpers, nullary, Bool/String/
  Float/Int/Unit, actual sampled ADT and nested List encoding, and
  zero-budget behavior. Dedicated Contata smoke **154 real comparisons
  +7 guards**, zero mismatches; independently rederived one alternative
  legitimate source solver core. Two new native tests cover type/bit
  identity deduplication and nested List versus constructor encoding.
- Exact locked all-target/all-feature build, **344 library +1 CLI
  required-LLVM Rust tests**, strict Clippy/fmt/table/precommit pass.
  Source focused adapter cases **26 passed** (23 deselected) in 9.67s;
  installed native synthesis CLI **95 exact +8 guards** passed, including
  independent/mutual/seed/zero-budget paths. These are not a claim that
  relational public search or other example-driven backends are complete.
- Hosted checkpoint 95 Rust and Docs successful, Python 28/30 successes.
  Actual Python full-suite failure logs: 32 failed, 7,551 passed, 302
  skipped, 30 subtests (31 cvc5 construction API failures and one removed
  sklearn PassiveAggressiveClassifier). Optional RL MCTS same cvc5 API,
  42 passes. No production Python or dependency edits to mask drift.
- Full aggregate on the unchanged exact native binaries completed
  **05:39 UTC 1 January 2027: 69,625 actual requests, zero
  comparison-contract mismatches**. Two preceding nonunique stream
  sequence choices independently validated (17 native / 12 source
  values); Contata property case used same source core in aggregate.
  Installed probe SHA256 `c29c50632512d049d21a4277ab0328ff5248b1cf148df2e9a799d2459fac00f2`;
  CLI SHA256 `b23719ff2fa3fc34608a71696fffe4c2c7db6aad3e747f7259960eb167a315fe`.
- Next: actual objective-bearing per-member search and per-round
  obligation refinement, followed by joint whole-program runtime gate.
  Source ordinary FIFO and TDSyn support optimization (rank real
  objective scores); do not conflate ordinary Pareto ranking with
  satisfaction-only backend checks or with the final joint acceptance.
  Contata version-space, additional backends/tactics/deterministic
  budgets, public API/LSP and GPU remain staged. Keep Python authoritative
  and the draft open, with no merge/default cutover.

## Checkpoint 97: real ordinary mutual owner-round search and refinement

- Factor the actual three-round fallback into `owner_rounds.rs`, called
  by existing native owner-group dispatch. Maintain exact member order,
  group-wide current fills and distinct genuine status; source-style
  failed member search preserves its former sibling aid, whereas a
  returned None clears it. Invoke the actual whole-program gate only
  for a fully genuine mapping; after each unsuccessful round invoke
  the actual scalar trace/SMT obligation refiner on the current sketch.
  Propagate shared IO rows to subsequent owner-local adaptation.
  Keep a genuine fallback mapping distinct from joint acceptance.
  The empty-spec/property refiner is an exact no-op, not an assumed
  successful solver decision.
- Add a diagnostic actual-backend entry point for one closed scalar
  mutual group. It reuses production owner search, owner-local example
  adaptation, property corpora, typed validation, mandatory checks and
  ordinary Pareto objectives. Normal single-site FIFO validation is
  appropriate when all other holes are filled. Preserve explicit
  guards for unfilled objective-bearing siblings and unsupported group
  shapes, tactics, bounded CNF or clustering. Retain the public CLI
  guard for broader relational objective-bearing dispatch pending
  end-to-end status and group-shape integration.
- **11 scripted schedule comparisons** against the genuine source
  fallback loop (only member search controlled, not its joint
  check or refiner): source budget/sibling scope, exception vs None,
  accepted first/later round, no-solution partial mapping, a rejected
  genuine final mapping, type and example rejection, property-based
  trace/SMT growth into a subsequent round, including a failed member
  retaining a stub and an actual two-owner relational property.
  **8 actual ordinary FIFO/TDSyn comparisons** use real source and
  native candidates, original example and mandatory checks, owner
  property corpora, relational and impossible global properties.
  Compare acceptance, gate sequence, refinement counts and returned
  fill presence, not spelling of non-unique candidates. All 19
  targeted comparisons passed; two actual cases retained genuine
  fills despite three failed joint gates. The diagnostic is not a
  claim of complete public relational support.
- Hosted checkpoint 96 Docs passed; the Python workflow 28/30 jobs
  passed. Its actual full-suite logs show 32 failures, 7,550 passes,
  303 skips and 30 subtests (31 cvc5 construction API failures and
  sklearn's removed PassiveAggressiveClassifier). Optional RL MCTS
  had the same cvc5 construction failure and 42 passes. No Python
  production source or dependency changes in this checkpoint.
- Exact locked all-target/all-feature build, **346 library +1 CLI
  required-LLVM Rust tests**, strict Clippy/fmt/table/precommit pass.
  Original source mutual suite: **12 passed**. Expanded Contata smoke:
  **173 actual comparisons +7 native guards**, zero mismatches; four
  controlled rounds grew shared IO rows and one alternative legitimate
  source solver core was independently rederived. Installed synthesis
  CLI **95 exact +8 guards** passed in the unchanged full rerun. The
  first CLI invocation encountered a source-only multiprocessing queue
  shutdown stderr exception (bad file descriptor/semaphore release) on
  fifo-singleton-mutual, with identical exit status and stdout; no
  comparator, budget or production changes were made to secure the rerun.
- Hosted checkpoint 96 Rust workflow subsequently completed successfully.
  Full aggregate on the unchanged exact native binaries completed
  **07:51 UTC 1 January 2027: 69,644 actual requests, zero
  comparison-contract mismatches**. Two nonunique stream sequence
  choices independently validated (17 native / 12 source values);
  one alternative legitimate Contata core independently rederived.
  Installed probe SHA256
  `b6d118b33417ed6855dcd2a8e287c77b78bc8cf1e1e23abb88e37e4ab87f9a28`;
  CLI SHA256
  `cdab401295b868bc75a699732f8702b213101cf5d62152e08bcc50c260d5a5c7`.
- Next: supported closed-group objective-bearing public dispatch with
  explicit genuine-but-rejected fallback status; broader mutual shapes,
  Contata version-space, other backends, deterministic budgets/tactics,
  public API/LSP and GPU remain staged. Keep Python authoritative and
  draft open; no merge or default cutover.

### Checkpoint 98 — public closed scalar co-synthesis and rejected-result status

- The production Rust API and installed native CLI now dispatch ordinary
  objective-bearing mutual groups through the same actual scalar owner
  round search and obligation-refinement implementation as the diagnostic.
  Restrict the route to one closed group, one hole per owner, scalar
  sibling stubs and ordinary supported goals. Preserve source-independent
  objective/CNF errors and explicit broader-shape, non-scalar, cluster
  and tactic guards, including hard native resource/unknown outcomes.
- A complete genuine mapping must have a conclusive final joint gate.
  On acceptance the original final core verification remains mandatory.
  On rejection, return `SynthesisFailure::RejectedMutual { terms, reason }`,
  not `CompletedSynthesis`. The CLI emits exit 2, the rejection reason and
  candidate-only mapping (plain/JSON), never a completed program or
  runtime execution. **Intentional status/display difference**: the
  original CLI displays even the source's genuine-but-rejected fallback
  as a completed result. Its mapping is still independently compared.
  A partial mapping remains unfilled. Objective-free and joint random
  dispatch are unchanged.
- Eight actual source/native API comparisons exercise final production
  synthesis on real FIFO/TDSyn cases, including example-only, mandatory
  and relational goals, owner-local properties and constant-false global
  property; two complete genuine mappings are rejected. Dedicated
  Contata smoke **181 actual comparisons +7 native guards**, zero
  mismatches, including four controlled schedules growing IO rows; one
  alternative source core independently rederived. Public CLI uses a
  uniquely refined scalar pair and actual examples and relational property:
  two accepted full output comparisons, source open-sibling objective
  error, four rejected candidate mapping comparisons (two backends, both
  output formats), and multiple-group/non-scalar public guards.
- Locked all-target/all-feature build, **346 library +1 CLI required-LLVM
  tests**, strict Clippy/fmt/table/precommit pass; original mutual Python
  tests **12 passed**. Installed native CLI full unchanged rerun
  **98 exact +4 rejected mapping status contracts +9 native guards**,
  zero mismatches. First full CLI invocation hit the source-only
  multiprocessing QueueFeederThread bad-file-descriptor/semaphore-release
  shutdown stderr exception in mutual-mixed-tdsyn, with exactly matching
  stdout and exit. Rerun unchanged; no comparator or budget relaxation.
- Hosted checkpoint 97 Rust and Docs succeeded. Python workflow 28/30
  successes; full suite 32 failures from existing dependency drift
  (31 cvc5 construction API failures and 1 sklearn class removal), 7,551
  passed, 302 skipped, 30 subtests; optional RL MCTS same cvc5 construction
  failure and 42 passed. Production Python and dependency baseline intact.
- Exact quiet full aggregate completed **09:56 UTC 1 January 2027:
  69,652 actual requests, zero comparison-contract mismatches**. Two
  nonunique stream sequences independently validated (17 native / 12
  source values); one legitimate alternative Contata core independently
  rederived. Exact validated executable SHA256s:
  probe `15d3fb8f26eaa10057d04901ddf3aa2307a32a3eb7203e058207969731450a58`;
  CLI `051e465aa8c532b2db8eceb423708901aa9f3897a453c577eb283b61304c82fd`.
- Next: actual Contata/CATA unary scalar version-space enumeration,
  denotation and source-consistent solver/validation adapter (not an
  alias for ordinary search); List DSL, broader group shapes, other
  backends, deterministic budgets/tactics, public API/LSP and GPU remain
  staged. Python remains authoritative and PR remains draft.

### Checkpoint 99 — actual native Contata/CATA scalar version space

- Implement the actual lazy-at-round-boundaries CATA bottom-up version
  space for unary Int/Bool members, not another ordinary search alias.
  Port the ordered typed atom/operator/member banks including the
  source's internal nil/isEmpty/head/tail List scaffold even for scalar
  signatures. Preserve first-member argument atom choice, exact
  source syntax and size, recursive-shape detection (including matching
  member names on bare variables), concrete scalar observations, the
  source Bool parameter quirk and Python Bool-as-Int observations,
  empty-vector compression, Int-only observation closure with
  nonnegative predecessors, stable size order, persistent seen keys,
  ordinary/recursive cap tails, terminal and two-level conditional
  results, source reference-identity test and deduplication of emitted
  syntax. Native bounded size/caps/deadline/resource guards fail
  explicitly and remain sticky; List signatures/constructors and
  denotation/SMT/core adapter/public Contata are not claimed yet.
- **83 independent real-source stream comparisons**: 81 completely
  exhausted finite streams and two default-cap lazy prefixes, **6,556
  actual candidates** with matched ordered syntax, size, recursive
  marker and observation vectors (6,111 recursive-shaped, 2,532
  nested-condition expressions, 2,247 including List scaffold).
  Includes mixed signatures and name collisions, both merge modes,
  empty and Bool inputs, large integers, small/zero caps and depths.
  Observe actual source input closure through the generator boundary
  within `synthesize_group`; compare actual original generator and
  concrete evaluators, never reconstructed expected streams.
- Dedicated Contata smoke **264 actual comparisons +11 guards**,
  zero mismatches; four additional native guards test unsupported
  List signature, invalid empty group, excessive depth and timeout
  after the actual source initial atoms. Existing real public owner
  gate/refinement and adapter tests unchanged.
- Hosted #98 Rust workflow passed the earlier native smoke and check
  CLI steps, then failed **one stale normal-CLI expectation**:
  `mutual-relational-open-holes` still expected the old exit-16 guard
  after checkpoint 98 opened the scalar objective route. Original
  fixture actually reaches TDSyn and exhausts all three rounds; both
  independent source/native CLIs return the same exit-2 unfilled
  identities at nominal zero budget (1s per member per round). Move
  it into exact installed synthesis parity; keep a genuinely
  unsupported two-mutual-group fixture for normal CLI implicit
  dispatch. No production fix or comparator weakening. Corrected
  full installed normal CLI **49 exact +1 error class +5 guards +2
  cache** and full synthesis CLI **99 exact +4 rejected mapping status
  contracts +9 guards**, both zero mismatches.
- Exact locked all-target/all-feature build, **350 library +1 CLI
  required-LLVM tests**, strict Clippy/fmt/table/precommit pass;
  original source Contata tests **8 passed**. Hosted #98 Docs passed;
  Python 28/30 successes; same 32 dependency drift failures (31 cvc5
  construction API and one removed sklearn class), 7,551 passed,
  302 skipped, 30 subtests; optional RL MCTS same cvc5 issue. No
  production Python/default/dependency changes.
- Exact quiet full aggregate completed **11:55 UTC 1 January 2027:
  69,735 actual requests, zero comparison-contract mismatches**.
  Two alternative stream sequences (17 native / 12 source values)
  independently validated; one alternative Contata solver core
  independently rederived. Exact validated executable SHA256s:
  probe `c8cd5247621f89757f564c39ecb07a3aaa239af19bc342f7d0702422b66f72cd`;
  CLI `640d4106822f0f9c0969bbfbe4fd785f2b04243b947175aff9e7c170afd5a91c`.
- Next: actual scalar `_denote`, ground example UF assertions and
  per-candidate SMT consistency, exact source callback/member
  schedule; actual binding, type validation, whole-program gate and
  standalone/group Contata dispatch remain staged, alongside List DSL,
  other backends, deterministic budgets/tactics, LSP and GPU. Python
  remains authoritative; draft stays open, never automatically merged.

### Checkpoint 100 — actual native scalar CATA denotation and SMT selection

- Port source `cata._denote`, `_build_ufs`, `_spec_assertions`
  and the scalar branch of `synthesize_group` in
  `contata_scalar_cata.rs`. Consume the actual lazy-round
  version-space generator; no copied fixture solutions. Implement
  exact concrete-guard short-circuiting, symbolic ITEs, strictly
  smaller nonnegative concrete recursive arguments, scalar UF
  signatures, Int/Bool arithmetic/coercion and equality (including
  source Z3Py mixed-sort comparison orientation), structural
  `isEmpty nil`, undefined destructors and typed sort errors.
- Each candidate solver contains **every** member's ground
  example facts and that candidate's own member denotations.
  Skip source unsupported-shape errors; do not silently skip
  sort/configuration errors, resource limits or unknown/timeout.
  Acceptance callback only after SAT, emission only after callback
  accepts, original member and candidate order. Reject unknown
  example targets, invalid/duplicate/colliding member names and
  List signatures explicitly. Bound examples, trials/assertions,
  candidate depth, integer size and wall time.
- The independent actual Python source denotation is compared on
  **24 version-space streams, 18,333 candidate/input values**:
  **6,584 exact SMT sort and expression pairs** (whitespace only
  normalized), **11,465** source ValueError skip cases, **284**
  Z3Py sort/type errors. Mixed signatures, negative, zero,
  arbitrary-size and Bool inputs, recursive shapes, symbolic and
  concrete guards. This is formula parity, not merely outcome counts.
- **28 actual source `synthesize_group` comparisons**, 19 selected
  groups, 36 SAT callback trials and 26 emitted bodies, matching
  exactly including source sort error, no result cases, rejected
  callback order and incomplete groups. Genuine mutually recursive
  even/odd solution in both source member orders, predicate and
  arithmetic examples, mixed signatures, large integers, no examples,
  max size zero, conflicting sibling facts and a changed sibling pin
  changing the SAT callback sequence. The per-member existential
  solver is not proof of actual joint acceptance.
- Dedicated Contata smoke **316 actual comparisons +17 explicit
  native guards**, zero discrepancies, source `tests/contata_test.py`
  **8 passed**. Locked all-target/all-feature build, strict Clippy,
  fmt and table checks, precommit, **353 library +1 CLI required-LLVM
  Rust tests** pass. Installed normal CLI **49 exact +1 error class
  +5 guards +2 cache**, synthesis CLI **99 exact +4 rejected mapping
  status contracts +9 guards**, both zero mismatches.
- Hosted #99 Python: **28/30 successes**, full suite **32 known
  dependency drift failures** (31 cvc5 construction API, one removed
  sklearn PassiveAggressiveClassifier), 7,550 passed, 303 skipped,
  30 subtests; optional RL MCTS same cvc5 error. Docs passed.
  Hosted Rust reached the aggregate after all earlier smoke/CLI steps
  passed, including the repaired normal CLI guard.
- Next: actual core binding on in-scope parameter/member/operator
  identities, polymorphic operator instantiation, checked exact
  refinement-output example adaptation, real validation/archive and
  native public single/mutual Contata dispatch. List denotation/pins,
  remaining synthesis backends, deterministic budgets/tactics, LSP
  and GPU remain staged. No Python production/default changes.
- Full quiet **serial** aggregate completed 1 January 2027, 16:33
  UTC: **69,787 actual requests, zero comparison-contract
  mismatches**. Two alternative stream sequences (17 native / 12
  source values) independently validated; one alternative Contata
  solver core independently rederived. Two preceding parallel
  aggregates each had one timing-sensitive, pre-existing native
  max(x,y) abduction discrepancy (eager lazy-walk and isolated
  abduced-branches respectively). Exact first request passed three
  isolated reruns; reconstructed 64-request batches gave 1 and 0
  mismatches. A temporary diagnostic-only binary observed actual
  Unknown at 1.079s and no guards for the same eager refined goal,
  while successful attempts completed in 0.6–0.8s. Both source and
  native use the one-second subdeadline. This is evidence of timing
  sensitivity, not a proof of the cause of every historical failure.
  No production abduction changes, no deadline or comparator changes,
  and no fixture/corpus removal. Serial execution changed only LLVM
  worker concurrency from two to one; the original validated binary,
  complete corpus, batch sizing and per-program limits were retained.
  #99 hosted Rust CI also completed successfully. Exact validated
  executable SHA256s: probe
  `14268b0d99074ecd012585ddd575df8e027124b04f5e1d408c1bb4ea66a6fc62`;
  CLI
  `c888358ae94bcdece7c77ae7cd4cd72a304ea5f44a57a8844dda0619684fdc0b`.

### Checkpoint 101 — real Contata core-name binding and scalar group adapter

- Port `_param_type`, scalar and List-shape classification from
  `_dsl_type`, `_operator_names` and `_to_core` in
  `contata_binding.rs`. Exact parameter identity; last-wins by textual
  name in `ctx.vars()`; source List aliases and precedence; type
  application at Int and explicit true refinement lambdas; original
  origin tags/default literals; curried applications, member-before-
  operator and parameter-before-member binding. Missing names produce
  no candidate. Native fresh predicate binder allocation follows
  deterministic operator ordering; source set ordering may differ.
- Port the group-candidate adapter from `cosynthesize_group`:
  real compiled hole context, owner/parameter identity, explicit unary
  I/O rows, argument and result DSL tags, all member ground facts,
  actual CATA member stream selection; bind the entire selected group
  with the first member's operator context. A missing selected head
  makes the group unavailable, not a retry or a guessed term. No
  claim of success based on existential per-member SMT consistency.
  Native limits and List/non-scalar/invalid-identity guards are explicit.
- The exact lexical fixture oracle calls actual source adapter helpers
  over version-space streams, comparing full core AST, Name IDs and
  locations; independent compiled programs use real source group
  selection and joint gate, comparing textual shape and accepted
  outcome. Both compilers substitute their original bound identities
  into the original program and check actual types, examples and
  properties. No synthetic expected group solutions.
- Next: required refinement-derived example adaptation (exact
  uniqueness/coverage, not guessed outputs), candidate validation and
  archive integration for single holes, guarded public group/single
  Contata dispatch; List denotation/pins and the remaining native
  compiler work still staged. Python remains the authoritative
  default; no merge or cutover.
- Focused oracle: 16 exact binding streams, 1,560 generated
  terms (1,493 bound, 67 unbound), and 10 independently compiled
  group searches (7 complete candidate groups, 5 jointly accepted,
  2 rejected, 3 no-result cases). Exact fixture comparisons preserve
  binder identities and origin tags. Native two new unit tests pass.
- Hosted checkpoint 100: Rust aggregate/workflow and Docs succeeded;
  Python application 28/30 jobs successful. The two failed jobs are
  the known source dependency drift: full suite 32 failures
  (31 cvc5 construction API failures and one removed sklearn
  PassiveAggressiveClassifier), 7,551 passed, 302 skipped, 30 subtests;
  optional RL MCTS 42 passed, one same cvc5 failure. No production
  Python or dependency changes in the migration slice.
- Quiet dedicated Contata smoke: **342 actual requests +17 native
  guards**, zero mismatches; all 1,560 new exact binding terms and
  10 compiled group cases confirmed. Initial smoke while concurrent
  precommit/validation work was running differed on an old
  six-second TDSyn mutual @require/@example case: native accepted
  in round one, source accepted in round two after a rejected gate
  and zero new obligations. Both returned genuine full accepted
  fills. Three exact isolated request replays matched round-one
  acceptance, as did the full quiet smoke. Evidence of timing
  sensitivity, not a change to the owner-round implementation,
  deadlines, comparator or retained fixtures.
- Locked all-target/all-feature build, strict Clippy/fmt/table
  checks, final precommit and **355 library +1 CLI required-LLVM
  Rust tests** passed; original Python Contata tests **8 passed**.
  Native installed normal CLI **49 exact +1 error class +5 guards
  +2 cache**, synthesis CLI **99 exact +4 rejected mapping status
  contracts +9 guards**, zero discrepancies. Validated executable
  SHA256: probe
  `aacc537859abf0997f1f954b15fde25dc39ec6577ee24783e26744f0629c8de4`;
  CLI
  `24b847b06bbda33b6dbf18b4effa935109daf4dbe7d358522ba802e56cf74038`.
- First full serial aggregate: **69,813 requests, 2 mismatches**
  on existing max(x,y) abduction cases, not the new Contata
  binding/group comparisons. Request 67609 eager lazy walk has
  same RNG witness and number of options, but different conditional
  candidate ordering/IDs; request 68686 source had one abduced
  branch while native had none. These cases share the pre-existing
  one-second wall-time subdeadline. Identical isolated replays
  matched 2/3 and 3/3 respectively. This is not a successful full
  validation, and no comparator/fixture/deadline adjustment or old
  abduction implementation change was made. Repeat the same
  complete serial regression before publishing this slice.
- Second identical, quiet serial debug aggregate: **69,813 requests,
  4 mismatches**, again existing max(x,y) cases only (67609, 68684,
  68685, 68686), not new Contata comparisons. For 68684–68686 the
  source generated one branch and native generated none. The runner
  reports tuples in expected(source), result(native) order. Ordinary
  batches drain prior LLVM work before comparison; direct LLVM
  worker overlap was not established.
- Counterbalanced, diagnostic-only isolated runs of those four
  requests instrumented actual arm attempts (both source-first and
  native-first), keeping the one-second cap. Native returned
  UNKNOWN with zero guards/conditions in six of eight attempts:
  arm durations 0.783–1.044s against 0.765–0.988s remaining after
  branch setup; two took 0.839/0.899s and returned valid guards.
  Source returned valid guards in seven of eight attempts
  (0.333–0.754s); its one UNKNOWN at 0.824s had only 0.808s
  remaining. Per-process wall and CPU totals tracked closely.
  This directly demonstrates deadline sensitivity on both sides,
  more frequent on the native unoptimized build in these runs.
  Original source and validated debug binary restored exactly.
  Investigate standard optimized release build as additional real
  executable validation; retain original debug CI and both failed
  runs. No changed source oracle, limits, cases or comparator.
- Standard optimized pre-performance-fix release build succeeded,
  but exact repeated old four cases only matched 9/12 (debug
  remained unvalidated). Native/source timing still matters.
  Phase diagnostics showed actual weakest-assignments search
  dominates (e.g. 570–976ms, ~241–271 solver queries, up to 128
  recovered UNSAT cores including repeated queries). The attempted
  generic incremental validity solver was not retained: the Unit
  prelude carrier forced fallback, and fresh repeated Unit
  declarations in a single Z3 context are invalid. No disabled
  guard or unsafe cross-thread Z3 object was retained.
- Coherent native solver performance follow-up: source
  `semantic_minima` already reuses one solver/cache for a whole
  comparison pass. Native scalar-only minimization now uses one
  isolated Z3 context, one actual selector-independent assumption
  solver and bounded exact assignment/Name formula cache; Unit's
  real single-constructor sort is created once in that context.
  Predicate nonemptiness formulas are translated with the same
  genuine scoped counterexample machinery; only proven implication
  removes a valuation. Nominal/abstract/reflected constraints keep
  the original isolated comparison path. Shared context caches
  neither lexical expression lookup nor proof across declarations.
- MARCO strengthening caches the tracked core beside the exact
  positive assumption set it proved. A conclusive core proves any
  assumption superset containing it, and a conclusive SAT superset
  supplies an existential witness for every subset. Reuse these
  only without explicit deterministic max-check budget; preserve
  bounded-check source requery order. UNKNOWN is never evidence
  for monotonic inference; consistency still requires a genuine
  premise solver check and discovered MUS/MSS classes are still
  blocked exactly. This is native efficiency, not a change to the
  actual one-second cap, fixture, comparator, or proof obligation.
- New focused source weakest case compares a Unit-scoped
  semantically stronger strict-positive alternative, weaker
  nonnegative alternative and incomparable strict-negative
  alternative. New tests verify cached tracked cores remain bound
  to the original assumptions, reuse a real core for a superset,
  and scalar formula reuse across distinct valuation comparisons.
  Existing weakest smoke (now 24 comparisons) matched source
  assignments and statuses. Repeated exact max-goal replays still
  occasionally differ under wall-clock limits (both source and
  native); final complete validation of the combined patch is
  pending, not an asserted successful checkpoint.
- Combined optimized build with the performance follow-up: locked
  build, debug strict Clippy/fmt and **357 library +1 CLI required
  LLVM tests** passed. The entire optimized native recursion/guard/
  weakest/abduction smoke **158 requests, zero mismatches**
  (57 recursive, 36 guard, 24 weakest including the new case,
  41 abduction), including old branch-first max and actual source
  compiled walks. The same source oracle remains unchanged in
  the smoke. Debug focused branch smoke still had timing-sensitive
  failure in the excluded-x max case once; this is not reported as
  a successful debug aggregate. Exact combined debug executable
  SHA256: probe
  `047d93c11403d607405bdcc78d1c2ec75e4909ba98faf51280023cbabd628c39`;
  CLI
  `21299bf32206d4aebd6c33a933dcbe285269cdc7d683f318466a34fb4b06444d`.
  Optimized release executable SHA256: probe
  `af2fcd72c4a9a987575b1e26686f59a6b0a879847567527ca593207582a5af1e`;
  CLI
  `040b7c135eed9494e2492ca75846ccf366cf945282ab552b6dc54c052550e5d7`.
- Combined optimized Contata smoke **342 actual +17 native guards**
  zero mismatches; installed normal CLI **49 exact +1 error class
  +5 guards +2 cache** and installed synthesis CLI **99 exact
  +4 rejected mapping status contracts +9 guards**, zero
  discrepancies on complete retry. The first synthesis CLI attempt
  encountered source-only QueueFeederThread cleanup traceback text
  on the zero-budget TDSyn independent case; both processes exited 2
  with the same no-valid-candidate result. The unchanged complete
  retry passed exact stderr comparison. Final precommit passed.
- First full serial optimized combined aggregate **69,814
  requests, 1 mismatch** (old 67609 eager lazy max walk only).
  In this run the source offered the ordinary conditional with
  three holes while native actually produced the abduced conditional
  guarded by x>=y and an else hole. Both had 31 options and
  identical RNG witness. This is the reverse missing-guard side
  from the earlier repeated native deadline failures. Three exact
  isolated unchanged-comparator replays passed in both compilers.
  No new Contata or weakest-semantic cases differed, nor any of
  old 68684–68686 branch-only cases. Repeat the full optimized
  aggregate once without changing code, tests, budgets or
  comparison contract; the first result is not described as pass.
- Final repeated optimized full serial aggregate **69,814 requests,
  2 mismatches**, not a pass. Existing row 67004
  `property_samples` (seed 0, count 1) source unsupported versus
  native timeout; row 67609 eager lazy max walk again differed.
  Isolated exact retained-comparator replays: first case 3/3
  matched, second 2/3 matched. No new Contata or new weakest
  cases failed. Previous full aggregates and focused successes are
  separately reported above. The implementation and validation
  evidence are preserved; no publication is claimed or authorized
  by these failed full runs.

### Checkpoint 101 follow-up: independently measured finite semantics and wall behavior

After the recorded complete optimized aggregate failures, the finite-work
oracle and original-budget measurement are intentionally **separate**. The
complete ordinary aggregate is retained with its original strict comparator
and every previous fixture. The explicit test feature and probe modes
only extend safety ceilings in the finite-work oracle, not the installed
compiler, original probe mode, or the real-budget measurement. The scoped
override resets after every probe request; paired tests ensure the ordinary
one-second cap is retained when the mode is not selected.

- Two complete debug finite-work runs through the actual existing scalar
  sampling, lazy and eager walk, source-compilation and IFAB fixtures:
  **378 requests each, zero mismatches, zero implicit deadline/UNKNOWN
  outcomes**. The final gate independently rechecked **2,231 actual native
  scalar input terms and four actual emitted native then arms and Boolean
  guards** using the source checker. Both explicit max-check-limited
  abduction UNKNOWN cases remain explicit matching refusals, not proofs.
  Source-typed uninhabited-domain check confirms the actual false-refinement
  fixture is empty: source and native samplers both actually exhaust 64
  attempts and return unsupported; no empty sample set is accepted as
  a property check. The original source has no outer cap for this probe;
  in the final finite-work run the source takes 15.072 seconds, native
  0.714 seconds including transport, and both return unsupported.
- Two separately reported **original-budget measurements each ran all 378
  requests and had two mismatches**. First run: row 327 eager-option max
  walk, source attempt UNKNOWN after 949.097 ms on 937.227 ms remaining,
  native valid in 724.858 ms; row 356 excluded-variable branch, source
  UNKNOWN after 991.861 ms on 981.979 ms remaining, native valid in
  367.335 ms. Both are old max cases. Second run (with the final separate
  source-oracle vs comparator timing and native actual assigned budgets):
  row 355 lazy branch, source valid in 502.597 ms with 966.105 ms
  remaining; native UNKNOWN in 942.452 ms with actual 928 ms limit.
  Row 356 eager excluded-variable branch, source UNKNOWN in 968.311 ms
  with 962.441 ms remaining; native valid in 658.884 ms with 945 ms.
  Each losing side actually exceeded the same original one-second
  branch subdeadline; both sides had conclusive matching results for
  these fixtures in the finite-work gate. No production cap was changed
  or mismatch hidden. Original wall gate fails as recorded; it is **not**
  reported as passing. For the previously differing empty-domain sample,
  both source and native refused under the original limits in the final
  wall run (source 13.358 seconds, native 0.609 seconds, native cap 1s).
  This is evidence for bounded exhaustion vs wall timeout, not a claim
  that all earlier actual wall runs passed or that every prior timeout
  cause was proven.
- The explicit wall and semantic CI matrix jobs use original fixture
  functions and produce separate per-case JSONL evidence, including
  raw refusal reason, source-oracle and comparator elapsed times,
  native transport elapsed time, attempted branches, actual assigned
  milliseconds and UNKNOWN/expiry. A matching explicit bounded refusal
  is not a successful proof. The full ordinary aggregate remains a
  strict independent check; its real-budget failures, when present,
  remain visible.
- Final optimized all-target/all-feature build (including original-budget
  per-request telemetry): **378 finite-work requests, zero mismatches,
  zero implicit deadline/UNKNOWN outcomes**, again with 2,231 independently
  checked scalar terms and four then-arm/guard judgments. The corresponding
  original-budget run had **378 requests, one mismatch**: max eager-option
  row 327, source UNKNOWN after 954.304 ms against 951.746 ms remaining,
  native valid after 675.577 ms with 976 ms assigned. Both exact outputs
  still differ; the real wall gate is intentionally red. No retry
  until clean. Exact optimized probe SHA256
  `348fbe8963eb0d5d07ab17006edf886d2e095510f3fd15ea49bfb6b042350730`,
  native CLI
  `b4214fa416ea6a5677f57fa7f7af812a5f250ba83bf00b34710d446967217011`.
  Focused source-oracle and native wall records include assigned budget
  and duration; semantic and wall JSONL SHA256 respectively
  `9495c1b8a6da919b481fbfad449d61f1606576b80c30ef1c8f07d0bca4a7534e`
  and `ab57dfb907e36f946ddade617488af42dbc2d6b022b5915c429153dd1e0098de`.
- **358 library + 1 CLI Rust tests** passed including the explicit
  scoped probe-cap reset test; strict Clippy/fmt, generated table checks,
  Contata binding smoke (342 actual +17 native guards) and installed normal
  CLI (49 exact, 1 error class, 5 guards, 2 cache) passed. Pre-commit
  passed after formatting only the two new/extended test drivers.
- Optional full original-budget telemetry via `differential.py
  --wall-report <path> --llvm-jobs 1` preserves the old default runner,
  strict comparator, complete request stream, index order and original
  limits. Verified 64 identical actual original vs telemetry comparisons,
  exact serial index order, and distinct timeout/UNKNOWN/unsupported/
  rejected outcome labels; complete run remains separate.

- Full original-budget serial optimized audit completed with **69,814
  actual comparisons, 4 mismatches**, including **825 LLVM requests**
  with no mismatches. JSONL records are contiguous from 0 to 69,813.
  The original strict exit status is 1, not a pass. Row 67004
  (empty-domain sample) was source unsupported/native timeout; the
  actual native request elapsed 1,033.376 ms on the original 1,000 ms
  cap, versus source+comparator 15,811.735 ms. Exactly this input has
  an independently proven empty domain and matching 64-attempt
  refusal in the semantic gate. Rows 68685 and 68686 (existing max
  abduced branches) were source no branch/native valid branch,
  with actual native arms 315.447 and 320.495 ms against remaining
  budgets 990 and 989 ms, source+comparator durations 1,040.016
  and 1,060.576 ms. The focused real-budget logs directly captured
  analogous source UNKNOWN after the one-second deadline in this
  max family and matching conclusive semantic results; the full
  audit itself does not instrument the source's nested branch
  deadline for those rows.
- Row 69305 was an old owner-search fixture, newly observed as a
  mismatch: enumerative backend, two mutually grouped Boolean members
  with fixed examples, source returned no genuine fills and no joint
  gate (three zero-refinement rounds), native filled both and passed
  its joint gate. Actual native 2,062.308 ms, source+comparator
  7,191.140 ms, original group budget 6,000 ms and per-member 1s.
  Diagnose this separately with actual source member-search exception
  telemetry and independently source-checked native raw candidates.
  Do not assume that a longer source elapsed time alone establishes a
  correct native candidate or that all mismatches share a cause.
  The complete JSONL SHA256 is
  `40b210420ea8d17ec7e83e8c49551144970a67b3cb47986827ffa652bc0fd209`,
  aggregate log SHA256
  `04546a462fa0b931a4e9eb7509f9f86b8e0a9c765ad24bedfb1ce188fe4afc9b`.

- Added a separate verification of **all 16 actual owner-search fixtures**
  (eight diagnostic, eight public) including their actual native returned
  core terms. Original wall mode keeps 6,000 ms total, 1s per member;
  finite-round semantic mode explicitly grants a 30,000 ms test-only
  group safety allowance (5s per member), retaining the actual three
  rounds, source backends, seed and gate comparator. The earlier full
  audit's 69305 owner-search difference did not recur in the separately
  instrumented original-budget runs: both members actually returned
  and passed joint acceptance. Source's swallowed per-member exception
  in that aggregate is not retroactively observable; its exact cause
  remains unestablished. Do not equate elapsed time alone with proof of
  a timeout.
- The first additional independent gate test exposed a **test allocator
  artifact**, not a proven native acceptance defect. In the repeated
  separately compiled source gate, the preceding source search had
  advanced its name counter: source holes hf9/hg11, respective local
  parameters b8/b10; the native actual mapping for the g owner used
  b6. Freshly compiled source and native lexical problem manifests,
  with the existing source oracle's allocator reset, instead both
  have hf5/hg7 and b4/b6. Direct diagnosis rejected raw b6 under
  the inherited counter at typecheck, before any property check. Reset
  and restore only the independent test compilation allocator.
  Both original actual native mappings (real wall row 6 and semantic
  public row 14) then pass the actual unmodified source typecheck,
  examples and all three source properties at two trials each; the
  actual sibling f's b4 substituted for g's b6 is rejected in both
  negative controls. The final gate requires exact decoded source and
  native hole identities and never rewrites candidate variables.
- After that test correction, both complete owner gates passed
  **16 requests, 0 comparator mismatches, 0 inconclusive, 0 source
  gate disagreements, 16 independently source-checked actual native
  mappings each**. Original-budget owner report SHA256
  `a7becccfd0b047e642d0908fa6a14ec67bd7f342d05255dbf0dc3635dfd8ebec`;
  finite-round semantic owner report
  `163225dab817ff8e2b17d1fcfe2300db5101f4412fd63d61bd725c7c28d1f9dc`.
  Optimized detail-capable test probe
  `12939c79534d07ac94a4397ddabd154001d257179deca7892083e3a37881c383`.
  This additional opt-in test response field does not change ordinary
  owner-search output or the production compiler. The previous full
  audit's four actual differences remain reported; the original wall
  gate is not declared globally green on the basis of a later focused
  pass. Finite-search semantic validation covers 378 + 16 distinct
  corpus requests, 2,231 independently checked scalar values, 4
  actual branch then-arm judgments, and 16 actual owner mappings
  with independently checked joint outcomes. Whole compiler
  migration remains incomplete.

- An existing Rust one-second unit fixture
  `exhausted_refined_abduction_uses_actual_three_hole_fallback`
  timed out in two later parallel suite runs (the first after the optional
  owner detail field; the second after adding the separate semantic unit).
  Initial earlier required-LLVM 358-library+1-CLI runs had passed. Explicit
  diagnostic isolation of the unchanged original fixture passed in
  0.33s with the actual three-hole fallback; the additional finite-work
  semantic unit independently passed in 0.35s with no implicit
  UNKNOWN/timeout. These are distinct results, not a relabeling of a
  parallel timeout as success. CI keeps the original one-second test
  and runs it separately from solver-heavy unit tests; the rest of the
  suite includes the semantic unit with the original input and exact
  assertions. Production defaults, all prior fixtures and the wall
  gate's failure behavior remain unchanged.
  The final split was run, not merely configured: **358 library tests
  and one CLI test passed** in the semantic/rest-of-suite command
  (one exact original wall fixture filtered from that command only);
  the isolated original wall fixture passed as above, for **360
  executed Rust tests** across the two gates. Final strict Clippy,
  fmt and pre-commit passed. The ordinary opt-out owner probe
  diagnostic and public response schemas were checked unchanged
  on actual successful whole-group mappings; the extra detail
  is only explicitly requested by the new test harness.

## Checkpoint 102: checked refinement-derived scalar I/O

- Reference: `aeon/synthesis/refinement_examples.py::derive_refinement_examples`
  and the final example-required fallback of
  `aeon/synthesis/example_adapters.py::adapt_example_metadata`.
  Native `src/refinement_examples.rs` combines the existing owner-local
  CSV/assertion/property adapter with the real scalar refinement
  relation. It retains the original Rec-prefix lexical judgments,
  declaration/lambda binder substitution and exact result-hole guard;
  original metadata is copied, not mutated. `src/smt_solver.rs` adds a
  separate checked sampling session with native typed models, explicit
  domains and independent uniqueness/coverage queries. No Z3 handles
  or non-Send compiler contexts cross the scoped worker boundary.
- Int/Bool ground inputs are independently checked in dependency order
  and their result types specialized and checked. A witness is not an
  exact label unless all sampled input alternatives are UNSAT; a finite
  bound is not completeness. Report sampler termination, rejected
  rows and inconclusive uniqueness/coverage explicitly. The source
  adapter's relational matcher is implemented via actual native
  typechecking of each candidate output against its specialized
  type. Only unique Int-only rows get numeric training data in this
  implemented stage. Nonunique rows retain their relational matcher
  and do not supply invented labels.
- New standalone source differential smoke (native PATH empty of
  Python): **37 real compiled fixtures, 92 independently source-checked
  native witnesses, zero mismatches** in each of two separately run
  gates. Four additional actual reference-supported Unit, String,
  Float and ADT fixtures verify explicit native staged refusal. Per
  gate: 29 matched success statuses (including pre-existing metadata
  precedence without derivation), five matched unsupported cases,
  three matched no-checked-examples cases, four explicit staged
  guards. Negative/large integers (beyond i64), finite and infinite
  domains, dependent parameters, Boolean outputs, nullary, nonunique
  outputs and altered relational matches, no examples and exact cap
  vs actual exhaustion, contradictory refinements, missing owner,
  correct/wrong/nested holes, zero budget, CSV/numeric/explicit
  assertion precedence are exercised. Checked witnesses independently
  satisfy source type judgments and actual source SMT SAT plus
  alternative-output/coverage queries; exact finite input sets and
  binder identities match. No implicit unknown or rejected ground
  witness accepted in these successful gates. Arbitrary incomplete
  model order is not normalized into an exact parity claim.
- The ordinary gate retains the original 2s sampling budget and
  200ms per-solver check; actual maximum observed adapter times on
  these fixtures were 202.3ms source and 506.5ms native (adapter times,
  excluding compilation, process startup and independent comparator).
  The finite-semantic test-only probe uses the source's native
  deterministic SMT resource limit (1,000,000 units), same native
  sampler/uniqueness rlimit and explicit 2s native check safety ceiling
  within a 5s envelope; maximum adapter times 1,136.8ms and 1,267.5ms.
  Production limits remain intact. An earlier 5s envelope **without**
  the separate solver safety/resource mode failed on a source
  no-checked-examples status (case 9, 488.8ms source vs 299.7ms native
  returning five rows). That run is retained as a real discrepancy,
  not counted as semantic success or a retrospectively proven timeout.
  The subsequent distinct actual source resource-mode gate verifies
  the finite relation; the ordinary original-budget gate also passed
  separately, without relaxing its limits. Previous local #101
  original-budget aggregate differences remain documented.
- The hosted #101 Rust migration workflow for exact parent
  `caa51504313b75dae4680b332f0bbae441a59c82` (run 53310823842)
  completed all three jobs successfully, including the unchanged
  ordinary aggregate and the separate finite-semantic and wall
  search/owner jobs. That is a hosted parent result, not a local
  #102 whole-corpus rerun or a claim that the earlier serial
  wall discrepancies were erased. The #102 CI includes both new
  refinement-example gates alongside the unchanged prior corpus.
- Final native all-target/all-feature build and split required-LLVM
  Rust tests passed: 358 library + one CLI, plus the isolated original
  one-second fallback (0.48s), 360 Rust tests total. Focused unchanged
  Python source tests initially ran during build: 75 passed, two
  one-second AFTA/Bustle search failures (no expression enumerated).
  These are actual earlier source failures, not new Rust mismatches;
  the source production code/dependencies remain unchanged.
- Deliberate remaining scope: Unit singleton and exact Unicode String,
  rational-only Float decode/re-encode, bounded constructive ADT
  domains plus unbounded uniqueness/coverage, all unsupported opaque
  or polymorphic paths, real runtime candidate relational validation
  and archive/ranking integration for example-required public
  backends. The new local adapter and matcher are not public
  Contata dispatch or complete compiler parity.
- Strict Clippy initially identified the new large probe request variant;
  boxing that probe-only request preserves the wire protocol. Final
  full all-feature build, strict Clippy and no-default-feature check
  passed. The two full refinement gates were rerun with the final
  boxed wire request: again 37 cases /92 checked witnesses /0
  mismatches each plus four guards. Maximum final adapter times
  were 431.0ms source and 1,756.7ms native in the semantic gate,
  530.2ms source and 1,038.8ms native in the original-budget gate.
  These are observations, not performance guarantees.
- Final unchanged Contata regression smoke also passed 342 actual
  source comparisons and 17 explicit native guards, zero mismatches;
  this includes 1,560 generated binding terms and the independently
  checked jointly accepted/rejected compiled mappings. The two
  earlier Python one-second failures were rerun in isolation with
  their original source settings, without simultaneous compilation:
  both passed (7.29s combined test invocation). The initial failed
  run is retained; isolation is not proof of the exact prior cause.

## Checkpoint 103: Unit, Unicode String, rational Float examples

- Extend the actual source-shaped owner-local refinement adapter from
  Int/Bool to Unit, String and Float. Keep the existing source metadata
  precedence, exact lexical result-hole identity, independently checked
  ground arguments and specialized output matcher. Scalar Unit is
  the native shared singleton enum and literal; no numeric aliases.
- Native typed model extraction now has an explicit refinement-only
  rational Float path (refuse algebraic values, do not use the generic
  model extractor's approximation), and a String code-point cap of
  256 characters. The previous general String extractor retains its
  65,536-character bound and typed Unicode decoding. Reuse the
  existing exact rational-to-binary64 rounding and source shortest
  decimal SMT Real translation. No source production files changed.
- Distinguish raw model blockers from encoded executable-value
  blockers. Reject a model if the ground checker fails, block only
  that raw tuple; block raw accepted/duplicate inputs for enumeration.
  Deduplicate on re-encoded solver expression identity; use that
  exact re-encoded input and output in the independent
  uniqueness/coverage queries. Signed zero has one real SMT
  identity. No unknown or approximate model proves uniqueness.
  Numeric training labels include Int and Float only, and only for
  verified unique results; nonunique outputs retain their relational
  checker.
- Both actual source gates passed **76 compiled fixtures, 130
  independently source-checked native witnesses, zero mismatches**
  each, plus one explicit staged source-supported ADT refusal.
  All 37 previous cases remain, the three prior primitive guards now
  have real positive parity, and 39 added scalar/opaque cases cover
  Unit singleton and contradictions, shadowing, dependent mixed
  inputs, nonunique String alternative (a genuinely different
  accepted output) and wrong-type output rejection, escaped controls,
  embedded NUL, Unicode/non-BMP, 256/257-character boundary, rational
  Float extremes including subnormals and max finite, decimal
  rounding, signed zero and explicit algebraic failure. Opaque
  nominal type refuses sampling on both sides. Each mode matches
  61 successful source statuses, eight unsupported, seven
  no-checked-examples, plus the single explicit ADT stage guard.
- Two actual narrow rational-domain controls exercise reconstruction:
  the domain `0.1 < x < 0.10000000000000003` and identity result
  produced one independently validated re-encoded row, 19 duplicate
  inputs and no rejected models in each final run; no completeness
  claim. The tiny negative interval against zero produced one checked
  row, six duplicate inputs and 13 rejected raw models in each mode;
  no false second signed-zero label. The source 1/3 and 0.1+0.2
  fixtures have no checked examples because their decoded ground
  values do not survive the actual source/core check. Explicit
  algebraic Float and oversized String unsupported outcomes match.
  All successful cases independently check actual source SMT
  satisfiability, alternative outputs, and coverage; finite complete
  unique I/O sets (not arbitrary model order) match.
- Finite-semantic gate unchanged: actual source deterministic resource
  limit 1,000,000 and native opt-in same sampling/uniqueness rlimit,
  5s envelope and 2s native per-check safety ceiling. Observed maximum
  adapter time 557.2ms source / 1,158.4ms native. Independent ordinary
  2s/200ms gate unchanged: maximum 164.6ms / 905.0ms. Both run the
  actual native compiler with Python absent from native PATH; no
  timing/unknown status treated as parity. These are measurements
  of this run, not performance guarantees. Keep the existing entire
  ordinary aggregate and every prior timing gate in CI.
- Remaining: constructive bounded ADT relation domains from actual Rec
  constructor signatures and independent unbounded uniqueness/coverage
  checks (including constructor field contracts); general opaque and
  other unsupported types; real runtime candidate relational validation
  and archive/ranking integration before public example-driven
  synthesis dispatch. No default change, merge, or release.
- Native all-target/all-feature build, strict Clippy, no-default
  check and formatting passed. Required LLVM Rust suite: 358 library
  and one CLI test in the rest-of-suite gate, plus the isolated
  original one-second fallback in 0.41s (360 tests total). Actual
  unchanged Python focused refinement/example-adapter suite: 77
  passed (54.81s). The earlier #102 source timing failures remain in
  its historical record. The original shared literal solver family
  passed the standalone native smoke (179 direct queries and eight
  connected programs), and then the original aggregate comparator on
  that exact family with actual wall telemetry: **187 requests,
  zero mismatches**. This detects regressions of the generic extractor
  while adding the refinement-specific decode boundary.
- The first unchanged broader Contata smoke did not pass: at the
  existing `enumerative` 6s mutual `@require(f 0=true)`,
  `@example(g 0=false)`, property `f 0 != g 0` fixture, both actually
  accepted complete mappings, but the native first gate accepted
  (`[true]`, no refinements) while source observed `[false,true]`
  and one refinement round with zero added obligations. The original
  comparator still rejects that difference; the actual first run is
  preserved (no retrospective claim of its exact cause). Neither
  this owner-search path nor the source search algorithm was changed
  by the primitive sampling slice. Separate approved semantic and
  real-budget owner validations are reported below, not used to erase
  the earlier observed intermediate-gate discrepancy.
- Both separate independently checking owner gates then passed all
  **16 actual requests each, zero comparator mismatches, zero
  inconclusive, zero independent source gate disagreements, 16 complete
  native mappings independently source-checked**. On the exact
  earlier broader-smoke mismatch fixture, the semantic gate (30s
  group, 5s/member) and the original wall gate (6s group, 1s/member)
  both observed first-gate acceptance and no refinement in both
  implementations. Source returned genuine members, with g elapsed
  5.063s in semantic mode / 1.049s in wall mode (including overhead).
  This is evidence from new actual instrumented runs, not proof of
  the precise earlier source choice. The original smoke mismatch
  remains recorded; no whole new Contata smoke pass or ordinary
  full aggregate claim is made for #103.
- Hosted #102 Rust migration run 53320806704: both dedicated
  refinement-example tests and both finite-search jobs passed;
  native-and-differential has passed all steps through the standalone
  CLI checks and the exact aggregate is still running at this check.
  Hosted Python run 53320806612 completed 28/30 jobs; the full-suite
  and optional RL MCTS jobs failed (same two jobs as the previous
  checkpoint). The source code and dependencies were not altered.

### Checkpoint 104: constructive ADT refinement sampling and relational checks

- Generalized owner-local refinement tuples from scalars to typed
  constructive GroundValue trees, preserving source Rec lexical identities
  and concrete type applications/field substitutions. Actual datatype
  recognizers/accessors enforce declared field and return contracts in
  bounded sampling; independent unbounded uniqueness/coverage uses the
  source's depth-zero rule. Each term is ground-checked in the actual
  prefix. Scope changes invalidate the translation memo; no measure
  values or labels are fabricated. Explicit unsupported for unresolved
  abstract refinement parameters and unrepresentable carriers.
- The previous scalar path and production timing policy remain unchanged.
  The tests now exercise Wrapped Unit, nullary/polymorphic/recursive
  shapes, dependent field contracts, nested Unicode/Float fields and
  actual NAND full-adder: eight inputs, nonunique output depths, accepted
  different depth and rejected negative depth/incorrect logic. Bounded
  depth exhaustion cannot imply unbounded coverage. The separate
  recursive-measure audit reports source and native proof unknown
  without counting the case as semantic parity; three executable
  witnesses were independently checked, but completeness is false.
- The first additional exploratory structural-measure case
  (`Chain Unit`, length <= 2, identity) was rejected by the strict
  test when the source's coverage proof returned canceled. This
  observed inconclusive result is retained; the audited case has
  the same source fixture, limits and independent checks, and is
  explicitly excluded from the passing comparison count, not treated
  as successful coverage. Source/native uniqueness remains checked.
- Hosted #102 Rust migration run 53320806704 completed successfully
  (all jobs including exact aggregate). Hosted #103 run 53327974336:
  both finite-search jobs, original Contata smoke, scalar example
  gates, all native steps through CLI/artifact checks succeeded;
  the original exact aggregate was still running at this check.
  Hosted #103 Python run 53327974235 had 28/30 successes, full suite
  and optional RL MCTS failed (same two jobs as earlier); Docs passed.
  Neither Python sources nor dependencies changed.
- Next: example-derived metadata must actually drive native runtime
  candidate evaluation, relational output checking and whole-program
  joint validation, with real archive/ranking and explicit unsupported
  for remaining shapes before public backend dispatch. No default
  switch; draft remains open.
- Initial full independent semantic and original 2s/200ms wall gates each
  ran **91 conclusive compiled-source fixtures, 164 independently checked
  native witnesses, zero comparator mismatches**, plus one separately
  reported recursive-measure proof audit with three checked witnesses
  and inconclusive coverage, not counted as parity. Across all 92
  actual adapter calls per gate, 76 source/native OK pairs (one audit),
  eight no-checked-examples pairs and eight unsupported pairs. The
  audit's source unknown was recorded directly at
  `complete = uniqueness_solver.check() == z3.unsat`; no unknown
  sampling/uniqueness/ground checks are accepted. Maximum observed
  adapter time (not a guarantee): semantic source 388.1ms/native
  526.3ms; ordinary source 300.5ms/native 541.5ms. The #103 Float
  re-encoding/duplicate/rejection cases remain exercised.
- All-target/all-feature build, strict Clippy, no-default check, format,
  generated tables and all pre-commit hooks passed. Required-LLVM native
  tests: 358 library plus one CLI, and the original isolated one-second
  fallback passed (0.19s), total 360. Unchanged focused Python tests
  (`refinement_examples_test.py`, `example_adapters_test.py`): 77 passed
  in 29.65s. Original typed literal smoke: 179 direct + eight connected.

- The unchanged broader Contata smoke passed **342 actual requests and
  17 guards with zero comparator mismatches**, including an independently
  checked different source core choice. The historical #103 local
  intermediate-gate discrepancy remains in its record; this is a new
  actual original-budget run, not retrospective attribution.
- Added a structural-depth discriminator on the actual source: a Unit
  input and Chain result of length 0 or 4. Only nil is sampled at depth
  four, but the independent unbounded alternative-output check finds a
  longer possible result. The sample exhausts, has one row, complete
  input coverage, **nonunique** output, and no fabricated exact labels.
- Final gates after the discriminator: **92 conclusive actual
  source/native compiled fixtures, 165 independently source-checked
  native witnesses, zero comparator mismatches in each mode**, plus
  the separate three-witness inconclusive coverage audit (93 adapter
  calls total; 77 OK pairs, eight unsupported and eight no-checked-
  examples pairs including the audit in OK). Both actually observed
  the sole nil witness with unbounded nonuniqueness. Maximum observed
  adapter time (not a performance guarantee): semantic source
  410.8ms/native 866.8ms; original wall source 450.4ms/native 806.5ms.
  The ordinary aggregate remains unchanged in hosted CI; no new
  local full-aggregate result is claimed.

### Checkpoint 105: actual owner-local PBE execution and candidate gate

- Source `_pbe_probe` lexical prefix is evaluated once, exact Name IDs,
  with the real singleton Let/Rec binding and actual child environments.
  Raw probing follows source zip; candidate gate requires full consistent
  metadata rows. Typed scalar and registered constructor tuple conversion;
  raw/partial callable application and reusable first-row callable handle
  preserve actual lexical capture and reject cross-session use. Shared
  absolute deadline, per-execution native fuel and explicit resource/
  unsupported/error states. Legacy flattened Lists are explicitly
  unsupported in this constructive path, not reinterpreted.
- Metadata precedence, typed label equality versus real derived relational
  output check, independent actual whole-program QTT/CNF and prepared
  refinement proof, then owner-local mandatory runtime specs and actual
  target-dependent property corpus reused from adaptation. Unknown proof
  is not a passing or definitively rejected observation. Non-checkable
  objective ranking is deferred; unported checkable shapes refuse.
- Actual source entrypoint capture supplies independent real `pbe_probe`
  and checked validator; actual BUSTLE accept closure is exercised on
  finite supplied candidate vectors for the supported non-optimizing
  fixtures. This is a gate, not a native BUSTLE compiler/search claim.
  Tests distinguish example consistency from proof (explicit f(0)=0
  with constant 0 on an identity refinement; bare uninstantiated
  overloaded + despite correct operational outputs) and proof from
  runtime (require and property false). Explicit labels override
  refinement-derived rows; typed equality distinguishes False and 0.
  Raw repeated probes never re-execute printing prefix; owner/suffix
  and wrong lexical identity are absent. Bound operation reuse,
  curried actual calls, nested polymorphic constructors, Unit and
  Float probe seam, Unicode, length-four Chain beyond sampled nil and
  true nine-NAND full-adder candidate with alternate depth all tested
  against source. Unsupported malformed tag/arity, zero deadline,
  multi-hole and runtime error never count as acceptance.
- Prior #103 hosted Rust run 53327974336 completed successfully
  including exact aggregate. Hosted #104 run 53334720565 both finite
  search jobs passed; native full aggregate in progress at 18:45 check,
  all earlier smoke/CLI/artifact steps passed. Python and Docs workflow
  results unchanged in kind (Python failure, Docs success); no source
  changes. Check the exact job outcomes next wake.
- Next: real typed BUSTLE schema/constant/component extraction and
  actual operation enumeration with correct accept-before-merge,
  archive/fitness direction and seeded selection, before public backend
  dispatch. The source BUSTLE guidance model and other example-driven
  backends have distinct contracts. No default switch or merge.
- Final PBE smoke: **16 actual compiled-source fixtures, 39 supplied
  candidate terms, 81 actual candidate output observations, 33 selected
  corpus rows, 13 raw probes, nine repeated bound calls**; source BUSTLE's
  actual accept callback invoked for 12 supported fixtures. 18 accepted,
  15 example-rejected, two type-rejected, two runtime-rejected, one
  operational error and one explicitly unsupported output; zero
  comparator mismatches. Four additional native guards checked (zero
  wall deadline, multiple independent holes, wrong constructor arity
  and unregistered tag). The first exploratory run treated an
  uninstantiated overloaded + as typed; actual native correctly rejected
  it despite matching outputs. The source compiled counterpart has
  TypeApplication(Int); final suite tests both correctly instantiated
  positive and uninstantiated negative against the actual source
  validator, retaining the initial failure.
- The previous exact constructive sample gates both still passed **92
  conclusive fixtures / 165 independently checked witnesses / zero
  comparator mismatches**, plus the separate three-witness recursive-
  measure audit whose unbounded coverage query is unknown in both
  implementations and is not included in parity. The original source
  runtime smoke passed 104 actual scalar candidate checks, 247 sampled
  property trials and 13 solver search queries/26 actual candidate
  checks, zero mismatches; reports include genuine alternative solver
  choices and explicit rejections/errors/unsupported.
- All-target/all-feature build, strict Clippy, no-default check, generated
  tables, fmt and pre-commit passed. Required-LLVM native tests: 359
  library plus one CLI, plus the original isolated one-second
  fallback (0.29s) passed, **361 tests**, including the new cross-session
  callable/captured-row test. No production deadline or earlier
  aggregate fixture changed; the full ordinary aggregate remains hosted
  and was not repeated locally here.
- Unchanged focused Python reference suite including the actual BUSTLE
  backend (`refinement_examples_test.py`, `example_adapters_test.py`,
  `bustle_test.py`): **121 passed** in 42.36s. Hosted #104 Python run
  53334720501 confirmed 28/30 successes, failures full-suite and optional
  RL MCTS (same two jobs as preceding revisions), Docs succeeded.
- A separate instrumented evidence replay of the unchanged PBE test
  also passed all 16 fixtures, 39 candidates and four guards; private
  transcript retained 19 actual native requests/responses and 103
  independently compared source observation pairs (81 candidate
  outputs + 13 raw probes + nine bound calls). Largest actual native
  request wall time including compilation and preparation was 2.664s,
  not a latency or throughput guarantee.

### Checkpoint 106 — executable typed unguided BUSTLE value bank

- Ported exact typed scalar/structural validation and source ordered literal
  extraction (Unicode code points, one vote per example, ordered top 32
  substrings); source helper oracle: **51 structural/scalar values** including
  exact depth/node and Int/String boundaries, wrong fields/sorts, separate
  concrete parametric shapes, exact ordered constants.
- Native parameter atoms, independent constants, real nullary heads and
  cached owner-local `PbeCallable` per operation. Real child vector application,
  ternary conditional, positive ordered partitions/Cartesian products,
  pending batch flush, unique/duplicate/invalid counts, budget/value limit
  and exhausted/solution. Cached observations enter the actual checked
  whole-program candidate gate internally; the direct probe still observes
  its term. Acceptance precedes dedup. Unknown/unsupported/resource/time
  are explicit, not successful rejections. Printed-identity mode is a
  bank-only enumeration, not a claimed objective-ranking implementation.
- Actual independent source BUSTLE finite component-stream oracle: **19
  actual compiled-source fixtures, 487 generated expressions, 281 stored
  bank values, 21 real accepted candidates** (including seven accepted
  visits in printed-term mode), exact banks, typed vectors, weights,
  child positions, core terms, counters and stop reasons; zero mismatches.
  Real divide-by-zero and out-of-range values are counted as invalid;
  actual refinement and required-runtime rejections sharing a vector with
  the later correct term show acceptance-before-merge. The derived
  nonunique case accepts 99 although it differs from the solver's sampled
  output. Monomorphic Chain/Tree, polymorphic constructor and nullary
  Chain Int, structural observer, unary/binary nested, ternary/conditional,
  Unicode constant and explicit value-cap/exhaustion fixtures. Core terms
  compared structurally apart from generated locations. Source collector
  drives the selected component stream in the oracle; no fake labels,
  no native claim of full component collection or guided search.
- Prior #104 hosted Rust workflow 53334720565 succeeded including the
  original exact aggregate. #105 hosted Rust workflow 53342202176 both
  finite-search jobs succeeded; native full aggregate still in progress at
  the 19:35 check. Preserve original aggregate and existing finite-search
  gates; Python default and unrelated source dependency drift unchanged.
- Next: actual native BUSTLE/FTA typed component collection, ordered
  concrete schemas and typeclass alias expansion; online actual
  CandidateArchive via native bundled fitness and seeded Pareto selection.
  Then learned signature/model and public backend end-to-end/other
  backend coverage. No public dispatch, merge or default switch yet.
- Final source/native bank evidence replay: 20 JSONL records (19 compiled
  fixture request/response plus independent schema/constants), 283 unique
  candidates, 173 duplicates, 17 invalid; 281 actually stored values
  (two are still pending at early solution), 535 checked stored-row
  observations and 34 accepted-row observations. Four exhausted, one
  value-limit, 14 solution stops. Schema valid 34/rejected 17; exact
  ordered 5 Int, 2 Bool, 39 String constants. Max observed source
  enumeration 329.314ms and max native request including compilation/
  example preparation 398.699ms under the separately measured 15s
  envelopes; not a speedup or latency claim. Earlier exploratory source
  process emitted a multiprocessing QueueFeederThread bad-file-descriptor
  diagnostic after completing its checks; final evidence run had no such
  diagnostic. Preserve the exploratory log.
- Final required-LLVM 359 library + 1 CLI + original isolated one-second
  fallback (0.19s) = **361 tests**, no failures. Previous exact actual
  PBE oracle repeated: 16 compiled source fixtures, 39 supplied core
  candidates, 81 observations, 13 raw probes, nine bound calls, four
  guards, zero mismatches; unchanged Python focused BUSTLE/refinement
  suite **121 passed** in 41.99s (7 source multiprocessing warnings).
  No local full ordinary aggregate rerun; hosted workflow retains it.
- Final all-target/all-feature build, strict Clippy, no-default/all-target
  check, rustfmt, generated tables and full pre-commit all passed.
  The initial dependency build could not resolve the pinned Z3 release via
  the GitHub API; subsequent builds used the independently checksum-verified
  official Z3 5.4.1 release archive, not a different solver or dynamic
  substitute. No compiler/reference dependency changes.
