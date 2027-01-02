# Aeon compiler migration parity contract

## Scope and end state

Standalone native Rust compiler (`aeon` executable and Rust compiler library),
without Python in the compiler's runtime path. The Python compiler is the
reference during migration, not an implementation hidden behind a Rust CLI.
Do not remove the Python implementation, change packaging defaults, or claim
replacement until parity is established and cutover explicitly reviewed.
Preserve the existing public Python-facing workflow during the transition.
Separate any permanent binding/API design from this port; do not silently
remove the Python API. Native Python integrations and third-party synthesis
backends are tracked separately and cannot count as native compiler coverage.

Baseline: `bec02f84e8492746bb16374dd6a0e058bf59140e` (`master`, 2026-12-27).
Existing #746 diagnostic-recovery work and Python dependency compatibility
fixes are independent changes; re-characterize when updating this baseline.

## Units of equivalence

- Compiler CLI invocation: source bytes, arguments, stdin, working directory,
  module/search paths, options and environment in; exit status, stdout, semantic
  diagnostics (kind/message, source spans, ordering), generated artifacts out.
- Module compilation: interface, linked imports, inferred/elaborated/core IR
  (including binder identity, refinements, multiplicities and source locations),
  cache behavior, trust and diagnostic results.
- Verification: accepted/rejected/unknown, proof/VC obligations, counterexamples
  (validate the witness rather than requiring identical solver model choices),
  and resource limits. A skipped obligation must never count as a proof.
- Lowering/evaluation: value, observable effects and error class; LLVM/other
  compiler outputs tested by executing the supported target, not text similarity.
- Intermediate native units: typed operation + arguments in, value or error
  category out, using the Python implementations as independent oracle.

Only checkout-specific absolute paths (canonicalized relative to fixture roots),
wall-clock duration, incidental logging and nondeterministic solver witness
selection (when independently validated against the same obligation) may differ.
Do not normalize a change to inferred types, arithmetic, runtime outputs,
trust, deadlines, diagnostic class or source position. Freeze seeds and solver
versions when comparing; treat unknown and timeout separately from rejection.
Do not turn unsupported input or a fallback into a successful Rust test.

## First milestone: foundational values

The JSON-lines `aeon-port-probe` is a test-only seam, **not** the compiler CLI.
Its Python oracle directly calls the reference leaf modules. Compare every
multiplicity pair including borrowing and `n`, canonical/noncanonical token
spelling, rendering for all superscript/subscript mappings, identifiers with
unbounded integer IDs and Python Unicode trimming, source positions, and
persistent collection snapshot/update behavior. Also compare kinds (including
arrow variance, source display and constructor kind building). The probe reports
invalid token as a structured `ValueError` category (Python repr formatting of this leaf's
invalid token is not compared; actual compiler diagnostic text is not waived).
Names are UTF-8 strings; malformed UTF-8 and Python-only lone surrogate values
are outside this leaf seam. Positions use `usize` for genuine nonnegative source
coordinates; arbitrary synthetic negative coordinates are not compiler inputs.

## Measurement and next phases

`python3 rust-compiler/tests/differential.py --probe rust-compiler/target/debug/aeon-port-probe`
compares both implementations and reports input and mismatch counts; no source
runtime substitution inside the Rust probe. CI runs this plus Cargo tests,
format/build/clippy. Add a differential corpus for each new phase before shifting
production responsibility. Include malformed input, negative integers, large
integers, Unicode, ghost/refinement cases, recursion, borrowing, typeclasses,
imports, proof and synthesis holes, and real project examples. Use the existing
pytest tests and `.ae` examples as input corpora, not just translated assertions.

Sequence: foundational values → full core/surface AST and parser → binding,
imports, desugar/elaboration/lowering → type inference, ownership/termination →
SMT/Horn/reflection and proof traces → linking/artifacts and code generation →
CLI, LSP and integrations → native cutover with complete differential evidence.
Keep feature-by-feature coverage and failure counts in `PORTING.md` (including
unported features). Do not cut over or delete the reference early.

## Core AST and parser characterization

The AST test adapter accepts a typed, tree-shaped wire solely for the test seam,
not an artifact format. Serialize the independently constructed source objects
and compare their fields, including locations, raw literal bits and companion
metadata. Preserve the source comparison separately from a consistent
structural Eq/Hash. Data sharing during immutable liquid substitution is tested
natively; full Python object identity, mutable renaming, caches and runtime
objects require separate characterization. Source holes without a location and
nondeterministic object-address repr are explicitly identified; rendering of
these unstable addresses is not compared at this seam. Constructor shape checks
are limited to well-formed typed ASTs and actual source assertion cases.

For the native surface parser, reuse `tests/parser_locations_test.py` (nested
span `(1 + 2) *\n  3`, precedence and associativity), attached versus spaced
method/anonymous-constructor dots (`f 1.toString`, `f .Ctor`, qualified names),
and `tests/syntax_diagnostics_test.py` (EOF trailing newlines, comments, tabs,
imported locations). Additional coordinate control was characterized against Python:
`def x:String := "é😀" +;` produces `UnexpectedToken`, line 1 column 23 (scalar
offset 22); `syntax_diagnostic` span (1,23)–(1,24) and message
``Expected an expression after `+`, but found `;`.`` (semicolon UTF-16 offset
23, UTF-8 byte offset 26). Compare reference scalar source positions and test
LSP encoding conversion separately; UTF-8 bytes and UTF-16 code units are not
source column numbers. No span-normalization shortcut.

## Native core source parser seam

For `aeon/core/aeon_core.lark`, compare `parse_term` / `parse_type` on source
strings using a native Rust contextual lexer, LALR interpreter and AST actions.
The checked-in static tables are deterministic exports of the existing grammar;
Python is only a development generator and independent test oracle, not a
runtime dependency. Compare complete AST values including synthesized locations
(the existing core parser does not populate file spans), or raw failure class,
expected token types, offending token text/type and scalar coordinates. No
surrogate-only strings or resource-bound overflows are silently accepted: those
return distinct unsupported/resource categories and are tracked as outstanding
parity, not matched source failures. Native `Unliquefiable` is a representation
of the source parser's `None` refinement, never verified as a valid predicate.
Full exception text, compiler surface AST spans and syntax diagnostic prose
remain required at the appropriate surface/compiler boundaries.

## Native surface program syntax seam

The independent comparison now also operates at the full program grammar's
concrete syntax-tree boundary, including the reference proof-layout expansion,
contextual lexer/postlexer and Lark tree construction (filtered tokens,
inlining, generated list nodes and missing optional slots). Complete preorder
tree entries include token text and kind, child count, scalar token/rule span
and container span. Match syntax failure class and raw coordinates separately
from the actual public `syntax_diagnostic` message, original-line excerpt,
file location and rendered tab-aware caret. Compare Unicode code-point offsets
before LSP encoding, not byte or UTF-16 offsets. Tree positions are those of
the layout-expanded source, as in the reference; diagnostic excerpt coordinates
are clamped to original source lines. Frozen Python 3.12 Unicode data is
generated at development time, with no Python runtime dependency.

This seam does not measure `TreeToSugar` semantic transformations, semantic
errors, source-level AST field locations, standalone expression/type start
entrypoints, imports, elaboration or verification. Native syntax recognition
alone is not successful compilation. The next seam compares independently
transformed native and Python surface ASTs, including parser-generated binders,
proof expansions, synthesized locations, visibility, declarations and metadata.

## Semantic surface parser seam

Compare actual source-language `parse_main_program` and separately configured
`mk_parser("expression")` / `mk_parser("type")` to native semantic parser
entrypoints, not a reconstruction from reference ASTs. Reset the reference
fresh counter for each independent request and observe its final state; the
native caller threads an explicit fresh counter through parses. Compare all
typed AST fields (including nullable/optional metadata, order of declarations,
source vs synthesized locations, qualifiers, literal bits and generated
binders). Compare the raw and rendered syntax error fields from the actual
start rule; compare source semantic AeonError category, message and position,
and transformer VisitError's original exception class. Python traceback
and full transformer message parity remains outstanding.

Native source equality for `calc` is separate from structural identity,
honoring the source dataclass compare flags. AST transformation is not
binding or elaboration: elaboration-only nodes, shared mutable names/aliases,
caches, source comparator behavior on arbitrarily constructed non-parser
nodes and arbitrary runtime objects still require characterization. Explicit
resource and unsupported-scalar boundaries do not count as matched source
acceptance/rejection. In particular a missing proof fact must not be accepted
as a valid proof. Keep full compiler semantic/verification gates.

## Binding and scope-identity seams

Compare actual source → parse → bind for both semantic surface ASTs and core
syntax. At the surface-program boundary call the reference
`bind_program(..., expand_classes=False)` and the corresponding native
`bind_expanded_program`: typeclass expansion itself is a separate, not-yet
ported step. Compare declarations, all names and their IDs, kind/multiplicity
and metadata fields, source vs synthesized spans, and the final allocation
counter. In the surface seam also compare partitions of node-field paths
that refer to the **same newly allocated Name object** (IDs minted by the
binder, not all unrelated parser/global builtin identities). The native
name value shares an immutable allocation; structural equality and hashing
remain value-based. A forward reference in a mutual group must point to the
same prebound sibling identity, not merely a name with plausible spelling.
Test lexical shadowing, dependent argument/refinement scopes and decreasing
metrics (including scopes in leading lambdas), predicate parameters before
argument types, inductive forward references and constructor-scoped measures.

The core seam compares source parsing plus binding, as well as typed fixture
binding for nodes not emitted by source parsing (liquid predicates/Horn
arguments, recursive companion metadata). Explicit rejected shapes remain
rejected: unliquefiable/missing refinements, unsupported existential at this
binding boundary, and unsupported elaboration-only terms. Binding does not
verify types or proofs. The core binding phase clears old mutual companions
and the subsequent explicit population phase reconstructs sibling signatures,
parameters, metrics and bodies, matching the source.

Binding contexts have a separate executable mutation seam: both real source
contexts and native scopes use first exact (text, id) lookup for core, share
binder/name handles, preserve live type edits, distinguish replacing one
binder's name from mutating a name shared by multiple binders, invalidate
warmed positive caches when an earlier binder's name changes, and snapshot
the list structure on extension. Compare query results and alias identity
checks after ordered mutation traces, including the #723 regression.
Elaboration lookup is newest matching text, not core lookup. Compare
core/surface context entry binding plus an actual term, including builtin
declarations, type variables, constructor arguments and predicate sorts,
and distinct admissible uninterpreted binder shapes.

Native mutable handles are confined to scope entries; the bound AST
currently carries immutable shared Name values. Mutable object graph
identity beyond introduced binding names, propagation of arbitrary later
AST name edits through a shared name cell, raw invalid input field mutation,
trusted-name sets, constructor registries/instances and persistence codec
rebuilds are not yet full parity; do not treat these seams as proof of
elaboration or typechecking completeness. Test probe records explicit source
assertion categories, not full Python assertion prose. Full semantic
diagnostics and resource limits remain separate requirements.

## Surface transformations and typeclass expansion seams

Typed surface AST fixture operations now compare `get_type_vars` (including
its location-sensitive set behavior, lower-case constructor variables and
polymorphic shadowing), source diagnostic text for the fixture types,
one-step nested refinement normalization, exact-Name and normalized textual
type substitutions through terms/types, term substitutions through dependent
types and match branches, refinement-parameter substitution, top-level
refinement alignment and alpha comparison. The alpha comparator is separate
from both the dataclass-style source comparator and Rust structural Eq. Match
the historical choices (e.g. alpha comparison ignores multiplicities but
checks annotation types; source dataclass annotation comparison ignores the
type). Preserve source locations or synthesized defaults exactly as each
operation does. Numeric literals compare by Python's mathematical value at
this surface comparison boundary (including bool/int/float), not by core
floating-point term equality. Wire values retain exact literal bits.

These operations use typed constructed fixtures plus actual parser-generated
fixtures, not a claim that the input AST wire is an artifact format. For
unsupported input shapes compare the source assertion category or actual
ValueError message. Full arbitrary Python dynamic objects, unification
variables, arbitrary SInduction dataclass representation, nondeterministic
ordering of distinct variables with identical spelling in source sets and
Unicode-version edge cases are outside this seam. Do not equate an
unimplemented shape with successful substitution or verification.

The default native surface program binder now calls actual typeclass
expansion. Compare independently parsed programs passed to the source
`expand_typeclasses` or default `bind_program`, against native expansion
or default binding. Compare all generated declarations, ordering, dictionary
names, method/default/projection bodies including native-call expression
strings, superclass constraints, higher-kind parameters, quantities, original
declaration metadata, registry class/instance contents, allocation counts and
new binding-name alias partitions. On TypeClassError compare the exact
message, location and partial registry state. Preserve the source behavior
that classes and instances remain in the returned program, while the
registry is cleared for each expansion (even an empty program).
Overlap checks unify all head arguments, namespace each instance's variables,
retain repeated-variable equality and perform an occurs check. Constraints do
not disambiguate overlapping heads. Native provider qualification preserves
instance ordering and is unit tested. Imported class discovery, hoisting and
qualification in the full module pipeline, dictionary resolution at call
sites and verification of instance method laws remain unported; a native
dictionary AST is not a verified dictionary.

## Source session, module scopes and interface-import seams

Use actual temporary filesystem fixtures, not a precomputed resolution table.
Compare ordered search containers (cwd, cwd/libraries, installed package,
AEONPATH), fallback package discovery, canonical deduplication including
relative roots and symlink aliases, source paths recorded even for misses,
dotted module file names, override-only source files, universal-newline
disk reading vs verbatim override strings, parsed ASTs and exact fresh-count
state. Cache identity is compared across repeated canonical accesses and
across clear/new session; a failed parse must not populate the parse cache.
Compare missing-module diagnostics (ordered source container paths and
locations), raw/rendered imported syntax errors and source semantic errors,
package-only strict containment including symlink escapes, and filesystem
error category/path where available. Host fixture absolute paths are the
same on both sides. Non-UTF-8 path/surrogate representation, OS-specific error
prose and Windows path/UNC behavior are not established by Linux fixtures.

Compare source dependency-order projection on supplied module caches, with
shared dependencies appearing once before consumers. This is the source
link-order helper's observable behavior (including skipping missing cache
entries and visited cycles), **not** permission to compile missing/cyclic
source modules. Gather imported class/instance declarations in source DFS
order with datatype opens excluded and parse cache reused. The metadata
helper skips failed imports as Python does; complete compilation must report
them rather than accepting the program.

Compare name resolution over typed term/type inputs and independently parsed
definitions/module scopes, including lexical shadowing, dependent argument
and refinement scopes, nested method-call recovery from dotted syntax,
known-module missing symbols, unqualified ambiguity, datatype constructor
qualifier selection by insertion order, module-prefixing and refresh of
constructor scopes. Source implementation drops specific metadata when
rebuilding some definitions/recursive terms/instance arrows; preserve that
observable behavior in this port rather than silently fixing it. Compare
exact errors and source spans.

Compare the metadata-only source helpers for supplied module interfaces:
qualified/open/selective/aliased imports, existing seen modules, transitive
class declarations, type declaration deduplication, imported elaboration
entries and constructor maps. Context signature lifting uses the source
core-to-surface conversion on typed core fixtures, including predicate
conversion, implicit holes, source locations, exact literal bits, source
unsupported existential/invalid shapes, and the source's removal of
unresolved Horn-only refinements from lifted interfaces. Lifting a signature
does not discharge any VC. Fixture descriptors explicitly do not represent
trusted CompiledUnits; actual interface exports, source-cache invalidation,
artifact hashing/serialization, checking and full linked execution remain
required. Immutable AST name identity and context instance-list aliasing
beyond tested scopes remain open.

## Inductive expansion, structural induction, source inlining and spine seams

Compare independently parsed programs passed through the exact reference
phase order selected by a test (pre-binding without class expansion,
class expansion where requested, inductive rforall inference, inductive
expansion, or induction before binding). Observe every generated type
declaration, constructor/projection/measure/recursor definition, source
location, arity, quantity, instance flag, predicate parameter, name/ID,
and the fresh-name counter. Compare the actual five constructor registry
maps (ordered constructor groups, type parameter counts, field skeletons,
all measures, structural measures) and class/instance registry state,
including partial state after failures, repeated registration, and clear.
This is constructor metadata, not trusted solver evidence. A measure
is marked structural only on the source's exact constructor equations:
direct recursive fields with correct multiplicities and constant zero/one,
arbitrary-precision integer sums, either equation orientation, conjunction
search, binder identity and canonical measure spelling. A misleading
measure name or nonstructural contract never manufactures a recursive
cardinality fact. Clearing native metadata does not yet cover the
reference's SMT cache reset side effect, since verification is not ported.

Compare induction expansion into real recursive calls, let-bound induction
hypotheses and matches, field/hypothesis arity and constructor selection
(local declaration wins over import), and structuralRank metric synthesis
only when no explicit metric exists. Match exact ProofElaborationError
message and source span. This phase rewrites proof AST, it does not prove
termination or a theorem. The native source-import inlining seam observes
actual filesystem parse/cache state, reverse import order, dependency-first
definition order (including a diamond), prefixed definitions and
constructor/measure aliases, lexical resolution, public/explicit exports,
reexports, duplicate/aliased imports and ambiguity state, source registry
state, fresh counter and seen module scopes. Missing/syntax/name-resolution
errors stay errors; a dependency's parsed or inlined AST is not a trusted
module. Preserve source-specific scope and metadata quirks rather than
altering behavior during the port.

Compare isolated definition signature construction, unary Int recursion
metric inference, main tail/hole selection, type-declaration deduplication,
mutual companion signatures, uninterpreted signature context insertion and
nested SRec spines. Match lowering chooses the source's qualified or first
compatible inductive, produces handlers in declaration order, preserves
scope metadata and leaves unresolved matches or missing-case holes for a
later checker. It does not claim exhaustive matching, successful synthesis
or validation. Imperfect metadata propagation and Python-only native
expression strings are preserved at this AST stage solely for parity;
native evaluation/code generation must implement verified semantics
without running hidden Python. No full desugaring integration, subtype
verification, reflection, solver, checked artifact or execution claim.

## Definition type preparation and source proof preparation

Compare independent parsing of source definitions (including several files,
optional pre-binding and class expansion) followed by the actual source
passes in the selected order. A bare parametric constructor's fresh arguments
are shared inside one definition, not across definitions; explicit type
applications and higher-kinded arguments can remain unsaturated. Compare
full typed AST, fresh counter, source tags, argument quantities, metadata
resets, inferred variable kinds and forall ordering. Collect free variables
from signatures and embedded body types, honoring explicit type abstractions.
Implicit refinement parameters require an unresolved predicate applied to
its own refinement binder. Concrete predicates and same-file/imported
symbols remain concrete; inconsistent predicate sorts are an error. Verify
a different-file bare predicate does not accidentally suppress generalization,
and rforalls are inserted inside a leading forall exactly as in the source.

Compare first-declaration constructor canonicalization, exact-ID then
normalized textual concrete-type substitutions, nested refinements (including
the source's substitution traversal boundaries), context-variable and
uninterpreted signatures, constructor maps, and the source's removal of
instance-context metadata on reconstruction. Include explicit typed terms
with companion signatures, elaboration-only holes, and source locations;
canonicalization does not normalize predicate bodies or introduce trust.

Compare GPU import injection, inlining only fully applied standard
`Refinement_` definitions in predicate positions, and `_` marker expansion to
body equality or a public application identity for recursive/equation-based
bodies. Native/uninterpreted bodies, unsupported constructs, malformed
recursor handler arities, missing termination metrics and recursive values
must not be treated as reflected facts. A generated metric remains a proof
obligation; no native solver/termination evidence is installed by these
passes. The inliner has an explicit depth/fuel limit on pathological
recursive/exponential source inlining rather than an implicit Python
recursion failure (not an equivalence or successful verification claim).

Tactic lowering compares allocation order, unique hole identifiers, script
order, collision behavior with preexisting metadata and partially completed
definition metadata. Use both actual source parsing and constructed SBy
nodes: many current parser proof forms lower before this pass and therefore
do not exercise its late allocation. The native tactic metadata contains
only tactic scripts; arbitrary decorator metadata/queue composition and
execution are still pending. Proof holes remain holes, not evidence. These
passes are staged components; whole-program desugaring and verification are
not yet available natively.

## Surface decorators, display metadata and dependency ordering

Compare independent source parsing and binding, then actual sugar decorator
application, late tactic lowering and core queue collection. Preserve every
registered sugar/core name, strict unknown-name and invalid-contract errors
with source locations, IDE prefix/arity deferral, core-before-deferred
ordering, argument validation and helper order (all primaries first, then
helpers). The typed metadata carries documentation, hard bounds, recursion,
property samples, error/cluster expressions, goals, examples, numeric
training rows, legacy scalar/list I/O and registered constructor trees,
parameter names, misses and tactic scripts. Goals retain their direction,
length and kind; a `require` goal has zero length and a generated violation
helper, not an already-satisfied contract. Preserve scalar representations
including arbitrary integers, exact float bits and Boolean distinctions.
Compare the full AST and metadata after each phase, including freshly
allocated helper names and the pending core queue; metadata is not proof,
execution, evaluation or authorization to emit LLVM/GPU code. The function
metadata records are typed; the harness compares field membership/values,
not the incidental iteration order of keys inside a metadata record.

CSV comparison includes actual authorized fixture files and inline text,
non-strict comma/quote handling (quoted newline, CRLF versus inline CR,
escaped quotes, empty cells/rows, malformed records), declared scalar types,
Unicode decimal digits, numeric/Boolean parsing, exact numeric-vs-categorical
loss, and the same column/row error categories and messages. The native
expander takes an explicit file-reading capability from its caller rather
than using hidden ambient file/service access. It does not evaluate arbitrary
expressions in examples or data. Complete platform-specific I/O diagnostics,
rare Python repr Unicode categories and resource boundary cases remain open.

Native `@example` text uses the surface expression/type printer with
precedence, infix Unicode spelling, width-sensitive document layout,
display-only beta/conditional normalization, unused-name handling and typed
annotations. Compare independent actual source and typed terms, including
nested groups past the 120-column layout width. The printer's local caches
avoid repeated traversal of the same document choices. Display-only
normalization has bounded work; whole-program AST formatting, the source
recursor-schema restoration pass (including already-linked Core schemas and
its fresh-name effects), and fallback induction dataclass repr are still
pending. No compiler transformation or verification depends on display
simplification.

Compare native provider hoisting with Python's real symbol table and source
hoister on the same strings and parsed programs, both before and after the
stable native-import partition. The pinned RustPython parser is used only
as an expression syntax parser (no interpreter/VM or imports). Global-name
analysis observes lambda/default lexical scopes, comprehensions including
Python 3.12's module-level inlined iteration names versus generator-local
names, walrus scope/error rules, calls, subscripts, f-string expressions and
Unicode 15.0 NFKC identifier normalization. Compare actual native expression
strings from the repository's libraries/syntax examples and adversarial
fixtures. A failed parse/scope analysis leaves the native diagnostic to a
later compiler stage just as the reference hoister ignores syntax errors.
There is no claim of complete Python 3.12 syntax or runtime compatibility;
new syntax not accepted by the pinned parser and resource limits must be
resolved before enabling native expression execution. No Python source is
executed in Rust. Name collection over all relevant definition/term/type
fields and dependency-first stable traversal preserve cycles, exact symbol
identity and last-by-name lookup behavior; hoisted definitions are not
checked or trusted. Native module/compiler orchestration still pending.

## Connected desugaring and preparation boundary

The native desugar phase now composes the prior native preparation passes in
reference order. Compare actual independent parse, theorem-statement check,
induction expansion, prebinding with classes deferred, `desugar` and optional
final context/term binding. The prelude's 29 source signatures are parsed by
the native surface type parser on an independent import-time counter (not
evaluated); compare their exact context entries and the source overwrite order
of extra variables. Compare the entire returned desugared term and context,
all declaration, constructor and metadata fields, fresh state and partial
constructor/class registry state on failure, and the post-bind term/context.
Compare actual source and generated decorator syntax diagnostics, exact theorem
statement diagnostics, namespace/qualified-name errors, source import errors,
and decorator/CSV errors.

Main-source tests access shared temporary filesystem fixtures and actual
checked-in library files, including transitive dependencies; module-path tests
also supply explicit ordered interface descriptors and compare against the
same source metadata path. They do not claim independent dependency verification,
export artifact generation, or a compiled-unit cache. In the native module path
with no supplied dependency interfaces and a file import, return an explicit
missing-interface result rather than attempting an unimplemented recursive
compiler. Partial supplied metadata has the source helper's skip behavior; a
later compile driver must check missing/rejected units before accepting any
module. Imported induction metadata is supplied by the caller, as in the
source driver; full checked dependency preparation is still pending.
The theorem-statement check rejects explicit holes in statements but does not
complete or accept theorem bodies. The post-bind term is elaboration input,
not an inferred or verified core term. In particular unexecuted native
expressions, unresolved synthesis/proof obligations, core hooks and SMT
cache/trust behavior remain outstanding. Whole-program native compilation is
not yet claimed.

## Inference graph and resolved type-conflict seam

Native inference types live in a compilation-local arena with typed internal
nodes (variable, applied constructor, union, intersection) and stable object
identity distinct from source structural equality. They cannot be exported
as a surface type until the internal nodes are eliminated. Compare actual
Python `elaborate_foralls`, `type_substitution`,
`type_variable_instantiation`, `free_type_var_names`, `apply_constructor`,
`unify`, `extract_direction`, `_resolve_uvars`, `_same_inferred_type`,
`_merge_inferred_refinements`, `_base_subtype`, `replace_unification_variables`,
`remove_unions_and_intersections` and `handle_unification_in_type` against
independently parsed source types and constructed shared graph fixtures.
Track created variable identities by allocation order, preserve repeated
concrete-bound identity, ordered lower/upper edges and their original
source terms, memo invalidation, inferred parameter/function metadata and
fresh counter state after every step. Compare both raw conflict requirements
and rendered error message/location when the requirements are surface types.
No inference-internal type is printed as a fabricated resolved type.

The graph contains no solver trust. Structural unification deliberately
strips refinements at the source's same points; final dependent refinements,
type argument holes and constraints need later core verification. Native
direction traversal handles shared/cyclic bounds by identity; explicit
first-bound recursive resolution is bounded and fails rather than accepting
a recursive type, and coinductive equality of pathological recursive
dataclass structures is not claimed equivalent to Python's RecursionError.
Multi-variable shallow forall introduction has Python-set iteration order
ambiguity; compare single-free-variable and explicit forall cases here and
keep the source-order choice documented. Refinement method selectors require
actual lexical method resolution; native collapse returns an explicit
PendingMethodResolution rather than treating them as solved. Diagnostics
that still contain inference-only types remain structured; source excerpt
attachment and full elaborator diagnostic rendering are future seams.
Bidirectional term elaboration and final inference-free lowering are still
required; the graph operations do not establish checked program parity.

## Bidirectional term elaboration (first pass)

Native elaboration uses a typed term intermediate (separate from surface
syntax) with arena type IDs in annotations, explicit and implicit type
applications, refinement abstractions/applications and dictionary holes.
Source literals share primitive type objects before binding; binding creates
fresh type nodes, so equal but independently allocated bounds retain their
reference identities. Compare actual independent synth/check (including
ordinary and dependent abstractions, conditionals, recursive and nonrecursive
bindings, implicit instantiation, explicit type argument bounds, refinement
polymorphism and dictionary-hole insertion). Compare entire intermediate
terms, inferred result types, all ordered constraints and their original
source terms, generated names and final counter. Lexical variable/method
lookup is newest-by-text; method calls reinsert receivers at the matching
explicit argument position, skip instance arguments, and eta-expand partial
applications. The first top-level check pass retains signatures for diagnostic
recovery and returns a distinct rejected result; only Ready can proceed to
inference removal. Preserve the reference's first-pass-only failure semantics
rather than adding the unrelated core recovery PR.

The independent corpus also connects actual parsing, theorem-statement
preparation, desugaring and final binding to shallow forall expansion and
the first check spine; compare ordered errors and recovered intermediate
trees. The recovery tree is diagnostic data, never a successful program.
Both reference and native run only the first elaboration pass in this seam.
In particular, Boolean ordering is rejected later by the source, not a
first-pass failure. No verification or actual dictionary resolution yet.

One concrete unsupported intermediate case remains in the differential
harness as an explicit known gap, not a parity pass: an explicit refinement
application such as `id{Int}{|fun n => n > 0|} x` may need to insert an
elaborated predicate whose own type application still carries a unification
variable into the dependent result type. Native export correctly refuses
that unresolved annotation, and substitution returns UnresolvedReplacement
if the actual referenced predicate needs it. For unused parameters the same
source traversal still runs, without manufacturing a term or dropping a
predicate. The reference elaborates that example. The harness independently
runs both implementations and requires this exact explicit gap; a changed
result fails the gate until reviewed. The next stage must represent
inference-typed predicate terms in the type graph and remove the exception,
then implement complete inference removal, lexical refinement selectors,
instance evidence resolution, second-pass errors, and lowering. A synthetic
type argument or an unchecked dictionary must never be treated as evidence.

## Complete surface elaboration and typed dependent predicates

Graph types now store the same typed Term intermediate used by elaboration,
including inside refinement predicates and datatype refinements. Value
substitution preserves the actual replacement tree and arena annotation IDs;
a predicate lambda that contains an inferred type application is never
prematurely exported, weakened, or substituted by a placeholder. Source
type identity remains memoized and ordinary syntax is lifted without fresh
inference allocation. Recursive declaration annotations, companions and
metrics also carry typed graph references. Preserve the source's distinction
between alpha comparison (unknown graph type cases compare false) and
dataclass equality (live bounds, source metadata, cycle guard). The formerly
explicit known-gap fixture now participates in ordinary exact differential
comparison; no exception remains in the harness.

Source synth/check and re-synthesis of the typed intermediate share the
same native algorithm. Bound provenance and conflict requirements can carry
an elaborated term, including unresolved type arguments; diagnostics with
unexportable source/type annotations remain structured instead of inventing
surface syntax. During removal, re-synthesize the original elaborated let
value (with the source's honest Top fallback) and the already-processed
type-application body. Preserve fresh allocation, explicit supplied
refinements, Base/Arrow kind behavior and inferred Horn holes, not proofs.

The connected second pass performs union/intersection removal with lexical
scope, selector resolution inside refinements, ordered-comparison rejection,
and class-evidence resolution using the actual compilation-local registry.
Lexical givens and projected superclass evidence precede global instances;
unique unresolved-variable-compatible givens are considered only after
exact matching. Match full class heads and arguments, higher-kinded
constructor patterns, repeated forall variables, dependent instance
constraints, ambiguity and nontermination checks. Resulting dictionary terms
must still be checked in core. The first-pass rejection prevents all second
pass work; second-pass diagnostics accumulate per declared top-level
definition and return no eligible term on error.

Compare the actual Python check and removal spines, source-generated
declarations, source/synthetic locations, typed results and causal bound
state; include real packaged library imports, lexical/given/class instances,
refinement selector placement, explicit abstract predicate lambdas and
captured-variable controls. Native elaboration success is distinct from core
verification, runtime execution and source-level assertions. The captured
wrapper variants with equal input and stronger output refinement all
elaborate, although the reference verifier rejects the stronger result;
retain those as future checked-compiler gates. Only a genuinely
inference-free term can be exported to ordinary surface syntax, and the next
stage must lower that term and its context before any verifier claim.

## Surface lowering, context conversion and bound core

Compare actual elaborated source terms and contexts lowered to the native
core representation, plus the independent reference's lowering-only
sequence `lower_to_core_context`, `lower_to_core`, `bind_ids`, and
`populate_mutual_companions`. Compare ordered context entries (including
kinds, typeclass/linearity metadata, datatype predicate sorts and uninterpreted
signatures), the raw core AST, bound core/context, mutual companion values
and metric formals, source/synthetic locations and the fresh counter.

Surface liquefaction retains the reference's first-order application shape
and location rules, distinguishes an absent liquid representation from
LiquefactionException/assertion, preserves Horn names and ordered available
base-variable sorts, handles typed applications, lets, recursion, conditionals
and exact literal values. Type lowering freshens abstraction binders before
lowering their domain; only base-like domains join the Horn environment and
get the dependent-result variable substitution. Nested refinements are
normalized, unknown binder IDs freshened, bare Set becomes Set Int, Top and
refinement/type quantifiers retain their actual source meaning, and datatype
predicate arguments are lowered through the core predicate conversion. A
nonliquid refinement is explicitly invalid; it never becomes a true predicate.

Core parser normalization and core liquefaction now share native operations
with lowering rather than retaining two implementations. Preserve the source
value/type substitution traversal and location quirks, constructor-predicate
Horn sorts, and simultaneous use of the constructor registry for guarded
eliminators. The latter requires exactly the declared handlers/fields;
a function-valued field cannot be applied through a first-order selector.
The returned tester/selector terms are not verified claims or freely assumed
axioms. Recursion depth and shared normalization work limits fail explicitly.

**Important boundary:** this connected test is the pure lowering seam, not
yet the complete compiler driver. The frozen driver first lowers a context
and checks calls inside refinements, then evaluates eligible closed
refinements/closed pieces (or defers for user holes), and only then lowers
again, binds and completes theorems. Neither implementation in this seam
runs that earlier precondition check/evaluator. For example, a call with
0 or -1 to a positive-argument function may produce a structural core term
here, but the actual Python driver rejects it before folding; higher-order
List.all can be nonliquid here yet evaluate to true in an accepted program.
Never use a lowering-success result as checked compiler acceptance. The
existing precondition and refinement-execution fixtures are retained for
the future connected check-before-folding gate.

## Core typing context, primitive signatures, sort inference and WF

Native typing context reads the live bound scope rather than inventing types:
first exact value/type-variable lookup, last exact constructor declaration,
lexical concrete-variable shadowing (a refinement binder hides an earlier
concrete spelling), constructor higher-kinds and instantiated predicate
sorts. Trusted names remain a distinct, empty set for this pre-verification
stage. Builtin injection is the same context initialization previously used
by binding/lowering.

Primitive literal and operator signatures preserve selfification, exact
fresh-name allocation, Bool false negation, Unit literal identity, the
polymorphic Set operators, and the divisor precondition for both / and %.
These are types that generate future obligations, not a division-by-zero
proof. Distinguish ordinary type substitution (stop at matching forall,
combine nested refinements) from type variable instantiation (traverse
forall, combine refinements on a directly replaced type variable); preserve
constructor-head application and predicate Horn-slot type mapping. Source raw
instantiation allows some ill-kinded refined abstractions and nonliteral Horn
slots with nonbase sorts; retaining their raw fields does not validate them.

Compare native liquid contexts, ordered term/type queries, function signature
projection, fast needed-symbol lookup with existential fallback, explicit
bound variable precedence, refinement and reflected binders, polymorphic
sort equations and occurs checks, nested datatype sort unification,
Int/Float coercion, legacy Set Int, nullary constructor schemas, ite and
Array_get's implicit dictionary argument. For map/set projections compare
key-value contents and the multiset of known types rather than arbitrary
Python hash iteration order. Non-base types and unsupported predicates
are not silently treated as Bool. For a Horn application the source returns
the Bool sort, not a discharge of its unknown predicate. Preserve the source
literal Bool fast path and well-formedness's exact Base/Star behavior,
predicate-domain instantiation/fresh witnesses, lexical extensions and
failure/exception distinction. Error classes are compared at this seam,
not full liquid diagnostic wording; depth-bounded work fails explicitly.

A connected test uses actual parsed, prepared, desugared, elaborated, lowered
and bound programs. Compare the independent reference/native well-formedness
outcomes of actual context signatures and top-level recursive declarations
in lexical scope, including genuine packaged-library and refinement cases.
It still deliberately does not check bodies, check source-level refinement
call preconditions, execute closed predicates, discharge VCs, recognize
trusted artifacts or evaluate programs. In particular a well-formed Bool
predicate can be false; this is never evidence that its contract is proved.

## Core verification-condition construction and subtyping

Native verification conditions use typed immutable shared nodes for the six
source variants: liquid, conjunction, implication, uninterpreted/reflected
function declaration and type-variable declaration. Preserve source locations,
predicate slots and the declaration's refinement flag. Structural equality is
separate from the legacy comparison (including type/liquid comparator quirks
and the declaration flag ignored by source equality). Literal true is the
conjunction identity; a false conjunct is not silently discarded.

Compare the exact source alpha key, including allocation order, branch-scope
restoration, raw Horn representation, Unicode identifier classification and
Python string escaping, and the source legacy variables_free_in projection.
The source alpha key intentionally ignores some observable distinctions
(e.g. quantity, refinement declaration flag, and most locations), and its
existential fallback retains a dataclass representation. The free projection
is not semantic free-variable analysis (source compares strings to Name and
omits uninterpreted/type declarations). Neither of these legacy operations
is sufficient as an independent proof/cache identity. A raw unresolved
LiquidHole has process-address-dependent Python repr; native code rejects
that key rather than fabricating a canonical proof key. Explicit depth/work
limits return errors rather than successful checking.

The dependent value substitution operations are distinct from type-variable
substitution and from each other: matching refinement forall scopes differ,
value/refinement binders shadow, the refined base remains outside its value
binder, constructor predicate substitution avoids capture, and existential
binder types are traversed until the matching binder. Nonliquefiable
abstractions are left unchanged; unsupported implicit-refinement placeholders
raise an error. Preserve actual source locations and multiplicity.

Core subtyping constructs obligations, never solver outcomes: bare value
types are wrapped with fresh singleton names, constructor argument covariance,
invariant datatype predicate arguments (two directional implications after
sort validation), erasure without reconstructing missing relations, dependent
function argument contravariance/result covariance, borrow-vs-owner
distinction, rigid polymorphic opening and arbitrary refinement predicate
declaration. Existential-left binds implications in reverse order; source
opaque right-existential behavior retains only the body, not a witness.
Preserve declaration lowering including return-refinement erasure, trusted
contract opt-in, first-order-only declarations, measure-specific polymorphic
result rule, and reflection-domain signature without own postcondition.
No unverified routine receives trust through this seam.

The connected corpus reaches actual source programs, lowered bound contexts
and lexical recursive signatures. Compare declaration constraints in an
untrusted context plus reflexive signature subtyping obligations, raw VCs,
fresh counts, exact legacy alpha keys and projected names. This is not
synthesis/checking of term bodies, entailment, theorem discharge, ownership
checking or source acceptance. The actual driver still requires precondition
checks before refinement evaluation/folding; no proof or runtime result can
be inferred from the shape of an obligation.

## Abstract-refinement instantiation, Horn freshness and core body checking

Port actual explicit predicate application (including curried lambdas,
liquefaction after inlining, simultaneous substitution, and datatype
predicate arguments), and implicit Horn application with the full predicate
domain list, last-domain fallback and source literal-slot checks. Preserve
the original argument at a matched implicit application; do not recursively
instantiate it as the explicit variant does. Preserve source distinctions
between predicate-parameter shadowing and the type walk through a
refinement forall. Unknown or invalid liquid syntax yields errors.
Fresh Horn instantiation uses the ordered admissible context and result
witness; native datatype predicates use instantiation-specific domain sorts,
with higher-order or missing domains rejected. Occurrence queries distinguish
the source list (which skips reflected function bodies) from the Boolean
query (which includes them). Neither operation solves a Horn variable.

Native core term checking generates obligations for primitive literals,
exact primitive and lexical variable identity, annotations, holes, expected
abstractions, type/refinement abstraction and applications, ordinary calls,
non-function lets, and conditionals. Preserve raw application identities
only for the source-eligible heads, with the original 64-node budget unless
explicit exact mode is requested. Reuse an argument's exact inference
under the same scope; lift function/argument existential binders only into
the appropriate obligations and result. In an if, check the guard's own
preconditions outside its returned facts; branch-local result witnesses
are guarded by the condition or its negation. A nonliquefiable guard has
an opaque Boolean witness, not invented facts. Check-mode and synth-mode
fresh-name ordering is separately compared. Substitution of a liquid value
through term annotations follows the source, preserving recursive metrics
and companion metadata.

Compare raw inferred types, raw constraints, alpha keys, legacy free
projections, fresh counter and source error class. An error category is not
yet the complete source error payload/message. Explicit unsupported
boundaries: recursive declaration trust and termination, function-valued
let reflection, dependent recursor checking, array-valued core literals,
and full ownership/linearity checking. Neither a generated true VC nor
the presence of an equation makes a native body an accepted program.
No native SMT validity, Horn solving, module trust or execution is claimed.
Connected fixture bodies use the actual prepared/elaborated/lowered/bound
core and declared lexical input signatures, independently comparing checked
nonrecursive definitions, including conflicting refinement obligations.
They do not mark any declarations or modules trusted, execute refinement
precondition checks/folding, check recursion or certify compiled artifacts.

## Recursive definitions, termination, reflection and constructor cases

A recursive body does not obtain its declared refined codomain as an
inductive hypothesis without the whole group's metric. Erasing the return
contract leaves argument refinements and multiplicities intact; nested
datatype return arguments are erased, as are return-side relation arguments.
Check-mode freshens declared and sibling signatures; synth-mode preserves
the source signatures. The body, continuation and termination obligations
remain separate; the termination condition may not assume that same
definition's reflection. Sibling signatures and formals follow the actual
mutual-group metadata; a sibling without an appropriate metric cannot
establish descent. Explicit trusted declarations are still controlled by
the context's trusted-artifact set; native builtin-head recognition only
chooses the source declaration signature, not an arbitrary trusted module.

Reflection recognizes actual lowered lambda and type signature structure,
aligns value formals to type formals, rejects Horn bodies, opaque native
identities and refinement-parameter-dependent bodies, and admits external
symbols only as in the source structured result-identity gate. Array logical
bodies require the exact checked implementation pattern, argument types and
builtin name identity (including Copy evidence); no native Python string is
executed. Recursive reflection availability is conditional on the separate
termination VC. Neither an identity nor metric metadata asserts validity.

Native termination construction traverses the actual recursive body,
including beta/let substitution, call paths, nested lexical refinements and
generated constructor branch facts; it aligns caller and callee formals, uses
each sibling's actual metric, rejects malformed/incompatible measures, and
requires strict lexicographic descent plus nonnegative callee measures.
Earlier path and binder facts cannot leak into unrelated paths. The source
failure to infer an optional type omits only that evidence; native-only
resource/deferred errors propagate instead of being mistaken for a source
failure. Explicit work/depth boundaries return errors. Termination VCs are
not discharged here.

Motive-directed checking re-instantiates generated eliminators at the
expected result type and actual scrutinee type arguments. Retained
datatype relations use a common predicate, erased relations have separate
safe constructor evidence that bounds the proposed stronger relation;
preserve field scope, constructor result equations and branch hypotheses.
Computed predicate scrutinees are scoped under a single witness. The source
narrow syntactic contradiction check rejects obviously unreachable
branches; other refined-scrutinee reachability cases require auxiliary SMT
entailment, currently an explicit deferred result (not fabricated reachable
or unreachable). Nondependent computed scrutinees use ordinary
synth/check. Native solver-free parity covers source cases not requiring
that auxiliary query. Full ownership/QTT, array-valued core literals,
native solver, trusted-module verification, refinement execution/folding,
theorem checking, runtime and public entry points are outstanding.

Compare complete raw types, constraint structures/locations, legacy keys
and name projections, fresh counts, reflection candidate bodies, occurrence
paths through actual VCs and error categories. Connected tests run actual
program construction through core checking over the full bound term,
including structurally correct and incorrect recursion, mutual definitions,
and retained/erased datatype match examples; these are constraint-generation
results, not native verification outcomes.

## Ownership facts and ordered QTT usage

The standalone native `linearity::check_linearity(term, context)` entry point
implements the source's separate `ownership.py` and `linearity.py` pass over
linked core syntax. Its `Result<Vec<Diagnostic>, AnalysisError>` distinguishes
an empty list of **usage** violations from a failed, incomplete or exhausted
analysis. It does not discharge type/refinement, reachability or termination
constraints, complete synthesis holes, authorize code execution, or make an
imported signature trusted. The compilation driver must still order all of
those phases as the source does.

- `ownership::Shapes`: exact transparent type wrappers and scalar identity;
  retained owners, returned closure profiles, borrowed formal roots,
  specialization, merge with formal alignment, opaque recursive-result
  collapse, and admissibility at quantified callback parameters. External
  signatures are conservative; annotations cannot erase an inferred owner.
- `ownership_facts::Analysis`: infer on an isolated runtime occurrence tree
  (immutable `Arc` subtrees shared by distinct positions must not overwrite
  lexical facts). Preserve exact bound names, type facts, reference sets,
  origin projection and borrowed callback markers. Infer read captures by
  running the actual ordered walker using the partially built fact table.
  Iterate real Rec and mutual companion profiles until stable; opaque nested
  results collapse to a finite shape. Work/depth exhaustion is explicit.
- `qtt_usage`: exact QTT combination and scaling, syntactic counts separate
  from quantities, sticky mismatch and opaque FFI Bottom, deferred hole
  minima, ordered borrow/move and capture; branch joins and alias projection
  including the source distinction between direct scaling and erased tallies.
  `ownership_facts::Walker` accounts for typed curried calls, the reserved
  owner transfer after later arguments in a complete call, simultaneous loans
  and moves, alias substitution where order matters, and curried capture.
- `linearity`: visit every runtime binder and argument, validate owner type,
  local borrow restrictions, lexical loan scope, escape/transfer/capture,
  callbacks, early work in curried resource functions, recursive capture,
  deferred/erased/linear binder obligations, with typed error fields, counts,
  and actual ordered locations of variable uses. Simultaneous loan diagnostics
  use deterministic name order; the source's hash-set iteration is not a
  stable ordering contract. The harness compares the full diagnostic multiset
  (but not cross-diagnostic ordering), and preserves each use-location list.

The source FFI sentinel recognizes `native` and `native_import` by exact
reserved spelling, even in a raw core Var with a different identifier. That
legacy behavior is retained separately from core reflection and module
artifact trust; it is not permission to execute a string or grant solver
trust. A future source fix should be evaluated on both implementations, not
silently combined with the port. The native pass isolates shared runtime
occurrences instead of using structural `Eq` as ownership-table identity;
metadata and erased refinements remain shared and are not traversed. Resource
limits and native-only failures are surfaced, not treated as missing evidence.
The connected harness uses the actual packaged Array/List and Copy sources,
not dummy declarations, and runs preparation, elaboration, lowering and
binding before checking usage. The separate pure-lowering seam still omits
actual driver preconditions and closed refinement evaluation. Native
array-valued core literals, SMT/Horn, proof completions and module trust are
outstanding; array syntax in source programs here tests usage of lowered
calls, not execution or checked array-valued core literals.

## Runtime-valued array literals and verification input projection

`ast::CoreValue` separates term/runtime literal payloads from logical
`Literal` scalars. Existing scalar wire tags and exact float-bit identity
remain unchanged. Nested arrays use the recursive `array` value tag; no
array-valued SMT literal or implicit scalar coercion has been introduced.
Term structural identity keeps payload types and bits even when the legacy
source comparison regards list elements as equal (Bool/Int/Float numerical
equality, signed zero, arbitrary integer width). The source's list hashing
raises TypeError, and Rust structural hashing is not an attempt to reproduce
that error or a proof identity. Python's in-memory NaN object-identity
shortcut in list comparison is not modeled in the value-only wire; independently
decoded NaNs compare unequal. Non-scalar opaque Python objects and tuples
are not native array elements; their runtime interoperability remains an
explicit boundary rather than a cast. Core-to-surface lifting of runtime
arrays is explicitly deferred to the synthesis/resugaring slice; ordinary
surface array syntax already lowers to constructor calls.

`Checker::synth_array_literal` requires a list payload, an actual one-argument
well-formed Array constructor and checks every element against the declared
element type, recursively for nested lists. Exact scalar value classes
select Bool, Int, Float and String. Unit/unsupported values and mismatches
do not establish a cast. For a registered matching `Array_size` uninterpreted
declaration (including exact constructor identity, correct result and
newest qualifying entry), the inferred refinement states only the observed
list length. Without it, the returned type has no extra length refinement.
Element refinements and arbitrary content predicates remain separate VCs.
Arrays are not liquefied into constants. This stage does not prove the VCs,
execute a native Array operation or accept a synthesis candidate.

`entailment::entailment_context` projects the actual lexical context into
the complete VC with reverse binder wrapping, using exact name identity.
Keep parametric constructor arguments and type-variable sorts, refinement
binder flags, first-order lexical declaration signatures, uninterpreted
contracts (lower polymorphism only, preserve refinements), and explicit
reflected bodies. Type-level/Top/polymorphic lexical binders and higher-order
variable functions contribute no new assumptions where the source omits
them. No proof cache, validity, or automatic artifact trust is established.

`qualifiers::extract_qualifier_atoms` extracts finite candidate atoms from
variable/uninterpreted signatures, optional goal/term and set-valued unary
measures at bound variables. Match source traversal (including ignored
refinement abstractions, erased refinement arguments, existential types,
recursive metrics and companions), split conjunctions, omit true and
top-level Horns, and respect the cap. Membership templates match constructor
and type-variable text the way the source does, but emit exact bound
identities. The returned sequence represents a set, not a proof. Dedup
ignores locations, normalizes signed zero and preserves first observed atom.
The legacy Python application comparator ignores arity, yet hash includes
all arguments. Native qualifier set keys retain full arity: malformed
prefix/hash-collision equivalence is not a valid logical-atom contract.
Source truncation ties with equal repr depend on set iteration; native
retains insertion order for such ties. Unhashable holes and resource
exhaustion are explicit, not empty candidate sets.

The connected harness takes genuine lowered, bound programs using packaged
Array/List libraries, builds source/native checker VCs, projects their
lexical scope and extracts qualifier atoms. It also checks native array
payloads at the actual bound Array result type. These are preparation
results for the solver, **not acceptance or refutation**. SMT canonical
scopes, per-call guarded contracts, specialization, reflection evaluation,
SMT translation/validity and whole-constraint Horn assignment follow next.

## Canonical SMT preparation, reflection, and first native solver discharge

`smt_prepare` now ports the source's actual lexical SMT scope traversal
and pre-translation pipeline. Scope maps are persistent and insertion
ordered. Trivial clauses are skipped using the source rules; the bound
name set spans sibling clauses but lexical variables/premises do not.
Alpha-renaming occurs only for actual name collisions (including a
previous sibling's binder); conservative full type/liquid occurrences
include erased predicates and Horn metadata, not just free variables.
Shadowed binders stop rewriting. Curried formal variables retain actual
nested constructor arguments. An unsupported constraint shape is an
error, not an empty proof. The actual solver walks leaves lazily with the
same fresh counter, so an early counterexample does not inspect later
unsupported siblings; source proof-cache skipping is deliberately not
implemented as a validity shortcut.

Per-call result contracts scan the goal and its accumulated premises,
including nested calls. Open the result at the application and all
formals at their arguments; guard it by every refined input domain,
including dependent later parameters. Omit partial calls, true/false
posts, unresolved Horn metadata and out-of-scope symbols. Do not recover
an ordinary definition's postcondition while checking its own body; the
existing checker controls which declarations are present. Keep the actual
source operator/name rules, including the exact internal array operation
IDs, and Python Unicode 15 character classifications.
Specialization shares one map across each clause's premises, conclusion
and later guarded reflection calls. It preserves qualified type names,
nested carriers, constructor fields, logical Copy-erased Array reads and
reflected twin definitions. It mirrors the legacy source lowered
type-variable naming convention and sorted concrete-sort signature key
(the latter does not encode the association of each formal with its
actual type). That key is not a proof identity; the native solver rejects
a mismatched actual function domain rather than inventing a new trusted
contract. The complete datatype/opaque carrier and specialization
collision review remains a later verifier gate.

`smt_reflect` distinguishes acyclic unfolding from guarded evaluation
when a datatype operation or dependency cycle is present. Acyclic PLE
uses source argument order, exact call arity, 256-step/4,096-node and
seen-term stopping rules, with native checked work/depth bounds.
Remaining calls stay opaque. Guarded evaluation uses simultaneous
fresh-name substitution and the source 256-round/call and body
depth/size limits. Only an actually established input domain and chosen
branch produce a ground call equation; undecided tests are queued, not
guessed. Native decision calls use the actual supported Z3 fragment with
the source's 100 ms guard cap, and do not recursively use the equation
being justified. Unsupported decisions produce no equation; a final SAT
answer after an unsupported decision is conservatively reported
unsupported rather than presented as a definite source counterexample.
Full datatype guards remain outstanding.

`smt_solver::verify` links the **official native Z3 5.4.1** library through
the pinned Rust wrapper, not Python, a subprocess fallback, or a fake
boolean evaluator. The current supported fragment is Int, Float (Real), Bool, String,
single-inhabitant Unit, finite sequence Array over supported element
sorts, source concrete Int/Bool **classified** sets (both map to one
integer Z3 set carrier in the frozen implementation; Bool membership
itself is unsupported by the Int domain), Int singleton/empty and
typed concrete membership/union/intersection/difference/subset, and
well-typed first-order uninterpreted functions over these carriers.
Integer division/modulo implement the source's divisor-sign floor
semantics, also for two literal operands and division by zero's
unconstrained SMT term; no zero-divisor obligation is skipped. The
numeric translator preserves raw host Int/Float values until source
coercion: literal-only `+`, `-`, `*` and comparisons retain arbitrary
integer/IEEE double semantics, while division/modulo explicitly cross
into SMT arithmetic. All symbolic Float variables, sequence elements,
and first-order signatures use the same Z3 Real carrier, not Float64.
Finite host Float values become exact shortest-decimal rational numerals
(Python RealVal), not their binary ratio; shortest ties round to even and
asymmetric IEEE rounding intervals retain a roundtripping coefficient.
Non-finite host comparisons can be evaluated, but non-finite coercion
is unsupported, as is Real modulo. Integer-to-Real promotion follows
Z3 arithmetic at symbolic boundaries. Exact mixed host int/float
comparisons retain integer precision; too-large int-to-float conversion
and over-budget host arithmetic return unsupported. String
literals use source Z3Py escape conversion (including NUL and Unicode).
Arrays use actual native sequence theory; known literal tables retain
the balanced symbolic-index conditional with the original out-of-bounds
read, not an unconditional in-bounds assumption. Known element tables
store already coerced SMT elements, with thread-local shared ownership;
concatenations above 65,536 known elements fall back to the exact native
sequence read rather than materialising an exponential table. Unused declarations
are not materialized. Exact scope and actual argument sorts are checked
before calling a function. Each independent clause uses a fresh solver
and native context; only unsatisfiability of the negated implication (or
sound trivial/simplified falsity) establishes a proof. SAT gives a model,
unknown preserves a reason, and unsupported is distinct from both.
No proof cache is keyed by legacy source alpha keys, and no unknown
becomes success.

Native opaque and exact datatype sorts are context-local. The source's
Unicode 15 uppercase classification, nominal scalar name and nested
argument mangling are preserved; lower/non-uppercase placeholders use
Int exactly at this source boundary. Exact inductive names discard the
head binder id, retain argument sort identities, and strip ids from
primitive scalar parameters. Under-applied or open raw-TypeVar
instantiations remain opaque; a same-head recursive field uses the actual
datatype, while a different nominal field referring to an open builder
uses the source's opaque forward carrier, not a fabricated mutually
recursive datatype. Native Z3 validates the datatype declaration and
rejects malformed or non-well-founded constructors. Each leaf
pre-materializes explicitly declared sorts and referenced variable and
function carriers in source order. Unused signatures are not put in
the solver. Actual constructors, recognizers and field selectors use the
instantiated carrier. Constructor translation at a consuming expected
sort bypasses the identity-only term memo: the very same nil object
may denote List Int or List Bool (and Float), in either order. Typed
function domains and constructor fields guide expected-sort lookup;
exact lexical scalar shadows retain their Unit/Int sort. Opaque constructor
distinctness applies only to actual referenced constants from a registry
group without an exact datatype constructor. Exact datatype distinctness
and injectivity are Z3 theory, not additional guessed axioms.
Only explicitly validated structural-measure metadata installs recursive
Z3 functions: nullary zero, otherwise one plus the measure of each
same-type recursive field. A custom measure named size with different
constructor equations is not given cardinality semantics. Matching
actual sorts are required; never create a fresh unconstrained recursive
measure to repair a mismatch. Actual datatype recognizers and selectors
participate in the bounded guarded reflection solver.

The source abstract-set macro is ported before materializing the canonical
SMT query, including the same limited type environment (a literal has no
macro type), exact/stripped/base-name lookup, scoped function type
substitution and the first abstract operand's element type. Abstract
membership expands empty, singleton, union, intersection and difference
to Boolean formulas. Abstract equalities and inequalities compare
membership at the source's *single shared* `__aeon_set_elem` skolem
across premise/conclusion; its type is selected in the same source
last-first traversal and the extra variable overrides a matching scope
name exactly as source. Generated leaves are not recursively re-expanded.
Unchanged applications preserve identity; rebuilt nodes retain source
locations. This characterizes the source quantifier-free encoding,
including its fixed-name and mixed-sort limitations; it is not a
claim of general quantified set-theory soundness. Work/depth limits
are explicit failures, not proofs.

Abstract Set carriers are opaque `AeonSet_<element base name>`
sorts, with the frozen source's nominal token (not a new concrete Int
set). Leaf membership is an actual uninterpreted binary predicate
keyed by actual SMT element/container sort names, with matching
signature; no solver axioms or fresh arbitrary proof results. Host
literals or host-only Boolean results lack an SMT sort at this boundary
and appropriately fail when the source would. Non-expanded concrete
integer-set primitives use actual Z3Py numeric coercion (Real to Int
via ToInt, including negatives), after macro expansion. A typed
abstract Float singleton/membership compares exact Real values rather
than flooring them. Bool-valued concrete membership still rejects;
`Set_sub` for opaque abstract sets remains unsupported as in source.
Raw Float literals can produce a concrete singleton because source
macro type inference deliberately has no literal case.

This is intentionally still a **partial verification seam**, not full
compiler acceptance. Unresolved Horn assignments, unsupported function
domains, missing datatype instantiation evidence, malformed sorts or
scalar coercions remain explicit. Low-level terms
whose source fixture relies on prior-session datatype pre-materialization
must supply a typed scope or explicit sort seed; the native leaf does not
reuse hidden previous solver state. The source's recovery can rebind some
mismatched truly uninterpreted functions during translation; the native
fragment still rejects unported mismatches. Higher-order signatures and
unresolved measures are not replaced with guessed proof symbols. The
native solver is not the default checker, and the driver still needs
precondition-first evaluation, Horn solving and checked artifact/proof
linking.

The differential harness independently uses actual source flattening
(instrumented immediately before reflection for the first seam), actual
source guarded contracts/specialization/reflection and source translation
plus Z3 for supported proof verdicts. Comparison at the validity seam is
by proven/invalid/unknown/unsupported status, not a byte-identical model
or source cache-driven allocation counts. Native model presence and
deterministically injected unknown/reason are separately unit-tested.
The connected program seam goes through genuine parse, preparation,
elaboration, lowering, binding, core checker, entailment projection and
native solver; it does not yet include all source driver/Horn/ownership/
execution steps. It includes all seven real frozen
`native_refinement_recursion_test.py` examples (four valid, three invalid),
and raw native array payloads at the actual packaged Array types.
The Float extension adds the exact four frozen Float division programs,
positive and negative refined arithmetic, Float arrays, and the original
`normal_below_7_good.ae` / `normal_below_7_bad.ae` programs with Array and
Math imports. Both sides verify the good and reject the bad example at
this proof seam; no stochastic execution or empirical probability claim.
The datatype extension adds actual Counter declarations with standard
size/cardinality and two custom-equation variants (leaf=1 or increment=2):
each correct two-constructor witness is verified and each false
refinement rejected. It also runs actual packaged List programs through
the same partial seam: both source and native stop at unsupported Horn
constraints (source assertion on an unresolved match_predicate), not
a claim that List already passes whole verification. Independent direct
source-Z3 cases cover exact Nat/Tree/List/Pair constructor and selector
theory, paired sort-directed shared nil translation, ordinary UFDs and
custom opaque sorts, wrong branches, malformed declarations, structural
measures, and guarded datatype reflection.
The abstract-set extension exercises the exact source macro AST and
extra-variable mapping, concrete and abstract membership, source
Float coercion boundaries, polymorphic/scoped lookup, typed opaque
predicates and actual source solver statuses. Four checked-in Synquid
List-Snoc/List-Reverse regression programs (correct explicit witness
and return-input negative for each) reach the genuine native SMT seam
and match both source verdicts: both correct witnesses valid, both
identity replacements invalid. Six actual concrete-set source examples
and four positive/negative typed abstract Token/Float functions also
reach SMT. These are verification results, not native synthesis, not
full imported List/Horn checking, and not stochastic execution.
The debug native probe uses a bounded 64 MiB stack to accommodate the
actual deep imported definition spine (the default main stack overflowed).
Production stack-safe traversal remains an end-to-end hardening item. Native
PATH-absent smoke tests verify the pinned library version and SAT
counterexample, with no dynamic libz3 dependency.

## Whole-constraint Horn verification seam

The independent comparison now also runs the actual source
`aeon.verification.horn` candidate generation, global assignment and
verification against the native predicate-abstraction implementation. Compare
initial and weakened candidate ASTs (including name IDs, literal values and
application arity, omitting candidate locations and comparing unordered candidate
membership (the source extra-atom set has no stable order)), and the actual final proof verdict.
The normalized comparison does not conflate an inferred predicate with a proof.
The typed product retains the source prelude, concrete slot constants, typed
custom measure applications, logical predicate declarations, and scoped
qualifier adaptation. First occurrence controls a hole's vocabulary; all
occurrences receive the same solution. The true-assignment shortcut checks the
entire unchanged obligation after substitution, including explicit contracts.
Independent invalid obligations cannot be repaired by unrelated holes.
Every Horn-head clause is checked again after weakening; only then verify the
remaining consumers using that same assignment. No per-diagnostic solution,
no local premise invented from an unknown, no success from unsupported or
unknown SMT results. A bounded non-progressing or exhausted inference is
explicitly not proved. The source Boolean solve interface can collapse
inconclusive results to rejection or throw; native retains distinct statuses,
and does not reproduce an infinite unchanged-assignment loop.
The source qualifier enumeration and its existing abstractions are preserved
rather than treated as general-purpose CHC solving or a claim of completeness.

Connected verification now accepts the original eight-player Horn tournament
with winner > 0 and rejects the exact winner > 10 mutation. The five previously
Horn-blocked imported List programs (unrefined construction, Int and Bool
length one, and their wrong lengths) reach actual native Horn+SMT: three
valid, two invalid. This connection is the pure frontend/core-check/entailment
seam, not the complete precondition/evaluation/ownership/proof/artifact
driver. Native PATH-absent smoke runs all seven. Auxiliary recursor
reachability, checking every required driver phase, synthesizing unknown
programs, and full runtime/CLI/LSP verification remain separate gates.

## Verifier auxiliary reachability and driver precondition prefix

The connected Horn verifier now makes the actual source recursor auxiliary
entailment query after the existing narrow syntactic contradiction check.
The query uses the original typing context, before generated field binders,
and the negated constructor fact. Reject an unreachable branch with the
handler's source location only when the syntactic check establishes a
contradiction or the real native solver proves impossibility. Unknown,
unsupported, failed projection or satisfiable auxiliary query does not prove
reachability or authorize skipping the branch: the original branch
constraint must still be constructed and checked with constructor and field
hypotheses. Retain the construction-only raw VC probe mode, which explicitly
defers solver-dependent reachability instead of inventing a verdict.
Comparisons include the original source refined-match tests, an SMT-only
contradiction using >= (and a distinct arithmetic form), and both accepted
and rejected actual branches after nonproving auxiliary queries. Compare
exact UnreachablePatternError locations and normalized auxiliary proof
events (proved or not proved); native unit tests independently pin the
distinct Invalid, Unknown and Unsupported paths and actual bad-handler
verification after each.

The driver prefix now checks source refinements on the **completed
elaboration and lexical lowered context before refinement evaluation or
core term lowering**, using the real port of
`aeon/verification/preconditions.py::check_refinement_calls`. It checks actual
calls' refined formal requirements under dependency-limited context, prior
actual argument substitution, and source branch/short-circuit rules. Do not
treat the result refinement of the type under construction as an assumption.
Computational/higher-order outer predicates that cannot be liquefied are
visited for first-order calls in immediate term fields; datatype predicates
are checked under their actual scoped relation parameters. Compare complete
source precondition diagnostic identity, failing predicate AST including
location and binder IDs, rendered predicate, and actual offending-call span.
This is a stage verdict, not compilation: valid here does not assert that
the result contract, runtime call, termination, ownership or synthesis
passes. Preserve source-specific behavior characterized by these tests:
the dependency-minimized precondition context can omit an unrelated
term-level guard or value fact even when it would help; the actual source
prelude typing signatures for primitive division/modulo do not make this
separate precheck reject literal zero divisors. These are not new
recommendations or permission to evaluate unsafe calls, and all later
source checks must remain required. No runtime execution, external Python
FFI, refinement folding, proof/module completion or final driver acceptance
is claimed by this stage. Native full connected verification smoke includes
both source-derived acceptance and rejection controls without Python on
the native process PATH.

## Native operational interpretation and refinement execution

The core interpreter test seam compares the original evaluator's **actual
value, exact stdout and error category**, including source recursion trace
records (exact name, first argument, result and parent index). Values retain
arbitrary-width integers, exact Float bits, Unicode strings, arrays, tuples,
sets and callable identity inside the runtime. Wire comparison marks callable
results as callable rather than comparing nondeterministic object-address repr;
set members are normalized for iteration order only, not for value identity.
For the supported operations, source lexical capture, curried eager calls,
zero-multiplicity erasure, recursive and mutually recursive groups, source
integer floor division/modulo, Float arithmetic, equality, generated inductive
constructors/recursors and dictionary projections run in Rust without Python.
The test-only connected runtime stage deliberately evaluates the bound core
without asserting that the source program passed verification. General Python
`native` and `native_import`, external host APIs, arbitrary Array library
foreign snippets, opt-in runtime contract blame, LLVM/GPU dispatch and the
interactive execution interface are not implemented by this seam. An
unavailable operation is explicit, never substituted by an opaque success.

The refinement-execution pass compares complete transformed surface ASTs,
including source locations, exact binders, metadata and literal bits, plus
actual stdout. Connected requests first execute real precondition checking,
then apply the source main-hole rule, fold genuine executable predicates
and lower/bind again; their complete bound core and context are compared.
Actual Boolean results replace closed predicates, scalar closed subexpressions
can reduce independently, and failed/unsupported computations cannot produce
a successful proof. The reference leaves user-hole programs unfolded at the
main-driver stage; the direct fold API rejects open holes. The spelling
`main` is exempt only from this particular fold guard; this is not a general
identity rule for synthesis targets. Do not let a hole suppress a failing
precondition. Native foreign execution not available to the folder is explicitly
recorded as deferred; resource violations are distinct. Full program acceptance
still requires the later core/ownership/termination proof and driver phases.

## Whole checked core and strict source warnings

The checked-core API applies the same whole-term sequence as
`check_type_errors`: expected-type well-formedness, genuine core checking
(including native auxiliary entailment), one complete projected VC with
global Horn solving, then the independent ownership check. A thrown core
error returns before ownership; an ordinary failed refinement proof and
ownership violations are both reported, in that order. The diagnostic-only
per-definition recovery proposed separately in #746 is **not** included.
An unknown/unsupported proof and a failed projection cannot become successful
compilation. Preserve the whole failing obligation if decomposition cannot
identify a culprit or runs out of its bounded diagnostic work.

For diagnostic decomposition, re-project using the same fresh supply;
infer one global Horn assignment over that projected VC and apply it
before splitting into scoped conjuncts. Split only mandatory conjunctions
in the conclusion (never disjunctions), preserve declaration/refinement
markers and locations, and prefer the innermost real goal/obligation span.
The native diagnostic retains the original scoped VC, precise available
solver verdict and model, rather than inventing a simplified display
predicate. Counterexample formatting, source excerpts, complete diagnostic
payloads and the source display simplification/fallback locations on
synthetic-only obligations remain separate renderer work.

After a clean core check, scan false parameters and decidability in source
order, de-duplicate authored spans according to the source rule and
normalize source paths. An impossible parameter is a nonfatal warning
even in strict mode; nonlinear multiplication, variable divisors,
exponentiation and quantified predicates yield the original warning
construct/message/span, with strict mode returning one rejection per
warning. Do not initialize a runtime, code generator or synthesizer as
part of this checked-core API. A checked open synthesis hole is not a
closed executable. This API assumes theorem completion and correct
module linking have occurred (the current connected source comparison
uses theorem-free source with imports inlined). It is not yet a standalone
file compiler or replacement CLI.

## Theorem completion and the first explicit tactics

Check the original theorem statement during surface preparation and run
theorem completion after real preconditions, refinement folding (or the
source hole guard), lowering, binding and mutual-companion population, but
before the full checked-core stage. Traverse the actual core Rec spine in
source order, preserving locations, multiplicities and companion metadata.
A theorem may not depend on an unfinished definition (including transitive
dependencies and references in its type), contain an unresolved authored
hole, or contain an unsuccessful tactic script. Use exact Name identities,
not base-text membership, for dependency and replacement; metadata scripts
are looked up by hole base text as in the source. Keep the source reference
traversal's omission of nested tuple and predicate-wrapper fields. Check
constant theorems under only the preceding context, never their own declared
proposition; report a later completion failure before an earlier constant
proof failure, as the source recursive walk does. A main program with an
unrelated ordinary synthesis hole may be checked, not executed; a library
may not retain any holes, including an authored `?main`. The current
connected library-prefix seam tests that guard, not full dependency linking.

Refined hole identification preserves explicit-hole order, skips hole-free
children, uses actual synthesized application and let types, dependent
substitution and the same lexical contexts, including reflection for
completed local definitions, opaque incomplete definitions, companions,
and type/refinement abstractions. It deliberately omits implicit refinement
holes, annotations' type fields, and metric judgments (the source lists
metric holes but does not infer a goal there). Share structural work limits
across a proof completion, and reject missing judgments rather than inventing
an expected type or witness.

Explicit `assumption` and `apply?` choose actual concrete variables in
source order, honor lexical shadowing and the source excluded prelude names,
and invoke native well-formedness, subtype-VC construction, global Horn/SMT
entailment, QTT transition and final independent check of the actual
candidate. The first requires subtype both ways, the second only forward.
An unknown tactic anywhere in a script rejects; a known but unported tactic
reached while goals remain is explicitly unsupported; a reached goal-free
state skips subsequent registered steps. The other five registered tactics,
general partial-term tactic state and judgment reconstruction, synthesis
search and model witnesses are not yet ported. Whole-program checking is
still mandatory, in particular for enclosing linear/erased parameters. No
successful proof is derived from a declaration, timeout, unsupported solver
result, or hidden Python execution. Imported induction requires genuine
dependency loading and linking; the connected pre-link seam is not a
replacement for that actual compiler path.

## Partial tactic state and the native component library

The explicit engine executes the source registry step by step, with a
separate `collect_hole_judgments` from the theorem-completion
`get_holes_info` helper. In a partial sketch, annotated holes use their
ascribed type, holes in a function position force the inherited goal for
both application children, otherwise actual synthesis determines the
argument domain. Abstractions substitute the dependent result, Rec
values use the preceding context and Rec bodies add the declared type
(no reflection here). If branches share the original expected type;
this helper does not assume the branch condition. Refinement application
visits the body only, and type application synthesizes the wrapped body.
Unsupported source shapes remain explicit errors even when hole-free.
The distinct focal edit methods remove an immediately enclosing
annotation for inst or rewrite it for split while preserving the original
source positions and metadata. Exact general term substitution is used
for the other tactics.

Every transition checks the **whole** annotated partial sketch using native
ownership/linearity (or the caller's enclosing-sketch checker), not merely
the focal candidate. Missing uses may be deferred by holes, but an erased
or duplicate use is not repaired by adding another hole. Recompute the
judgments after each step, choose the least hole by (text, id), stop when
none remain, and independently type-check the actual final term against
the original goal, even if inst updates the current sketch goal. Do not
accept residual explicit holes hidden from the partial judgment traversal.
Unknown registry names reject before execution; registered steps after
closure are skipped.

Split peels only the left conjunct of an exact binary `Name("&&", 0)`
refinement, not the original target. By_cases uses the first Boolean
concrete hypothesis that passes whole-sketch QTT, creates then/else holes
in that source allocation order and processes the lexically earlier
`_else` before `_then`. Inst uses the actual ordered concrete base universe
and native kind compatibility/substitution, drops the focal annotation
before applying the type, and changes the sketch goal only for the same
source type. It may still fail the original final proof, as in the source.
Constructor introduces a dependent arrow with a fresh lexical variable,
or searches the actual ordered grammar component library.

The component library resolves nearest bindings, including logical
shadowing of runtime declarations; excludes typeclass dictionaries and
source excluded names; creates actual type/refinement applications,
prefers matching exact goal arguments (including refinements) over the
concrete type universe, and opens unconstrained abstract predicates with
implicit Horn holes, not assumed facts. Retained result predicates are
found by identity and argument position and re-elaborated through the
native lifted logical scope, including operator type application;
unavailable elaboration or registry evidence remains an error. On shape
selection, strip refinements and existential/refinement wrappers, compare
appropriate alpha structure (not a proof), search the primary return-base
bucket before the non-base bucket, and bind dependent later arguments
lexically with the declared multiplicity. Candidate shape alone never
proves a goal.

Reuse search components only in the same live lexical context and
canonicalized parameterized base goal, matching source identity/weak
lifetime semantics within a proof engine. A snapshot of a context keeps
identity; adding a binding does not. This preserves reuse of generated
implicit predicates across multiple constructor steps in the same source
context (fresh independent predicates would alter the proof/search).
The cache contains neither solver verdicts nor trusted facts; final proof
checking is always required. Bound work/caches explicitly; unsupported
or resource-limited paths cannot become success. The model-backed
`choose_literal` tactic is covered by the next checkpoint; general search
backends and complete compiler linking remain unfinished. No Python runtime
is used by this engine.

## Typed literal model solving and existential feasibility (checkpoint 33)

The search seam is the actual `tdsyn.constraints.existential_formula`,
`tdsyn.incremental.ContextQueries.assumptions` first-query encoding,
`tdsyn.smt_solve.solve_literals` and `tactics.choose_literal`. Value holes
carry an expected type, preceding ordered witness bindings, accumulated
predicates and path guards. Refinement-expression holes are not value
witnesses. Update existing bindings in their source order. A guarded
refined hole declares its bare type and adds the actual implication of
the guard chain to its substituted predicate. No constraints and no
nontrivial bound refinement mean no SMT model query (even if the lexical
context happens to contain other refinements).

Each atom is encoded using the real entailment context, reversed
implication frames for the witnesses and explicit predicates, and false
as the conclusion. Flatten and prepare each leaf through the same actual
specialization/return-contract/guarded-reflection path as verification
before creating the next atom. Use the existing abstract-set expansion
and typed Z3 translator. Preserve atom order and source-equivalent
deduplication (complete arity rather than merging malformed prefix
applications). Bare witness types are used in each atom and false is
the result for an empty flattened formula. Selectors assert actual
implications, and solver checks take those selectors as assumptions.
For overlapping witness/context/declared formal names, or function and
polymorphic bindings, use the whole existential formula as in the
source fallback. All atoms in a query share one native Z3 context and
one actual SortTable/nominal datatype identity; lexical declaration and
expression caches are cleared per atom. In particular two restrictions
on the same List witness may not be satisfied by values of two different
redeclared List sorts.

The solver returns typed values only. Complete all scalar witnesses in
the model itself, then exclude the exact chosen SMT tuple by a blocking
disjunction (not the rounded host tuple). A new query starts with its
own native solver; blockers never leak to a sibling. This stage does not
yet retain incremental context/atom solvers across separate search calls,
nor implement source cache-generation invalidation and a shared
synthesis deadline/rlimit: repeated nondeterministic model choices and
full search traces are not claimed equivalent. Per-check timeout is
bounded by the caller's cap and 500 ms; zero budget makes no model query.
Bound model count, witness count, atoms/leaves, numeral bytes, string
length, algebraic precision and native translation work. Unknown or
unsupported yields no candidate; existential feasibility prunes
**only** actual UNSAT and retains unknown, unsupported and expired
queries. No source proof is manufactured from search feasibility.

Model numerals are read using the pinned typed Z3 APIs from live ASTs,
not parsing a counterexample's display text. Int is arbitrary precision;
Bool is evaluated as a concrete truth value. Real rational conversion
rounds the mathematical ratio directly to finite IEEE binary64 with
nearest-even normal/subnormal rounding (including signed underflow),
never independently casts huge numerator and denominator. Algebraic
bounds are refined until both round to the same binary Float; precision
exhaustion or a nonfinite result is explicit extraction failure. Strings
decode integer character codes from actual model substrings, preserving
Unicode and embedded NUL rather than interpreting Z3's printed escapes;
the existing scalar-Unicode restriction remains.

The seven explicit tactics now have native implementations.
`choose_literal` accepts only Int, Bool and Float, calls the shared
model query for one witness, rejects nontrivial refined goals with no
model, and defaults 0/true/0.0 only for plain or true-refined goals.
Preserve existing annotations/source locations on ordinary replacement.
The model-selected term is not a proof, even for an exact mathematical
Real. Independently validate a closed substituted literal predicate
(`literal_satisfies`); source raw arithmetic and symbolic Real arithmetic
remain distinct. Every completed explicit script still goes through
whole-sketch ownership and authoritative native well-formedness,
checking and entailment against the original goal (a rounded square
root of two is not an exact real solution). General type-directed
worklist expansion, incremental search cache, candidate evaluation,
all search backends, actual recursive compilation/link/artifacts,
standalone CLI and backend/public interfaces remain unfinished.

## Source modules, linked core and installed native check mode (checkpoint 34)

The production `CompilationSession` entry reads real UTF-8 .ae files
(or explicit editor overlays) through `SourceSession`. The module
identity is the canonical source path, explicit dotted module name and
SHA-256 of the actual source text. Resolve all direct import paths before
compiling any, collect the dependency dictionary in the source LIFO
order, and report dependency failures in direct import declaration
order. Local datatype opens are not file imports. A missing, cyclic,
resource-limited or rejected import cannot provide a fabricated interface.
Native cycle/size limits are explicit, not unbounded source recursion.

Each real dependency is independently parsed, its actual bound local
inductive/class/instance declarations are recorded, and its source
compilation proceeds through the existing preparation, desugar,
binding, elaboration, refinement-call precheck, allowed closed refinement
folding, second lower/bind, mutual companions and theorem completion.
Capture sugar export types from the real bound **pre-elaboration** SRec
spine; do not reconstruct them from erased core types. Main source
desugaring already inlines real dependency bodies: never graft them a
second time. Ordinary library units are source-compiled but their core
bodies remain unchecked until linked into a main. Open holes in a
library are rejected; open main/check-only user holes are permitted as
in the source, not a proof of an executable closed program.

Export the actual internal Rec binder, actual core type and captured
sugar type, with ordered first-position/last-value mappings. Apply source
member aliases (canonical constructor and measure name, no silently
chosen conflicting alias), private/explicit export filters and reexports,
and export actual uninterpreted signatures separately after filtering,
as the source does. Preserve source module-qualified mapping and local
constructor maps. Dependency interface data comes from native source
units, not external test manifests. A valid in-memory cache entry has
the same canonical source identity, actual source hash, and current
transitive dependency resolution paths and hashes; cached dependencies
must also correspond to those identities. Reuse an unchanged unit;
invalidate on changed source/overlay/resolution path/hash. Restore only
registry entries from actual local imported declarations. Clear the
parsed-source cache on public compilation entry so an editor change does
not inline a stale AST. No Python .aec deserialization or disk artifact
persistence yet.

Link dependency spines in actual provider-before-consumer DFS order,
without duplicating a shared dependency. Graft only the terminal Rec
body, preserving source locations, values, metrics, quantities and
companions. For explicit separate-unit linking, reconcile free runtime
Var names against the final spine by base spelling only when not
lexically bound; preserve source wrapper location behavior and do not
rewrite type/refinement/metric/companion metadata. Merge actual contexts
by first equal binder (not first name), retain shared binder handles
with a fresh list and filter local duplicates by exact exported name.
Source metadata merge retains last values, not mutable input
containers. An imported declaration is never a proof or a trust token.
**Explicit conservative difference:** for theorem-bearing libraries the
source skips exported dependency Rec bodies by marking names trusted,
even if those ordinary library bodies have not been independently
typechecked. The native linker does not grant that trust. It checks
actual linked dependency bodies before treating the theorem library as
checked. An invalid provider can cause an earlier native rejection;
one concrete source-accepted bad-provider/theorem pair is characterized
separately, not hidden within the matching-case count. Main programs
verify actual inlined bodies, including ordinary libraries.

For actual complete file checking, use the staged standalone
`aeon-native --check` binary. Its real module compiler invokes the
authoritative native checker and, only after successful core checking,
false-parameter and decidability scans; strict mode adds errors as a
driver policy while keeping source-unit exports. No ordinary
execution, general synthesis or LLVM initialization is performed in
check-only; genuine compile-time theorem tactics and supported closed
refinement folding still run. Foreign or unavailable core decorator
execution is explicitly deferred rather than reported as success.
Math/functools providers now have explicit native module identities;
the four actual Math top-level constants use real IEEE binary64 values
from Rust, and supported bare ASCII non-keyword lexical native
expressions recover an actual lexical value. The module import state
is evaluator-local (rather than source process-global Python imports),
lexical shadowing is respected, use without the actual provider is not
silently evaluated, and arbitrary Python snippets and unported
provider operations remain unsupported. This is not the complete
Math/Array foreign runtime or a stochastic execution backend.

`aeon-native` is separate from the authoritative `aeon` CLI during
migration. It supports a real .ae file, `--check`, `--no-main/-n` and
`--strict-decidable`, including `AEONPATH`; other modes/flags are
explicitly rejected. The staged install consists of the binary in
`PREFIX/bin/aeon-native` with actual .ae library resources in
`PREFIX/share/aeon/libraries` (or an explicit
`AEON_NATIVE_LIBRARIES` resource directory, not Python). The native
executable is tested outside checkout with Python absent from PATH.
Success, warnings, syntax, strict policy, source paths and error
exit classes are compared against actual source processes. Failure
headers and exact source spans are compared; complete detailed core
VC/excerpt/counterexample display remains pending. Installed library
search paths must name the real installed resources, not the reference
checkout. Cross-unit compile-time output accumulation, core decorators,
deterministic solver resource limits, runtime/codegen, synthesis
backends, artifact persistence and the rest of the public interface
remain unfinished. This is not a full native compiler cutover.

## Stage 35: validated native library artifacts

The staged check-only executable has an **opt-in** persistent native
cache. For example, on Unix, choose a new directory in a trusted
user-controlled location (the parent must already exist):

```sh
aeon-native --check --cache-dir "$HOME/.aeon-native-cache" --cache-stats Main.ae
```

This is a new native format, not a reader/writer of Python's version-14
pickled `.aec` sidecar. Native compilation does not inspect or change
Python sidecars. Without an explicit store, the native compiler still
uses its compilation-local source/module cache only and writes no
artifacts. The library API accepts an explicitly opened
`ArtifactStore`; `CompilationSession::artifact_stats` exposes actual
disk hits, misses and writes. The optional CLI stats line is emitted on
stderr separately from compiler diagnostics. The cache's absence,
corruption or unavailability is a miss, never evidence of proof success.
On a platform without the Unix implementation, explicit opt-in reports
the cache unavailable and the compiler uses actual source.

The cache stores versioned typed native data: the actual complete
ordinary library core, source locations and binding IDs, context entry
order, mutable shared-name/binder alias graph, exports (including
captured sugar types), type/class/instance/inductive declarations,
constructor and class registries, metadata, local output, and ordered
direct/transitive dependency sources. Immutable `Name` values retain
their text and arbitrary-precision IDs; allocation addresses are not
portable. A restored scope uses fresh containers and reconstructs its
shared mutable identities explicitly; no trusted-name set, proof result,
or checked-body flag is serialized. Restored ordinary libraries are
**unchecked bodies**, exactly like the cold library stage. They cannot
make an invalid provider prove a theorem; actual linked provider bodies
are still checked by the main/theorem verification path.

Cache reuse requires an exact SHA-256 source digest (universal newlines
as in the Python reader), canonical source path, explicit module
identity, relevant compilation options, exact incoming fresh-counter
state and constructor registry, format revision, native build
fingerprint, and actual linked Z3 version. The build fingerprint includes
the native source tree and generated grammar tables, build script,
Cargo.toml/Cargo.lock, Rust compiler version and target/profile/features/
code-generation configuration. On a hit the allocation interval is
advanced to its actual stored end; old IDs cannot be silently reallocated.
A leaf library can skip parsing and subsequent compiler phases. An
importing ordinary library still parses actual current source and
compiles/resolves the real dependency graph (recursively eligible for
artifact reuse). Only then can it skip elaboration/lowering: the source
dependency dictionary order, all current canonical dependency paths and
hashes, full bound dependency unit fingerprints, incoming allocation
and constructor state must match. This preserves current dependency
errors and reacts to a direct or transitive edit, deletion, resolution
change or changed bound interface/registry. In contrast, Python's source
disk-cache path can skip the importer parse entirely.

The cache is conservative: main programs, theorem bodies, decorators
(which may read files) and ordinary libraries whose current graph
contains these are not restored from artifacts. Editor overlays,
in-memory source compilation, package-only imports, and explicit
no-cache compilation cannot read or write this disk store. Larger or
deeper payloads that exceed the bounded format/decode checks also fall
back to source. Future effectful compile-time providers must either add
their real external inputs to the validity contract or disable
persistence for the affected graph. No general persistent solver/proof
cache or runtime result cache is claimed.

**Trust boundary.** Only designate a private local cache directory you
control. Do not select one supplied by an untrusted repository or copy
its authentication key. The Unix store requires current-user ownership
and no group/other access; it holds the verified directory descriptor,
uses relative no-follow opens with private regular files and bounded
reads, and creates a 32-byte random local key only in the designated
directory. HMAC-SHA256 covers the format magic, exact internal cache
slot and payload; verify before any AST decode. A plain source checksum
is not sufficient authentication. Concurrent initialization uses
exclusive temporary files and an atomic no-overwrite key publication;
data writes use private exclusive temporary files and atomic replacement
with file sync, preventing partial or symlink-target writes. Payloads
are bounded to 16 MiB and the decoder's depth limit remains enabled.
A slot is stable per canonical path/module/format instead of producing
a file for every source edit or build. This is local compiler-owned
cache storage, **not an artifact interchange format** or protection
against arbitrary code already running as the same user with access to
the key. Whole-store cleanup/retention policy and a non-Unix private
storage implementation remain follow-ups.

The repository ignores `.aen` and `local-authentication.key` to avoid
accidentally putting local cache data in Git; the selected directory
should nevertheless stay private and outside shared repositories.
This checkpoint was verified on Linux: 15 actual warm artifact
differential requests (included in 64,123 total, zero mismatches), 44
real installed native cache process invocations (12 independently
compared with the original source CLI), and source/graph invalidation,
wire roundtrip and authentication safety tests. macOS filesystem
behavior has not been run in this checkpoint.

## Stage 36: core metadata, diagnostic presentation and compile output

The three actual registered core decorator actions now execute natively at
the source phase boundary. `after_typecheck` sets its flag and rejects a
positional argument. The `@llvm` and `@gpu` hooks publish the source's
literal-valued options (including defaults, positional order, named
aliases/full keys, and named-over-positional precedence). The source
ignores nonliteral, unknown and excess arguments; repeated hooks reset
their own defaults, preserve other metadata and update the exact
function name. Preserve the source's shallow-dictionary snapshot
behavior: a pre-existing sugar metadata record sees updated core fields,
whereas a new core-only key and consuming the queue affect only the final
record. A successful main applies the metadata phase following actual
core verification. Ordinary libraries and a failed main's compile unit
retain source metadata with the ordered queue and empty final metadata;
the separate main linking/tooling seam applies from the snapshot as the
original driver does. A source `after_typecheck(1)` assertion has exit
code 1 and the same assertion message, not a Python stack traceback.
The check-only entrypoint also invokes this real link metadata seam.
These are **pure metadata hooks**, not completed LLVM/GPU compilation,
runtime fitness or evaluation.

Refinement diagnostic presentation is a separate, non-authoritative
operation on the **actual raw rejected obligation**. Native
`vc_display.rs` ports the source's expression folding, variable and
term equality elimination with usage-site locations, fixpoint,
goal-preserving mode, inert facts and unrelated context pruning,
source text and labeled simplification history. It preserves the
source comparator's prefix behavior and its historical signed integer
division/remainder truncation and context-pruning quirks **only for
display**. The resulting constraint is never used for proof, Horn
assignment, solver cache or a fresh satisfiability claim. The actual
raw obligation and validity remain available unchanged, and an
unsupported/over-limit display falls back to the real raw diagnostic.
The display uses a distinct allocator seeded after real checking;
it does not affect authoritative name allocation. Input depth and
expanded-work/constant-size bounds protect ordinary library-thread
stacks; a deeper or unsupported display does not turn an invalid/unknown
obligation into a successful check.

The file checker uses actual raw-goal source location, Unicode scalar
excerpt from the tracked source file (including imported files and
available editor overlay), the source's scalar clipping rule, the
simplified failed predicate and facts. For a real invalid clause it
can show the compact actual binder witness: collect live arity-zero
interpretations from the precise SAT model of the authoritative
clause during diagnostic verification, filter to actual scope binders
that remain in the displayed VC, preserve exact arbitrary integer and
rational numerals and Boolean values, and retain the actual solver
representation for other values. No completed defaults, printed-model
parsing, unrelated helper/constructor entries or model invented from a
new query on the simplified display. The source re-solves the prepared
display to render a witness; a native witness may differ in its chosen
values or available bindings, since it is grounded in the original
authoritative check. Unknown/unported solver results remain
unverified, not invalid with a fabricated witness. Source and native
generated binder IDs sometimes differ; comparisons of selected
symbolic installed diagnostics explicitly normalize only the repeated
numeric binder suffixes, retaining actual aliases, values, messages and
coordinates. Direct display AST comparisons retain exact IDs and
locations. The native CLI does not implement full source elaboration,
ownership/other error prose or LSP transport yet.

The compilation session exposes actual compile-time output for its
latest public file/program request. This accumulates actual local
refinement-fold stdout in recursive source compilation order, even
when later checking or core metadata fails. The unit's local output
remains local. A validated disk/memory module hit never replays old
output; the main's actual fold still executes. Cold real dependency
graph, changed importer order, warm in-memory graph and independent
source/natively authenticated warm disk graph have been characterized.
A per-request output bound explicitly rejects over-limit execution,
rather than pretending an incomplete output/effect completed. The
native normal evaluation command and actual backend/contract/synthesis
execution still remain to be implemented; no default cutover is implied.

Validation: 64,762 aggregate native/source differential requests,
zero mismatches; 639 independent new actual metadata, display/excerpt
and compile-output comparisons. 193 native unit tests and 175 frozen
focused source tests passed. 43 installed native check file invocations
with 30 exact stream comparisons, three binder-only normalized and
three assertion-message comparisons, and 46 installed native cache
process invocations with 14 independent source comparisons all passed.
No normal-runtime, LLVM/GPU, full diagnostic/LSP or synthesis parity
claim.

## Stage 37: normal concrete source execution and Array runtime

The standalone installed executable now has a real normal evaluation mode
after successful native source compilation and link, using the actual
linked term and constructor registry. The compiler does not run rejected
programs; `--check` still performs no runtime evaluation. In normal
mode the authored main application uses Int 1, including with
`--no-main`; the synthetic no-main expression and the returned value
are not printed, as in the original CLI. Actual runtime stdout follows
actual compile stdout. Runtime exception categories and exit status
are preserved for implemented operations; no Python traceback is
manufactured. An unsupported operation or explicit runtime resource
limit exits nonzero, retaining observed previous output. A cached
ordinary library retains its typed core and still evaluates its actual
runtime initializer during each independent run, without replaying old
compile-time effects.

Backend discovery follows the source Let/Rec spine, same-base-name
truthy metadata discovery and exact-name/ordered fallback selection.
Positive LLVM/GPU targets explicitly fail normal native preparation
until their actual backend has been ported; a disabled flag remains
ordinary native evaluation. This is not a GPU/LLVM interpreter
substitution. General synthesis and remaining holes are explicit
unsupported gates. The runtime-verification flags are honored as
check-only flags, but requested normal runtime contracts still reject
until actually implemented. Other unported CLI modes also reject.

The bundled Array interpreter ABI now implements actual list storage,
including mutation with original identity, independent physical copy,
wrapper projection/continuations, read/borrow, constructors, reverse,
map/filter/imap/zip and right fold through native callbacks, sum of
arbitrary Int and compensated Float mean, and the remaining exact
source Array expressions. Array operations are explicit Rust
implementations of the known standard-library snippets; foreign
Python code is not executed. Compile-time and runtime evaluator share
this ABI. Source reference effects and errors are independently compared.
The typed linearity discipline does not allow cycles or arbitrary
aliased mutation through callbacks; a forged cyclic insertion through
trusted foreign code explicitly fails. Invalid trusted numeric values
outside the implemented ABI, expanded representation, extreme resource
usage and non-deterministic host repr remain explicit limitations; do
not treat an unsupported observation as a successful evaluation.
No general native provider/foreign host, runtime contract, LLVM/GPU,
synthesis or full product parity claim yet.

Validation: 64,922 aggregate native/source differential requests,
zero mismatches; 160 independent direct actual Array comparisons,
197 native Rust tests and 174 frozen focused source tests passed.
Actual installed normal CLI had 53 native invocations and 52
independent source invocations (43 exact stream/exit, one actual
runtime error class, seven separately asserted unsupported gates,
two warm/cold runtime cache cases); no mismatch within the specified
comparison/gate contract. Existing check and cache CLI suites also
passed: 43 check file invocations and 46 native cache process
invocations/14 independent source comparisons. No full foreign host,
runtime-contract, LLVM/GPU or synthesis parity claim.

## Stage 38: opt-in native runtime contracts and scalar native ABI

Normal concrete native execution can now enable the source runtime
contract mode. Contract state is built from the actual linked typing
context, with exact uninterpreted names and actual callable bindings.
Recursive and mutual functions, non-erased value bindings and expression
annotations execute the same checks as the reference; curried closures
capture dependent arguments and lexical values, and recursive self calls
use the wrapped callable. A callback boundary reverses positive/negative
blame; nested callback boundaries can reverse it again. Source
uninterpreted and unevaluable liquid forms are deliberately skipped, as
in the original runtime. This is partial runtime contract enforcement,
not a new proof of all liquid predicates. Runtime errors outside the
source's ordinary skipped TypeError/zero division/overflow cases,
actual nested violations, unported native operations and explicit
resource bounds remain failures rather than false runtime success.
The native CLI preserves actual runtime-contract violation blame,
binding, predicate and location, returning exit 16 with the source
header/hint and any prior stdout. The independent static checker still
runs first; no contracts run in --check.

The native evaluator also implements a bounded scalar/native expression
subset using only RustPython's syntax parser. Its whole accepted grammar
is validated first. Scalar literals, lexical names, numeric operators,
exact Int/Int true-division rounding, short-circuit logical operations,
ordered comparisons, conditional expressions and actual lexical curried
callbacks run in Rust. This is not a general Python interpreter or a host
global/module import path. Arbitrary host attributes/calls, unported
Python builtins and providers, unsupported nonnumeric operations,
float floor division and unsupported exponentiation fail explicitly.
Known bundled Array and generated ADT/dictionary ABI paths remain
separate. No Python executable, arbitrary host eval or claimed FFI
coverage is involved. LLVM/GPU execution and full synthesis are still
explicitly unavailable in this stage. No default cutover is implied.

Validation: 65,113 aggregate native/source differential requests,
zero mismatches; 191 new actual independent direct scalar/contract
comparisons; 198 native Rust tests and 52 focused frozen source tests
passed. Installed runtime contract CLI 40 native/40 source invocations
(ten exact successes, 15 actual violations with only generated binder
suffix normalization, 14 disabled cases, one unsupported-provider
gate with source control); normal CLI 53 native/52 reference,
check CLI 43 file invocations and cache CLI 46 native/14 source
comparisons, all passed under their respective stated parity and gate
contracts. Neither executable dynamically links Python or Z3.
No general foreign host, LLVM/GPU, synthesis or full product parity claim.

## Stage 39: actual native scalar LLVM CPU execution

The explicit LLVM CPU selection now lowers a bounded subset of checked
scalar core definitions to typed LLVM IR, verifies the module and executes
machine code with LLVM MCJIT. This is not an interpreter with an LLVM label:
the native engine resolves compiled trampoline addresses, and direct probe
comparisons record the actual compiled call count. The Linux x86_64 engine
uses the LLVM 19.1 C API from a system shared library (or an explicitly
selected absolute `AEON_NATIVE_LLVM_LIBRARY` path); the frozen independent
Python oracle uses llvmlite LLVM 22.1.0. Ordinary native execution and
`--check` do not load LLVM. Missing/incompatible LLVM or unsupported
compiled shapes fail explicitly, without interpreter fallback.

Concrete scalar signatures, constant getters, curried host calls,
selected scalar calls, ordinary recursion, let/if, integer and floating
operations use native code. `Int`/`Long` have i32/i64 ABI slots,
`Float`/`Double` f32/f64 and `Bool` i1; integer arithmetic uses i64
intermediates, with narrowing at source ABI and control-flow boundaries.
Signed floor division and divisor-signed modulo preserve source behavior
for defined operations. Runtime contract wrappers still check host
boundaries before entering machine code. Zero and signed minimum/-1
division, call depth, fuel and lowering limits fail explicitly rather than
invoking undefined operations or unbounded recursion. No mathematical
refinement fact is emitted as a machine-level attribute or assume at
this stage. Machine-width wraparound is tested against the source LLVM
backend, rather than the unbounded interpreter.

Pointers/arrays, vectors, ADTs, higher-order compiled arguments,
mutual recursion, erased targets, arbitrary foreign calls, GPU, and
machine-safe optimization hints still require separate implementation.
Resource limits are deliberate conservative refusals, not general source
parity claims. LLVM portability outside the tested Linux x86_64/19.1
configuration is not claimed.

Validation: **65,192 aggregate differential requests, zero mismatches**
(including 79 new actual source LLVM machine-code comparisons); 201
native Rust tests passed with LLVM required, 65 focused frozen source
LLVM/contract tests passed. Installed scalar LLVM CLI: 19 exact successes,
one real contract violation, three unsupported-feature controls, three
resource guards, and three missing-library controls; no mismatches in
their stated comparison/gate contract. Existing installed normal CLI:
53 native/52 independent source invocations (45 exact, one runtime
exception class, five guard cases, two cache cases); check CLI: 43 file
invocations; runtime contracts: 40 native/40 source invocations;
artifact cache: 46 native/14 source comparisons. All passed. Build, fmt,
Clippy, all ten existing PATH-absent smoke scripts and three generated table
checks passed. Neither native executable directly links Python or Z3;
the selected LLVM CPU path loads the separately installed LLVM library.

## Stage 40: machine-safe scalar LLVM refinement hints and actual O3

The scalar backend now lowers the source integer refinement interval
helper and direct comparison facts. Exact dependent declaration binders
are renamed onto the real lambda parameters; only representable signed
integer comparisons and supported positive conjuncts are retained.
Reversed comparisons, exclusive range endpoints, empty ranges, shadowed
binders, and out-of-machine-width literals are characterized against the
source helper. The read-only helper preserves the source's operator
spelling and conjunction quirks for constructed predicates; actual checked
code generation requires the exact primitive operator identity. Unsupported
arithmetic in predicates, OR/NOT, floating comparisons, and foreign calls
do not establish machine facts.

A separate interval analysis tracks actual SSA widths and conservatively
checks arithmetic against the source logical integer width, not just
the widened i64 intermediate. Possible overflow, unsafe division or
narrowing disables refinement hints across the module. On a safe module,
representable argument predicates are tested against the actual machine
arguments; only the dominated specialized branch executes
`llvm.assume`, and the other branch executes the ordinary compiled
machine code. Nonnegative power-of-two division/remainder can use a
logical shift/mask. Annotated values get an assume only if machine
intervals prove the comparison, including the scope of a directly
tested branch. The other branch never inherits that fact. Typed scalar
locals represented as core `Rec` are SSA values, not a second function,
and do not silently narrow a widened expression.

Fresh selected call results can receive `!range` only after a separate
all-machine-input analysis establishes the declared range, without
trusting caller parameter or callee refinement hypotheses. Its proof
includes zero from the native blocked/resource-error return path.
A result range that depends on a valid input or excludes an actual
error-state return is conservatively omitted. No unguarded parameter
range attributes, arbitrary mathematical facts or load/array metadata
are asserted. Relative to the source optimizer this guarded approach
may deliver fewer optimization hints, but it does not introduce
undefined behavior on a machine argument that violates a mathematical
refinement after ABI narrowing. Such source-undefined cases are tested
only against the native machine ABI, not run as an alleged source oracle.

The optional LLVM 19.1 C API also now runs the actual new-pass-manager
`default<O3>` module pipeline with the native target data layout, and
verifies the module both before and after the pass pipeline. MCJIT
receives that optimized module. The frozen independent LLVM 22.1 source
uses the corresponding optimization pipeline; exact IR or performance
equivalence across LLVM versions is not asserted. The differential
probe observes actual generated LLVM facts, independent reference IR
and the actual optimizer's logical shift where specified, as well as
real engine invocation counts and machine-code results. Full LLVM
array/vector/ADT/higher-order lowering, GPU and remaining providers,
synthesis and LSP are still separate work.

Validation: **66,178 aggregate independent differential requests, zero
mismatches**, including 920 direct signed-interval comparisons and 66
new actual checked source/LLVM comparisons. The latter include 38
positive assume controls, 11 logical-shift controls and six fresh
call-range controls, with a real post-O3 logical shift observed on the
first positive program. The previous 79 actual scalar LLVM comparisons
still pass. **204 Rust tests** with LLVM required; 65 frozen source
LLVM/decorator/contract tests passed; the independently previously
failing TDSyn source-budget test passed in the frozen local environment.
Installed LLVM CLI: 26 exact independent successes plus one contract,
three unsupported, three resource and three library controls. Existing
normal CLI: 53 native/52 source invocations, check CLI: 43 file
invocations, runtime contracts: 40/40, cache: 46 native/14 source;
all zero mismatches in stated contracts. All-target/all-feature build,
fmt, Clippy, ten previous native PATH-absent smokes, three generation
checks and precommit pass; neither executable directly links Python or
Z3. Selected LLVM requires the separately installed LLVM library.

## Stage 41: concrete CPU Array staging and selected reduction/count loops

The source CPU executor has two distinct storage contracts, not one.
The ordinary language Array is a Python list; `CPULLVMExecutionEngine` stages it
into an independent ctypes buffer and does **not** write that buffer
back to the list. An input-backed pointer result is reconstructed as a
new list using the last original host integer argument (regardless of
its machine-width narrowing), otherwise the first list's length. This
historical extent rule may return a prefix even when the declared
result refinement says the entire input length. The independent source
storage witness explicitly distinguishes this case from
`ManagedArray`, which is registered for write-back and same-object return.
The ordinary Rust runtime Array currently represents the former,
not the latter. The source CPU path does not automatically wrap ordinary
lists into ManagedArray; the source CUDA path does. No managed/foreign
buffer identity claim is made for this checkpoint.

Concrete Array Int and Array Float arguments now pass through a typed
native ABI. Aligned owned Rust i32/f32 buffers are staged separately for
each source argument, including independently addressable zero-length
buffers. The source arity stays unchanged; private machine slots pass
the staged pointer plus the actual length. Internal LLVM calls, typed
local values and conditional joins carry a `{ ptr, i64 }` descriptor.
There is no way for a source integer to become an arbitrary pointer.
A return is copied only from a matching live input buffer of the same
element type. Where the source's legacy inferred extent would read
outside a real allocation, the native path reports an explicit
IndexError; it does not attempt to reproduce undefined behavior. Native
input staging is capped at 100,000 elements per array.

Actual LLVM load/store, no interpreter substitute: exact linked
`Array_get` and `Array_set` identities must have the expected native
operation body and lambda parameters. Indexed access checks the signed
machine Int index (unsigned comparison rejects negatives) against the
true buffer extent before any GEP/load/store. It also checks the first
prior failure; an invalid native access sets explicit status 4 without
accessing memory. Stores return the same descriptor **within** the
machine invocation; ordinary host lists are still copied on return, and
the host original remains unchanged. LLVM never receives an unchecked
refinement as proof of pointer validity. The native `get` path erases a
static Copy evidence variable; the frozen source compiler's checked
`Array.get` case fails during LLVM generation (undefined Array_get).
That native-only success is explicitly a separate control, not a
successful differential request. A source store of a widened integer
expression can also fail LLVM generation; the native store narrows
at its real ABI, and that source-failure case is not claimed as parity.

The exact linked monomorphic ArrayKernels `reduce_n_int`,
`reduce_n_float` and `count_n_int` compile to actual loops with SSA
index/accumulator PHIs and live machine-code calls to an exact selected
concrete scalar callback. Negative or oversized counts fail before any
read; callbacks share the existing first-error/fuel/depth state and
stop on failure. Zero length returns the initial reduction or zero
count. Numerical results preserve real i32/f32 ABI and sequential order,
not the arbitrary-precision host evaluator. The NumPy provider has only
an explicit native identity (required for importing ArrayKernels);
conversion and NumPy operations remain unsupported. No Python
interpreter, fallback, or foreign operation was added.

Allocating map/zip outputs and actual filter count/ownership semantics
are distinct: the source CPU map allocates a new output buffer, **not**
an in-place update. ManagedArray, ReadOnlyBuffer, NDArray descriptors,
additional array element types, arbitrary higher-order captures, GPU,
remaining providers and synthesis/LSP/product parity remain separate.

Validation: **66,212 aggregate independent requests, zero mismatches**
on the final widened-index guarded binary, including 34 new actual
checked Array LLVM cases (ordinary copy, empty and width controls,
stores, copied prefix, nested/conditional machine calls, real sequential
reduction/count). Independent PATH-absent smoke repeats all 34; native
get versus source generation failure and source ordinary/managed storage
identity are separately recorded, not in the parity denominator.
**207 Rust tests** with LLVM required, including real native-only
out-of-bounds, widened i64 index, invalid extent, callback failure and
copy/identity controls. Frozen source LLVM/decorators/Array borrowing
and DataFrame/Array integration: 106 passed, six warnings. Installed
LLVM CLI 29 independent exact successes, one contract, three resource,
three unsupported and three library controls. Existing normal CLI
53 native/52 source invocations, check CLI 43 file invocations,
runtime contracts 40/40, cache 46/14; all zero mismatches under the
respective stated contracts. All-target/all-feature build, fmt,
Clippy -D warnings, twelve prior native PATH-absent smokes, three
generated-table checks and precommit passed. Neither native executable
directly links Python or Z3, and actual selected LLVM is the installed
LLVM 19 library.

### Native LLVM CPU allocating map and zip (checkpoint 42)

Exact linked `ArrayKernels_map_n_int`, `map_n_float` and
`zipWith_n_int` with expected native bodies and lambda identities
compile to real sequential LLVM loops. Only concrete, exact selected
scalar callbacks are accepted. Each map or zip produces a **fresh**
array, not a mutation of its staged input. This matches independently
observed source CPU behavior for ordinary lists. Selected machine
calls can compose these allocations and pass results to subsequent
machine kernels. Result widths and Float bits are the machine ABI.

For each host call, the Rust host owns initialized aligned temporary
storage (maximum 400,004 u32 cells per call, plus the independently
bounded staged input buffers). The generated entry receives the
temporary storage and capacity as private arguments; nested calls
share the bump cursor with the first-error/fuel/depth state. Every
allocation has a length header and a distinct data address, including
an empty allocation. Every input length is checked before allocation
or reading, using the actual widened count. The generated IR checks
capacity before a GEP, and immediately stops on callback failure.
Allocation exhaustion returns ResourceLimit; invalid input length
returns IndexError. No source-visible pointer or allocator, host
callback, interpreter or Python fallback is used. The output ABI
returns address, descriptor length, and arena extent; the host checks
the returned pointer against either matching staged storage or exact
recorded allocation starts and length within the live arena. It then
copies through safe Rust slices, not arbitrary address dereferences.
The source's historical inferred return size is retained when it
fits the actual descriptor. Empty results reserve one unique cell.
Arena memory is released at invocation end, including failure.

The source direct selected `filter_n_*` path is **different**: it
compacts its input and returns the same host object with dynamic
length via a special entry ABI. General nested filter expressions
instead allocate in the source unless the generator has the filter
length-output path. Do not silently use map's fresh-storage semantics
or its legacy return extent convention for direct filters. Filter,
ManagedArray, ReadOnlyBuffer, NDArray, additional types and arbitrary
higher-order/GPU operations remain separate.

Validation: **66,231 aggregate independent differential requests,
zero mismatches**, including 53 actual checked source/native Array
LLVM comparisons (19 new map/zip cases: Int/Float, widening, empty,
noncommutative zip, nested calls and map-to-reduce). The PATH-absent
Array smoke repeats all 53; separate actual source fresh-map/zip
identity and prior copy/managed/get controls are outside the
denominator. **209 Rust tests** with LLVM required, including
temporary arena exhaustion, exact allocation boundary and invalid
length controls, callback failure and nested allocation composition.
Focused frozen source tests 106 passed (six warnings). Installed
LLVM CLI 31 exact successes, one contract, three resource, three
unsupported and three library guards. Normal 53/52, check 43 file
invocations, contract 40/40, cache 46/14; zero mismatches within the
respective stated contracts. All-target/all-feature build, fmt,
Clippy -D warnings, twelve prior native PATH-absent smokes, three
generator checks and precommit pass. Actual LLVM 19.1.7 vs source
22.1.0; neither native executable directly links Python or Z3.

### Native LLVM CPU owning filter, nested filter, and direct conditional plan (checkpoint 43)

Native exact linked `ArrayKernels_filter_n_int` and `filter_n_float`
compile to actual stable-order LLVM loops with selected Bool-returning
scalar callbacks. The original host input is staged; the direct
selected host entry compacts that staging buffer and publishes its
dynamic selected length. The host checks the original count before
machine narrowing (non-bool host Int, nonnegative, bounded by the
actual input and i32 max), and returns ValueError on an invalid host
count. The result address must match **the selected input**, not
another valid buffer, and the count must not exceed the requested
prefix even when backing capacity is larger. On success the ordinary
Array owner is updated through safe Rust slices and returned with
its exact original identity; callback error does not publish partially
written staging storage. An empty/all-rejected filter returns the
same now-empty owner. Floats retain machine f32 bits.

This special owning entry is separate from the normal selected
function, which allocates a fresh result when called internally.
Selection matches the direct filter body and vector parameter plus
direct count parameter or literal; the normal internal function does
not mutate its input. Allocating filter reserves capacity equal to
the input prefix but initializes only the selected logical prefix.
Arena entries record capacity and logical length in distinct header
cells; later allocations are located by capacity, and the returned
descriptor must match the recorded logical length. An invalid
historical inferred extent that would read past the selected prefix
fails explicitly rather than reproducing source undefined reads.
Every read is bounded and every selected write is at or below the
current read index; prior failure and callback error stop the loop.
Bounded arena now reserves a maximum of 400,008 u32 cells per call,
including both headers and unique empty-cell storage.

The actual source `array_plan.py` normalizes collective expressions
into host stages and branches. A characterized top-level conditional
with a direct filter arm, existing Array parameter arm, and Bool
parameter condition now has a native host dispatch: if the untouched
arm is selected, return that exact owner without machine invocation
or validation of the inactive branch; if the filter arm is selected,
execute the owning machine filter entry and publish its own dynamic
count. The unrelated last Int is therefore *not* the result length.
Both branch outcomes and the reversed branch are tested. The ordinary
internal function remains compiled. This is the explicitly bounded
direct-conditional plan subset, not the general collective
normalizer, fusion, multistage execution or NDArray plan layer.
Ordinary nested filter calls do not use the selected wrapper unless
they are actually separate host stages. No Python or host substitute
for the machine loop was added. ManagedArray, ReadOnlyBuffer,
BorrowedBuffer, NDArray and general plan orchestration remain
separate. Source raw prefix/identity guards and machine-state errors
are characterized separately from checked process results.

Validation: **66,247 aggregate independent differential requests,
zero mismatches**; 69 checked source/native Array comparisons, 67
actual machine executions and two host-only branch controls; 16 new
(14 real LLVM, two host-only). All 69 repeated with Python absent
from native PATH. Independent source storage/raw prefix/error,
fresh map/zip, direct filter and conditional ownership witnesses and
native known Array.get/source failure are outside the denominator.
**211 Rust tests** with real LLVM required, including direct original
owner, exact prefix guard, original host count error class, nested
fresh allocation, logical-versus-capacity headers, invalid returned
address/count, first callback failure and both host branch directions
(zero actual calls for untouched arm). Focused frozen-source tests
106 passed (six warnings); installed LLVM CLI 32 exact successes,
one contract, three resource, three unsupported and three library
guards. Normal CLI 53/52; check 43 invocations, contract
40/40, cache 46/14; no mismatches in stated contracts. All-target/
all-feature build, fmt, Clippy -D warnings, twelve prior native
PATH-absent smokes, three generator checks and precommit pass. Actual
LLVM 19.1.7 vs source 22.1.0; native Z3 5.4.1.0.

### Native host NDArray ownership and operations (checkpoint 44)

Implemented the exact bundled NDArray host ABI for ordinary list-backed
storage. The native runtime now distinguishes an NDArray owner from the
original Array. Reshape consumes only the handle, transfers the same
shared storage, and never copies its elements. Returning to rank-one
Array exposes the original list object. Invalid shape/rank/element
count fails before ownership transfer; consumed owners fail subsequent
operations. Dimensions are non-Bool non-negative signed-32-bit Ints;
product is checked without overflowing, even with zero axes and a
large suffix stride. The bounded Rust runtime refuses actual allocations
over 100,000 elements separately from invalid shapes. Checked row-major
indexing, dimension/count, get/take (the source runtime does not
invalidate take), set, fill and discard are supported. Set increments
the storage version; equal list replacement does not replace the old
elements or increment it; positive zero tracks the corresponding
version. Raw alias identity survives transfer and mutation.

The exact host map, stable filter (packs to rank one), left reduce,
inclusive/exclusive scan, shape-checked zipWith, and map_rows execute
native curried Aeon callbacks. Elementwise list-comprehension updates
are published only after callbacks succeed; map_rows commits rows in
order, matching source partial-row progress on failure. Checked host
iterate alternates two same-shaped buffers, reinitializes the
destination each iteration, verifies the returned storage identity
and shape, invalidates the borrowed view on every callback exit, and
discards unused ownership. ReadOnly.read indexes the expiring view
without a Python interpreter; expired views also report ValueError
through truth testing, including a retained callback closure. No GPU
device allocation is implied.
Source callback sequences and untyped failure cases are independently
exercised. Generic raw Python mutation through unchecked aliases,
arbitrary native Python snippets, generic ReadOnly sequence operators
and address-dependent NDArray repr remain outside this subset.

This is host execution, **not** native LLVM NDArray descriptors or GPU
execution. ManagedArray (distinct list-compatible versioned storage),
persistent ReadOnlyBuffer/snapshot, reduce_axis (returns managed
storage), device/provider coherency, the CPU NDArray ABI/descriptor
bridge, and general ArrayPlan orchestration remain explicit follow-ups.
The ordinary Array LLVM ABI is unchanged. Frozen Python remains
authoritative.

Validation: **66,396 aggregate independent differential requests,
zero mismatches**; 149 independent direct core source/native comparisons,
including invalid dimensions and bounds, zero-sized shapes, consumed
owners, mutation, callback order/failure, shape mismatch, left folds,
packing, rows and iteration. Native process runs with PATH absent.
Separate original-source identity/version/zero-stride/borrow-expiry
witnesses and four native storage tests are outside that count. Real
checked source reshape example, collectives and iterate+ReadOnly
programs execute natively with exact output. 215 Rust tests passed
with real LLVM required; 27 focused original-source tests passed
(six warnings). Installed normal CLI 56 invocations (48 exact, one error class,
five guards, two cache); LLVM CLI 32 exact successes, one contract,
three unsupported, three resource and three library guards; check
43 invocations (30 exact, three binder-only normalized and three
assert-message comparisons); artifact 46/14; contracts 40/40. All
comparison contracts matched. All-target/all-feature build, fmt,
Clippy -D warnings, 13 previous native PATH-absent smoke suites,
three generator checks and precommit pass. Actual LLVM 19.1.7 vs
reference 22.1.0; native Z3 5.4.1.0.

### Managed host storage, persistent read-only snapshot and CPU Array staging (checkpoint 45)

Native ManagedArray is distinct from ordinary Array, with mutable host
cells and shared storage metadata. Metadata does not own its host;
native NDArray wrappers built over the same managed list share the same
metadata even when the wrappers are distinct. Reshape and rank-one
to_array preserve the original list owner. Managed exposure does not
mark the list exposed; ordinary-list exposure does. Equal storage
replacement preserves objects and version; managed list assignment
increments version even for an invalid index, as source. Exact bundled
Array length/index/assignment/copy/reversal/concatenation and
callback/iteration operations accept managed lists. Slice reversal and
list addition with either managed operand create managed lists; the
bundled explicitly 'list(arr)' copy, map/filter comprehensions and
allocating ordinary results are plain lists. Their content, subtype,
aliasing and version are tested separately. General Python list methods
outside bundled native snippets are not a generic Python evaluator.

Native reduce_axis retains rank, reduces the chosen axis to length one,
left-folds in row-major order, returns fresh ManagedArray storage and
does not invalidate the original raw host handle (checked linear source
consumes the argument). Zero-length reduced axes emit the initial value
per surviving coordinate, whereas zero nonreduced dimensions give
empty results. Shape/product, axis and resource guards precede allocation.
A managed map_rows takes managed row slices and increments parent
version per completed row, plus the initial source version increment.
Persistent ReadOnlyBuffer snapshot consumes the NDArray handle while
sharing the original host, not copying it or expiring it. ReadOnly.read
reads the persistent and callback-scoped views; expired borrows still
fail. Sequence equality follows source list conversion (ordinary and
managed lists, tuple, string and read-only views); comparison errors
propagate even inside nested sequences. Exact trusted snapshot method
is ported for internal provider use, not arbitrary host Python.

Real LLVM Array staging accepts distinct managed and read-only inputs.
Each argument stages independently; after successful machine execution,
every managed buffer writes back in argument order, even for scalar or
fresh allocation results. Exact managed input pointer/element return
preserves the original list identity and full actual length before
legacy ordinary-list extent inference. Direct filter publishes the
staged full managed buffer, then truncates to validated selected length
with the separate source version increment. Ordinary list copy and
filter ownership behavior are unchanged. Read-only input stages a
plain copy, never registers for managed write-back, and cannot be an
owned selected filter target (the raw bridge witness does not imply
all checked ReadOnly LLVM type lowering). For forged/invalid machine outputs,
native checks prevent unsafe reads and pointer leakage; in particular
an unchecked read-only pointer result with no inferred extent is not
returned as a raw address. No GPU-current synchronization or actual
LLVM NDArray descriptor is claimed.

Validation: **66,590 aggregate independent differential requests,
zero mismatches**; 183 additional direct ordinary/managed/snapshot host
requests (332 total including checkpoint 44), zero mismatches;
11 new checked source host reduce_axis → actual LLVM Array CPU calls
(native/actual reference) including Int/Float identity, dynamic set,
fresh map, direct filter all/none/empty (80 total checked Array cases:
78 actual machine and two host-only branch controls). Separate raw source and native
metadata/owner/scalar-writeback/snapshot/cycle witnesses outside the
denominator. Actual original array_pipeline example with @gpu
decorators removed (as frozen interpreted source test) prints 15426
on both host runtimes. **218 Rust tests** with actual LLVM required;
42 focused source tests passed (six warnings). Installed normal CLI
57 invocations (49 exact, one error class, five guard, two cache);
LLVM CLI 32 exact successes, one contract, three each
unsupported/resource/library guard; check 43 invocations (30 exact,
three binder normalized, three assertion-message); artifact 46/14,
contracts 40/40. Zero mismatches in stated comparison contracts.
All-target/all-feature build, fmt, Clippy -D warnings, 13 previous
native PATH-absent smoke suites, three generators and precommit pass.
Native LLVM 19.1.7 vs source 22.1.0; Z3 5.4.1.0. Remaining:
native NDArray CPU descriptor ABI and real machine operations, general
collective plans, device/provider coherency, GPU, broader bindings,
native synthesis, LSP and full product parity.

### Checkpoint 46: real CPU ranked NDArray descriptor ABI

The native CPU runner now stages concrete `NDArray a Rank1/2/3`
parameters in stable aligned host-owned buffers and a descriptor with the
source C ABI: data, offset, rank, three shape entries, three stride
entries, error (80 bytes on x86-64, verified field offsets). It carries
one descriptor address in a trampoline argument slot; the result must
match an exact registered descriptor and its element kind. The adapter
supports Int, Float, Long, Double and Bool storage widths, including
distinct empty allocations. No raw address is exposed to Aeon.

The linked prelude intrinsics are identified by their exact native
bodies and Name identities. Actual LLVM code implements rank-specific
get/take/set, count, dimension, fill, to_1d, from_1d2 and from_1d3.
Static Copy evidence for get is erased, not called. Index checks dominate
all element GEP/load/store instructions; actual descriptor rank and
shared error state are checked before any field access. Reshape checks
signed dimension bounds and every unsigned product overflow, followed
by equal element count, before changing rank, shape or strides.
Zero-sized dimensions and large unused suffix strides are preserved.
Fill loops traverse only the staged element count.

Successful invocation validates all registered descriptors in argument
order, writes each staged allocation back to its original host storage
with the ordinary/managed version rules, and transfers the returned
owner only when its shape changes. Scalar results do not publish a
descriptor's reshaped dimensions to the owner. Prior valid earlier
arguments can be written back before a later descriptor error, as in
the reference. No invalid pointer is dereferenced at the host boundary.
The native shared first-error guard explicitly stops further operations
on invalid/unchecked inputs rather than reproducing the source's
possible later side effects after a failed descriptor operation.
No general foreign pointer manipulation is exposed.

Coverage is concrete rank 1–3, scalar reads/writes, identity, count and
dimension, zero axes, reshape round-trip and reshape+fill in the same
compiled function. Long/Double are witnessed at the raw machine seam,
not claimed as checked-source coverage: the frozen surface compiler
did not lower the corresponding attempted native-literal programs.
Separate raw reference and Rust tests cover ABI offsets, bad index and
reshape, overflow, host identity, all five scalar widths, ordered
partial write-back and scalar reshape shape preservation. The real
source examples zero_matrix_2d and zero_volume_3d use the CPU decorator
in the installed-CLI witnesses, not a GPU/fallback claim.
No arbitrary Unit/discard lowering, private row subdescriptors,
NDArray collective kernels, general ArrayPlan, device coherency, GPU,
broader providers, synthesis, LSP or full product parity is claimed.

Validation of this slice: **41 additional checked-source actual machine
comparisons, zero mismatches**, required native LLVM 19.1.7 vs reference
LLVM 22.1.0; **223 Rust tests** with actual LLVM required; 27 focused
source CPU/descriptor tests passed (four warnings). Raw witnesses are
outside the checked-source denominator. Existing installed CPU CLI
32 exact comparisons, contract check and three each of unsupported,
resource and library controls passed; both additional original-example
CPU variants produced exact outputs (0 and 0.0). All-target/all-feature
build, formatting and Clippy -D warnings passed. The full earlier
differential corpus is rechecked separately, and the 41 new actual
machine comparisons are now included in the CI aggregate harness.

Final aggregate: **66,631 independent requests, zero mismatches**
(66,590 previous corpus re-run + 41 new actual checked-source NDArray
machine requests from the new smoke harness). Native installed CLI
34 exact successes with Python absent from PATH; all former contract,
unsupported, resource and library controls pass. Six relevant earlier
PATH-absent smoke suites (LLVM scalar, Array, refinements, NDArray host,
Array host, contracts) and three generator checks passed; precommit
passed. CI now runs the integrated 66,631-request corpus.

### Checkpoint 47: CPU NDArray map_rows

The real machine compiler recognizes the exact linked NDArray map_rows
native implementation and erases optional static Copy evidence. It
requires the inline index/row lambda and a rank-two matrix. The row
descriptor is private stack storage hoisted to function entry, reset
for each row, and points into the same staged contiguous allocation
at the original matrix offset plus row index times width. Scalar
captures remain lexical; outer owned NDArray captures are excluded.
The callback must return the same rank-one descriptor, with the
original data pointer, offset, width and unit stride. Result identity
is compared without dereferencing any unknown pointer. The parent
descriptor retains its shape and storage. Fill now respects the
descriptor offset and works even in nested subviews. The same
shared invocation state reports row bounds errors, metadata failures
and explicit fuel exhaustion. Fuel bounds work on zero-width matrices,
where the source's unchecked loop can otherwise run arbitrarily long.

The existing source/target contract allows explicit resource limits
and first-error guards on unverified raw input, not fabricated
successful calls. A row bounds failure prevents publication of the
failed parent storage; subsequent callbacks are not executed. Other
source raw later side effects after an initial failure remain outside
the claimed parity. No parallel/GPU launch, arbitrary higher-order
callable, or new general NDArray collective execution plan is claimed.

Final validation: **66,645 independent comparisons, zero mismatches**
(66,631 previous aggregate re-run and 14 new checked-source CPU row
cases), **227 Rust tests** with actual LLVM required, 12 focused Python
CPU row cases (four warnings), 55 total actual checked-source NDArray
CPU comparisons in the PATH-absent smoke, separate raw nested row
offset and result identity witnesses. Installed CLI 35 exact source
comparisons and 35 native-only successes; contract and three each of
unsupported/resource/library guard controls passed. All-target,
all-feature build, fmt, Clippy -D warnings, three generator checks and
precommit passed. No source production changes.

### Checkpoint 48: CPU NDArray reduction and selected filter

Exact linked reduce/filter intrinsics lower to actual scalar LLVM
callbacks. Reduction evaluates seed first, then folds each element in
row-major order at its actual descriptor offset. Initialization occurs
once, and the empty case returns the seed. Filter writes the current
element only when the predicate selects it, using a count no greater
than the examined input prefix. Width-accurate operations apply to all
five raw element kinds; scalar captures, inline branch control flow,
and exactly selected concrete callback signatures are retained.
The loop guards callback error status before further loads or stores
and charges fuel per processed element. Nested row subviews retain
their base offset. There is no generic host-interpreter fallback.

For direct selected filter the native host wrapper carries the original
descriptor identity and separate bounded packed count in the trampoline
output; the full staged descriptor is validated and written back before
logical truncation. Afterward the exact owner and storage remain,
rank becomes one and managed storage version increments separately.
The original reference may validate a bad count after its full
writeback; the native guarded boundary rejects an invalid returned
count/address before publication. Such unverified raw effects are not
claimed. The machine inner filter compacts the descriptor, but a
shortened inner descriptor cannot evade full-storage validation.
General multi-stage ArrayPlan extraction/conditional scheduling is
not implemented. Source programs with separately selected filter and
reduce calls do execute both actual CPU invocations.

The bundled sample constructor is a narrow exact native provider:
the actual host list of integers from zero to n-1, rank1 n, and
bounded pre-allocation checks. No generic Python import/evaluation
or Python runtime is used. Unsupported broader providers and source
GPU paths remain explicit, not disguised as successful execution.

Final validation: **66,686 independent requests, zero mismatches**
(66,645 prior re-run + 34 actual checked-machine CPU cases + seven
direct source range-constructor requests), 232 Rust tests with LLVM
required, 66 focused reference CPU tests (four warnings). The
89-case PATH-absent NDArray machine smoke is exact, with separate
raw filter owner/version witnesses. Both bundled reduction/filter
examples using CPU decorators independently agree: 524800/0/1024
and 262656. Installed CLI 37 exact comparisons and 37 native-only
successes, one contract, three each unsupported/resource/library
guard controls. Expanded aggregate transport first exceeded 180s
in a 256-request batch; the full corpus then passed in 64-request
batches with the identical time ceiling and unchanged parity
expectations. All-target/all-feature build, formatting,
Clippy -D warnings, three generator checks and precommit pass.

### Checkpoint 49: direct destination-buffer ArrayPlan map and zipWith

The actual linked intrinsic identities select a single direct host
ArrayPlan stage, not a generic interpreter evaluation. Public argument
arity remains unchanged; the stage uses source and optional other in
operation order, followed by used scalar captures and the distinct
destination descriptor. Lexical capture traversal preserves exact
binder identity; owned captures are unsupported. Selected helper
calls require the concrete scalar argument and result signature.
Ordinary internal calls to planned targets are explicitly unsupported
until normalization/inlining exists.

The host rejects zip shape mismatch before machine invocation, and
reuses the exact first owner for identical element type or allocates
a fresh bounded managed zero-filled destination for changed element
type. Separate aligned CPU staging for input(s) and destination
preserves the source writeback order and identity/version behavior.
The machine uses descriptor-relative offsets, rank/shape checks,
the destination extent, guarded callback CFG and per-element fuel.
All five raw widths and mixed type zip are supported. The specific
destination descriptor address and element representation must
match before host publication. The destination is written back last;
partially completed outputs after a failed raw callback are not
promised. No Python runtime or generic host evaluation fallback.

Raw tests characterize original/fresh owners, both nonempty and
zero-sized shapes, managed storage versions, input order independent
of public parameter order, mixed widths and pre-launch shape guard.
Checked surface comparisons include actual CPU launches, source
precedence, scalar captures and named callbacks, and Bool output
from Int inputs. The source raw stage witness runs the reference
pipeline with a real LLVM engine. General collective pipelines,
scan/reduce_axis, fusion, GPU and broader runtime/public product
coverage are explicitly not yet migrated.

Final validation: **66,704 independent requests, zero mismatches**
(66,686 prior full re-run plus 18 checked-source actual CPU
comparisons), 236 Rust tests with LLVM required, 43 focused source
CPU pipeline tests (six warnings), 107 total PATH-absent checked
NDArray machine comparisons and separate reference raw ownership
witnesses. Installed CLI 39 exact comparisons and 39 native-only
successes, one contract and three each unsupported/resource/library
controls. All-target/all-feature build, formatting, Clippy -D
warnings, three generator checks and precommit pass. Prior exact
migration CI passed build/test/Clippy and standalone smokes but
the final differential step was cancelled at the 30-minute job
limit; increase overall budget to 60 minutes without reducing
the corpus, case expectations, or per-request limits.

### Checkpoint 50: direct inclusive/exclusive scan and axis reduction

Exact linked scan/exclusive/axis intrinsics select a distinct
destination stage. Literal and direct scalar parameter seeds and
axes are supported. Computed scalar seed/axis expressions become
separate stages in the source and still require general scheduling;
they cannot be disguised as a single machine call here.

The CPU prefix loop evaluates the initial seed once, folds left in
row-major order, writes the result for inclusive and the preceding
accumulator for exclusive. Machine widths and callback lexical
identity are preserved. For axis reduction the destination keeps its
rank and replaces the selected extent with one. The native nested
loop uses source selected length, stride, and descriptor-relative
row-major address; initializes one seed per output; zero selected
extent emits only the seed for survivors, zero other extent emits
nothing. It guards stride before division, axis before dynamic
descriptor field indexing and shared error state before later
loads/stores. Fuel bounds output and inner combination work.

Validate original host Int axis before narrowing or launch; negative,
out-of-rank, very wide, Bool and non-Int produce IndexError before
allocating. A scan reuses the original owner; axis reduction always
allocates new managed storage, even if the reduced dimension has
extent one. Check enlarged output size before allocating when the
source is empty. Stage separate aligned CPU buffers and require
the exact destination descriptor address and element type before
ordered writeback and owner return. No partial unverified callback
output is promised. No source interpreter fallback or GPU claim.

General normalization/fusion, scalar/collective multi-stage and
branch scheduling, broad runtime/synthesis/backend/product parity
remain unimplemented.

Final validation: **66,735 independent requests, zero mismatches**
(66,704 prior full re-run plus 31 checked-source actual CPU
comparisons), 240 Rust tests with LLVM required, 43 focused original
source CPU pipeline tests (six warnings), 138 total PATH-absent
checked NDArray machine comparisons and separate reference raw
owner/version/invalid-axis witnesses. Installed CLI 42 exact
comparisons and 42 native-only successes, one contract, three each
unsupported/resource/library controls. All-target/all-feature
build, formatting, Clippy -D warnings, three generator checks
and precommit pass. Prior exact migration and Docs CI passed.
Python production remains unchanged.

### Checkpoint 51: one-stage map/zipWith fusion

A bounded straight-line chain of exact linked NDArray operations is
normalized into one destination stage: a map or zipWith followed by
one or more inline maps. Nested calls and ordered single-consumer
linear let chains are accepted. Alias bindings are consumed in
reverse lexical order only along the array operand, not substituted
through arbitrary scalar scope. Any leftover binding, capture of an
eliminated owner, unsupported collective or non-inline callback is
not admitted by this plan selector; general scheduling and helper
inlining remain separate.

The stage signature contains the actual array operands followed by
used scalar captures in dependency/lexical order, then the final
destination. Each callback binds its own exact parameter identities.
As in the source lowerer, an intermediate inline expression's lowered
logical scalar type determines the eliminated map/zip result width.
Explicitly convert at each intermediate boundary, including widened
Int truncation and Float rounding; do not infer from the final
destination. Check shared error status before any later callback or
destination store. The final type and shape determine whether the
original input owner is reused, including when a type-changing
intermediate maps back to the original element type. Shape mismatch
is rejected before launch. The other zip operand is not consumed
as output storage. There is only one actual native invocation and
no intermediate host NDArray or interpreter execution.

Tests cover exact checked source direct nesting and linear let
chains of two and three callbacks, rank 1–3 and zero extents, mixed
zip element types, distinct lexical binders, capture order,
Int-to-Bool-to-Int and fresh Bool outputs, signed Int wrap before a
subsequent predicate, Float precision loss at 2^24, and branch/scalar
let callbacks. The source oracle counts actual CPU engine calls,
and native raw tests check exact identity, managed version, fresh
owner, unchanged input where appropriate, and intermediate widths.
Further work: general normalization of function bindings and
selected helper calls, typed multi-stage/branch scheduling, computed
scalar operands, filter/reduce composition, broader runtime,
synthesis, GPU and public product parity.

Final validation: **66,756 independent requests, zero mismatches**
(66,735 previous corpus plus 21 checked-source fused CPU cases),
242 Rust tests with LLVM required, 43 focused original CPU tests
(six warnings), and 159 PATH-absent checked NDArray machine
comparisons plus independent raw reference witnesses. Installed
CLI 44 exact source comparisons and 44 native-only successes,
one contract and three each unsupported/resource/library controls.
All-target/all-feature build, fmt, Clippy -D warnings, three
generator checks and precommit pass. LLVM 19.1.7 vs source 22.1.0.
Prior exact Rust and Docs CI passed; existing Python dependency
failures remain separate.

### Checkpoint 52: typed straight-line host schedules

The public entry table retains original names, arities and signatures.
A supported multi-stage collective entry instead expands into private
typed stage definitions, with a value-slot schedule recording the
input slots and exact result slot. Machine entries are explicitly
excluded from ordinary selected helper name lookup; only the public
target can dispatch its schedule. Each step invokes the actual LLVM
engine and uses the existing checked staging and destination-owner
or filter-compaction boundary. No Rust expression interpreter is used
for the stages.

The bounded scheduler accepts one dependency chain among map, zipWith,
inclusive/exclusive scan, axis reduction and filter, with linear let
bindings or nesting and inline callbacks. Concrete intermediate
element and rank come from exact linked type applications (map
[input, output, rank], zipWith [left, right, output, rank], other
collectives [element, rank]); filter explicitly produces rank one.
Each stage has actual runtime free variables in lexical traversal
order. Computed scalar seed and axis expressions with scalar captures
are independently compiled stages, not host arithmetic. Each step
publishes the actual owning result before scheduling the next; downstream
validation failure does not roll back a successful upstream operation.

This slice deliberately refuses independent linear array binding
chains whose order can change during source normalization, and inline
map fusion internal to otherwise non-fused pipelines, which would
otherwise produce the wrong launch count. The direct fused path is
unchanged. General selected helper/function binding inlining, branches,
scalar-result reduction composition and Unit/discard remain future
work. Resource bounds limit private stages, expression traversal and
total machine entries. No GPU or full product parity claim.

Characterization includes actual CPU execution of two, three and four
stages, ranks 1–3, zero extents, filter packing and rank change, mixed
Int/Bool zip, intermediate type change and Float rounding across real
launches, scalar capture and computed seed/axis. Raw owner, managed
version, call count and failure ordering witnesses use both real
reference and native engines; native private launch indices cannot be
invoked as public targets.

Final validation: **66,791 independent requests, zero mismatches**
(66,756 previous corpus plus 35 checked-source multi-stage CPU
cases), 245 Rust tests with LLVM required, 43 focused original CPU
tests (six warnings), and 194 PATH-absent checked NDArray machine
comparisons plus independent raw reference witnesses. Installed
CLI 46 exact source comparisons and 46 native-only successes,
one contract and three each unsupported/resource/library controls.
All-target/all-feature build, fmt, Clippy -D warnings, three
generator checks and precommit pass. LLVM 19.1.7 vs source 22.1.0.
Prior exact Rust and Docs CI passed; Python application failures
remain separately documented in PORTING.md, including the isolated
synthesis budget-exhaustion control which passed locally.

### Checkpoint 55: selected collective helper normalization

Source planner normalization substitutes a fully applied selected function's
body before scheduling if the callee contains a collective outside callback
lambdas. This is not the ordinary machine call ABI. For the concrete
array-result subset, match the exact linked target, check argument
representations, require single runtime use per owned array formal and
permit only variable/literal scalar actuals. Preserve checked concrete type
applications; drop eliminated refinement wrappers; reject raw binder
collisions and bound traversal, expansion and stage counts. A recursive
collective pipeline is not accepted. The existing normalized array tree
then schedules real LLVM stages with source fusion, branch selection and
owner/version semantics, including a one-stage helper plan.

The additional 34 checked source examples distinguish inlined helper
invocation from separate nested launches, including ranks 1–3 and empty
extents, fused nested helper maps, conditional helper arms, scan and
filter composition. Raw actual source and native execution witnesses
compare the owner, managed storage publication/version and machine-call
count (one-stage helper and selected-arm fused map→scan). Negative raw
native controls reject a wrong exact identity, partial application and
recursive collective expansion. Local function-valued bindings, computed
scalar arguments, multiple syntactic occurrences of an owned array
formal, shared scalar lets, scalar-result reduction/Unit, GPU,
synthesis and public CLI/LSP equivalence remain distinct unfinished slices.

Final validation: **66,881 independent requests, zero mismatches**,
284 PATH-absent actual checked NDArray CPU comparisons including 34 new
helper cases, 251 Rust tests with LLVM required, 43 focused original CPU
tests, 51 exact installed CLI source comparisons and 51 native-only
successes (plus one contract and three each unsupported/resource/library
guards). All-target/all-feature build, fmt, Clippy, generator checks and
precommit pass. Prior exact Rust/Docs CI passed; Python baseline
dependency failures remain documented in PORTING.md.

### Checkpoint 56: computed scalar helper actuals

In the source array planner a scalar actual passed into an inlined
collective helper is an expression substituted into the callee body,
not an ordinary machine parameter. A bounded type walk allows exact pure
scalar primitives and conditional expressions over caller variables and
literals; unmatched builtin identity, mismatched type, arrays and
uncharacterized calls are rejected. Preserve the expression at its use
sites. A computed Int actual inside a callback can remain widened
through arithmetic before the callback result boundary. A scalar
conditional still narrows its own PHI result; a seed or axis actual
in operand position is a separately compiled native scalar stage.
No premature launch, artificial ABI narrowing or hidden AST evaluation.

27 checked source/native programs compare actual machine results and
call counts, including wide/repeated/unused actuals, Float rounding,
Boolean conditions, empty extents, nested helper fusion and computed
scan seeds. Separate actual source and native raw witnesses verify
owner/version and machine-call counts for both callback and independent
seed; a computed invalid axis launches only its scalar argument stage
and leaves the original owner untouched, while a valid axis allocates
a fresh destination. Negative raw type/primitive-identity controls reject
unsupported substitutions. Local function binding, arbitrary scalar
call actuals, shared scalar lets and scalar-result/Unit composition
remain distinct unfinished work.

Final validation: **66,908 independent requests, zero mismatches**,
311 PATH-absent actual checked NDArray CPU comparisons including 27 new
computed helper cases, 253 Rust tests with LLVM required, 43 focused
original CPU tests, and 52 exact installed CLI source comparisons and
52 native-only successes (plus one contract and three each unsupported/
resource/library guards). All-target/all-feature build, fmt, Clippy,
generator checks and precommit pass. The full aggregate was restarted
from the beginning after a session interruption; partial run was not
counted. Prior exact Rust/Docs CI passed; Python baseline dependency
failures remain documented in PORTING.md.

### Checkpoint 57: typed local collective functions

Checked typed local Rec function-valued bindings lower to scoped
LLVMFunction values in the source planner. For concrete array-result
functions with supported collective body, preserve exact local
definition scopes and fully applied calls, capturing only caller
scalar variables. The source eliminates function-value bindings even
when unused. Native substitution precedes the existing real machine
stage/fusion logic, including computed scalar actuals. No added machine
closure ABI. Reject unsupported ownership captures, local function
capture/escape, mutual/erased definitions and recursive expansion.
Match the source callee-stack rule for an inlined actual (direct
same-helper nesting rejected versus a previously normalized linear let
accepted); test both observed source cases.

32 checked source examples distinguish scalar capture, typed local
formals, zero extents, fused/unused/repeated local functions, branch
selection, same-spelling lexical shadowing and multi-stage/independent
array composition by actual calls and result. Raw reference/native
witnesses check ownership, managed publication/version and one fused
launch. Raw controls reject unsupported wrong exact identity,
owned capture, escaping or recursive local functions. An untyped
local abstraction is not claimed to compile (source checked probe
assertion); direct typed anonymous callee and shared scalar lets still
require distinct parity evidence, followed by scalar-result scheduling,
other providers and public product coverage.

Final validation: **66,940 independent requests, zero mismatches**,
343 PATH-absent actual checked NDArray CPU comparisons including 32 new
local-function programs, 254 Rust tests with LLVM required, 43 focused
original CPU tests, and 53 exact installed CLI source comparisons and
53 native-only successes (plus one contract and three each unsupported/
resource/library guards). All-target/all-feature build, fmt, Clippy,
generator checks and precommit pass. The standalone NDArray smoke's
initial all-at-once transport was interrupted by its 600-second
deadline; the complete smoke passed using the same 64-request/180-second
transport batching as the aggregate harness, with unchanged per-program
limits and the independent source oracle. Prior exact Rust individual
tests/smoke/install and Docs CI passed; aggregate CI was pending at
last check. Python baseline dependency failures remain documented in
PORTING.md.

### Checkpoint 58: shared scalar lets before collective stages

Source scalar lets survive array normalization and lower their RHS
exactly once before substituting the returned stage value into the
body. Native normalized scalar bindings retain lexical scope and
concrete scalar type, including typed scalar Rec, and local functions
may capture active caller scalar lets. A computed RHS is a real scalar
machine stage with its declared return width, not an inlined callback
expression; literal/variable aliases use zero extra launches.
Unused computed RHS still launches. Retain evaluation order before
branches and inside selected arms, and do not fuse through a retained
scalar-let barrier that the source planner does not eliminate.

43 additional checked machine comparisons distinguish widened
arithmetic narrowed at shared return, shared scan/map capture,
literal/alias versus unused computed RHS, shadowed locals, branch-local
and outer binding, local-function capture/body, inner array dependency
and Float, ranks 1–3 and zero extents. Independent actual raw source
and native witnesses compare launch/owner/version, identity arm without
launch, and invalid axis after scalar and successful upstream map
publication. Wrong declared scalar type rejected. No claim for
arbitrary scalar calls/array-dependent RHS or local binders inside RHS,
direct typed anonymous functions or scalar-result reduction/Unit,
wider providers/GPU, synthesis, LSP/public CLI.

Validated: 66,983 aggregate differential requests, zero mismatches;
386 standalone checked NDArray machine cases, zero mismatches;
256 Rust tests with LLVM required; 54 installed CLI exact and 54
native-only cases, plus the same contract/guard checks.

### Checkpoint 59: terminal scalar reductions, Unit and discard

A native collective plan may now return a concrete scalar or Unit.
For composed reduction, lower the input array dependency first, then
the typed seed, then the actual existing machine reduction loop with
one borrowed descriptor. The source direct reduction entry ABI is
unchanged. Retain a shared array binding only for the characterized
straight-line pattern of one or more exact reduction borrows followed
by one discard; evaluate that owned input once. Discard is a real
machine stage with canonical private Unit result (zero byte), no
interpreter disposal or fabricated launch. A terminal host literal
uses its original value, with no machine return-width boundary or
extra launch. Scalar/Unit branch results preserve selected-arm order.
Use-after-discard, duplicated owned array uses, callback/branch
capture of retained shared array, and mismatched raw literal types
remain rejected in the scheduler. No general new higher-order or
arbitrary collective-in-scalar-expression lowering.

56 additional actual checked-source machine cases cover ranks 1–3,
zero extents, nested map/filter/scan reductions, borrowed reduction,
multiple borrows then discard, terminal Unit/Int/Float literals,
selected scalar/Unit branch arms, typed reduction binding, seed
narrowing and Float/Bool element reductions. Independent actual raw
source/native witnesses check owner/version, stage counts and invalid
axis after a successful upstream map publication.

Validated: 67,039 aggregate differential requests, zero mismatches;
442 standalone checked NDArray machine cases, zero mismatches;
259 Rust tests with LLVM required; 57 installed CLI exact and 57
native-only cases, plus the same contract/guard checks. Public Unit
parameter signatures remain rejected (independent source ctypes
argument binding fails).

## Joint SMT synthesis model characterization

The existing source shared solver uses one existential assignment for all
holes and universal clause variables. A model is search output, not proof.
Compare source construction of schemas and ordered clauses independently,
then invoke the actual source Z3 enumerator. Model choices can differ;
compare search cardinality, termination category, and verify every decoded
candidate with the independently translated source clauses. Require
extensional distinction between emitted model interpretations, not distinct
printed terms. Independently substitute the complete candidate into the
original checked program (remove only the exact synthetic main tail) and
run source and native refinement and ownership checks. Report construction
rejections, unsatisfiable, time/resource/unknown, decode failure and actual
candidate rejection separately. A verified type alone does not discharge
runtime-only property, example, require, CSV, bounded-CNF or fitness checks.
No public native synthesis cutover until these checks and backend search
orchestration are implemented and characterized.

### Independent decoded witness

A native model is accepted as logical evidence only after the actual decoded
Aeon syntax has been liquefied and its complete product of definitions applied
to every ordered shared clause. Each implication is independently negated
and checked for a counterexample in a fresh Z3 context, without the search
model, its assumptions, or an uninterpreted stand-in for a candidate. Use
exact hole/formal identities (including recorded abstraction binders),
typed Int/Bool/Real arguments and result, and simultaneous definitions.
Missing bodies, unresolved holes, malformed lambda wrappers, unbound
variables, bad arities/sorts, duplicate schemas, and unresolved calls are
not validity, including when a problem has no clauses. Free clause variables
represent universally quantified inputs through satisfiability of the
negation. Stop on the first invalid, unsupported, unknown, timed-out, or
resource-exhausted check and preserve its category; only prove all clauses
when every check is UNSAT. The checker has one explicit cumulative deadline
per witness rather than unbounded per-clause retries.

Compare against the actual source liquid conversion and independent Z3
negated-clause checks, including known-invalid candidates rather than only
those selected by a solver. A separate whole-program compiler check must
also pass. Neither is evidence of execution, `@require`, property sampling,
bounded-CNF validation, or fitness; keep these further acceptance stages
distinct before exposing a native synthesis result.

### Scalar candidate runtime specifications

Completion and execution are distinct. Construct one candidate program by
exact whole-hole substitution, preserving the original top-level bindings;
run both the independent decoded logical witness and ordinary compiler
checks first. A failed, inconclusive or malformed result must never reach
the evaluator. The current native satisfaction seam executes actual
generated scalar `@require` and `@example` helpers, not their symbolic
counterparts. Requirements run first, add no objective dimensions, and
must equal zero; only then collect numerical example helper results.
A finite nonzero actual result rejects, not a proof failure. Evaluator
error, unsupported operation, resource exhaustion and timeout are distinct
from an observed specification mismatch.

Match source prefix and suffix semantics: prebind the static prefix up
to the first hole-bearing definition; with any requirement, compute only
each helper's actual transitive candidate dependencies, preserve lexical
binding identities (including supported native scalar free reads), and
reuse one candidate-local environment and values. With no requirement,
walk the complete suffix once to collect examples. Duplicate goals are
deduplicated in metadata order. Unrelated failing objectives do not run
ahead of a failed requirement. Unknown native dependency syntax or
unimplemented mutual binding groups are explicit deferrals; do not
pretend a dependency was unnecessary. The runtime budget is enforced
while interpreting, separately from the solver and structural budgets.

Compare actual source bundled evaluation, generated helper scores,
underlying error categories, observed output and binding evaluation
counts. Include a candidate that proves an exact Real clause but
fails its actual IEEE Float example. Bounded-CNF checks remain before
execution and unported declarations block the runtime stage. CSV,
arbitrary fitness/optimization, sampled property and other unsupported
goals cannot be silently counted as accepted. This seam is not yet a full
backend candidate archive or public synthesis result.

### Bounded CNF and exact-fit CSV candidate contracts

The independent bounded-CNF structural contract is now part of the
candidate gate, after logical and ordinary whole-program reports and
before runtime. Normalize the actual completed Boolean definition with
the source's exact formal identities, annotations/type applications,
unrestricted aliases capturing their original lexical environment,
negative input literals, conjunction and disjunction. Do not distribute
arbitrary formulas, silently discard an unused initializer, or accept
helper calls, non-Bool literal values, unrestricted foreign variables,
conditionals, malformed applications or restricted bindings as CNF.
Canonical clause order is text, numeric binder ID, polarity; duplicate
literals/clauses and tautologies are removed, true has no clauses and
false exactly one empty clause. Even a conjunction containing false must
validate every initializer/operand before canonicalization. Inspect
every declared bound in the completed program, including surrounding
definitions. Resource exhaustion and invalid syntax are explicit,
not a valid structural certificate.

CSV satisfaction uses the actual generated numerical helper (sum of
squared numeric errors or mismatch count); compare source objective
vector conversion to finite Float, not a stand-in row predicate. A zero
score satisfies this **source score** contract, including its rounding
and underflow behaviour; it does not prove bit-identical individual
rows. A finite nonzero score is an observed mismatch, distinguished from
a runtime fault, overflowing conversion, nonfinite score, logical
failure, bounded-CNF failure, or timeout. Requirements are evaluated
first. Match the source's collection of all supported numerical helper
values before converting their objective scores, reusing one candidate
cache. Keep the actual Int or Float-bit helper values and report the
failed gate separately. Do not interpret structurally rejected candidates
as CSV counterexamples or solver unsatisfiability, or claim property,
arbitrary fitness/optimization, or public backend coverage yet.

### Deterministic sampled property corpus and actual runtime

Property satisfaction is still distinct from a symbolic proof. Select
properties on the original sketch, matching the source's text-based
metadata convention and exact referenced binder identities across the
definition graph. Only properties that reach a synthesis target are
relevant, including through helper definitions; deliberately unrelated
properties do not force a spurious unsupported result. Reject relevant
malformed/polymorphic or unimplemented argument domains rather than
pretending their samples were generated.

The initial supported generator is the source's minimal-context random
walk for unrefined Int, Bool, Float and String. Its ordered closed literal
productions, CPython integer-seeded MT19937 choice stream (including the
singleton hole draw), sample count/default, per-argument seed and cached
corpus are characterized against the **actual source TypeSampler**, not
arbitrary test values. Verify closed inputs through the ordinary compiler
and a real native input-evaluation check; a fixed corpus must never
depend on an unresolved target. Prepare the corpus before searching and
reuse it for every candidate. Refined scalar domains now use actual native existential literal
completion in the source's minimal generation context, with the
source's five-model bound and one random choice over a nonempty model
list (no random singleton-hole draw). The actual validation context
checks the entire literal against the specialised type and validates
its runtime execution. For dependent argument types substitute earlier
concrete terms left-to-right using exact binder identities, then reuse
one sampler and its stream for each argument position and exact
specialised scalar type. Retain the actual specialised case types as
evidence. The same fixed corpus is reused independently of candidate
search. Nonunique Z3 model choices can diverge from independently
chosen source values: exact comparison is required for ordinary and
single-witness cases; for explicitly nonunique cases preserve and
report observed sequence differences, compare actual case counts and
specialised types, independently check each native input with the
source checker/runtime validator and compare source fitness on that
exact corpus. This is not exact corpus identity or statistical parity.
When a refined domain has no decoded literal model, try the actual
ordered backward scalar literal grammar and its source necessary
conditions. The random walk's deferred mode still rejects conflicts
from exact integer equalities under conjunction; never flatten a
disjunction or a conditional guard. Build real typed partial state,
preserve exact sibling/child hole identities, zipper paths, shared
bindings and guarded deferred constraints, then check whole partial
QTT. Independent complete input type/runtime validation remains
mandatory; a closed grammar production is not an accepted sample.
A generation context lacking a reflected predicate can fall back to
closed scalar proposals, validated against the actual fuller context.
The fixed sampler may reuse only genuine zero/single-witness solver
exhaustion evidence (actual UNSAT, including after blocking the first
model), and reuse rejected literals only on an actual falsified
ordinary checker obligation for the exact type/context. Empty decoder
results, unknown, errors, resource limits or solver bounds are not
exhaustion proofs. Every rejection still consumes the original RNG
draw; nonunique solver model sequences still execute per proposal.
A non-scalar domain or a scalar without closed terminal productions
remains an explicit preparation blocker until the remaining
nonterminal grammar, lexical-context expansion and ADT generation
are ported. Resource/timeout guards do not mean that an empty property
corpus passed.

After logical/type/structural and required runtime gates, run each
actual source-shaped property application on the completed program.
Prebind the original candidate's static prefix once per property and
execute the entire suffix for each fixed argument tuple, exactly as
source property fitness does. Only actual Bool True passes. False and
non-Boolean values fail; an actual execution exception counts toward
the source failure score but is retained as an error rather than an
observed false predicate. Resource/timeout/unsupported is not a
completed score. Compare actual case values, order, observed outcomes
and failure counts against source corpus generation and evaluation.
Scalar numerical rejection and property rejection retain independent
evidence; requirements short-circuit before property execution. Do not
interpret a passed sampled property as proof for unsampled inputs or
a complete native synthesis backend result.

### Native indexed grammar components and typed production families

General search and authored constructor tactics share the actual
monomorphization implementation, but they must retain their distinct
selection policies. For ordinary search, use source lexical nearest
declaration order (including runtime shadowed by logical declarations),
expression domain, exact self/recursion/explicit unavailable name policy,
source excluded names and typeclass dictionary exclusion. Specialize
numerical, equality and set operators to the source allowed sorts; retain
exact datatype argument and retained abstract-relation specialization,
including nullary polymorphic values. Cache ordered functions and
closeable values by live weak context, canonical instantiated goal,
domain and skip policy (and fixed constructor registry), never a
transient unrelated lexical scope. Preserve actual bucket query order:
primary return/first-argument/value base followed by other-base bucket,
or all entries in source order for a non-base query.

The actual backward application production freshens each dependent
argument into a typed worklist child, substitutes exact child identities
into the remaining signature, and propagates the actual result contract
and symbolic expression equality to every child. Forward close uses the
actual value type; forward application selects an actual in-scope
argument, checks source base/shape or actual eager subtype feasibility,
then substitutes the given argument before building any remaining
children. All per-production necessary checks remain distinct from
whole-program proof. Constructor classification strips actual term
applications, annotations and instantiations and consults the registered
source constructor names. A source-compiled constructor worklist site
must use actual linked compilation and ordinary hole judgments, not
fabricated declarations. Compare both actual source ordered library
and source constructor expansions, including typed paths and guarded
obligations; closure of a production is not an accepted synthesis
candidate. This is the component/production seam, not yet full seeded
lazy walk scheduling, context-changing lambda expansion, linked QTT
callback, ADT input validation, candidate archive or public synthesis.

### Native demand-driven typed random walk

The source lazy TDSyn route uses the actual CPython integer-seeded MT19937
stream for both the 53-bit `random()` probability and `randbelow`/Fisher–
Yates shuffle. Consume exactly the source random operations: try joint
leaf completions first, choose a hole only when no completion exists,
then draw the constructor-priority probability. Shuffle the two
constructor generator descriptions, and shuffle each full indexed
bucket before filtering nonconstructors. Do not construct, allocate or
check unconsumed siblings. On the general route open an abstraction
first, retain its fresh lexical child scope (including the source
binder-level printed-name collision rule), and otherwise shuffle
literal, close, application and branch families before constructing
individual productions. The actual unrefined ordinary conditional opens
three typed holes and guards both arms. Forward search is separate and
shuffles the actual concrete variables and then their accepting bucket;
it may close a goal at the depth bound with a supplied argument.
Depth increments only for a production that adds children and the
source lazy walk tries at most twice its depth budget.

For leaf completion, every pending hole must be a scalar term-domain
hole; jointly solve actual ordered previous bindings, dependent
constraints and guards. Replace exact hole identities, then filter
completed whole-partial terms through root QTT before a single choice
from the actual model list. The query uses the first pending hole's
lexical context; root ownership checks use the original root context,
not a recently opened argument scope. Preserve contexts of siblings
and propagate only the selected production's scope to its children.
The walker preserves RNG and cache across fresh attempts, including
genuine failed walks. Compare each actual selected partial (including
path, guards, constraints and exact lexical binder identities), final
proposal or stuck status, and a non-consuming witness of the following
random value. For source-compiled sites, the context and goal come from
actual linking and ordinary hole judgments. A complete walk is a
proposal only, not a fully validated synthesized program or input.

Explicit gates remain for potential recursive-fold production and
refined branch guard abduction: do not skip them to claim a complete
random search. Unknown/unsupported solver encodings retain source
fallback behavior; elapsed budget and native resource limits are
reported separately, not as successful completion. The focal
single-step trace is not a resumable state after a scope-changing
production; the full walk owns those scopes. Linked surrounding-sketch
QTT callback, property-input lexical filtering/runtime validation,
retry/fallback policy, remaining synthesis scheduling and full
backend/CLI integration are still separate tasks.

### Native recursive context, fold production and branch-first IFAB

The TDSyn synthesis context must be prepared from the actual checked
recursive declaration, not just the printed name of an in-scope
function. With a real `decreasing_by` metric, align the declaration's
type/refinement and value formals with the actual body. Freshen callee
formals and substitute dependent argument and result contracts; attach
the lexicographic less-than and all nonnegative callee conditions at
the last admissible scalar/datatype formal when all metric variables
are in scope. Retain the distinct caller metric identities. Replace
exact lexical bindings (including mutual siblings) in place, preserving
trusted context and order; incompatible/missing sibling metrics yield
Top. Ordinary TDSyn preparation does not open unmeasured recursion;
explicit source recursive-context fallback erases final return contracts.
Do not infer a metric by name. This is a new synthesis hypothesis and
does not discharge ordinary termination obligations.

Generate actual recursive folds before the randomized ordinary
backward families: use registered constructor and decreasing
non-eliminator entries from the source-ordered indexed library, reverse
the first datatype argument's matching variables, avoid reusing a
datatype variable already supplied, and preserve scalar argument
reuse and exact dependent substitutions. Bound the source call list at
four and fold list at eight accepted closed productions. Consume one
recursive constructor slot and fill other slots from actual lexical
variables. Evaluate source feasibility before yielding the ordered
folds; whole-partial QTT still filters each consumed candidate. A fold
does not make the entire program valid.

The native finite Synquid vocabulary retains all actual source
harvested typed qualifier atoms and nested Boolean templates,
substituting out-of-scope placeholders according to their exact sorts
and visible grammar binders. Condition vocabulary excludes atoms
mentioning registered datatype values. Ordered relational guard
descriptions include in-scope direct operands, and template
instantiation over visible Int variables and 0/1; ordinary pair,
triple and quadruple conjunction fallback retains source caps and
order. A logical condition is not an executable guard unless
realization actually succeeds; measure/addition fallback only compiles
the already-inferred condition using its actual in-scope signature.

The native weakest-assignment/MUSFIX solver is distinct from ordinary
verification Horn solving. Start all unknowns at true (or supplied
seed valuations), apply actual Horn substitutions, require each
predicate's creation-scope nonemptiness, and on a violated clause
freeze its head and only strengthen negative occurrences. Use actual
tracked Z3 selector assumptions, unsat cores, MARCO subset/superset
blocking and premise consistency so contradiction between individually
nonempty predicates cannot prove an arbitrary head. Enumerate
syntactically minimal sufficient sets and discard stronger valuations
only by actual semantic implication in each predicate's creation
scope. Preserve incomparable alternatives and exact status;
partial enumeration is unknown, not exhaustion or a usable guard.
Source set-valued results are compared without arbitrary solver
discovery order; generated executable guard/branch order is compared.
Native concrete validity caching is exact structural and local to the
solve; source alpha-key/session-wide incremental cache and shared
translation performance are not claimed. Nominal carriers are shared
within each actual counterexample formula transaction; distinct solver
transactions cannot alias duplicate datatype sort declarations.

For branch-first IFAB, choose actual feasible closed source then-arms
(close, literal and forward application), build the branch-local finite
predicate and nonempty witness, construct actual native core typing
VCs under that assumption and use the actual weakest solver, not a
guessed guard. Minimize conditions semantically, retain realizable
guards, and explicitly report unsupported logical-only realizations.
TDSyn's actual eight-arm/one-second subdeadline and source ordinary
three-hole fallback apply only after real branch inference is
inconclusive. Inferred branch returns a real else hole under the
negated guard; QTT rejection of an inferred production is not a reason
to fabricate a different branch. Bounded timeout/resource outcomes
are distinct from successful proposals. Context-changing native lazy
walk now consumes actual folds and abduction; whole-program
verification and linked sketch QTT still separate, and complete
eager/native backend scheduling/PBT input validation remain unported.

### Ordered eager walk and default random ADT property input contract

Eager expansion is the actual ordered list of source backward then forward
productions, each after path replacement, dependent obligation propagation,
depth and root-partial ownership filtering. The refined backward list
computes its ordered applications before other families, and the first
eligible scrutinee elimination fills the first argument with the first
matching concrete variable while preserving the original remaining child
constraints. The ordinary conditional is generated only when no branch
is inferred. No random draw is consumed by enumerating the list. Eager
random sampling first tries actual simultaneous scalar leaf completion,
chooses one focal hole, disables expensive eager pruning but retains
necessary equality consistency, optionally restricts to fewer remaining
holes, and makes exactly one seeded choice. Unchosen alternatives' lexical
children are not leaked into the selected partial. Initial leading
function abstractions are opened at depth zero with dependent substitution;
root ownership is still checked using the original root context and type.
Compare ordered alternatives, actual partials, selected terms and
continuation of the CPython RNG stream, including stuck and depth-bound
controls. Timing and actual abduction subdeadline remain source-shaped;
inconclusive inference is not a successful inferred guard.

The default PBT random backend samples non-scalar ADT inputs from the
actual program's available declarations, removing only the forward closure
of unfinished executable declarations and excluding logical-only
definitions from the executable grammar. Source context trusted names,
constructor/measure registry and exact binder identity are retained.
64 lazy and 64 terminal-preferring eager attempts use one initialized
partial and seeded stream per specialised argument type. No incomplete
term, failed whole-type check or failed dependency-sliced input evaluation
enters the corpus. Runtime input validation reconstructs actual Let/Rec
nodes and mutual metadata in original order; unrelated open or throwing
definitions cannot contaminate the input validation. Runtime timeout and
resource failures do not count as success. Exact deterministic cases
are compared directly; independently generated nonunique model streams
remain separate evidence and every native value is checked against the
source type and source runtime, using that very corpus for linked property
execution when joint candidate construction is supported. A standalone
fixed property-plan request does not assert joint SMT backend support;
a source-invalid empty domain reports exhaustion, not a passing empty
corpus. The scalar-only optimization remains restricted to literal
inputs. Other PBT backend streams/rotation, whole surrounding-sketch QTT
callback and full BFS/optimization/public backend scheduling remain
separate unported stages.

### Native resumable candidate streams and linked ownership

The ordinary enumerative backend and random backend consume the same
source-shaped scoped grammar as the earlier single-walk seam, but are
different streams. A scoped partial retains exact binder identity and
each child's lexical context. Forking a FIFO branch snapshots the scopes;
an abstraction's child receives its opened context, not a sibling's.
Ordinary FIFO enumerates the first hole, calls the actual joint leaf
solver before expansion, resumes that same partial after yielding its
models, and appends complete expansions before incomplete expansions.
Only incomplete expansions count toward the expansion limit; the
worklist limit applies after append. The source consumer's budget is
checked before popping, including the zero-budget first-candidate rule.
A separate native resource/deadline guard reports timeout, not a
successful empty result. Deduplication uses source term comparison
rather than structural Rust equality, retaining literal float bit
identity and ignoring term locations/annotation types where the source
does. This covers well-formed grammar terms; equality/hash anomalies
in arbitrary malformed core type arities are not an unrestricted
Python set implementation. Random streams reuse the initialized state
and PRNG, consume failed attempts, and do not deduplicate.

A supplied enclosing-sketch validator **replaces**, rather than
supplements, root-fragment annotation checking, matching
`PartialAST.qtt_feasible`. It substitutes all exact site occurrences
in the real linked core program and runs native ownership checking in
the original root typing context. This includes already-used linear
values, erased use, and linked implementation ownership facts. The
callback is used on the initial partial, accepted productions, literal
completions and completed walks; infeasible partials cannot enter the
stream. Linked random products share a single seeded RNG and restore
every site's original sketch after a failed sibling. Subsequent-site
callbacks see earlier completed choices and later original partials.
A proposal is not final type/specification/fitness validation. The
typeclass component-expansion boundary, public backend driver, complete
optimization and TDSyn's different input/constructor-lane schedulers
remain to be migrated.

The property preparation seam accepts `random_search` and
`enumerative` input backends. The latter uses a persistent bounded FIFO
per exact specialised argument type (4096 incomplete expansions and
4096 queued partials); the source trial index selects the backend,
even when dependent specialization introduces a fresh sampler. The
default random initial state/RNG is not reset when a different backend
is selected. Scalar generation uses the source's minimal context;
ADT generation excludes unavailable executable declarations but keeps
logical facts. The common whole-type and dependency-sliced executable
input gates remain necessary; a bounded exhausted enumeration is an
explicit unavailable input search, never an accepted empty corpus.
The earlier literal-only corpus acceleration is restricted to the
default random backend. TDSyn and single-action PBT streams are not
silently substituted for enumeration.

Exact deterministic stream comparisons include source FIFO counts,
independent seeded random draws, bounds, lexical abstractions and
linked linear/erased/repeated-site cases. Two refined-condition stream
cases intentionally have nonunique inactive-branch SMT models. Source
and native independently enumerate those models, which may change the
number of distinct yielded terms due to source deduplication. Retain
that difference explicitly; require identical expansion, leaf-query,
and returned-model-row counts, the same uniquely constrained initial
result, distinct bounded proposals, no residual holes, and source
typechecking and actual runtime result on every term of both streams.
This is not exact ordered model-stream equivalence, nor an assertion
that arbitrary synthesized programs satisfy a runtime contract.

### TDSyn input backend streams (checkpoint 76)

The source input-only `TDSynSynthesizer.iter_input_candidates` is a
distinct continuation protocol, not an alias for ordinary FIFO search or
`TDSynSynthesizer.synthesize`. It peels leading function binders at depth
zero in the same source scope and checks feasibility of the initial
partial. Its default eager expansion with `_iteration == 0` and no
recursive guidance preserves the source's backward-then-forward candidate
order; backward mode omits the forward actions. If the root expansion
includes a recursor whose first applied argument is a variable appearing
free in the original goal contract, it orders the five source lanes
(bound eliminators, completed constructor folds, complete values,
ordinary incomplete productions, nested eliminators). Use exact variable
identity, the actual replacement at the zipper path, and the constructor
registry rather than inferring this ordering from display text.

In bounded TDSyn BFS, **every** pop consumes an expansion slot, including
a closed initial partial. Emit each complete term or joint scalar model
of that pop once using source term equality, then expand the original
incomplete pop even when it yielded models. Produce the eager expansion
list before consuming its first child; inspect each child immediately.
Emit complete children or child SMT completions directly, and enqueue
only incomplete children with no completions. Check the worklist bound
after each append, not after a whole batch. Generator pulls preserve
the pending sibling position and model rows. Zero expansions emits
nothing; normal count exhaustion differs from a native hard timeout.

Random TDSyn input search resets the initialized partial's depth to zero
each attempt, calls joint literal completion before choosing a hole,
uniformly chooses one eager expansion without terminal preference,
and performs at most twice the configured depth steps. It returns an
observable failed attempt (`None`) when no complete feasible candidate
was found, rather than hiding that attempt or terminating the stream.
The exact seeded RNG continues across both successes and failures.
Initial, expanded, and SMT-completed sketches use the same whole-root
or supplied linked-sketch ownership gate. Every proposed input still
needs the common source-shaped independent whole-type validation and
runtime dependency-slice check.

The linked property-plan seam now accepts `tdsyn`,
`tdsyn_enumerative`, `tdsyn_backward`, and `tdsyn_random` in addition
to `random_search` and ordinary `enumerative`. The two equivalent
source BFS names have separate configured streams when rotated;
stream keys include argument position, exact specialised type and
backend name. Source random TDSyn failed attempts count against the
same PBT attempt bounds. Backend-specific count exhaustion is an
unavailable input search, never an accepted empty property corpus.
Actual source candidate stream sequences, failed attempts, stopped
states and RNG witness are compared directly; actual source property
plans compare the full accepted deterministic input corpora and types.
This does not extend the earlier nonunique model-choice comparison to
these new deterministic cases. Named individual one-step PBT actions,
lazy TDSyn input configuration outside the PBT modes, full synthesis
fair constructor lanes/recursive guidance across iterations, and
optimization and product CLI/LSP integration remain separate stages.

### Named one-action input continuations and public one-step selection

The source PBT `input_candidates` named-action path is separate from
the general TDSyn input backend. Generate the action's actual ordered
candidate list once (not a filtered combined backward search). A
`backward_abs` root is a raw goal hole; the other actions preopen leading
abstractions, as the source does. The individual backward literals,
variable closes, applications and ordinary conditional preserve their
own production families; `backward_if` does not run conditional
abduction. `forward_close` and `backward_close` are equivalent
productions but distinct persistent input backend names. Generic
`backward` is exposed in the public one-step action list, not the
source PBT input-synthesizer list.

The forward let actions introduce a typed `Rec` with the source
default unrestricted multiplicity and no recursion metric or mutual
companions. `forward_let_app` wraps the actual ordered forward
applications and ascribes the original goal type, not an open return
type. `forward_let_if` binds an ordinary three-hole conditional.
`forward_let_abs` creates the source ordered Int/Bool/Float abstraction
values; `forward_let_tabs` introduces a fresh base-kind type binder.
Both preserve separate lexical contexts for the value's hole and the
renewed goal: the goal sees the let binder but not the value's formal.
`forward_let_tapp` scans available polymorphic declarations in source
order, applies the source identifier or infix-section condition, and
instantiates that specific declaration using the source concrete type
universe, numeric/equality/set restrictions and retained predicates.
The printable-identifier judgment uses Python 3.12 Unicode 15.0's
generated exact start/continue ranges. It does not accept unprintable
operators, approximate all non-ASCII names, or materialize unrelated
library members before instantiating the selected declaration. The
renewed goal copies the original constraints. All productions use
the actual source-shaped zipper/obligation/guard expansion and
fresh collision-safe grammar binding.

PBT consumes each eager initial production's continuation before
expanding the next one. Its initial named production has depth one
if it has subgoals, zero otherwise, irrespective of the subsequent
input depth bound. Each sibling gets its own TDSyn BFS worklist,
source comparison set, pop allowance and worklist bound; it may
produce the same candidate as another sibling. There is one native
hard deadline for the whole stream. The source trial rotation,
per-specialised-type stream identity, bounded attempts, independent
type check and dependency-sliced executable input gate are unchanged.
Some named actions have no viable initial production in the minimal
scalar context or exhaust after validation: this is an explicit
failure to produce a corpus, not a reason to run another backend
or insert literals. Eleven named input modes are added to the six
previous modes.

The public demonstrative one-step consumer does **not** enter this
continuation. Apply the same named action once, scan the actual
ordered productions, whole-root/linked ownership gate each,
return the first complete term accepted by the supplied validator,
or retain the first feasible partial if no complete term validates.
Rename all remaining explicit holes to `<function>_goal_<index>`
with source traversal order and identity zero; do not solve those
newly named holes. Return no candidate if neither outcome is
available. Validation rejection is distinct from a native
resource/time failure. The linked single ordinary site seam uses
the actual compiled and linked program's exact site, root ownership,
bounded-CNF and whole-program checker; it deliberately does not
claim the full product's typeclass-component expansion, constructor
sharing, fitness or CLI scheduling. Actual source public one-step
results and source PBT continuations are compared separately, with
a separate actual linked-source validator corpus.

### Completed synthesis assessments, static size and full search policy

Source constructor sharing preserves registered pure constructor data
trees only. Recognize actual registered head through application,
type/refinement application and annotation wrappers. Traverse the
application spine in argument order; before a nested constructor,
bind an already applied non-atomic curried head, then bind the nested
constructor in its source evaluation order. Insert unrestricted
fresh `_data` lets in reverse binding order. Return the original
immutable node when no bindings were needed. The source validation
copy recursively shares values within their enclosing branch,
abstraction and binding; it does not move evaluation across branches
or replace the returned/runtime candidate merely to accelerate a
proof. For TDSyn complete assessment, root constructor sharing is
instead the source's actual offered candidate and its surrounding
ownership gate is rechecked. Unsupported/resource-limited traversal
is not a successful rewrite.

The problem-local complete assessment cache uses the represented
source typed key, not legacy source term equality. Preserve all
semantic typed fields, including exact name identities, annotation
types, bit-exact floating literals, bool/int distinction, refinement
and type arguments, multiplicity, recursion metadata and complete
constructor arities. Omit only locations. Bounded key construction
can bypass caching; it does not reject the candidate. The cache
snapshots immutable keys before constructor sharing, maintains the
source LRU order, refreshes duplicates, caches definitive ownership
failure/type rejection and scored assessments, but retries
inconclusive query/evaluation and ordinary callback failures. A
no-objective accepted result returns before remembering its key;
a hard watchdog/resource failure remains explicit. This is not a
claim that the source session-wide TypecheckingCache is fully
migrated; that additional cache separates generation, timeout, context
and unprepared complete program.

The shared Pareto archive implements strict dominance for mixed
minimize/maximize components, dimension mismatch, nonfinite score
rejection, first representative of an equal score, ordered removal
and append. A fresh seeded CPython RNG chooses a surviving archive
member. The ordinary candidate driver checks the budget after an
assessment (one pull even at zero budget), returns the first valid
candidate if no objective components and otherwise preserves the
ordered evaluated front. Full TDSyn uses its different complete
assessment cache and wall-budget outer loop; zero source budget
does not start a search. Expression size counts each expression
occurrence, including type/refinement application and annotation
wrappers, but not types, decreasing measures or mutual companion
metadata. An unresolved explicit hole cannot be scored. The
original per-definition hole paths locate only actual replacements
in the completed program, not fixed surrounding syntax or other
definitions. No user-code execution is needed for size fitness.

Full TDSyn eager enumeration now uses the source alternating ordinary
FIFO/deepest-constructor heap with shared ticket identity and visited
set. Increment the iteration before each pass; preserve the five
source guidance lanes and shuffle only the specified lanes.
Select arrow holes first among structural holes, otherwise the last
structural one, or first scalar if all scalar. Check actual complete
and SMT-completed proposals directly via the complete assessment
cache and continue incomplete branches even after a model was
produced. Root refined bound eliminators suspend their siblings;
recursive guidance also suspends a deeper incomplete sibling after
a completed case arm. Resume the suspended queue only when the
ordinary and constructor lanes are drained. Constructor path
eligibility keeps the inherited constructive flag. No source
candidate/depth cutoff is imposed; native ticket/work/deadline guards
are explicit resource/timeout outcomes.

Full random-mode search uses a distinct CPython local walk RNG,
not the eager iteration-order RNG. It restarts from the same
source initial sketch, preferentially selects structural holes,
tries all actual joint leaf models before deeper exploration,
and applies the source probabilistic restart rule. In eager mode
assess each actual ordered child, then favor constructor choices
with the source probability; in lazy mode consume a single demanded
production with the local RNG and stop a failed completed walk rather
than enumerate siblings there. Return the first validated no-goal
candidate or seeded archive member at the source wall-budget
boundary. Source and native hard deadlines remain distinct; no
source-timing equality or native-resource-success claim.

Full deterministic lazy enumeration uses the same fair scheduler,
but the queue retains a resumable cursor at the source generator
yield instead of a generated list of children. First demand opens
an abstraction exclusively, or generates the source eager recursive
fold slice, then requests literals, close values, applications, and
finally the refined branch inference/fallback. Forward is a separate
generator, consuming the concrete variable/function pairs in source
order. Later application siblings do not allocate holes, ask the
solver or perform branch inference until demanded. Cache and retain
the lexical context identity while a cursor is suspended. Before each
yield, apply actual local candidate constraints and whole-partial
ownership admission; propagate native resource/deadline guards rather
than claiming exhaustion. Ordinary source generator exceptions end
that direction, not the other direction. No constructor-first random
walk, expansion shuffle or local random draw occurs. Re-enqueue the
pending generator with its inherited constructive flag before any
child assessment or ticket insertion. Take exactly one yielded child
per ordinary turn; keep shared guided/ordinary ticket identity, and
do not eagerly suspend siblings of a bound eliminator in lazy mode.
Source-direct prefix comparisons include exact fresh allocation deltas
for unrefined literals/components/conditional/forward applications,
plus exact source terms, depth, hole count and unchanged RNG state.
Only the explicitly bounded diagnostic probe limits requested yields;
full source search uses its wall budget and separate hard guards.

The actual compiled linked single ordinary-site seam now assesses
supplied candidates and drives full eager/lazy enumeration and eager/lazy
random with whole surrounding ownership, bounded-CNF, validation
constructor sharing and native whole-program checking, plus actual
bundled runtime numeric/mandatory fitness and static size or no
declared goals. The problem-local evaluator prebinds the exact
original binding prefix before the target function once, before
candidate admission. A dynamic prefix containing earlier holes
instead evaluates from the completed program per invocation.
Size-only/no-goal preparation never evaluates even a failing
prefix. Retained prefix environment IDs and mutable list aliases are
shared across candidates, not cloned or rebuilt. Runtime's hard
binding budget remains cumulative and explicit; no claim of
equivalence of memory reclamation or wall time.

Mandatory requirements evaluate first in metadata order, comparing
the actual helper value to numeric zero (including false/float
signed zero), not coercing strings or vectors. A nonzero result
rejects the candidate and contributes no dimensions. With any
requirement, use the actual lexical dependency slice and share
computed helper values/failures across goals for the most recent
source-equal program, resetting the candidate cache for a different
program. Without requirements walk the entire suffix once before
converting scores, including potentially failing unrelated bindings.
Collect expression/example/CSV/constraint helper values by identity
in source order, then flatten together with size by metadata order.
Nonzero finite example/CSV/constraint scores remain objective values;
strict candidate satisfaction checks are a distinct existing gate.
Ordinary evaluation exceptions invalidate a candidate; hard native
unsupported, timeout or resource limits are not scored or cached as
ordinary rejection. The present seam does not claim mutual recursive
runtime dependency groups or arbitrary native host snippets.

Numeric vector conversion follows CPython 3.12 scalar/list/tuple
rules: exact dimension including singleton containers, finite
IEEE-754 scores, Python Bool/Int/Float and numeric strings (Unicode
15.0 decimal blocks, signs, exponents, whitespace and legal
underscore separators). ManagedArray is a list subclass; Aeon's
custom NDArray and read-only/borrowed views are not Python lists
or float-convertible objects. No implicit NumPy conversion.
Native list and numeric tuple displays execute actual supported AST
elements in order under the bounded scalar expression parser; both
lexical dependency inventory and evaluation use the same grammar.
String-tagged tuple displays (literal or computed) are explicitly
unavailable outside the registered constructor ABI; no general host
execution or constructor-forgery fallback.

Property fitness for one ordinary linked site uses the independently
prepared, fixed relevant corpora from the source-shaped property sampler.
Append one minimized count per corpus to synthesis-local goals in source
order, leaving global validation metadata unchanged. Irrelevant properties
do not block ordinary synthesis. Prepare each corpus once and prebuild its
call spines. Per candidate, mandatory goals run before numeric collection
and ordered scoring; each property obtains its own actual newly evaluated
prefix and executes the full suffix for each case. Non-True (including
ordinary case exceptions) counts as a finite failure, not a verifier
rejection. Prefix errors invalidate a candidate; hard native unsupported,
timeout or resource failures never become scores. The strict property
satisfaction gate still distinguishes ordinary case exceptions from
observed false outcomes.

Native single-site resource fitness uses the real process CPU clock
(Linux and macOS POSIX clock, Linux verified) around the actual suffix
thunk, not wall time or static counts. Energy chooses once per process:
readable Linux powercap intel-rapl:* energy_uj counters, or the source's
15-W CPU-time proxy (estimated joules, not measured energy). Powercap
reenumerates before each measurement, reads the same paths before and
after one actual thunk, sums per-counter nonnegative microjoule deltas
and clamps wrap/reset to zero, exactly as the source does. A later
counter read failure does not produce a score or execute the candidate
again; unsupported CPU clocks remain explicit (other target OSs are
not yet validated/ported). No RAPL access assumption, no elevation, no
per-process attribution of package energy. The single linked-site
scorer includes non-size goals of separate benchmark functions in
source metadata order with exact deduplication. Resource goals use the
full fresh suffix around actual measurement after mandatory and numeric
collection, in metadata order; numeric helper cache never substitutes
a saved value for this measurement. Real CPU/energy values are inherently
nondeterministic: compare exact other score bits, effect/binding order,
dimension and rejection class, and independently require finite
nonnegative actual measurements; do not claim ordered Pareto equivalence
on noisy timing. Controlled counter fixtures compare actual read/write/
read source behavior exactly, without changing or faking host counters.
The existing native search entry takes only a wall budget; full
deterministic-budget product mode (source rejects resource objectives),
typeclass component expansion, joint candidate products/backend
scheduling and product CLI/LSP/GPU/public integration remain separate stages.
Source direct complete-assessment protocols, actual repeated
runtime effects and numeric score vectors, real full source search
schedules and actual linked source validators are independently compared.

## Synthesis typeclass evidence (backend-independent preparation)

Compare the ordered finite source type universe exactly, including partial
applications, kind filtering, shape-erased refinements, exact scoped name
identities and function multiplicities. Compare the source matcher success
flag and the ordered, possibly partially populated substitution (including
failure), not merely whether a compatible unifier exists. For dictionary
resolution, compare the actual returned checked Core term or absence across
a sequence of goals within the same resolver, with exact type applications,
locations, binder IDs and fresh-counter increments. Exercise source local
given and projected superclass precedence, reverse lexical dictionary values
versus forward provider order, remaining kind arguments, constructor
exclusion, recursive requirements, shadowing, and repeated cache hits.
A head match alone is not evidence; refined dictionary goals must independently
pass core wellformedness, checking, and entailment. Expired deadlines return
absence as in the source; native resource/solver unknown or unsupported
results remain explicit failures, not missing instances or proof. Unstable
placeholder/object-address repr is not a claimed cache-equivalence seam.
This leaf comparison is not yet a comparison of alias generation/expansion
or a complete backend synthesis invocation.

## Synthesis typeclass method specialization and linked candidate expansion

Compare the exact ordered aliases and ordinary prepared lexical types with
source `prepare_typeclass_components`: the owner and excluded functions,
given-only evidence, early well-kinded constraint pruning, ordered
polymorphic instantiations and dictionary discharge, original-values-only
complete calls, and all intervening fresh allocations. Alias IDs and source
lexical/type IDs are exact, even in linked source traces; no renumbering of
method aliases is allowed. Compare sequential expansion through variables,
holes, applications and shadowed abstraction binders, and the final
Boolean-identity simplification (not an evaluator or inliner; leaves
refinement argument and nonidentity branches intact).

For the linked single-site backend, grammar states and raw cache/events/archive
retain their synthetic aliases, while the actual original program replacement,
QTT gate, complete validation, CNF, runtime and fitness computation, and
returned selected result use the expanded Core. The selected complete
result is revalidated and simplified. Charge method preparation elapsed
wall time against the search budget; unknown native proof/resource outcomes
are not successful evidence. Compare actual compiled generic Convert,
higher-kinded Pointed, numerical Squares and linear Combine sketches.
In particular a raw alias cannot conceal two applications of one linear
argument, nor can a size score count a surrogate variable instead of its
full expanded term. Preserve independent exact scores, ownership rejection,
deduplication and selection in the actual linked source/backend trace.
This is not yet a full product entrypoint comparison: source
fitness-helper shadowing/excluded-name scope preprocessing, joint per-hole
scope/expansion, external backend dispatch, output/PBE wrappers and
product deterministic-budget mode remain to be integrated.

## Source synthesis scope filtering and joint typeclass products

Compare the source fitness-helper name set and the exact ordered original and
derived typing entries (including all constructor metadata, reflection bodies,
refinement and type-variable categories), concrete binding order and value
lookups. Non-size objectives, examples and cluster names contribute by source
spelling; only present executable/value categories get sorted zero-ID Unit
shadows. Exclude the exact five source intrinsic spellings only from variable,
uninterpreted and reflected entries; the logical/type declarations and original
program remain untouched. Unchanged contexts retain their lexical cache
identity, and new scope entries retain the trusted-name set, not fresh IDs.
Native linked single-site grammar uses the prepared scope while the original
program is still the actual validator and fitness context.

For linked joint random proposals, prepare all hole component scopes in source
target order before backend recursion preparation, excluding all open owners
from method specialization and respecting each explicit owner/local evidence.
Use the same fresh allocator and one bounded preparation deadline. On every
partial-product and final QTT gate, expand each hole with its own definitions
and substitute sequentially into the original program in site order. A failed
walk restarts the entire product. Compare raw grammar products, expanded
proposal terms, exact lexical/alias IDs and attempts independently with actual
Python preparation and the actual joint random iterator. The exposed proposal
does not retain an internal alias. Compare two generic Convert holes with
distinct local dictionaries, two linear Combine holes, and a shared single
linear argument across two Consume holes (every product consumes it exactly
once after expansion). This is a whole-program ownership-feasible **proposal**,
not a complete joint typechecked solution, runtime fitness report, or product
budget parity; joint derived property-helper metadata and final joint
assessment/selection/return contracts remain separate work.

## Atomic fixed-product joint validation and assessment

For an ordered finite stream of raw joint products, use the source's actual
linked hole inventory, original whole program and original verifier context.
Prepare each site's own typeclass definitions after shadowing grammar helpers
from all metadata, including the derived joint property goals. Exclude every
open owner during component preparation. Gather distinct metadata goals in
insertion order (including each owner's size objective), followed by relevant
fixed property corpora once across all open targets. Anchor bundled scoring
at the first hole-bearing definition; never pre-evaluate a sibling hole.

Reject wrong arity, any remaining program hole, whole-program ownership
violations, bounded CNF violations and failed complete type checks. Apply
each site's own expansion and sequential substitution before the whole gate.
Prepare nested constructor expressions in a validation-only copy of each raw
element, then expand and substitute; runtime scoring and returned products use
the original terms. A 256-entry proof cache keys the entire expanded, unshared
typed program in the fixed verifier session/context/options, not raw product
equality, individual hole or an erased annotation. Inconclusive proof results
are not accepted or cached. Runtime mandatory requirements are checked even
when they are the only goals; an optimizing backend retains finite nonzero
CSV/example/property scores. Repeat full validation for guarded fitness and
the final whole selected product. Do not skip repeated raw products in the
driver. Native score memoization uses a bounded exact typed raw snapshot;
source pool equality/hash quirks and exact worker side-effect/timeout
scheduling remain separate, not claimed equivalent. Errors/resources are
explicit and no inconclusive result becomes a score or verified solution.

Compare actual source `_synthesize_joint` and `native_search.drive_candidates`
(with actual source EvaluationPool, property sampling, verifier, UI events and
typechecking cache) against the native linked fixed-product assessor. Compare
ordered raw products and score bits, every UI event and archive insertion,
selected per-hole expanded terms, ordered names/goals and proof cache counts.
The fixture replaces only the candidate-production iterator with finite
known products. Exercise invalid arity/open/ill-typed products, typeclass
evidence cross-use, duplicate/missing linear use across holes, nested shared
constructors scored unshared, typed annotation cache separation, bounded CNF,
separate size goals, coupled numerical goals, relational property failures,
CSV/examples, require-only and require-plus-optimization. No full joint
backend scheduling, external process/repeated runtime side effects, resource
objective bit equality, or public cutover is implied.

## Actual joint random backend driving atomic assessment

The linked random backend consumes the same prepared hole set and derived
joint metadata as the whole-program assessor, with the original context
and individual typeclass alias definitions preserved. Source
`RandomSearchSynthesizer.synthesize_joint` does **not** call TDSyn's recursive
guidance preparation; do not silently add it. Initial partials are created
for all sites before sampling; one seeded RNG spans every site and product.
Every attempted product starts from the original sibling sketches. A failed
site walk restarts the entire product. Expand each local alias in its own
scope before applying the existing QTT partial gate to the whole sketch.

Demand products one at a time: assessment of the current raw product,
including proof cache, guarded runtime requirements, scores and archive,
must precede generation of the next. Use one fresh allocator for both.
Retain raw trace and archive; return only a wholly revalidated, simplified
and locally expanded selected product. No objectives means first valid
product, including final validation; otherwise use the seeded source
Pareto choice. A pulled candidate is assessed even if the source wall
budget expires during generation. Charge typeclass preparation elapsed
time against the source search allowance; the iterator checks its own
deadline before starting each site walk. The driver checks its elapsed
budget after assessing each candidate, so a zero budget on the driver
is distinct from a zero-budget iterator that never yields. Separate
native generation/proof/fitness timeouts and explicit finite attempt/prefix
guards from source elapsed time. Report first-valid, budget, attempt or
prefix termination without claiming complete enumeration. Native hard
errors are not successful candidate assessments.

Compare actual compiled source `_synthesize_joint` calling the original
`RandomSearchSynthesizer.synthesize_joint`, real sampling and
`native_search.drive_candidates`, with only an observed site iterator
and finite `islice` of the real product stream for deterministic prefixes.
Compare named sites/goals, raw products, exact ordered score bits, UI events,
proof cache counts, Pareto archive, selected expanded terms and attempts.
Include actual zero budget, empty prefix, a failed walk restarting the full
product, first-valid refinement, independent per-owner sizes, coupled
numeric objectives, mandatory requirements (valid and rejected), relational
properties, constructor alternatives, generic dictionaries with separate
owners, and shared linear consumption. Preserve the existing typed/cache
contract; no exact elapsed-time equivalence, source worker scheduling or
raw equality/hash quirk parity is implied. Deterministic-budget product
mode, other backend dispatch and public CLI integration remain separate.

## Draft public ordinary synthesis and CLI

For an accepted actual source compilation, use raw top-level hole targets
before obtaining refined judgments, so dispatch consumes no fresh names.
Keep hole order by first occurrence and separately record the original
owners (including repeated holes). The synthetic unused tail is precisely
`Hole(Name("main", 0))`, not a bound user `?main`. Ordinary random dispatches
to the whole-program joint stream for multiple distinct holes or metadata
goals on a separate owner; otherwise use the single ordinary stream.
Ordinary FIFO uses the single-site stream, including its non-size external
goal merge. Native multi-site independent/partial and mutual enumeration,
explicit tactics, hard constraints and other synthesizers are explicitly
incomplete; do not silently substitute FIFO for the source CLI's default
TDSyn. Native finite attempt/expansion/worklist/prefix and hard timeout
guards are distinct from source wall budget termination, and cannot report
completion simply because the archive contains a candidate.

Return the selected expanded/simplified terms substituted sequentially
into the original whole linked core. Never print a validation-only
constructor-shared surrogate, remove a genuine hole, or mutate the
compiled unit's verification/artifact state. Independently validate the
final complete raw core with the original context and constructor registry,
the whole QTT/type/refinement checker and bounded CNF gate. Unknown,
unverified, hard errors and residual real holes cannot be success. Retain
the synthetic tail in the displayed original core only.

At the installed CLI boundary, actual source startup parses the prelude
signatures at import time before the initial source file. In particular
the `$` signature allocates four refinement binder names. Preserve these
allocations by parsing the same native signatures once against the CLI
compiler's initial fresh counter; subsequent desugaring uses a separate
prelude counter, as before. Direct compilation/probe requests still
start with the explicit zero counter used by their source oracle.
This matters to the raw `#str` output and generated typeclass names,
not just alpha-equivalent type validity.

For the supported explicit `-s random_search` and `-s enumerative`
entrypoints, compare the actual source and installed native process exit
code, output mapping, `#str` and `#pprint` output and stderr. The native
binary is outside the checkout with Python absent from PATH. Omit only
the original terminal's timing-dependent `# Synthesizing` and `# best t=`
progress lines, not any other stdout. Match `--budget` integer seconds,
negative allowance behavior, `--seed` signed arbitrary integer,
default or ASCII-escaped ordered JSON hole display, no-hole failure,
and check-mode precedence. The source's equals-form synthesizer option
alone does not request synthesis on a concrete program. Result display
does not run the synthesized program by default. Independent wall-clock
optimization samples and native finite resource guards remain outside
exact candidate-trace CLI parity; a fixed source result obtained in
one implementation is not proof of the other's result. Deterministic
CPython opcode/SMT budgets, synthesis with runtime refinement contracts,
default TDSyn, other synthesis options,
partial/mutual scheduling and full user CLI compatibility remain
separate. No Python fallback, default switch or release implied.

## Actual public single-site TDSyn

The public single-site TDSyn route supersedes the earlier "default
TDSyn incomplete" CLI limitation for this specific supported subset. It
does **not** make the older manually assembled linked full-search fixture
a public source oracle. The installed-process comparisons now invoke
the original AeonDriver, synthesize_holes and _synthesize_one, the actual
TDSyn synthesizer and the actual source EvaluationPool.

Keep source recursive-context preparation before typeclass component
preparation; charge alias-preparation time against search allowance.
Retain the original context and program for whole candidate checking.
A real top-level hole remains a site even in a program with the precise
synthetic main tail; that tail is not a second synthesis target. The
public validator checks whole expanded QTT and bounded CNF before the
problem-local, bounded, exact typed-program proof cache. The mandatory
runtime gate remains separate from the proof cache and is enforced
before scoring, including require-only searches. A TDSyn goal list with
only requirements is nonempty even though its fitness vector has zero
dimensions: retain a Pareto archive and a seeded choice rather than
ordinary first-valid termination. Guard scoring and check the returned
complete candidate again when bounded CNF, requirements or aliases
apply. Expand aliases and simplify Boolean conditionals even in the
no-alias case. The final public whole raw proof gate is still independent.
Conclusive rejection and timeout/resource/unsupported evidence are
distinct: a native hard fault is not an accepted candidate.

The installed CLI default for a real source hole is TDSyn enumerative,
not FIFO. Also support the tdsyn alias, tdsyn_random and tdsyn_backward
with eager or lazy expansion. Keep source factory AEON_SEED for the
persistent expansion RNG distinct from the driver's configured --seed
used by the random walk/Pareto choice; default factory seed is zero.
An exhausted TDSyn search with no valid result has its own source
failure message and exit 2. Compare the exact solution mapping, linked
program display, stderr and exit code through the installed binary
outside the checkout with Python absent from PATH; omit only the
original terminal progress display, including wall-dependent Pareto
rows (source fixtures independently assert the expected defined archive
score on fixed-result cases). Never compare equal candidate counts at
different elapsed wall times. Nonzero finite property/example scores
remain optimization scores, unlike mandatory requirements. Native hard
guard behavior, per-worker isolation, exact wall-time/evaluation budget
consumption and timing-dependent full Pareto trajectories are not
established as equivalent by these tests.

Multi-owner/repeated-site scheduling, partial/mutual synthesis,
explicit tactics, constraint/cluster-specific backends, runtime
contract synthesis, deterministic Python opcode budgets, additional
backends and complete public API/LSP remain separate. No Python
fallback, default product switch, or release is implied.

## Public independent per-owner scheduling

For non-joint ordinary enumeration and TDSyn, the source
synthesize_holes obtains the real refined judgments for the original
whole linked program once. Search each independent owner's first
listed hole with that original context and original sketch, not a
partially substituted program from an earlier search. Preserve
distinct bound Name identities even when display spellings coincide.
The source groups open targets by mutual_group_id: ungrouped owners
first, then groups with a single open member in group insertion order.
Actual multi-open-member mutual co-synthesis uses a separate
schedule described below, not two independent searches. An ambiguous
identical hole identity shared across owners also remains guarded.

A selected site is complete even when other original holes remain
in the checked sketch; this is not a proof of the complete synthesis
result. For objective-free independent FIFO, the candidate validator
must see exactly the original unrelated hole inventory. All other
ordinary/joint routes retain their complete-program requirement.
Actual QTT/type/refinement/CNF checks still apply to the sketch,
including per-site alias expansion. No runtime fitness may execute
an unresolved independent sibling. Source rejects independent
multiple-hole objective/property evaluation and multiple bounded-CNF
holes without a joint backend; preserve those source errors and exit
2. RandomSearch multi-hole continues to use the joint product driver.

Use one persistent TDSyn expansion RNG across independent owners,
clearing only problem-local library and completion/type caches.
Per-walk seed and per-site search budget remain source-shaped; do not
reseed the persistent expansion RNG per function. FIFO uses its
normal per-site iterator; no source wall-budget/resource guard is
waived. Collect optional site results in source order; a no-result
ordinary FIFO site does not end the entire independent schedule.
A TDSyn no-valid-candidate exhaustion still raises its source error.
Only after all independent sites have been tried substitute the
non-None mapping into the original linked core. If any genuine hole
remains, report the exact residual source identities and exit 2
without printing a complete synthesis result. Independently validate
the complete raw expanded linked core before displaying it; never run
it or pretend a sketch's proof is a final completed proof.

Compare actual installed source process outputs rather than manually
replaying the entrypoint. Include distinct owners, duplicate textual
spellings and JSON display, partial per-owner multiple holes, later
successful owners following a failed FIFO site, synthetic and user
main, no-main, real typeclasses/linear bindings, zero budget, a singleton
mutual group's delayed visit, source rejected objectives/properties/CNF,
and the persistent expansion RNG's actual three-site ADT result with
AEON_SEED distinct from --seed. A source counterfactual resetting the
factory synthesizer per owner (still using the original once-computed
judgments) produces Choice_b / Choice_c / Choice_c instead of the
actual public Choice_b / f / Choice_a; the public process fixture
therefore distinguishes a reset from genuinely shared RNG state.
Exact source output, exit and stderr
are compared apart from terminal time-dependent progress rows. Relational
mutual groups, other backends, explicit tactics and full API/LSP
remain incomplete; no default-product switch or Python fallback.

### Objective-free mutual-owner synthesis schedule

The source visits ungrouped owners and singleton groups before true mutual
groups, in group insertion order. Each member still selects its first hole
by bound identity. Use the same once-computed refined judgments, original
linked core and persistent TDSyn factory RNG for the whole schedule. The
source's group-level co-synthesis loop performs at most three rounds, with
each member's budget max(total / (3 × members), 1.0 seconds), including a
zero total budget and fractional seconds. Substitute only **other** members'
current non-None fills into the original linked sketch; do not carry
independent-owner mappings into the group.

Temporary body-carrier stubs peel exactly one refinement: Int zero, Bool
false, Float +0.0, String empty, and None for other types. They need not
satisfy the member's refinement and are never solutions. A finished search
returning None replaces its previous fill; normal TDSyn no-valid-candidate
exhaustion retains the previous sibling aid but removes the genuine-result
marker. Preserve hard resource, unsupported and inconclusive outcomes;
do not catch them as if they were ordinary exhaustion. A joint check
requires all members genuinely synthesized and non-None, and checks the
actual substituted original core. When no examples or properties are
present the source's relational acceptance has no extra test oracle and
obligation refinement has no obligations to add; if joint acceptance
fails repeat the source schedule. Return only genuine fills after the
third round. The public final complete-core raw QTT/type/refinement/CNF
check remains mandatory, with no runtime execution or fallback. Any
remaining hole is an actual source identity in the incomplete result.
At this earlier objective-free checkpoint, relational metadata was
guarded. The narrow public scalar objective-bearing route is described
below; broader mutual groups, clustering and additional backends remain
guarded. Source errors for multiple independent objectives/properties
and bounded-CNF holes remain separate.

Test actual installed source process outputs (not constructed oracle
callbacks) for successful zero-budget groups, invalid initial stubs
with TDSyn three-round exhaustion versus FIFO second-round recovery,
partial owner holes, mixed single and two true groups, non-base carriers
without stubs, Float/String/Bool scalar stubs, and TDSyn search variants.
Compare exact full mapping, rendered core, error and exit apart from
terminal wall-dependent progress lines; check actual source visit order,
three versus two rounds and fractional budget. Guard relational group
entrypoints explicitly. No complete source parity or cutover claimed.

### Scalar Contata trace-guided obligation refinement

Port the source `_accumulate_trace`, `_smt_unsat_core_obligations`,
`_property_to_ir`, `_property_counterexamples`, and the actual
`_refine_obligations` path for supported scalar values. Co-synthesis
acceptance remains a distinct gate: the public relational group route is
still guarded pending actual per-member runtime fitness and independent
whole-group example/property acceptance. A refinement outcome is not a
proof of any candidate or program.

Trace observations use actual native evaluator call entries, including
the original parent index and scalar return value, excluding callable
partial applications. Source dedup uses function **text**, argument and
result representations; finite scalar tagged values preserve representation
identity (including signed zero) separately from Python numeric equality
(Bool/Int/Float and exact mixed integer comparison). Preserve first
observed identities and encounter order. An edge exists only between a
recorded parent and its child with equal results and different text/argument
representation; unrelated equal return values, repeated identical calls,
partial results and unrelated traces cannot imply structure. Malformed or
incomplete traces and unsupported non-scalar runtime carriers are explicit
failures, not synthetic observations.

Create one real Z3 uninterpreted function per source name text with the
first encountered argument/result signature. Bool, unbounded Int and
finite Float-as-shortest-decimal-Real use real Z3 sorts. Strings and Unit
are encoded as source opaque Val constants keyed by value; no extra
distinctness axioms. Reject incompatible signatures and unsupported sorts,
rather than cause solver sort exceptions; Int-to-Real promotion is
supported. Source pins observations on an identical function/argument
tuple from the spec (Python numeric equality); only unpinned facts are
tracked, alongside spec, declared-function edges, and supported relational
IR: values, applications, negation, equality/disequality, boolean and/or
and four order comparisons. Unsupported relational subexpressions are
explicitly counted as skipped as the source skips them. Bound search and
solver/input resources. Only an actual UNSAT tracked query with observation
labels is eligible for refinement. Solve again using just the spec,
structure and translated relational constraints; never include contradictory
observations in this model or enable model completion. Decode concrete
typed model numerals/Bool/rational Float and actual reverse-mapped opaque
constants only; do not make up opaque witnesses. Restrict results to group
members, exclude unchanged observations and keep solver unknown, inconsistent
spec, no blame and no decoded obligation explicit. A satisfiable or
inconclusive trace is not a candidate acceptance.

Actual example probing substitutes a call tail into the original linked
core and executes the native evaluator with tracing; independently drive
each unary property at the source's integer inputs 0..=8. Only a genuine
Boolean False produces a relational IR: concretely evaluate non-member
subterms and closed call arguments, preserve supported symbolic member calls
and boolean/relational operators. Rerun each distinct member call separately
before accumulating trace facts; do not join equal outputs from unrelated
runs. Source's property-call set iteration is not ordered, so the native
first-encounter schedule may select a different legitimate unsat core.
Append only newly derived member IO examples, based on actual solver
obligations and source duplicate equality. Native source-built core probe
uses genuine compilation, real metadata, runtime and solver; no Python
execution in the Rust binary.

Compare the actual source accumulator and tracked solver (force ground
values in direct solver cases), actual filled mutual example and property
programs through original Aeon driver including source refinement metadata,
and enforce native timeout/unknown, malformed trace, non-finite scalar and
sort guards on installed probe outside Python PATH. For the one explicitly
identified source property case whose unordered call-set can change the
UNSAT core, spec, trace fact/edge sets and relational IR must still match.
If a different added obligation is proposed, independently rerun the real
source solver on the actual observed blame claims for that candidate, with
unchanged spec/structure/relations; only an independently rederived exact
obligation of the same count passes. This permits valid nonunique core
choice, not arbitrary output or a weakened acceptance test. Arrays, ADTs,
opaque containers, incompatible signatures and hard unsupported operations
remain guarded; no complete co-synthesis or CLI/LSP parity claimed.

### Contata whole-group acceptance

The source co-synthesis oracle applies the actual member fills, checks the
whole core against Top, checks every generated @example helper in metadata
order, and only if all examples pass runs every @property from the actual
filled program. This is different from single-target or joint-product
fitness: a property can relate multiple members, refer to no open target,
or be completely unrelated to the mutual group. Completed programs must
not use the open-target selection rule (which would incorrectly return
an empty corpus).

The native acceptance boundary checks the real substituted core using the
existing verifier, separating conclusive rejection from unknown or resource
limits. The caller passes genuine fills, not provisional sibling stubs;
the existing objective-free mutual schedule uses this boundary after
assembling the group. Source metadata example helper text resolves to the
last actual top-level Rec identity, not to an arbitrary name with the
same spelling; Let and Annotation wrappers remain on the execution spine.
Evaluate each example against a fresh complete native interpreter, require
exact Boolean true, record every example, and do not begin properties
after any example fails. Missing helpers, false/non-Boolean and ordinary
runtime faults cannot count as success.

Select every declared property in source Rec order with the source
first-textual-binding rule, explicitly record malformed polymorphic or
non-Bool source skips rather than claiming they executed, and build real
input corpora using the supported random-search sampling path (seed 0,
dependent arguments, type validation, runtime validation, scalar cache
reuse, available completed definitions for ADT inputs). Fresh whole-program
evaluation per trial retains simultaneous mutual closures. Require exact
Boolean true; stop that property's original trial sequence on first
failure but execute subsequent properties. The acceptance predicate does
not return the source's minimized counterexample rendering: shrinking is
a separately observable reporting path. Known malformed sample counts,
unsupported generation/evaluation, solver unknown, timeout and bounded
native resources remain inconclusive, never an accepted assignment.
Native task deadlines guard the full operation as well as a maximum
five-second trial, distinct from source's per-trial wall-time policy.

The independent oracle calls the actual Python _joint_accepts on original
compiled programs and actual proposed scalar fills. Wrappers record
actual run_examples and run_properties results without replacing either
function: compare the acceptance Boolean, ordered example owner/index and
result, ordered property name/trial count/result, and explicit skip
identities. Source examples include accepted/rejected recursive even/odd,
wrong candidate types/refinements, all example outcomes and gating,
unrelated failed property followed by later successful ones, dependent
and nullary input, deterministic Bool streams, and an actual ADT corpus.
Native guards and exact-Bool, lookup and deadline unit tests are
additional, not source parity counts. This boundary does not yet expose
relational co-synthesis in the installed public dispatch: per-member
fitness must preserve original open-target exclusions, mutual runtime and
round-wise obligation updates before that guard can be removed.

### Contata per-member property selection and native runtime fitness

The source independent member search receives the *current* partially
filled sketch plus the original set of open owners in its mutual group.
Neither the property relevance set nor the unavailable input-construction
set may be inferred only from the holes still visible after sibling
substitution. Use exact bound names for transitive dependency closure
over actual top-level Rec and Let values (including Annotation spine
wrappers); metadata property names retain the source textual matching and
first-binding semantics. Check malformed source property specifications
that reach a selected owner before excluding runnable cross-member
properties. Keep runnable properties only when they reach at least one
selected owner and no other originally open owner. Excluded corpora do
not consume a sampling budget. Unavailable executable definitions begin
with all original open owners, even those filled by stubs or candidates,
and grow by transitive dependency, before native input sampling. Logical
signatures remain visible; fixed corpus generation uses real source-shaped
random-search seed, specialized dependent arguments and executable ADT
validation. All-property joint acceptance remains a distinct operation.

Source mandatory runtime cache uses _require_slice on the suffix starting
at the owner anchor. Keep the whole contiguous mutual group within that
suffix, exact bound dependencies and group-wide textual environment for
supported native scalar global reads. CandidateEvaluationCache actually
reconstructs the contiguous group and evaluates it once for *each*
not-yet-cached member in source order, with the same prior context; only
then extends its context with all the values. Reuse those actual values
within the same candidate, and do not recompute or copy cache entries
between distinct candidates. This differs observably from executing
each Rec one at a time: eager group effects may occur for every queried
member, and unrelated throwing bindings outside the slice are not run.
Malformed noncontiguous groups and unsupported nested dependency forms
remain explicit native guards.

Do not silently improve the source prebind_prefix and expression
collection paths. They evaluate the singleton Rec with replaced tail,
even if it originally belonged to a mutual group; a later-member anchor
can split a group, and an earlier closure may then have no later sibling.
The property fitness path executes the actual suffix per case after that
same source prefix, counting failures as source does. Whole-group
acceptance, in contrast, executes the full filled core. Exact score
bits, ordinary runtime failure/rejection distinctions, actual eager
output, repeated candidate caching and requested binding order are
compared independently, including forward/backward calls, real mutually
recursive closures, later anchor, property-only and requirement-only
cases.

The linked member fitness probe compiles actual source with group holes,
resolves actual owner and sibling hole IDs, applies genuine scalar
sibling substitutions, selects owner-local metadata goals and only
eligible property corpora, independently verifies each filled candidate
and executes the native bundled fitness. The source oracle invokes
property_corpora_for_target, check_type and real
make_bundled_fitness_evaluator on the same compiled source and
assignments. Compare ordered owner objective kinds, corpus names,
score bits, evaluation failure and actual output. This is the runtime
and relevance boundary, not the complete source _synthesize_one
adapter/round search. IO example adaptation, per-member backend search
validator/fitness integration, and genuine accumulated refinement rounds
remain explicit deferrals in public relational co-synthesis.


### Owner-local checked example adaptation before search

The source `_synthesize_one` adapter for backends that do not require
examples copies the current member's metadata, appends CSV observations,
then derives evaluated example and fixed property labels in that order.
This checkpoint implements that actual executable seam, not a surrogate
label producer, and leaves refinement-derived fallback for
example-required backends explicit.

The native extraction follows the source's leading Let/Rec and actual
Abstraction spine. Strip Annotation, TypeApplication and
RefinementApplication at call boundaries. Substitute Let values and
sample cases by exact bound identity. Only both orientations of fully
applied target equalities, including unconditional conjunctions, yield
pairs of prospective input/output expressions. Conditional/disjunctive
properties, other relations, target-on-both-sides and transitive target
references do not become labels. Build a minimal independent expression
slice from exact value references; current holes and the target are
forbidden. A filled sibling may be evaluated by an explicit example,
while cross-owner property relevance was already excluded using the
originally open group. Preserve the source singleton slicing semantics
instead of silently adding otherwise unneeded group members or helpers.

Evaluate each side with the actual native evaluator under one bounded
adapter deadline and per-expression bound. Ordinary runtime failures
and non-data values do not produce rows. Unsupported native behavior or
resource exhaustion is explicit; a native timeout is marked rather than
claimed complete. Preserve Python scalar kinds; Unit and unregistered
or ill-shaped tuples are not data. Registered constructor trees are
kept for constructor IO; the separate legacy IO encoding recursively
flattens List_nil/List_cons only, including nested List values while
preserving other constructor fields. Source repr identity deduplicates
observations (int/float/Bool distinct, signed zero distinct, NaN repr
canonicalized); contradictory labels survive. Existing rows preserve
order and duplicates, numeric training rows include only exact int/float
values, and actual target parameters accompany generated labels. Each
derivation phase has the source 64-observation cap. Shared metadata is
unchanged.

Both native linked TDSyn and FIFO owner constructors now use owner-only
benchmark goals and receive the selected property plan and local adapted
metadata from the current sketch. Ordinary public single-target dispatch
retains its existing external benchmark-goal behavior. The public mutual
objective-bearing route and unfinished-sibling fitness remain explicitly
guarded until owner search validators, genuine per-round refinement, and
joint acceptance are independently exercised end to end. The direct
compiled source adapter differential covers CSV/explicit/generated rows,
actual property corpus order, equality orientation and Let instantiation,
contradictions, cross-owner exclusions, current sibling state, independent
helpers, Bool/String/Float/nullary, registered ADT data and flattened
nested Lists, and zero budget/Unit non-data. No original runtime property
or mandatory/example validation is removed by derived labels.

### Native owner-round fallback with real scalar search

The ordinary mutual fallback schedule has a separate executable state
machine used by production owner dispatch. It preserves member order,
three rounds, the minimum one-second budget per member per round, and
the current candidate or scalar stub for every sibling. A successful
return of None clears a previous fill; a source-style search failure
retains a previous fill as an aid but removes its genuine status.
Non-genuine stubs are never returned as solutions. Only a complete
all-genuine mapping invokes the whole-program type/example/property
oracle. Inconclusive native verification is an explicit guard. Every
unsuccessful round (including a partial round and the final round)
refines the filled sketch using actual instrumented evaluations and
the scalar SMT refiner, growing shared owner IO metadata. When there
are neither member IO rows nor property metadata, refinement is a
proven no-op and the empty solver job is omitted. Owner-local derived
example rows remain a local copy; subsequent member searches read
the updated shared metadata. The final source fallback may still
return genuine fills after a failed joint gate. Mapping completeness
and joint acceptance are distinct fields, not interchangeable.

A closed, single scalar mutual-group diagnostic runs actual ordinary
FIFO or TDSyn search with current sibling fills, the original open-owner
scope, owner-local adapted examples and selected property corpora,
whole-sketch candidate validation and actual Pareto/mandatory fitness.
Normal single-site FIFO validation is used when there are no other
holes, not the objective-free unrelated-sibling escape hatch.
The diagnostic explicitly rejects unsupported group shapes, non-scalar
stubs, tactic scripts, bounded CNF and clustered objectives; an
objective-bearing sketch with a genuinely unfilled sibling is guarded.
Its complete per-round reports retain the gate and actual refinements.
The public Rust API and installed CLI now call that same narrow route for
ordinary objective-bearing groups, with exactly one hole per owner and
no other open owner. The final complete mapping requires a conclusive
accepted final round and then the original final core verification.
A complete but rejected mapping returns the distinct
`SynthesisFailure::RejectedMutual { terms, reason }` result, not a
`CompletedSynthesis`. The installed CLI emits exit status 2, the joint
rejection reason and candidate-only mapping (plain text or JSON), without
a synthesized program. This is an intentional status/display difference
from the source CLI, which displays the fallback mapping as complete
even when every group gate rejected it. Incomplete fills remain
`Unfilled`; hard native guards or inconclusive outcomes remain errors.
The normal objective-free and random joint routes are unchanged.
Broader group shapes, non-scalar refinement, additional goals and
backends remain staged. Contata version-space is a separate unported backend.

Differential tests run the original source round loop with controlled
member-result streams while leaving the source gate and SMT refiner
untouched; they compare the actual sibling values, incoming shared IO
rows, budget, gates, post-refinement rows and final partial mapping.
Additional cases run the real FIFO and TDSyn backends on both sides
with original example, mandatory and owner-local property objectives
and whole-program relational properties; compare the genuine returned
mapping status, every gate and the number of derived IO obligations,
not non-unique candidate expression spellings. In particular a
constant-false property leaves genuine fills but a rejected final
assignment on both sides. These cases are not a claim that arbitrary
relational candidates or all backend-specific search policies match.

Public API comparisons additionally invoke production `synthesize`
with the same eight independently observed source searches, including
the rejected genuine fallback cases. CLI checks use real source processes,
a uniquely typed scalar pair with example and relational property
metadata, and a constant-false property. The accepted cases compare
the complete source CLI output; rejected cases compare the exact
candidate mapping separately from the intentionally distinct status and
absence of a completed program. Open/multiple groups and non-scalar
stubs remain explicit public guards. Joint example/property acceptance
is the source's check with finite sampled properties, not a general
proof of property validity or a claim of optimal fitness.

### Native Contata/CATA scalar version-space enumeration

The production-side `contata_version_space::VersionSpace` is a distinct
lazy-at-round-boundaries port of the source `cata._enumerate_bodies` CATA
version space, not an ordinary FIFO/TDSyn alias. Supports unary Int/Bool
signatures and Int/Bool goal types. Retains the original internal List
bank containing `nil`, `isEmpty`, `head` and `tail` transitions even for
scalar members: these produce observable scalar syntax; dropping them
would change the search order. List signatures, productive list
constructor injections, recursive list execution and list denotation
are staged, explicitly unsupported in this slice.

The DSL parameter and literal atoms are initially kept even if their
observational keys collide. Operators and member calls are applied in
source order over stable size-sorted capped snapshots. Python
`_size` counts the head and arguments, not curried application nodes.
The first member seeds the parameter bank even for mixed signatures.
Member-call detection includes a bare variable with a matching member
name, call heads and nested arguments. Source concrete Int/Bool
evaluators preserve their limitations: Bool inputs may act as Int in
the Int parameter case; Bool parameter alone is not concretely evaluated
by the source Bool evaluator; `If` is not folded by either concrete
evaluator. List scaffolding has only concrete nil on scalar inputs.
Observation vectors and syntax keys are distinct; an empty input
vector is concrete even for symbolic terms. Source group observation
inputs are sorted unique non-Bool integers and their nonnegative
predecessors, preserving arbitrary-size integer values within explicit
native bounds.

Seen keys persist after bank evictions, and stable insertion order
breaks size ties. Cap the primary bank and preserve a separate capped
recursive-shaped tail. Terminal conditionals are accumulated outside
the bank; later rounds may use earlier conditional bases, comparing
base and recursive branch by object identity, not structural equality.
A round is fully generated before its candidates are emitted, so
accepting an earlier candidate need not generate later rounds.
Distinct syntax is emitted only once. Native finite depth/caps,
resource limits and deadlines explicitly fail rather than report
exhaustion; an error is sticky. The source default four rounds and
48/16/64/64 caps are accepted, as are lower characterization caps.
This is candidate enumeration only: no claim that a candidate
satisfies examples, is well-founded or typechecks. The actual scalar
denotation, uninterpreted-function SMT consistency, native binding,
validation, standalone/group adapter dispatch and additional backends
remain staged. Python remains the reference/default.

Tests invoke the independent actual source generator, concrete
evaluation, size and member-call predicate over the same signatures,
inputs and controlled caps. The source observation closure is observed
by intercepting the generator invoked by actual `synthesize_group`
before it searches, not by manufacturing candidate expectations.
Compare entire ordered finite streams or bounded lazy prefixes,
including syntax, size, recursive marker and observation vector.

## Scalar CATA denotation and example-consistency selection

`contata_scalar_cata` consumes the actual native version-space stream
for unary Int/Bool members. It ports the source's scalar `_denote`
semantics without a Python runtime: concrete literals and x, list
scaffold `isEmpty nil`, undefined destructors, strictly decreasing
concrete nonnegative recursive arguments, and concrete guard
short-circuiting before symbolic Z3 ITE construction. Symbolic guards
require both branch denotations. Z3Py's Int/Bool coercion is explicit:
Int-sort contexts convert Bool by ITE, Bool-sort contexts cannot cast
Int, Bool+Bool uses arithmetic ITEs, and unsupported Bool/Bool ordering
or subtraction is a sort error. The source mixed Bool/Int comparison
orientation is preserved. No List-valued denotation, list pins,
identity-colliding member names or duplicate member declarations are
accepted by this scalar fragment.

The scalar group selector starts a fresh solver for each candidate,
asserts **all** ground examples of every member, and then constrains
that candidate on the current member's own inputs. It skips source
ValueError-equivalent unsupported shapes but returns native sort,
unknown, deadline and resource errors explicitly. Only a SAT candidate
reaches the acceptance callback, in actual member/stream order; the
emission callback happens only after acceptance. No example means no
accepted candidate. Contradictory sibling facts prevent any candidate
from being accepted. This existential per-member feasibility is not
proof that the resulting definitions jointly satisfy their examples,
termination or types. Native public Contata dispatch and mandatory
refinement-example adaptation remain staged; Python remains the
reference/default. The checked lexical adapter described below binds
the resulting scalar group candidates and tests the actual joint gate.

Comparisons invoke the actual independent source CATA generator,
`_denote` and `synthesize_group`, including exact Z3 sorts and printed
SMT expressions (only whitespace normalized), ValueError and sort
failure classes, chosen terms and the SAT/accepted callback sequences.
The actual mutually recursive even/odd solution, both member orders,
predicate and arithmetic examples, mixed signatures, large integers,
contradictory sibling pins and rejected callbacks are included.

## Contata core-name binding and scalar group candidates

`contata_binding` ports the source Contata adapter over the actual
native version-space `Body` stream. Parameter lookup uses the exact
`Name` in the hole context; source operator lookup over `ctx.vars()`
uses the last textual binding, with the original ordered List aliases.
Leading type quantifiers instantiate at Int, and abstract refinements
use the explicit unary true lambda as in the source LTA monomorphizer,
not a new unproved hole. The source's unordered operator set may
allocate independent fresh predicate binder IDs in a different order;
native enumeration is deterministic. Existing declaration and parameter
identities are never replaced with new textual names. The DSL parameter
placeholder precedes the member map, which precedes the operator map.
Literals have their original default location, monomorphic variables
their default location, instantiated heads their LTA origin and
curried applications and conditionals their Contata origin. An unbound
operator makes the complete candidate unavailable, never an invented
binding.

The group adapter reads the real checked hole judgments and exact
metadata I/O parameter/row entries, requires nonempty unary examples,
and uses the first member's operator context. It invokes the actual
scalar CATA selector before binding the resulting complete mapping,
as the source group adapter does, and does not retry if a selected
body cannot bind. List signatures, non-scalar example values, invalid
member identities and resource/solver failure remain explicit. No
examples, malformed arity, unavailable parameter types and out-of-DSL
goals cannot produce a fabricated candidate. This returns candidates,
not a verified program: final acceptance requires the real whole-core
and runtime gate (including examples and properties).

Differential cases invoke the original Python `_operator_names`,
`_param_type`, `_dsl_type` and `_to_core` over actual generated bodies.
Explicit shared lexical fixtures compare exact serialized IDs, types
and locations, including last-wins shadowing, alias priority, nested
polymorphism, true refinement lambda, member/parameter precedence and
missing operator failure. Independently compiled Aeon programs compare
the source `_contata_version_space_group` candidates and actual
`_joint_accepts`: textual serialized shape omits independent compiler
ID allocations only; real lexical identities are retained in each
compiler's checked/evaluated program. Positive even/odd, predicate and
arithmetic assignments and negative property/refinement assignments
distinguish SMT selection from program validity. The native public
single-hole archive/validator loop, automatic refinement-derived exact
example adapter, public dispatch, List denotation and structural
examples are not yet part of this slice.

## Scalar weakest-valuation search performance

The source minimizes actual weakest assignments in a shared SMT
query. For plain scalar constraints (no nominal, abstract sort or
reflected declarations), native `semantic_minima` now similarly
reuses an isolated solver and bounded exact assignment-keyed
counterexample formula cache. Unit's single-constructor enumeration
sort is created once in that solver context. Individual formulas
use real scoped translation; assumptions for one implication are
not asserted for another. Invalid/unknown implication results do not
remove an alternative, and complex contexts retain the prior independent
pair verifier. No general nominal datatype cache or cross-context
Z3 object is introduced.

In the MARCO search a cached tracked UNSAT core is stored alongside
the exact queried selector set that proved it, rather than using
whatever core happened to be returned by the solver's latest call.
A real positive-assumption UNSAT core entails UNSAT of supersets;
a real SAT result entails SAT of subsets. In unbounded-check-count
mode only, use those actual monotonic facts without redundant queries.
The explicit max-check mode retains source requery/seed order;
inconsistent premises and unknown solver results are not accepted.
The actual fixed wall-clock limits remain unchanged and no stopwatch
variation is normalized away in the differential comparison.

### Finite-search semantics and original wall-budget behavior

Branch-first abduction is optional in the ordinary TDSyn search: the
reference retains **eight distinct then-arm attempts** and a **one-second
wall subdeadline**, and the existing native probe additionally has five
seconds for an entire walk. Scalar property sampling retains the source's
64 attempts and the existing native probe's one-second outer cap. A slow
valid branch can therefore disappear from the actual search stream under
load. This does not establish semantic equivalence, and cannot be fixed by
discarding a failed row or normalizing an ordinary conditional into an
abduced conditional.

Run the original complete differential corpus without changes to its
cases, production deadlines or comparator, and run these two independent
test jobs on the *same* original scalar-sample, lazy/eager-walk and
abduction corpora. The original source compilation, RNG seeds, exact typed
production enumeration, depth, resource limits and finite attempt bounds
remain unchanged:

- **Finite-work semantic oracle:** use the explicitly enabled
  `parity-probe` feature and the test executable's
  `--parity-semantic` mode (via `timed_search_parity.py --mode semantic`).
  Give the finite branch attempts a 20-second test safety ceiling and the
  affected native outer probe calls a 60-second ceiling. The identical
  source eight-arm algorithm uses a test-only scoped patch of
  `_ABDUCTION_SECONDS`; no production source function is replaced.
  Explicit direct-abduction `max_checks` and timeout fixtures retain their
  original limits and status. Exact existing comparators still compare the
  source and native proposals, including RNG continuation. Recheck actual
  native emitted branch guards and then-arms in the independent source
  type checker, actual native scalar values against their source type,
  and the actual unsatisfiable scalar fixture's empty domain. A proposal
  with an open else arm is not a completed solution; expected bounded
  refusals are not proofs. Any observed implicit UNKNOWN, expired safety
  ceiling or mismatch makes this gate fail, even if a fallback happened
  to give equal-looking output. The larger safety ceilings are not a
  performance claim or an unbounded walk.
- **Original wall-budget measurement:** the same probe feature's
  `--parity-wall` mode records actual elapsed times and branch outcomes
  using the unmodified original one-/five-second limits and source
  defaults (there was no source outer cap on standalone scalar sampling).
  Preserve both source and native statuses, including timeout,
  unsupported, no-branch and UNKNOWN. Record the original mismatches, and
  make the wall gate fail on unequal results rather than silently granting
  parity. This explicit telemetry supplements the unchanged ordinary
  aggregate; report the original-budget results separately.

The instrumentation is thread-local and explicitly enabled only at the
test executable's request boundary. No installed CLI flag, runtime budget
or default is changed, including an ordinary all-features build. Both CI
matrix jobs publish individual per-case JSONL timing/outcome reports even
on failure. A passing finite-work test and a failing wall test mean
semantic evidence with **unresolved wall-budget parity**, not complete
compiler parity.

For a comprehensive **original-budget** timing audit of every corpus
family (not just the focused 378), the ordinary aggregate also accepts
`--wall-report <path> --llvm-jobs 1` with the explicit `parity-probe`
feature built. It emits one JSONL record per original request: actual native
request milliseconds (excluding process startup), source oracle plus
comparator milliseconds, raw native and after-comparison outcome counts,
and any observed abduction timing events. The source aggregate timing
includes comparator-side independent source validation; the focused
report separately measures source-oracle and comparison time. Timing is
only additional evidence: the exact same comparator, request order,
transport limits and failure exit status are retained. The original
default aggregate invocation requires no feature or report option.

The owner-round search corpus has an additional separate
`timed_owner_parity.py` gate (all eight diagnostic plus eight public
variants). Its original-budget mode keeps the exact 6-second group
budget, one-second allocation per member, three rounds and seeded actual
backends. Finite-round semantic mode explicitly grants a 30-second test-only
safety allowance (five seconds per member); actual group rounds and
production defaults are unchanged. The source's actual caught member
exceptions and elapsed times are recorded, not reconstructed from a missing
fill. Both modes use the ordinary owner-search comparator, and independently
check each actual native returned complete mapping using the source's
whole-program type/example/property gate. A rejected mapping is not a
successful proof. The optional native probe detail exposes actual terms,
not invented terms from status flags.

Compile the second, independent source gate from a fresh test-local Name
allocator reset, restoring the prior counter afterward, exactly as the
existing source solver-problem oracle does. Require exact native/source
hole IDs and retain all actual candidate variable IDs. This is not a
textual-name mapping or alpha-renaming of an incorrect binding: the raw
native g-owner parameter b6 matches the independently freshly compiled
source's exact local b6, whereas the f-owner's identically spelled b4 is
not in that scope. See the owner-mapping identity controls in the
checkpoint record. Do not equate missing members, resource exhaustion or
inconclusive safety limits with completed solutions.

The Rust unit suite likewise runs the existing
`exhausted_refined_abduction_uses_actual_three_hole_fallback` wall
fixture unchanged and isolated from other solver-heavy unit tests. The
corresponding semantic unit uses the same false refinement, RNG seed
and expected three-hole conditional, with the explicit test safety
ceiling and no implicit UNKNOWN/timeout accepted. CI executes **both**
as separate gates; the original wall fixture is not deleted or allowed
to pass by returning a timeout, and the original ordinary aggregate
still covers all requests.

## Checked refinement-derived examples (scalar stage)

The native owner-local example-required adapter now follows the reference
`derive_refinement_examples` for scalar Int/Bool and the fallback order
of `adapt_example_metadata`. It operates on actual compiled recursive
bindings, aligns declaration and lambda binder identities, ignores only
the reference's result wrappers, and requires the actual result hole
and a nontrivial output refinement. It preserves CSV/assertion/property
metadata precedence without changing shared source metadata.

The sampling relation is made from the actual prepared counterexample
clauses of the projected context, with explicit domain predicates. A
single sampler and separate unblocked uniqueness/coverage solver share a
native Z3 context. The caller checks every decoded ground input in
dependency order and the specialized output using the native core
checker and entailment. Only accepted inputs block the whole input
tuple; rejected witnesses block just their input/output tuple. Native
Z3 handles stay on the solver worker; the lexical checker retains its
own context and receives only copied literal tuples.

For Int/Bool the raw and reconstructed encodings are exact. A uniqueness
claim requires UNSAT of an alternative output for each checked input;
a completeness claim requires actual sampling exhaustion and a second
UNSAT query over all accepted input blocks. A cap, timeout, solver
unknown or nonunique output is not such a proof. Nonunique rows remain
relational witnesses checked by the specialized output type; exact I/O
labels and numeric training rows are added only in the source-defined
unique/numeric cases. The source's default 32-row/128-attempt limit,
two-second sampling budget and 200ms per-solver check remain unchanged
in ordinary operation.

The new smoke has two independent gates. Finite-semantic characterization
uses the actual source session's existing deterministic SMT resource
limit (1,000,000 units), a native opt-in parity-probe resource limit of
the same size, a 5s sample envelope and a 2s native per-check safety cap.
The native ground checker uses its 2s safety timeout only in this test
mode. This does not claim that SMT accounting is identical between
language bindings or that the original deadlines are met. The distinct
ordinary gate retains the original two-second sample and 200ms solver
limits. Both exercise actual native compilation with Python absent
from native PATH. All sampled native rows are independently checked in
the original source's typed context, using exact lexical parameter IDs,
ground source judgments, SAT of the actual witness, independent
alternative-output queries and a coverage query. Finite complete input
sets are compared exactly; arbitrary incomplete/nonunique solver model
order is not. Source and native unknown results are explicit, not treated
as success.

Unit, Float, String, constructor/ADT and opaque domains remain explicit
unsupported guards in this scalar slice. In particular a bounded ADT
sample cannot establish unbounded uniqueness, and rounded real samples
would require re-encoding before the independent uniqueness query. No
public example-driven backend dispatch, archive completion, release or
compiler cutover is implied.

## Checked refinement-derived primitive values (checkpoint 103)

The scalar sampler and owner-local adapter now include **Unit, String
and rational Float**, as well as Int/Bool. Unit is the actual shared
one-constructor enumeration in the native solver context. It is
reconstructed as the core Unit literal, not another inhabitant or a
Bool/Int alias; refinements involving the prelude unit or a shadowed
binding retain lexical identity. Unit never creates numeric labels.

String model extraction uses the live Z3 sequence length and character
codes (Unicode scalar values, not bytes or printed-model parsing).
The dedicated refinement path rejects more than 256 characters, while
the general literal model extractor retains its previously implemented
65,536-character limit. Encoding uses the existing native translation
of Z3Py StringVal, including escaped controls, non-ASCII and the source's
interpretation of backslash-u escapes. No silent truncation.

Float refinement models are rational-only: the general literal-mutator
extractor's algebraic approximation is not used. Convert exact arbitrary
width rational numerator/denominator to IEEE binary64 with ties-to-even,
including subnormal values and signed underflow; reject a rounded
witness when the actual native core judgment rejects its reconstructed
value. Source shortest-decimal RealVal encoding is used after decoding.
The sampler still blocks the raw *input/output* tuple if a ground
check rejects, and the raw input tuple after acceptance or duplication.
The independent uniqueness/coverage solver instead constrains the
re-encoded executable input/output values. Deduplication is by actual
encoded solver expression (both signed zeros encode to the same
mathematical rational), not by raw model identity or Float bits alone.
Only UNSAT proves uniqueness or coverage. Numeric training requires
every input/output to be Int or Float, and only after uniqueness. The
existing typed relational matcher accepts another checked output even
when it differs from the original witness, but cannot accept a wrong
primitive type.

The original 37 cases are unchanged and the former three primitive
staged guards are now positive compiled-source comparisons. Added
fixtures exercise Unit output/contradictions/dependencies, mixed types,
nonunique String alternatives, empty/Unicode/non-BMP/escaped strings,
the 256/257-character boundary, negative/positive/subnormal/max finite
Float values, signed zero, non-rational model refusal, failed rounded
ground judgments, duplicate decoded inputs and genuinely re-encoded
accepted witnesses. An opaque nominal type still refuses sampling and
constructor/ADT remains an explicit staged guard. The two independent
semantic and original wall-budget gates and all previous ordinary
aggregate cases remain in CI. No public backend dispatch or cutover.

### Constructive algebraic refinement examples (checkpoint 104)

The native owner-local sampler now represents the source's executable ADT
tuples as `GroundValue::Constructor` with exact textual registry tags.
Constructor signatures are taken from the linked program's actual Rec
prefix, including the exact lexical Name; their type-polymorphic binders
are instantiated with the concrete type arguments. For each actual sort
variant, its recognizer implies the declared field and result refinement
contracts. Each field accessor is bound to the exact constructor binder
before translating subsequent dependent fields. Scoped translator overrides
are restored and expression memos cleared on scope changes. Opaque or
unrepresentable carriers, unresolved abstract refinements, missing
constructor declarations, incompatible arities and field/result carriers
are explicit refusals.

The sample domain is bounded to four constructor levels (scalar leaves
are still permitted); the separate coverage/uniqueness solver uses the
source's unbounded variant: at depth zero a nested ADT retains its current
refinement without the bounded exclusion. Bounded UNSAT does not by itself
establish completeness. The recursive field model uses actual recognizers
and typed accessors, not arbitrary measure values. Concrete executable
terms are reconstructed from the exact Rec Name, TypeApplication and
Application nodes, substituting prior arguments into dependent signatures,
and checked against the actual core context. Invalid/wrong-arity/wrong-tag
constructors or field types are not accepted by the relational matcher.
Re-encoding uses the same typed datatype constructor applications and
scalar encoding as before; raw blockers are distinct from executable
identity and proof blockers. Existing scalar-only translation and limits
are unchanged. Legacy flattened List values are not accepted as ADT
tuples in this path. This is not a public example-driven synthesis
backend or a claim that arbitrary abstract-refined ADTs are supported.

The pre-existing 76 scalar fixtures are retained. The former Wrapped
Unit staged guard becomes a checked case. New cases include nullary
variants, polymorphic and recursive constructors, dependent Bool fields,
bounded Int fields, nested Unicode String and rational Float, mixed ADT
and scalar parameters, nonunique outputs, exact nullary output, and a
recursive structural measure whose required depth is beyond the sample
bound. The actual existing NAND full-adder source is compiled and sampled:
all eight zero-depth Boolean input triples are independently checked in
Python, the logical output is correct, depth remains free, alternate
depths are accepted and negative depth/incorrect logical result refused.
No exact labels are fabricated for these nonunique outputs.
A separate structural-depth control constrains the result to length 0 or
4. Only nil can be sampled at depth four, but the independent unbounded
query finds an alternate longer output; uniqueness is false even though
the bounded solver exhausts its sole input and output witness.

The separate recursive structural-measure coverage audit uses the real
`Chain Unit` input `len <= 2` and identity result. Three independently
checked rows have unique output; the source's unbounded coverage query
returned unknown/canceled at its original limit and native also returned
unknown, so both withheld completeness. An independent source query with
its existing two-second safety limit was also inconclusive. This is not
a passing semantic equivalence proof; the audit is printed separately
from the successful cases. The original failed characterization is
retained. Only that specific source coverage query may be inconclusive
in the separately counted audit; sampling, uniqueness and individual
ground witness verification remain strict. No original sample budget,
prior fixture or aggregate comparator is weakened.

### Executable owner-local PBE probe and candidate validation (checkpoint 105)

The native PBE session now follows the actual source
`aeon/synthesis/entrypoint.py::_synthesize_one` probe seam. Evaluate each
linked Let/Rec prefix binding once with its own variable as tail, preserving
its exact lexical Name and real recursion closure. Stop before the target
owner, never evaluate its unfinished body or suffix/objective calls during
prefix setup. A concrete invocation binds the exact ordered io_params in a
child environment, then evaluates the actual open core term. Raw calls
retain the source's zip semantics; the acceptance gate requires every
selected metadata row to have the full consistent arity.

Runtime values are real scalar Unit/Bool/Int/Float/String and registered
constructor tuples (exact tag and field arity), recursively converted to
and from GroundValue. A legacy flattened List is not an executable
constructor tuple. A callable can be probed and applied, or bound once
on the first argument row as source BUSTLE operations do. Its actual
closure and capturing environment are retained with an opaque
session-specific handle: later rows cannot overwrite the captured value,
and another probe cannot apply the handle. Native evaluation uses its
existing per-execution safety fuel, aggregate binding-storage bound and
caller-supplied absolute deadline. Errors, unsupported values, resource
limits and expired deadlines are distinct from a concrete output.

Example rows have source BUSTLE precedence: constructor_io_examples,
io_examples, then refinement_examples. Explicit typed labels match
type-sensitively (including Python signed-zero Float equality); a
derived relation instead validates the actual observations against its
specialized output types, not against an arbitrary stored witness. The
existing refinement matcher remains available; this deadline-aware
matcher preserves explicit unsupported and unknown judgments instead of
mistaking them for definite invalid observations. No partial candidate,
wrong row arity, unavailable constructor, unknown proof or runtime
exception is accepted.

Only after example consistency does the candidate gate substitute the
complete actual site, check whole-program linearity/QTT and bounded CNF,
prepare shared constructor arguments, and invoke the actual checked-core
proof. The same property corpus prepared for adaptation is reused; no
second sampling or replacement with an empty corpus. Check the actual
owner's require/example/CSV goals and relevant sampled properties before
acceptance, keeping arbitrary objective scoring for the future archive
stage. Unported constraint goal handling is explicit unsupported.
A correct observation vector is not a type proof; a type proof is not
a passing runtime requirement. This gate is the single linked site
(with every occurrence of its exact identity), not an implicit
multi-hole backend. Core typing and the public Python default are unchanged.

The independent conformance test captures the real PBE probe and checked
validator created by the source entrypoint, and invokes BUSTLE's actual
accept closure on supplied concrete vectors for the supported
non-optimizing fixtures. No mock evaluator, fabricated candidate proof
or substitute model search. Unit/Float and non-optimizing schema gaps
are exercised only at the generic source PBE/validator seam. For the
actual full-adder objective, the nine-NAND candidate and incorrect
output are checked with the real source probe/validator rather than
pretending optimization is a Boolean accept/stop bit. The native
BUSTLE concrete schema collector, structural depth/node/int/string
limits, constant extraction, operation enumeration, observational
merging, trained guidance model and CandidateArchive ranking are not
yet implemented in this new path. No public backend dispatch is enabled.

## Unguided BUSTLE concrete bank (checkpoint 106)

The independent boundary is the **ordered typed component stream** into
source `bustle.search.enumerate_values`. Source BUSTLE's real compiled
entrypoint, collector, schemas and probe supply the selected component
heads/signatures to both sides. The target reconstructs its actual
parameter atoms from adapted owner rows and constant atoms independently,
evaluates supplied nullary heads over real rows, and binds each supplied
operation once on the first input row using the session-bound native
runtime closure. No observed output vectors or accepting labels are provided
to the target. Each generated operation applies its closure to the cached
child values per row; the conditional selects the actual Boolean branch.
Primitive execution errors and invalid schema values are counted, separately
from timeout/resource/unsupported/inconclusive native judgments. The latter
are explicit failures to conclude, not proof of invalidity.

The scalar/structural value validator checks exact Int/Bool/String identity
(Int magnitude at most 10^9, String at most 256 Unicode scalar values).
Constructor observations require the exact tag/arity and concrete field
sorts recursively, with at most 16 constructor levels and 128 constructor
nodes. Typed ADT instantiations and Bool/Int field identity are distinct.
The constant extractor returns source-ordered Int/Bool literals, empty
String and ordered observed punctuation, then the 32 highest-ranked
repeated Unicode substrings (length 2–16, one vote per example string;
count/length descending, lexical ascending). No guessed labels.

The bank visits weight-one atoms, then positive ordered weight partitions,
operation order and Cartesian child products, with nonnegative zero
unguided penalties, exact pending batch/weight-end/value-cap flushing and
separate solution, exhausted, value-limit and budget stops. Full row/schema
validity precedes the real candidate gate, which consumes the generated
vector without re-evaluating the whole candidate on every row; the original
public direct assessment still evaluates each term. Acceptance (including
derived relational matches, whole-program QTT/CNF/refinement and required
runtime/property checks) happens **before** observational or printed-term
merging. Consistency alone does not accept a term. The staging
printed-term mode keeps accepted visits for comparison and does not claim
numerical objective selection. Source default weight/value limits fit
the staged guard; exceeding the declared native resource envelope is an
explicit resource-limit result, not a purported exhausted search.

`bustle_bank_smoke.py` invokes source BUSTLE's actual unguided search and
accept closure on a finite, explicitly selected subset of the genuine
compiler-derived components; it compares ordered bank slots, typed output
vectors, structural core terms and child indices, weights, exact counters,
accepted visits, selected term and stop reason. Synthesized term location
metadata is not part of this generated-expression seam; input source
location tests remain unchanged. The separate schema/constant oracle
calls the actual source helper functions. Both search budgets are 15s;
source enumeration and full native request/compile wall times are reported
separately, not compared as throughput. No production deadline, previous
source fixtures or ordinary aggregate comparison is changed. The complete
native component collector (including source typeclass aliases, ordering,
polymorphic nullaries), learned model and online CandidateArchive objective
ranking/selection remain unported; no public BUSTLE dispatch or hidden
Python fallback is enabled.
