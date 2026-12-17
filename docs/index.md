# Aeon Programming Language

For contributor checks, compiler-session ownership, and generated semantic
tests, see [Project quality](project-quality.md).

For linear collections, read access, and curried calls, see
[Borrowing and ownership](borrowing.md).

For refined CNN architecture search with measured numerical objectives, see
[DENSER synthesis](denser.md).

**Aeon** is a statically-typed functional language built around two ideas that usually live in separate research papers:

1. **Liquid (refinement) types** — types that carry a logical predicate, so the compiler can rule out whole classes of bugs (negative balances, off-by-one errors, division by zero, ...) before the program ever runs. The proof obligations are discharged by an SMT solver (z3).
2. **Program synthesis** — anywhere you would write a value, you can write `?hole` instead. Aeon then searches for an expression that satisfies the surrounding type, optionally minimising or maximising a cost function. Several synthesizers are available (genetic programming, enumerative, SMT-guided, LLM-based, ...).

The two features feed each other: stronger types make synthesis precise (the synthesizer only proposes solutions the type system accepts), and synthesis lets you write *specifications* and let the machine fill in the *implementation*.

```
let age : Int := 25;
let age : {age:Int | age > 0} := 25;
let age : {age:Int | age >= 18 && age < 130} := 25;
```

All three declarations are valid, and each is more specific than the previous. Liquid types restrict the domain of values and functions, support assertions in the source code, and statically catch violations at compile time.

Other languages with liquid types — [LiquidHaskell](https://ucsd-progsys.github.io/liquidhaskell/), [LiquidJava](https://catarinagamboa.github.io/liquidjava.html), or Rust with [Flux](https://flux-rs.github.io/flux/) — bolt liquid types onto an existing language. Aeon was designed around them from the start, which is what allows synthesis to be deeply integrated as well.

## A complete example: types prove safety, synthesis fills the gap

The function below carries its full specification in its type:

* The **preconditions** say `price` is non-negative and `pct` is a real percentage (0–100).
* The **postcondition** says the discounted price is non-negative and never exceeds the original.

```
def apply_discount (price : Int | price >= 0)
                   (pct   : Int | pct >= 0 && pct <= 100)
                 : {r : Int | r >= 0 && r <= price} :=
    price - (price * pct / 100);
```

If the body ever violated those constraints (say, we accidentally wrote `price + pct`), Aeon rejects the program at compile time — no test required, no runtime check inserted.

Now suppose we don't know *the answer*, but we do know *what makes an answer valid*. How small can the yearly deposit be if we want to reach \$10,000 in 20 years at ~1% interest (compound factor ≈ 21.9)? We write the specification and leave a hole:

```
@minimize_int(deposit)
def deposit : {d : Int | d > 0 && d * 21900 >= 10000000} := ?hole;
```

Running this with `uv run python -m aeon --budget 10 -s gp file.ae`, Aeon searches for an integer that satisfies the predicate and is as small as possible — landing on `457` (since `457 * 21900 = 10_008_300`).

The same machinery scales up: holes can appear inside functions, take arguments, and be guided by training data (`@csv_file`), runtime energy use (`@minimize_energy`), or natural-language prompts (`@doc`, used by the `llm` backend).

## Important concepts when learning Aeon

The list below covers the ideas you'll meet first, with just enough context to get oriented.

For the precise boundary between proved, dynamically checked, trusted, and
unsupported claims, see [Soundness boundaries and the trusted computing base](soundness).

| Concept | What it means in Aeon |
|---|---|
| **Refinement types** | Types can carry a logical predicate: `{x:Int \| x > 0}` is the type of positive integers. Preconditions and postconditions live in the type itself and are checked statically by an SMT solver. |
| **Specifications as types** | A function's contract is its type. Once `withdraw : (balance:Int \| balance >= 0) -> (amount:Int \| amount <= balance) -> {r:Int \| r >= 0}` type-checks, the contract is proved — no runtime assertion, no test required. |
| **Immutability** | There is no assignment. `let x := 5` introduces a fresh binding for `x` in the scope that follows; the binding cannot be updated in place. |
| **Currying and space application** | Multi-argument functions are nested single-argument functions. You apply them with whitespace: `add 2 3` is `(add 2) 3`. Partial application is automatic. |
| **Expression-oriented** | Every construct is an expression and returns a value, including `if ... then ... else`. The last expression of a block is the block's value, so there is no separate `return` statement. |
| **No exceptions, no `null`** | Errors are not raised. Failure is modelled with inductive types (`Maybe a`, `Either a b`) or, when possible, ruled out by refinement types so the failure case becomes unrepresentable. |
| **Inductive types and pattern matching** | Data is defined with `inductive` (a sum of named constructors, each carrying typed fields), and destructured with `match ... with`. All constructors must be covered. |
| **Functional, not object-oriented** | There are no classes, methods, or inheritance — only functions and inductive types. Behaviour is composed by passing functions, not by overriding. |
| **Explicit polymorphism** | Generics are introduced with `forall t : B, ...` and applied at the call site with braces, e.g. `id{Int}`. Type abstractions in the body use `Λ` (capital lambda). |
| **Parametric refinements** | A function can be polymorphic over a refinement *predicate*, not just over a type. This lets one definition preserve whatever invariant the caller's arguments happen to satisfy. |
| **Synthesis is a language feature** | `?hole` is a legal expression. The compiler can search for an expression of the surrounding type, optionally guided by `@minimize` / `@maximize` decorators, training data, or natural-language prompts. |
| **Surface syntax** | Top-level definitions use `def`; local bindings use `let`. Function types use `->` (or the Unicode `→`). Comments begin with `#`. |
| **Entry point** | A function `main` returning `Unit` is the program's entry point. Side effects come from primitives like `print` or through the FFI. |
| **Python FFI** | Aeon is implemented as a Python interpreter, so it ships with a direct bridge to Python: `native "expr"` evaluates a Python expression, and `native_import "module"` pulls in a Python module (numpy, sklearn, etc.). The bridge is not statically type-checked, so an incorrect annotation surfaces at runtime. |

### Runtime verification

Aeon normally checks refinement types statically with the SMT solver. Runtime
verification is an opt-in safety net for values crossing trusted boundaries,
especially `native` expressions and Python FFI code:

```bash
uv run python -m aeon --runtime-verification program.ae
```

When enabled, Aeon checks refined function arguments and results as the program
runs. A violation raises `ContractViolationError` and reports whether the
caller supplied an invalid argument or the callee returned an invalid result.
This is useful for native implementations whose bodies Aeon cannot type-check,
and for catching mismatches in an FFI annotation.

Runtime verification does not replace static verification or prove arbitrary
code: it checks only executions that actually occur, and it adds execution
overhead. It is disabled by default. The old `--contracts` spelling remains
accepted as a compatibility alias, but new scripts should use
`--runtime-verification`.

Predicates marked `uninterpreted` remain abstract; runtime verification cannot
evaluate such predicates and therefore does not turn them into executable
runtime checks.

## The Aeon interpreter

See also the [Aldrich typestate case studies](aldrich-typestate.md) for statically
rejected protocol and ownership bugs with corrected Aeon counterparts.

See the [LiquidHaskell compatibility suite](liquidhaskell-compatibility.md)
for attributed Aeon ports, acceptance/rejection tests, and stability classifications.

Aeon is implemented as an interpreter written in Python. Despite being slow, it allows us to design [FFI interfaces](#FFI) with Python, supporting the vast ecosystem that Python offers (from numpy to sklearn or tensorflow).

Aeon can be executed directly from PyPI using [uvx](https://github.com/astral-sh/uv):

`uvx --from aeonlang aeon file.ae`

### Exit codes

The interpreter exits with a distinct code per error category, so scripts and
CI can react to *what* failed (defined in `aeon.facade.exit_codes`):

| Code | Meaning |
|------|---------|
| 0 | Success |
| 1 | Failing `--test` properties/examples, or an internal crash |
| 2 | Synthesis finished without finding a solution |
| 3 | Syntax error |
| 4 | Import error |
| 5 | Type mismatch |
| 6 | Unification error |
| 7 | Kind mismatch |
| 8 | Unknown name or variable |
| 9 | Method resolution error |
| 10 | Missing typeclass instance |
| 11 | Comparison on a non-orderable type |
| 12 | Linearity error |
| 13 | Core type-checking error |
| 14 | Invalid refinement predicate |
| 15 | Undecidable refinement (under `--strict-decidable`) |
| 16 | Other compiler error |

When several errors are reported, the exit code reflects the first one.

## Hello World

If your aeon file contains a function named `main`, it will be the entrypoint to the program.

```
def main (args:Int) : Unit :=
    print "Hello World"
```

Main returns Unit, which is the singleton type. It can be used like void in C.

> args should be an array of strings. This is not yet implemented.

`print`receives a string and returns Unit, allowing it to be used inside a main block. Just like in Scala, the last value of a block is its return value.

## Basic Syntax

### Comments

Just like in Python, any line starting with # is a comment. (The one exception
is `#[`, which opens an array literal — see below.)

### Literals

|   Type | Literals                            |
| -----: | :---------------------------------- |
|   Unit |                                     |
|    Int | ..., -2, -1, 0, 1, 2, ...           |
|  Float | ..., -2.0, -1.0, 0.0, 1.0, 2.0, ... |
| String | "", "a", "ab", ...                  |
|   List | `[]`, `[1, 2, 3]`, `[[1, 2], [3]]`  |
|  Array | `#[]`, `#[1, 2, 3]`                  |

#### Collection literals

Following Lean, `[1, 2, 3]` is a `List` literal and `#[1, 2, 3]` an `Array`
literal (`import List` / `import Array` to bring the types into scope). They
desugar to the library constructors — `[1, 2, 3]` to
`List.cons 1 (List.cons 2 (List.cons 3 List.nil))` and `#[1, 2, 3]` to
`Array.mk_concat (Array.mk_2 1 2) (Array.mk_1 3)` — and element types
are inferred. An empty literal (`[]` / `#[]`) is fine where the element type is
known (e.g. from an annotation: `let e : (List Int) := []`).

`Array` is a **linear type** (multiplicity 1): bind with `let 1 xs := …` and
consume each array exactly once. See [Linear `Array` buffers](array) for the
transform/read/copy API and how `Cuda.upload_*` consumes host arrays.

`[` is always a list literal — type application uses braces (`f{Int}`), so the
two never collide.

### Expressions

Aeon supports most operators that exist in mainstream languages.

```
let price := 100;
let total := price + (price * tax / 100);
let eligible := (age >= 18) && (score > 50);
let discount := if price > 50 then 10 else 0;
true
```

#### Unicode operators

Following Lean, several operators accept a Unicode spelling in addition to their
ASCII form. The two are exact aliases — they parse to the same term, so you can
mix and match freely:

| ASCII | Unicode | Meaning |
|---|---|---|
| `!=` | `≠` | inequality |
| `<=` | `≤` | less-or-equal |
| `>=` | `≥` | greater-or-equal |
| `->` | `→` | function-type arrow |
| `=>` | `⇒` or `↦` | lambda / match-branch arrow |

```
def classify : (n:Int) → Int := fun n ↦ if n ≤ 0 then 0 else 1;
```

Boolean implication keeps its ASCII spelling `-->`. (Equality is written `=`, and
definitions use `:=`.)

The formatter (`aeon --format`) normalizes to the Unicode spellings on output, so
`a >= b` and `fun x => ...` are reformatted to `a ≥ b` and `fun x ↦ ...` (Lean's
mapsto arrow).

Function application uses spaces. Multiple arguments group to the left:
`f x y` means `(f x) y`. An application used as an argument needs grouping:
`f (g x)`.

```
open Math
# ...
let result := Math_max 10 20;
```

Arithmetic operators work on both integers and floats:

```
let celsius := 36.6;
let fahrenheit := celsius * 1.8 + 32.0;
```

#### Operator sections

An infix operator wrapped in parentheses (with no spaces) is a first-class
value — its underlying (polymorphic) function:

```
let eq : (x:Int) -> (y:Int) -> Bool := (=);
let plus3 := (+) 3;
```

Sections exist for `(=)` (or `(==)`), `(!=)`/`(≠)`, `(<)`, `(<=)`/`(≤)`, `(>)`,
`(>=)`/`(≥)`, `(+)`, `(-)`, `(*)`, `(/)`, `(%)`, `(&&)`, and `(||)`.

## Functions

```
def add (x:Int) (y:Int) : Int := x + y;

def add : (x:Int) -> (y:Int) -> Int := fun x => fun y => x + y;
```

The above top-level definitions are equal to each other. The first version defines a function that takes two arguments, and has them available directly in the body. The second version defines an object of type function from int, to a function from int to int (curried, like Haskell), and defines that object using nested lambda functions.

`fun x => x + 1` is an anonymous lambda function (using Lean 4's `fun ... =>` syntax). The argument may be annotated with its type by wrapping it in parentheses: `fun (x:Int) => x + 1`.

### Application pipelines

Aeon supports Lean's low-precedence application operators, in expressions and
types:

```
f <| g <| x        # f (g x), grouping to the right
x |> g |> f        # f (g x), grouping to the left
List <| List Int   # List (List Int)
Int |> List |> List # List (List Int)
```

Ordinary application and arithmetic bind more tightly than these operators:
`f a <| x + 1` means `f a (x + 1)`. With mixed directions, `f <| x |> g`
means `f (g x)`, and `x |> f <| y` means `(f x) y`.

See [Lean's application reference](https://lean-lang.org/doc/reference/latest/Terms/Function-Application/#pipeline-syntax)
for the pipeline notation.

### The `$` operator

The `$` operator provides right-associative, low-precedence function application, similar to Haskell:

```
print $ int_to_string $ add 2 3    # equivalent to print (int_to_string (add 2 3))
```

When used with parametrically refined functions, `$` preserves refinements through the application chain.

### Reflecting function bodies into return types (`_`)

By default a top-level function is opaque to the solver: at a call site only its
declared return type is known, and the body is treated as an uninterpreted symbol.
Write `_` as the refinement of a function's return type to *reflect* the body into
the predicate, making the post-condition visible to the SMT solver everywhere the
function is called.

Example:

```
def inc (x:Int) : {y:Int | _} := x + 1;
def witness (x:Int) : {v:Int | v > x} := inc x;
```

`_` expands to `y = x + 1`, so `inc`'s return type becomes `{y:Int | y = x + 1}`.
The proof for `witness` then succeeds because the solver knows `v = x + 1` at the
call site, hence `v > x`.

`if`-then-`else` bodies are reflected too, lowering to `ite` in the predicate, and
`_` can be combined with manual conjuncts:

```
def abs (x:Int) : {y:Int | _} := if x < 0 then (0 - x) else x;
def double_nat (x:{v:Int | v >= 0}) : {y:Int | _ && y >= 0} := x + x;
```

Recursive functions can also be reflected. Supply a well-founded termination
metric (a unary integer function can infer its argument as the metric):

```aeon
def count (n:Int | n >= 0) : {r:Int | _} decreasing_by [n] :=
  if n = 0 then 0 else count (n - 1) + 1;
theorem step (n:Int | n > 0) : count n = count (n - 1) + 1 := by smt;
```

Aeon checks termination independently of the function's reflected equation.
Exhaustive datatype matches are reflected using constructor tests and field
selectors. Proof by Logical Evaluation (PLE) adds equations for calls whose
input preconditions and branch guards follow from the available facts, retaining
recursive calls on unknown inputs as logical function applications. This works
on symbolic constructor cases as well as concrete values. Unfolding is bounded;
reaching a limit leaves a proof obligation to be discharged, rather than
accepting it.

Reflection does not invent an induction hypothesis. Use `induction` (or a
terminating recursive lemma) for properties that require induction. See
[`examples/syntax/recursive_reflection.ae`](https://github.com/alcides/aeon/blob/master/examples/syntax/recursive_reflection.ae)
for a reflected reverse function and its length-preservation proof.

Native/uninterpreted bodies, higher-order bodies, and locally recursive bindings
cannot be reflected. Pure local value bindings are inlined. `_` can still be
combined with manually stated refinements; those properties are checked too.

Before SMT solving, Aeon also simplifies generated verification constraints (boolean identities, redundant equalities, and repeated trivial structure), which helps both solver performance and error-message readability.

## Types

See [Typeclasses](typeclasses.md) for automatic instance selection, superclass
constraints, constructor-polymorphic methods, and checked method contracts.

Type applications can be written without outer parentheses: `List Int`,
`Array Bool`, or `Pair Int Bool`. Parenthesized forms remain valid. Group
nested applications as `List (List Int)`, or use `List <| List Int`.

```
import List;
def empty : {xs:List Int | xs = List.nil && List.size xs = 0} := List.nil;
```

Types in Aeon can be very expressive. In refined types, `where` can be used interchangeably with `|`:

```
let count : Int := 5;
let count : {n:Int | n > 0} := 5;            # 0 would raise a type error!
let count : {n:Int where n > 0} := 5;        # equivalent to the above

def divide (num:Int) (den:Int | den != 0) : Int :=
    native "num // den";

def withdraw (balance:Int | balance >= 0) (amount:Int | amount > 0 && amount <= balance)
    : {result:Int | result >= 0} :=
    balance - amount;
```

Aeon infers the most precise type it can for each binding:

```
let balance := 1000;                          # inferred: {balance:Int | balance = 1000}
let remaining := withdraw balance 200;        # inferred: {remaining:Int | remaining >= 0}
```

## The decidable fragment

Aeon discharges every refinement proof obligation with the SMT solver z3. Liquid
Types are designed so the predicates stay inside a **decidable** logical
fragment, where z3 is a true *decision procedure*: it always answers
`sat`/`unsat`, so the type checker's verdict is reliable. That fragment is:

- **quantifier-free linear arithmetic** over `Int` and `Float` (QF_LIA / QF_LRA),
- **equality with uninterpreted functions** (EUF) — measures, datatype
  projections, and reflected function bodies become uninterpreted symbols, and
- the **predicate abstraction** that Liquid-type (Horn-clause) inference layers
  on top.

When a refinement steps *outside* this fragment, z3 becomes **incomplete**: it
can return `unknown` or time out, and a program that verified yesterday may
start failing for no visible reason. To make this failure mode visible, Aeon
classifies every refinement predicate and emits a located **warning** naming the
offending construct (and the option `--strict-decidable` turns those warnings
into errors). On the command line the warning is printed to stderr; in the
editor it surfaces through the language server as a `Warning`-severity
diagnostic on the offending span.

### In the fragment (no warning)

| Construct | Examples |
|---|---|
| Boolean / relational structure | `&&`, `\|\|`, `!`, `-->`, `=`, `!=`, `<`, `<=`, `>`, `>=`, `if`/`ite` |
| Linear arithmetic | `x + y`, `x - y`, `2 * x`, `x * 3`, `x / 4`, `x % 2` (multiplication, division, or modulo where at least one side is a **constant**) |
| Uninterpreted functions | measures, datatype projections, reflected/`native` functions applied in a predicate (live in EUF) |
| Predicate abstraction | inference holes for `Int<p>` / `forall <p>` parametric refinements |
| Set operations | `Set_mem`, `Set_cup`, `Set_cap`, `Set_sub`, ... |

### Out of the fragment (warned about)

| Construct | Why | Example |
|---|---|---|
| Nonlinear multiplication | product of two unknowns is undecidable | `{v:Int \| v = x * y}` |
| Non-constant division | division by a non-constant divisor is nonlinear | `{v:Int \| v = x / y}` |
| Non-constant modulo | modulo by a non-constant divisor is nonlinear | `{v:Int \| v = x % y}` |
| Exponentiation | no native z3 theory | `x ** y` |
| Quantifiers | leave the quantifier-free fragment | `forall`, `exists` inside a predicate |

The surface refinement language has no exponentiation operator or in-predicate
quantifiers today, so in practice the warnings you will see are the nonlinear
arithmetic ones; the rest are documented and detected defensively.

To stay in the fragment, keep at least one factor of a product (or a divisor)
constant, or model the relation with an **uninterpreted function** declared via
`native` — z3 then reasons about it by equality (EUF) instead of trying to
interpret the nonlinear operation.

```
# Warns: x * y is a product of two variables.
def mul (x:Int) (y:Int) : {v:Int | v = x * y} := x * y;

# No warning: one factor is constant (linear).
def double (x:Int) : {v:Int | v = x * 2} := x * 2;
```

## Modules and Imports

Aeon has a Lean-style module system. Each `.ae` file is a module whose name matches the file name (without extension). There are three forms of import:

### Qualified import

```
import Math
```

After a qualified import, names from the module are accessed via dot syntax: `Math.pow 2 3`. The dot syntax is desugared internally to `Math_pow`.

### Selective import

```
import Math (pow, abs)
```

This imports only the listed names, making them available unqualified.

### Open import

```
open Math
```

This brings all names from the module into scope unqualified.

### Module resolution

Modules are resolved by searching (in order):

1. The current directory
2. The `libraries/` directory bundled with Aeon
3. Directories listed in the `AEONPATH` environment variable

Import results are cached by resolved path, and circular imports are detected and raise an error.

## Polymorphism

Aeon supports parametric polymorphism using `forall`:

```
def id : forall t : B, (x : t) -> t := Λ t : B => fun x => x;
```

The kind `B` represents base types, and `*` represents all types. Type abstraction is introduced with `Λ` (capital lambda) and `=>`.

### Parametric Refinements

Aeon supports refinement polymorphism, allowing a refinement predicate to be abstracted over. This is useful when a function preserves a refinement without needing to know what the refinement is.

#### Implicit style (inferred)

When a type variable appears with `<p>`, Aeon infers the refinement quantifier automatically:

```
def clamp : (x : Int<p>) -> (lo : Int<p>) -> (hi : Int<p>) -> Int<p> :=
    fun x => fun lo => fun hi => if x < lo then lo else if x > hi then hi else x;
```

The predicate `p` is inferred. Whatever refinement the caller's arguments satisfy, the result is guaranteed to satisfy it too:

```
def main (args:Int) : Unit :=
    temp : Int | temp >= 0 := 50;
    lo : Int | lo >= 0 := 10;
    hi : Int | hi >= 0 := 100;
    result : Int | result >= 0 := clamp temp lo hi;  # refinement preserved!
    print result;
```

#### Explicit style

You can write the refinement quantifier explicitly with `forall <p : T -> Bool>` and introduce it with `Λ`:

```
def wrap : forall t : B, forall <p : t -> Bool>, (x : t | p x) -> {v : t | p v} :=
    Λ t : B => Λ <p : t -> Bool> => fun x => x;

def main (args:Int) : Unit :=
    score : Int | score > 0 := 42;
    safe_score : Int | safe_score > 0 := wrap{Int}{|fun n => n > 0|} score;
    print safe_score;
```

#### Type and refinement application

Type application uses braces: `f{Int}` instantiates a `forall t : B` parameter at
`Int`. A refinement parameter (`forall <p : T -> Bool>`) is supplied with
`{|predicate|}`:

```
wrap{Int}{|fun n => n > 0|} score
```

### Inductive types with parametric refinements

Inductive types can also carry abstract refinement parameters, allowing the same data structure to enforce different invariants depending on context:

```
inductive Container forall <p : Int -> Bool>
| mk (value:Int) : Container
```

## Inductive Types and Pattern Matching

Aeon supports user-defined inductive (algebraic) data types with Lean-style `match` expressions.

### Defining inductive types

```
inductive IntList
| empty : IntList
| cons (hd:Int) (tl:IntList) : IntList
```

Each constructor is declared with `|`, followed by its name, arguments, and return type.

### Pattern matching

Use `match ... with` to destructure inductive values:

```
def len (l:IntList) : Int :=
    match l with
    | empty => 0
    | cons hd tl => 1 + (len tl);
```

Each branch binds the constructor's fields by position. The `match` expression is lowered internally to the inductive eliminator (e.g. `IntList_rec`), so all constructors must be covered.

When printing compiled expressions or synthesis results, Aeon reconstructs
`match` expressions from fully applied inductive eliminators. This also works
for directly written calls and calls produced by synthesizers. For example,
`Candidate_rec c (fun ignored => 0) 1` prints as:

```aeon
(match c with
    | Candidate.first _ => 0
    | Candidate.second => 1)
```

Named handlers become branch applications to the pattern variables. Computed
handlers use typed local bindings when needed to preserve eager evaluation
order. Partial applications remain function applications. Parentheses delimit
nested matches so the printed expression can be parsed again.

### Measures

Inductive types can declare measure functions with `+`. A measure is a
logic-level function over a value of the datatype; it is used in refinements,
not evaluated by the Aeon runtime. Constructor result refinements state the
facts that clients may use about it:

```
inductive MList a
| empty : {e:(MList a) | len e = 0}
| cons (x:a) (y:(MList a)) : {z:(MList a) | len z = (len y + 1)}
+ len (m:(MList a)) : Int
```

A constructor may define each declared measure once on its result. For
example, `len z = len y + 1` uses the length of the tail to define the
length of the new list. Boolean measures can also be written as `present z`
or `!present z`. Put conditions on constructor inputs in the field types.
For instance, `mk (n:{x:Int | x = 0}) : Box` requires the caller to supply
zero. Writing `mk (n:Int) : {b:Box | n = 0}` would let a caller pass any
integer and then conclude it was zero, so Aeon rejects it.

Aeon checks additional claims after substituting the measure equations.
When a measure declares a refined range, each constructor must give an
equation that satisfies that range. The checker may use the declared
ranges of measures on fields as induction hypotheses. It conservatively
rejects obligations it cannot establish during inductive expansion.

For conventional structural size measures (`size`, `length`, `len`, or a
type-qualified form such as `List_size`), Aeon also reflects the datatype in
the SMT solver and gives the measure its structural equations: an empty
constructor has size zero, and a non-empty constructor has one plus the sizes
of its recursive fields. Other measures are logical symbols: give their
meaning through the constructor refinements, as `len` is above. They do not
introduce quantified axioms.

### Recursive functions and termination

Write a `decreasing_by` clause when a recursive function's termination metric
is not obvious. The metric is a lexicographic list of integer expressions:

```
def depth (n:{v:Int | v >= 0}) : Int decreasing_by [n] :=
    if n = 0 then 0 else depth (n - 1)
```

Aeon checks every recursive (and mutually recursive) call decreases the
metric lexicographically and that the call metric is non-negative. Once this
is checked, the recursive call may use its declared refined result—the
induction hypothesis needed by recursive specifications.

For simple integer recursion Aeon may infer a metric, but `decreasing_by` is
the reliable way to record the proof. In a `match` branch, the constructor's
result refinement is also available to the termination checker. This supports
structural metrics when the recursive field carries the required lower bound:

```
inductive Nat
| zero : {n:Nat | size n = 0}
| succ (p:{q:Nat | size q >= 0}) : {n:Nat | size n = size p + 1}
+ size (n:Nat) : Int

def depth (n:Nat) : Int decreasing_by [size n] :=
    match n with
    | zero => 0
    | succ p => depth p + 1
```

If no well-founded metric can
be established, Aeon does *not* assume the recursive function's refined return
type at its recursive calls; it only uses the underlying type. Thus unchecked
recursion cannot establish an arbitrary refinement, though it may still fail
to terminate when evaluated. Aeon deliberately provides no quantified
induction axioms: open lemmas such as `forall xs. length (append xs ys) = ...`
need an explicit, terminating proof function or future induction support.

<a name="FFI"></a>

## Foreign Function interfaces

Aeon supports interacting with the Python interpreter via the following functions:

```
native : forall a:*, String -> a
native_import : forall a:*, String -> a
```

You can use `native` to evaluate any Python expression:

```
let pi : Float := native "3.14159265";
let primes : List := native "[2, 3, 5, 7, 11]";
```

Using `native` allows you to embed any Python expression as an Aeon value. Note that this is not type-checked statically, so an incorrect type annotation will crash at runtime.

`native_import` allows importing Python modules directly:

```
let numpy := native_import "numpy";
```

For a step-by-step guide to wrapping a whole Python package — covering opaque types, designing refinements, uninterpreted functions, and the axiom-by-`native` pattern — see [Writing FFI bindings for a Python package](ffi).

For a worked case study of taming two especially error-prone modules — turning `KeyError`, ignored exit codes, and shell injection into compile-time errors — see [Typed bindings for `os` and `subprocess`](os-subprocess). The same treatment for HTTP — mandatory timeouts, status codes you can't ignore — is in [Typed bindings for `requests`](http). For combining refinements with **linear types** (QTT) to make resource lifecycles state-safe — commit-xor-rollback, close exactly once — see [State-safe sqlite3 with `Database`](database), [linear `Array` buffers](array), [explicit CUDA device memory](cuda), and [typestate protocols](typestate-protocols) (`Lock`, `Reader`, `Writer`, `Email`, `Downloader`, `Order`, `Stack`, `Deque`, `Iterator`). The same pairing for **safe parallel computation** — join/shutdown exactly once, positive worker counts, size-preserving `par_map`, proven `halves` splits — is in [Fork/Join parallelism with `ForkJoin`](forkjoin).

## Libraries

The standard library lives in `aeon/libraries/`. Import with `import M`, `open M`, or
selective `import M (f, g)`. Each module is documented in its `.ae` source and
rendered to HTML by `python -m aeon --doc`. Use `@doc("description")` on a
definition to supply its documentation and guide LLM synthesis:

```aeon
@doc("Adds one to an integer.\nx: The input integer.\nreturns: The input plus one.")
def increment (x:Int) : Int := x + 1;
```

`@doc` accepts exactly one string literal. Its text takes precedence over preceding
`#` comments; comments remain the documentation source when `@doc` is absent.
Argument descriptions (`x: ...`) and return descriptions (`returns: ...`) work
in either source. `@doc` replaces the former `@prompt` decorator.

### Generated reference

The full HTML reference — types, functions, refinements, and `@example` blocks — is
published under [stdlib/](stdlib/). Regenerate locally:

```bash
uv run python scripts/build_stdlib_docs.py
# writes docs/stdlib/*.html and docs/stdlib/index.html
```

The generated files are gitignored; they are produced from source by the
`Docs` GitHub Actions workflow and published alongside the rest of this site.

### Guides (narrative + lifecycle)

| Module | Focus | Guide |
|--------|-------|-------|
| `Array` | Linear host buffers, `size` refinements, `@llvm`/`@gpu` sized kernels | [array.md](array) |
| `DataFrame` | Linear pandas frames + Array column bridge | [dataframe.md](dataframe) |
| `Cuda` | Linear GPU buffers; kind/access/shape/shared/warp/status proofs | [cuda.md](cuda) |
| `Database` | Linear sqlite3 connections/transactions | [database.md](database) |
| `ForkJoin` | Linear pool/futures, safe parallel splits | [forkjoin.md](forkjoin) |
| `Lock` / `Reader` / `Writer` / `Email` / `Downloader` / `Order` / `Stack` / `Deque` / `Iterator` | Typestate protocols (LiquidJava ports) | [typestate-protocols.md](typestate-protocols) |
| `Http` | Typed `requests` wrapper | [http.md](http) |
| `OS` / `Subprocess` | Typed process and filesystem bindings | [os-subprocess.md](os-subprocess) |

### Module index

Core and data:

- **Array** — linear contiguous sequences (`#[]` literals)
- **Buffer** — mutable Int buffers for `@llvm` / `@gpu` kernels
- **List** — persistent linked lists (`[]` literals)
- **Map**, **Set**, **Pair**, **Tuple**, **Maybe**
- **String**, **Math**, **Num**, **Random**, **RandomKernels** (LCG for `@llvm`)
- **Matrix**, **Tensor**, **Image**, **Color**
- **ArrayKernels** — sized `map_n_*` helpers for LLVM
- **LoopKernels** — `fold_n_int` indexed loops for LLVM


Systems and I/O:

- **Cuda** — explicit CUDA Driver API (separate from `@gpu`); memory kind, access mode, 2-D launch, shared/warp, Status
- **Gpu** — tensor kernels imported by `@gpu`
- **Database** — sqlite3 with linear transactions
- **ForkJoin** — thread pools with linear futures and size-safe splits
- **Lock**, **Reader**, **Writer**, **Email**, **Downloader**, **Order**, **Stack**, **Deque**, **Iterator** — typestate protocols
- **Http**, **OS**, **Subprocess**, **Path**, **Socket**, **Sys**
- **Json**, **Args**

Machine learning (`Learning*`, **Models**, **NN**, **Statistics**, **Plot**, **Dace**, …), benchmarks (**PSB2**), and testing (**Testing**, **PropTesting**, **Certify**) are available but evolve quickly — see source comments and examples under `examples/`.

The generated [stdlib index](stdlib/) is the authoritative per-symbol catalogue when a module has no separate guide.

## Command-line options

|   Flag | Description                                                                   |
| -----: | :---------------------------------------------------------------------------- |
|     -d | Prints debug information                                                      |
|     -t | Prints timing information about the different steps of the compiler           |
| -l, --log | Sets the log level (TRACE, DEBUG, INFO, WARNINGS, ERROR, CRITICAL, etc.)  |
| -f, --logfile | Exports the log to a file                                              |
| -n, --no-main | Disables introducing hole in main                                     |
| --check | Typechecks, including refinements, without synthesis, runtime evaluation, or LLVM compilation; allows holes |
| --strict-decidable | Treats out-of-fragment refinements (nonlinear arithmetic, ...) as errors — see [The decidable fragment](#the-decidable-fragment) |
| --runtime-verification | Checks supported parameter and result refinements at runtime; see [Soundness boundaries](soundness) |
| --trust-report | Reports explicit axioms and refined native bindings in the trusted computing base |
| --trust-for FUN_NAME | Restricts `--trust-report` to assumptions reachable from a function |
| --test | Runs every `@property` and `@example` as a test and reports pass/fail        |
| --seed | Random seed for `--test` input generation (reproducible for a fixed seed)    |
| --input-synthesizer | PBT input backend; repeat to mix backends round-robin (default: `random_search`) |
| --doc  | Generates HTML documentation from the source file                            |
| --doc-output | Output path (file or directory) for the generated `--doc` HTML          |
| -s, --synthesizer | Selects a synthesizer — see [Synthesizers](synthesizers) for a full list and descriptions |
| --synthesis-format | Selects the output format for synthesized holes (default, json)      |
| --budget | Time budget for synthesis in seconds (default: 60)                          |
| --format | Prints a pretty-printed version of the code to stdout                       |
| --fix | Reformats the source file in place using the pretty printer                    |
| --export | Prints a stand-alone, pure-Python version of the named function — see [Exporting to Python](#exporting-to-python) |
| -lsp, --language-server-mode | Runs aeon in [Language Server Protocol mode](language-server.md) |
| --tcp | Specifies the TCP port or hostname:port for the LSP server                     |

Use `aeon --check file.ae` to validate a program without executing it or filling
holes. Normal refinement verification still applies: a specification whose
proof depends on a missing implementation may still be rejected. Compile-time
evaluation of closed refinement expressions is unchanged. `--check` and `--test`
are mutually exclusive.

Unresolved holes also defer missing linear uses, but do not excuse already
duplicated or erased runtime uses. Completed candidates must pass the exact
linearity check; `--check` does not establish properties of a missing body.

## Synthesis

Aeon supports the automatic synthesis of incomplete code. Take the following example:

```
def next_even (n:Int | n >= 0) : {r:Int | r > n && r % 2 = 0} :=
    (?hole : Int);
```

This function is incomplete: there is a hole in the program (`?hole`). When you run this program with a synthesizer, Aeon will search for an expression to replace the hole with, that satisfies the refined return type.

Because liquid types are limited, you can define your target function using decorators. The following decorators are available for guiding synthesis:

### Optimization decorators

```
@minimize(approx 3.0 - 5.0)
def approx (x:Int | x > 0) : Float :=
    (?hole : Float);
```

- `@minimize(expr)` — minimize the given expression, also extracts training data when the expression matches `f(args) - expected`
- `@maximize(expr)` — maximize the given expression (internally converted to minimization)
- `@minimize_int(expr)` — minimize an integer expression
- `@maximize_int(expr)` — maximize an integer expression
- `@minimize_float(expr)` — minimize a float expression
- `@maximize_float(expr)` — maximize a float expression
- `@multi_minimize_float(expr)` — multi-objective float minimization

### Expression-size objective

Use `@minimize_size` without arguments to minimize the size of the expression
inserted into a hole:

```aeon
@minimize_size
def double (x:Int) : {r:Int | r = x + x} := x * (?hole : {v:Int | v = 2});
```

```bash
python -m aeon --no-main --budget 5 -s enumerative examples/synthesis/minimize_size.ae
```

Here `2` is a valid replacement with size **1**. The existing `x *` and the
function's parameter are outside the hole and do not contribute to its score.
For a definition with several holes, the objective sums the sizes of their
replacements; holes in other definitions are excluded. Use `gp` or
`random_search` to optimize several holes jointly.

Size is the number of nodes in the replacement's **core expression tree**:
each variable, literal, application, lambda, conditional, binding, annotation,
and type/refinement wrapper counts once. Types, source locations and
termination metadata do not count. For example, `f x` has three nodes (an
application and two variables). A synthesized lambda counts, whereas an
existing lambda around the hole does not. This is a static score and does not
execute the candidate.

Backends that rank or enumerate candidates support this objective; see the
[specification matrix](synthesis-specifications.md) for their limits. Fixed tactic
steps/scripts reject size optimization because they do not generate
ranked alternatives. Search minimizes size among the valid candidates it finds
within its budget; it does not prove global minimality.

The decorator composes with numeric, CPU-time, energy, example and property
objectives. These form a Pareto trade-off: size is another objective, rather
than a tie-breaker that takes effect only after all example/property errors
reach zero. Refinement types remain hard validity requirements.

### Resource-use objectives

These add extra minimization objectives alongside numeric ones (for example `@minimize_int`). The synthesizer measures how expensive it is to **evaluate** the given expression for each candidate; the expression’s *value* is ignored, so its static type is unconstrained.

- `@minimize_cputime(expr)` — fitness is CPU time in seconds for evaluating `expr` (`time.process_time()` around the evaluation).
- `@minimize_energy(expr)` — fitness is energy in joules for evaluating `expr`. Uses readable Linux powercap RAPL counters when available; otherwise a CPU-time proxy (`cpu_time ×` a fixed watt estimate) so cheaper candidates still score better.

See `examples/synthesis/cputime_energy.ae` for a program that combines correctness and resource objectives.

### Data-driven decorators

- `@csv_data("1.0,2.0,3.0\n4.0,5.0,12.0")` — provide inline CSV training data (last column is expected output)
- `@csv_file("data.csv")` — load training data from a CSV file

Cells follow the declared parameter and result types: `Int`, `Float`, `Bool`,
and `String`. Numeric results use squared-error loss; Boolean/string results
use mismatch counts. Both decorators also expose exact input/output rows to
example-driven synthesizers. See the [support matrix](synthesis-specifications.md)
for exact-fit versus regression behavior and property-to-example conversion.

### Worked examples (`@example`)

`@example(assertion)` attaches a concrete, `Bool`-valued assertion about a
function — usually an equality between a fully-applied call and its expected
result. A single annotation serves three purposes at once:

```aeon
# Absolute value of an integer.
@example(my_abs (0 - 3) = 3)
@example(my_abs 5 = 5)
def my_abs (x : Int) : Int := if x < 0 then 0 - x else x;
```

- **Documentation** — the assertion is rendered next to the function by
  `--doc`, giving every function a worked, machine-checked example.
- **Test** — `--test` evaluates the assertion and requires it to hold,
  reported alongside `@property` results.
- **Synthesis specification** — when the body is a hole `?`, each example
  contributes a `minimize (if assertion then 0 else 1)` objective, so a
  fitness-based synthesizer is driven to satisfy every example
  (programming-by-example). A numeric `f(args) = expected` example is also
  recorded as a training point for the `decision_tree` synthesizer, which can
  learn a function directly from its examples.

```bash
aeon --test examples/pbt/examples_decorator.ae   # check every @example
aeon --doc  examples/pbt/examples_decorator.ae   # render them into HTML
```

Property-based tests use the related `@property` decorator: it marks a
`Bool`-returning function expressing a universally quantified law, checked on
a finite sample of inputs generated from its (refinement-constrained) types.
Passing samples are not a proof of the law. It serves
both testing and synthesis:

- **Test** — `--test` generates the requested number of inputs, reports the first
  failure, and shrinks it to a smaller counterexample.
- **Synthesis specification** — when a property directly mentions a function
  whose body is a hole, runtime-fitness synthesizers generate one deterministic
  corpus before search and minimize the number of failing cases. The same corpus
  is reused for every candidate, so candidate scores are comparable. Properties
  compose with `@example` and explicit minimize/maximize objectives.

A property that mentions several independently synthesized functions is not used
as a per-function objective while the other holes remain open. Relational
properties over a `mutual` group continue to be checked jointly by the `contata`
co-synthesis acceptance oracle. Symbolic whole-program optimizers such as
`cpsat` likewise do not translate sampled runtime properties.

For standard-library examples using shared synthesis grammar walks, SMT string
completion, dependent bounds, ADTs and linear resources, see
[Synthesis-backed standard-library properties](stdlib-properties.md).

### Unit testing (`Testing` library)

A `@property` with **no arguments** is just a unit test: one concrete case the
runner evaluates once (use `@property(1)` so it runs a single time). The
`Testing` library gives this a readable vocabulary — every assertion returns a
plain `Bool`, so unit tests and property tests share the same combinators and
the same `--test` runner:

```aeon
open Testing
open Image

# Unit test — one concrete case.
@property(1)
def test_invert_black_is_white : Bool :=
    black := Image.mk 4 4 (Color.mk 0 0 0);
    assertEqual (Image.get_pixel (Image.invert black) 0 0) (Color.mk 255 255 255);

# Property — the colour channels are generated; the assertion must hold for all.
@property
def prop_solid_pixel_is_fill
    (r : {v : Int | v >= 0 && v < 256})
    (g : {v : Int | v >= 0 && v < 256})
    (b : {v : Int | v >= 0 && v < 256}) : Bool :=
    col := Color.mk r g b;
    assertEqual (Image.get_pixel (Image.mk 8 8 col) 0 0) col;
```

Dimensions are checked here with `Image.get_width` / `Image.get_height`, the
runtime accessors whose return type is refined to equal the static `width` /
`height` measures — so the same number the type system proves is the one you
read back at runtime.

Available assertions: `assertTrue` / `assertThat`, `assertFalse`, `assertEqual`,
`assertNotEqual`, the ordering family `assertLess` / `assertLessEqual` /
`assertGreater` / `assertGreaterEqual`, `assertClose` (floating-point tolerance),
and the combinators `both` / `allOf3` / `allOf4` / `allOf5` for grouping several
checks into a single test. See `examples/testing/image_tests.ae` for a full
suite that tests the Image library.

```bash
aeon --test examples/testing/image_tests.ae
```

### Synthesis control decorators

- `@allow_recursion` — allow recursion during synthesis
- `@error_fitness(value)` — set the fitness value to use when an exception occurs during synthesis
- `@doc("description")` — document a definition for `--doc` and guide LLM-based synthesis

#### Hiding a binding from synthesis

To keep a function or variable (such as a fitness/oracle helper) out of the
synthesizer's grammar, shadow it with a `Unit` binding in the hole's scope:

```aeon
def synth (x: Int) : Int := (let oracle := unit in (?hole : Int))
```

Inside the hole, `oracle` now has type `Unit`, so the type-directed grammar
never builds it into a candidate. This relies on ordinary lexical shadowing and
replaces the former `@hide` / `@hide_types` decorators.

## Exporting to Python

The `--export=FUN_NAME` flag prints a stand-alone, pure-Python version of a top-level
function to stdout. Aeon evaluates the function body to weak-head normal form (stripping
the type-level machinery that elaboration introduces) and then renders it as Python,
mirroring the choices the interpreter makes at runtime:

- `native "..."` strings are **inlined verbatim**, so the FFI code runs directly;
- operators, `if`/`then`/`else`, `let`, and currying are rendered to their Python equivalents.

```bash
uv run python -m aeon examples/fibonacci.ae --export=fib
```

```python
def fib(n):
    return (n if (n < 2) else ((fib)((n - 1)) + (fib)((n - 2))))
```

### Dependencies are bundled

The export includes every top-level binding the function transitively depends on, and
drops the rest — **except** `native_import` bindings, which are always kept (the `native`
strings that use them reference the imported modules by name, which is invisible to the
dependency analysis). Value bindings — constants, `native`, and `native_import` — are
emitted as module-level assignments so references resolve to the value itself, exactly as
the interpreter binds them. This makes FFI-backed exports runnable as-is:

```bash
uv run python -m aeon examples/ml/linear_regression.ae --export=predict
```

```python
numpy = __import__('numpy')

sklearn = __import__('sklearn')

def predict(model):
    return lambda x: (float(model.predict(numpy.array([[x]]))[0]))
```

### Holes are synthesized first

If the program still contains a `?hole`, synthesis runs **before** the export, so an
exported function whose body contains a hole is rendered with the synthesized result
substituted in. Given:

```
def f (x:Int) : {y:Int | y = x} := ?h;
```

```bash
uv run python -m aeon file.ae --export=f --budget 5
```

prints a fully concrete Python function — the hole is gone, replaced by whatever the
synthesizer found to satisfy `y == x` (e.g. `x + (x - x)`). Synthesis output is kept
off stdout so the printed result is pure Python.
