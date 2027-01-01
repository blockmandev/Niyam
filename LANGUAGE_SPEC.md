# Niyam language specification — v0.1

Status: implemented M1 v0.1 core deterministic fragment. Strict mode lowers validated source into a canonical topologically ordered typed IR (`niyam-ir-v1`, bound to `core-model-v1` with FIPS 180-4 SHA-256), independently validates the IR and its lowering correspondence in pinned Lean 4.19.0 (`proofs/Core.lean`, zero `sorry`, zero axioms), verifies all helper functions modularly via `Niyam.guard_modular` (supporting `U64`/`Bool` parameters and returns, zero-argument helpers, `let`, path-sensitive `if`/`else`, checked `+`/`-`/`*`/`/`/`%`, short-circuit `&&`/`||`, relational constraints, unbounded contract natural literals up to 64 digits, and library-mode `check`), and verifies closed `main` execution and contracts. The lexer/parser, AST-to-IR lowering, constant-result Rust emitter, pinned rustc/linker, Lean kernel, and host OS remain in the trusted base; native machine code is not formally verified. See UNIVERSAL_PROOFS.md and IMPLEMENTATION.md.

## 1. Semantic foundation

The mathematical reference model is the authority, not the Rust emitter. Formalize the core in Lean 4 with explicit syntax, well-formedness, typing, evaluation and safety predicates. Use natural/integer arithmetic in contracts and finite-width values in programs. The long-term type system will incorporate dependent refinements and linear resource ownership; v0.1 uses a small simply typed fragment with contracts, not a full dependent type theory.

For a well-formed pure function f, a valid input x satisfies its precondition. Determinism requires that if evaluation yields y and z for x then y = z. Totality additionally requires that an evaluation exists for every valid x. Partial correctness requires any result to satisfy the postcondition. These are separate obligations. A unique result alone does not establish a meaningful specification.

## 2. v0.1 surface syntax

Files use .nym. UTF-8 input; ASCII identifiers initially, case-sensitive. Whitespace and // comments are ignored outside tokens. Reserved keywords cannot be identifiers. Grammar (EBNF, whitespace omitted):

```ebnf
program  = { function } ;
function = "fn" ident "(" [ param { "," param } ] ")" "->" type
           [ "requires" expr ] [ "ensures" expr ] block ;
param    = ident ":" type ;
type     = "U64" | "Bool" ;
block    = "{" { "let" ident "=" expr ";" } expr "}" ;
expr     = or ;
or       = and { "||" and } ;
and      = eq { "&&" eq } ;
eq       = cmp [ ("==" | "!=") cmp ] ;
cmp      = sum [ ("<" | "<=" | ">" | ">=") sum ] ;
sum      = prod { ("+" | "-") prod } ;
prod     = unary { ("*" | "/" | "%") unary } ;
unary    = "!" unary | atom ;
atom     = integer | "true" | "false" | ident
         | ident "(" [ expr { "," expr } ] ")"
         | "(" expr ")" | "if" expr block "else" block ;
```

Integer literals are nonnegative decimal digits. No implicit coercion, overloaded operators, mutation, shadowing, recursion, loops, dynamic dispatch, allocation, IO or imports in v0.1. Functions have unique names; parameters and local bindings have unique names within the function. Calls are statically resolved including forward references. Reject cycles in the call graph. Require exactly one zero-argument main returning U64 or Bool for an executable; a library check can omit main. Operators are left associative except comparisons/equality, which are non-chaining; calls and atoms bind most tightly. Use explicit parentheses for clarity.

## 3. Types, values and evaluation

- U64 represents integers from 0 through 2^64 - 1. Bool has exactly true and false.
- +, -, * require U64 operands; no wrapping, saturation or undefined behavior. Proof obligations establish results in range. / and % require a nonzero divisor; quotient is floor division and remainder is in [0, divisor).
- Ordering requires U64. Equality compares operands of the same type. !, &&, || require Bool. if conditions are Bool; both branches must have the same type.
- Bindings are immutable; arguments and binary operands evaluate left to right; && and || short-circuit; only the selected conditional branch evaluates. Each call uses its own lexical environment. There is no ambient mutable state.
- Define a checked reference interpreter with explicit outcomes (value or semantic fault), never implicit host arithmetic overflow. For strict well-typed, verified programs all reachable semantic fault cases must be excluded. Diagnostics and host resource exhaustion are separate from the abstract language semantics.
- v0.1 termination follows from a finite AST and acyclic calls, not from a heuristic timeout. Compiler/solver limits may cause rejection but cannot create proof success.

## 4. Contracts

requires defaults to true; ensures defaults to true. Preconditions can reference parameters; postconditions can reference parameters and the reserved result variable. No body-local bindings or arbitrary foreign functions in contracts. Initially restrict contract expressions to literals, parameter/result references, comparisons, arithmetic, Boolean operators and if; no user function calls or block-local declarations. Contract arithmetic is natural-number mathematical arithmetic, with subtraction permitted only when nonnegative, division/remainder only when divisor is nonzero. Range of a parameter/result is inherited from its executable type. Define short-circuit semantics identically. Every reachable contract expression must itself be defined: reject unproved contract-definedness obligations. Literals in executable expressions must fit U64; contract literals need not.

For each function prove: precondition is defined on typed inputs; any valid input has a terminating defined body, including all reached callees' preconditions; postcondition is defined and true of its result. Check each function modularly with its callee contracts (all local callees independently proven in topological order via `Niyam.guard_modular`, without inspecting callee bodies at call sites). main must have satisfiable precondition at its unique empty input. Contradictory preconditions are rejected (`E_UNIVERSAL_RANGE`) and never allow a proof of main relying on an unfulfilled precondition. Contract natural literals are bounded at 64 canonical decimal digits (`E_LIMIT` beyond that) to prevent resource exhaustion while admitting literals above `U64` (`2^64 - 1`).

Example:

```niyam
fn add1(x: U64) -> U64
    requires x < 18446744073709551615
    ensures result == x + 1
{
    x + 1
}

fn main() -> U64 { add1(41) }
```

Reject add1(MAX_U64) on a reachable path. Reject unchecked x + 1 for all U64 x without a sufficient precondition or branch guard. Accept guarded division: if b == 0 { 0 } else { a / b }.

## 5. Proof and trust boundary

Strict mode proves properties directly against the canonical typed IR (`niyam-ir-v1`, bound to `core-model-v1` and SHA-256 hashed) serialized into `proofs/Core.lean`'s `IrProgram`. Each generated certificate proves `irCheckProgram irProgram = true` and `irLowerProgram irProgram = some [...]` by kernel reduction, binding every lowered helper and `main` expression to the formal IR-to-core lowering theorem `Niyam.ir_lower_program_correct`. `proofs/Core.lean` establishes thirteen axiom-free, sorry-free named theorems: `eval_deterministic`, `eval_total_outcome`, `numeric_result_bounded`, `evalIn_type_sound`, `specEval_env_prefix`, `evalIn_env_prefix`, `guard_modular`, `nat_div_le_bound`, `nat_mod_le_pred`, `nat_sub_le_sub_bounds`, `ir_eval_deterministic`, `ir_eval_total_outcome`, and `ir_lower_program_correct`. The lexer/parser, AST-to-IR lowering, obligation generator, constant-result Rust emitter, pinned rustc/linker, Lean 4.19.0 kernel, and host OS remain trusted. Solver timeout, unknown, unsupported, missing, malformed, version-mismatched, hash-mismatched, or invalid proofs/artifacts fail closed with stable diagnostic codes. No admitted theorems, untracked axioms, or proof-by-test are accepted in the verified path.

## 6. Future semantics (not v0.1)

Refinement/dependent types, linear resources and explicit borrows; explicit Result and bounded arithmetic variants; recursion with ranking proofs, productive streams and resource bounds; deterministic concurrent schedules or proved commuting effects; explicit IO/state, capability tokens and external events; precisely specified floating-point rounding and nondeterminism. Stateful applications are deterministic only relative to complete specified environment and scheduling inputs. Unverified foreign code is not covered by core proofs. Introduce each feature through a versioned specification, proof obligations, implementation and acceptance tests.

## Experimental M7.9 profile (not v0.1 core)

The opt-in `build-input-loop` profile accepts a single unary U64
main with a literal runtime iteration bound and a literal result
bound, using the restricted `repeat_bounded` intrinsic. The complete
syntax, admissibility, semantics and trust boundary are specified in
[INPUT_LOOP.md](INPUT_LOOP.md). This is not a general loop statement
or extension of the core evaluator.

## Experimental M8.1 profile (not v0.1 core)

The opt-in `build-custom-loop` and `verify-custom-loop` commands admit
`repeat_verified(count, seed, invariant, transition)`, with a single
state, bounded runtime count and explicit inclusive interval invariant.
[Custom loop profile](CUSTOM_LOOP.md) specifies its precise grammar,
admission, checked semantics, proof obligations and trust boundary.
General-purpose arbitrary loops are not yet admitted.

## Experimental M8.2 profile (not v0.1 core)

The opt-in build-pair-loop and verify-pair-loop profile introduces
repeat_pair with simultaneous paired updates and a literal conservation
relation. See [Pair loop profile](PAIR_LOOP.md) for precise grammar,
admission, semantics and trust boundary. General tuple and arbitrary
relational/iteration-dependent invariants remain outside the profile.

## Experimental M8.3 profile (not v0.1 core)

The opt-in build-while / verify-while commands admit a restricted
while_verified expression with natural state ranking and optional
while_countdown transition. The source grammar, checked semantics,
limits and trust boundary are specified in [WHILE_LOOP.md](WHILE_LOOP.md).
General while statements and arbitrary termination measures remain open.

## Experimental M8.4 proof profile (not v0.1 core)

The build-while-machine / verify-while-machine commands accept exactly
the M8.3 source grammar, and construct an additional decoded instruction
model correspondence theorem. No source syntax or runtime semantics
change. See [WHILE_MACHINE.md](WHILE_MACHINE.md) for the trust boundary.

## Experimental M8.5 stack-machine profile (not v0.1 core)

The build-stack-machine / verify-stack-machine commands admit a
restricted ordinary two-local U64 program and conditional local
return with a bounded precondition and postcondition. See
[STACK_MACHINE.md](STACK_MACHINE.md) for precise grammar, native
frame semantics and trust boundaries.

## Experimental M8.6 frame-machine profile (not v0.1 core)

The build-frame-machine / verify-frame-machine commands admit bounded
immutable U64 locals, read-only value borrows, consuming logical moves
and addition. See [FRAME_MACHINE.md](FRAME_MACHINE.md) for exact
source grammar, lease rules, proof and trust boundary. No general
reference type or heap operations are introduced.

## Experimental M8.7 heap-machine profile (not v0.1 core)

The admitted pattern is alloc_words(n + 1), move, write_word at index n
with value n + k, read_word at n, free, and scalar return. All five binding
names must be distinct and the current lease must be used. Input n is
bounded by a declared limit no greater than 1,048,575; k is a nonnegative
signed-32-bit immediate, and the result bound is limit + k. Allocation
failure exits 3; release failure exits 4. Only successful release permits
successful output. See HEAP_MACHINE.md for the grammar and trust boundary.

## Experimental E2 compiler DAG profile (not v0.1 core)

The dag-check and dag-eval commands admit an eager, contract-free,
scalar subset of ordinary .nym source with up to 16 main U64/Bool
parameters, immutable locals and pure inlined acyclic helper calls.
Operations produce one typed immutable slot; references share reads of
earlier slots, and checked arithmetic carries ordered-fault dependencies.
Conditional/short-circuit lowering and general effects or heap references
are not admitted. See COMPILER_DAG.md for exact limits and proof boundary.

## Experimental E3 native streaming profile

The opt-in build-stream-machine profile recognizes exactly a U64 main
with runtime bound n, a literal upper-bound precondition (at most
U32_MAX), a result upper bound at least the square of the precondition
bound, and a body stream_first_square(n, D) with positive U64 literal D.
It returns the square of the smallest positive root at most n whose
square is divisible by D, or zero if none exists. Out-of-contract
input is rejected. It admits no arbitrary stream expression, and
ordinary DAG and other native profiles are unchanged. See NATIVE_STREAM.md.

## Experimental AI1 kernel profile

The separate ai-build/ai-verify source grammar is
`kernel ternary_matvec ROWS COLS REPEATS scalar|avx2|auto`.
It consumes a bounded binary signed i8 activation vector followed
by two-bit packed ternary weights, producing i32 dot products.
The shape and format are fixed; no general tensor types, arbitrary
kernel syntax, model inference or strict native semantic proof
are admitted. See AI_KERNEL.md for exact layout and contracts.

## IO1 compact decimal executable ABI

All compact profiles now require a checked common adapter: exactly one
decimal argv input of 1–20 ASCII digits representing a U64 (leading
zeros accepted); rejection on malformed/overflow input. Successful
results print canonical unsigned decimal followed by LF. The decoded
write requests stdout and reports success if the returned byte count
matches. Model and trust boundaries: NATIVE_IO.md.
