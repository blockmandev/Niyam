# Implementation status — M1, first slice

This is an initial reference evaluator, not the Niyam v0.1 release. The strict proof pipeline is still incomplete.

## Implemented

- Dependency-free Rust Cargo workspace, edition 2024, pinned Rust 1.101.0; first-party code forbids unsafe.
- Span-aware lexer and parser, ASCII identifiers, U64/Bool, immutable bindings, named pure functions, if/else, arithmetic/comparison/Boolean operators, short circuit.
- Static name/type/arity/return checks, duplicate rejection and acyclic call graph. The checked wrapper contains the parsed AST, not a canonical typed/proof-carrying IR yet.
- Checked interpreter: overflow, underflow, zero divisor and remainder produce explicit diagnostics. Only reached branches run.
- `niyam eval <file>` is deliberately exploratory and emits an UNVERIFIED notice. `check`, `build`, `run`, and `verify` always fail closed until proof integration exists. No native Niyam executable is produced.
- Separate pinned Lean 4.19.0 closed-expression model with determinism of the functional evaluation relation, totality of outcomes (including faults), and numeric result bound by construction. It is not yet connected to Rust execution.
- Host implementation limits: 64 KiB source, 512 lexical tokens, 48 parser nesting units, 100,000 evaluator steps, and 128 evaluator depth units. Inputs exceeding limits are rejected, not treated as mathematically impossible.
- Contracts intentionally rejected (E_UNSUPPORTED). No arithmetic proof of arbitrary input functions yet; evaluation checks only executed concrete paths.

## Local evidence

Initial commands executed with Rust 1.85.1:
- cargo fmt --all -- --check: passed.
- cargo test --workspace --locked: 8 test functions passed (3 CLI integration, 5 evaluator suites with multiple positive/negative assertions).
- cargo clippy --workspace --all-targets --locked -- -D warnings: passed.
- cargo run --locked -p niyam-cli -- eval examples/square.nym: stdout 25, UNVERIFIED notice.
- cargo run --locked -p niyam-cli -- build examples/square.nym: failed as intended, E_PROOF_UNAVAILABLE.

Lean 4.19.0: `lean proofs/Core.lean` succeeded after correcting example proof tactics. The kernel reported no axioms for the three named theorems. These are theorems about the small closed-expression model, not proofs of the Rust implementation or all Niyam programs. No independent human audit or native performance benchmark has been performed.

## Toolchain update — Rust 1.101.0

Re-tested on Rust 1.101.0 (4fe83d837), Cargo 1.101.0, edition 2024: formatting check, all eight test functions, and Clippy with warnings denied passed. The square example still returned 25 with the UNVERIFIED notice. The exact stable release is pinned for reproducibility; review and re-test future stable upgrades rather than silently floating the toolchain. The separate Lean model and proof-coverage limitations are unchanged.

## Next

Formalize typing, variables, lexical environments and acyclic function calls in Lean; define canonical typed IR; implement contract syntax with unbounded specification arithmetic and generate source-bound obligations; connect an independent checker before enabling strict build. Add correspondence tests and eventually a verified or independently validated lowering. Preserve fail-closed commands until then.

## M1 second slice — proof-gated closed-main native builds

This section supersedes earlier "strict commands unavailable"/"contracts rejected by parser" statements above, while preserving historical test evidence. Rust 1.101.0 and edition 2024 are included in this change.

- Implemented closed-main proof bridge (`niyam-proof`): static checks, de Bruijn lexical lowering, independent Lean type checks, precondition true, body successful result, postcondition true. Rust evaluator proposes a witness; Lean checks the exact theorem with no axioms and a pinned checker version. Lean failure, timeout, missing checker, invalid contract, unsupported program and proof-policy mismatch block publication.
- Initial contracts accept Boolean pure expressions, result in ensures and no body-local bindings/calls. Intermediate contract arithmetic uses mathematical Nat; literal lexer is still U64-limited. Function parameters and helper functions are accepted by the exploratory interpreter (without contracts) but not strict compilation. This prevents proving only the observed invocation while silently leaving universal helper obligations open.
- `check` returns the checked result; `build` stages source, generated theorem, trusted Rust emitter code and native binary then publishes a unique bundle after success; `run` executes only this newly generated native binary. This is constant specialization of a closed pure main, not a general code generation engine.
- `verify` replays source proof and checks exact generated text and recorded SHA-256 hashes; this detects ordinary file tampering but is not a signed attestation or proof of binary equivalence. An attacker who can rewrite the binary and its unsigned manifest can alter both. Never execute a supplied bundle in verify.
- Proof checker uses bounded model inputs, proof heartbeats and external GNU timeout; trusted Lean/rustup/compiler binaries, GNU tools, OS/filesystem, frontend, lowering and emitter are explicit trust assumptions. Build only for Linux x86-64, native Rust standard library output; no size benchmark claimed.
- Local validation on Rust 1.101.0 / Lean 4.19.0: 10 default test functions pass, 2 integrated tests run separately with the pinned checker (actual kernel accepts valid proof, rejects false pre/postconditions, undefined contracts and altered witness; native build/verify/run works and rejects artifact tampering). Formatting and Clippy clean. CI now includes the integral proof tests. See individual test cases for coverage; no independent reviewer/audit yet.
- Future: canonical typed IR, source-to-model correspondence, universal parameterized functions, per-callee obligations, larger Nat literal syntax, artifact authentication/translation validation, and verified backend.

## M1 third slice — axiom-free universal numeric helpers

The current strict path supports main plus universally checked U64 arithmetic helpers, described in UNIVERSAL_PROOFS.md. For all U64 parameter tuples, Lean checks precondition definedness and conditional body safety/postcondition, using interval proof terms for numeric +, -, * and restricted contracts. No heuristic solver axiom or new trust policy was introduced. Main calls helpers through explicit model guards, so concrete reached preconditions must hold; unused helpers still require proof. The named theorem program_ok conjoins every helper theorem with the concrete main theorem.

Local evidence: Rust 1.101.0, edition 2024, Lean 4.19.0. 11 default test functions and 3 Lean/native integration test functions (run separately) passed; Clippy and formatting checks are clean. Verified example returns 42, multi-helper program returns 11, identity at U64 max returns its input. Tests reject unsafe unused helpers, invalid calls, unsupported fragments, false postconditions and changed helper theorem text. Native build remains constant specialization via Rust; bundle version 2 records updated model scope and replay rejects mismatched old proof text. No independent audit or performance benchmark.

Remaining: general function verification (including relational preconditions and modular calls), canonical IR, formal source-to-model correspondence, independently verified native backend, and memory/resource semantics. M1 is not complete across the full language specification.

## M2.1 experimental ownership trace checker

Added niyam-ownership, proofs/Memory.lean, the independent memory-check command
and a closed .nymem example. Lean checks success of every abstract resource
transition, prefix payload-budget satisfaction and zero remaining live
allocations. See MEMORY_PROTOTYPE.md for exact syntax and trust boundaries.
The M1 native path remains unchanged; this does not implement a runtime
allocator, failure-path cleanup, general ownership typing, or a verified backend.

Local evidence (Rust 1.101.0 / Lean 4.19.0):
- cargo fmt --all -- --check: passed.
- cargo clippy --workspace --all-targets --locked -- -D warnings: passed.
- cargo test --workspace --locked: 15 test functions passed, 6 explicitly ignored.
- NIYAM_LEAN=/tmp/niyam-tools/lean/bin/lean cargo test --workspace --locked -- --ignored:
  all 6 integration/proof test functions passed, including 5 positive and 20
  rejected ownership model traces and CLI proof gate checks.
- lean proofs/Core.lean and lean proofs/Memory.lean: passed; the latter printed
  seven axiom-free named theorems.
- memory-check examples/ownership.nymem: PASS (abstract trace only).
No new third-party Cargo dependencies or unsafe code. No human security audit,
actual runtime allocation verification, or performance measurement.

## M6.1 experimental direct ELF and exact binary-size budget

Added a safe-Rust Linux x86-64 direct ELF encoder for the existing proved closed
result, with opt-in build-tiny and verify-tiny commands. The source proof gate
is unchanged. A new axiom-free Lean certificate proves the exact emitted byte
list length and its bound against the required byte budget. Verification
replays both proofs, compares regenerated bytes to the actual bounded file,
and checks manifest provenance. No runtime-linked library, assembler or linker
is required by the tiny emitter. No new third-party Cargo dependencies.

Local evidence (Rust 1.101.0, Lean 4.19.0):
- cargo fmt --all -- --check: passed.
- cargo clippy --workspace --all-targets --locked -- -D warnings: passed.
- cargo test --workspace --locked: 19 normal test functions passed, 8 ignored.
- NIYAM_LEAN=/tmp/niyam-tools/lean/bin/lean cargo test --workspace --locked -- --ignored:
  all 8 explicit integration/proof test functions passed.
- build-tiny examples/universal_add.nym 222 and verify-tiny with 222: passed;
  executable printed 42 and measured 222 bytes. Budget 221 rejected.
- Exact byte-count proof rejected a false inequality; CLI tests rejected
  same-length mutation and certificate/budget mismatch, and checked
  deterministic bytes and four boundary/Boolean results.
- bash benchmarks/binary-size.sh: seven output-equivalent binaries measured,
  including 222 bytes for tiny, 336,248 for legacy Rust emission, 281,088 for
  LTO Rust, 14,472 for dynamic C, 14,488 for C++, 676,288 for static C and
  4,352 for GNU assembly/linker. Go unavailable. See BENCHMARKS.md.

The exact-byte-count theorem is not a machine-code semantics proof. The
compiler/lowering, ELF encoder, byte serialization, syscall and OS remain
trusted. Only closed U64/Bool results, not general executable runtime
computations or real memory allocations, are supported by tiny emission.
No human audit or measured runtime performance.

## M7.1 experimental runtime structured stack backend

Added the opt-in build-runtime/verify-runtime commands, safe Rust structured
stack lowering, Lean stack-result certificate, x86-64 machine encoding and
runtime output conversion. The checker requires axiom-free reports for both
the source theorem and concrete runtime IR result, plus a separate exact
byte-count proof. Inlined supported helper calls and short-circuit branches
execute native instructions; user contracts are erased only after the
existing source proof gate. This is not a machine-code correctness theorem.

Local evidence (Rust 1.101.0, Lean 4.19.0):
- cargo fmt --all -- --check: passed.
- cargo clippy --workspace --all-targets --locked -- -D warnings: passed.
- cargo test --workspace --locked: 21 test functions passed, 10 ignored.
- NIYAM_LEAN=/tmp/niyam-tools/lean/bin/lean cargo test --workspace --locked -- --ignored:
  all 10 explicit proof/integration test functions passed (31 total).
- concatenated Core.lean + Runtime.lean: checked; runtime determinism theorem
  reported no axioms.
- Nine source fixtures matched both the Lean-checked reference result and
  actual executed native stdout. Eighteen direct opcode cases exercised
  arithmetic/comparisons and five fault exits (overflow, underflow, zero divisor).
- Invalid source, missing checker, insufficient size budget, same-length
  binary mutation and runtime proof mutation rejected; repeated builds
  regenerated identical bytes. False runtime stack theorem rejected by Lean.
- runtime-size.sh: universal add 302 bytes, conditional multiplication
  352 bytes; the existing constant profile remains 222 bytes for both.
  Raw hashes and exact reproduction script in benchmarks/.

No new third-party dependencies or unsafe Rust. Source-to-IR preservation
in general, native semantics, native call ABI, external inputs, allocator
correspondence and human security audit remain open.

## M7.2 independent native calculation-byte validation

Added opt-in build-native-checked/verify-native-checked. The existing
runtime encoder exposes its calculation boundary, and the independent
Lean Native.lean model decodes the literal executable bytes using abstract
register, flag, stack and PC semantics. The concrete calculation result
must agree with the source/stack witness; unknown encodings, invalid
stack/register accesses and bad fault targets reject. The profile permits
straight-line U64 operations, locals and inlined numeric helpers only.
All required source, stack, native, named model and exact-byte-size proofs
must be axiom-free. No new third-party dependencies or unsafe Rust.

Local evidence (Rust 1.101.0 / Lean 4.19.0):
- cargo fmt --all -- --check and Clippy with warnings denied: passed.
- cargo test --workspace --locked: 22 standard test functions passed.
- NIYAM_LEAN=/tmp/niyam-tools/lean/bin/lean cargo test --workspace --locked -- --ignored:
  all 12 explicit integration/proof test functions passed (34 total).
- concatenated Core.lean + Runtime.lean + Native.lean: checked, all ten
  named native-model theorems reported no axioms.
- Six positive native-byte profile fixtures executed and produced the
  expected output; unsupported branch/Boolean and overflowing source
  rejected. Rejected insufficient budget, missing checker, modified proof
  and changed executable. Independent decoder rejected five deliberately
  changed calculation/fault bytes (opcode, operand, guard target, unknown
  opcode and stub). An adapter-only mutation demonstrates the deliberate
  scope boundary: native_ok can still pass, CLI exact regeneration rejects.
- native-checked-size.sh: 302-byte add helper, 309-byte straight-line
  multiplication; both match runtime-profile executable SHA-256 hashes.
  No extra executable bytes from the external certificate.

This is concrete validation of a modeled region, not full x86/ELF/ABI
verification, generic translation preservation or native allocation
verification. The proof does not cover general control flow, the loader or
output adapter; native decoder semantics, real stack mapping, parser,
serialization, OS and toolchain remain trust assumptions. No human audit.


## Rust bundle verification security fix

The previous v2 Rust-backed verify command checked a hash in the same
mutable bundle, so a substituted program and updated manifest could pass.
The v3 format uses the same pinned Rust compilation function during build
and verification. The verifier compiles freshly regenerated Rust in a
private scratch directory with relative source/output names, a stable
crate name and path remapping, then compares the exact bounded executable
bytes. The supplied program is never executed by verification. Manifest
hashes remain consistency records, not an external authentication root.
Legacy v2 bundles must be rebuilt. Compiler, linker, OS and local tool
selection remain trusted; cross-host reproducibility is not guaranteed.
This does not authenticate a publisher or prove machine-code semantics,
and proof bundles disclose source and are not zero-knowledge proofs.

Regression: replace the executable with an executable shell script and
recompute its manifest hash. Verification must fail with E_NATIVE_BYTES,
without printing PASS or executing the script. Independently built
executables must be identical on the supported test host.

## M7.3 — bounded native control-flow verification

The native-checked profile now accepts closed U64/Bool computations with
unsigned comparisons, Boolean negation, short-circuiting and nested
forward conditional jumps. The independent Lean model scans every
instruction group in the calculation region then propagates incoming stack
depths across the structural forward graph. Unknown instructions, invalid
targets, invalid stack accesses and inconsistent joins reject. Concrete
execution still checks the chosen path, flags, arithmetic guards and the
source/IR witness. The exact 512-byte image cap and 128-instruction-group
fuel remain enforced. No new unsafe Rust or third-party dependency.

Evidence on Rust 1.101.0 / Lean 4.19.0:
- cargo fmt --all -- --check; cargo clippy --workspace --all-targets --locked
  -- -D warnings; 22 standard tests: passed.
- The concatenated Core, Runtime, Native and NativeControlFlowTests models
  checked: all 12 named native-model theorems have no axioms, and six
  additional concrete structural fixtures reduce in the kernel.
- The two independent native decoder regression tests passed, including
  four malformed control-flow cases. The old Rust bundle forgery
  regression and runtime and tiny profile tests pass. The native-checked
  CLI regression passed 13 positive fixtures, two faulting source cases,
  budget rejection and altered image/proof rejection.
- native-checked-size.sh built, replayed and executed all four benchmark
  pairs: 302, 309, 352 and 322 bytes respectively; corresponding runtime
  and native-checked ELF hashes are identical. Zero extra executable
  bytes, not a new general speed benchmark.

Native-checked bundle format v2 requires rebuilding v1 artifacts.
No claim is made about arbitrary runtime inputs, backward branches,
hypothetical untaken-path arithmetic/register validity, real stack
mapping, ELF loading, output adapter, native calls or generic source
lowering/refinement. Independent human review remains open.

## M7.4 — bounded runtime input prototype

The separate build-input/verify-input profile supports exactly one decimal
U64 argv argument with an interval-proved arithmetic main. It keeps the
existing closed-main profiles unchanged. Input.lean provides three
axiom-free generic lemmas including compile_correct, which connects
successful arithmetic source evaluation to actual structured stack-body
execution. The generated input_ok theorem is quantified over all allowed
U64 values, binds the actual source and Code and checks the postcondition.
Input parsing, precondition guard machine encoding, cleanup and output
adapter remain trusted, as does the native emitter. Runtime guards remain
in place; no proof-based removal yet. No new third-party dependencies or
unsafe Rust.

Local evidence (Rust 1.101.0, Lean 4.19.0):
- cargo fmt --all; cargo clippy --workspace --all-targets --locked -- -D warnings;
  cargo test --workspace --locked: 23 standard tests passed.
- Concatenated Core, Runtime and Input models: checked; three new generic
  model theorems have no axioms.
- Targeted ignored integration input_universal_native_and_replay passed:
  four native input programs, numeric boundaries including MAX,
  malformed/missing/extra inputs, precondition violation, six invalid or
  unproved source cases, fixed-budget failure, altered proof and swapped
  binary with rewritten manifest rejected. Existing M7.3 35-test full
  run was passed separately; the new full ignored run is not yet claimed.
- input-size.sh: both programs built, replayed and executed; add 441 bytes
  and square 446 bytes, different results using the same image.
  See raw TSV and INPUT_BACKEND.md. No new cross-language speed measurement.

The profile is only universal at source and stack-body level, not a proof
of arbitrary native-byte behavior. Independent review and remote CI are
still required.


## M7.5 — proof-driven arithmetic check elimination

The opt-in optimized input profile adds an independent Lean abstract word
model and four generic axiom-free lemmas, then requires a source-bound
universal optimized_ok theorem for the exact structured input body.
Only the body arithmetic carry/borrow branches are removed. The baseline
guarded path, input parser and precondition checks remain intact. Separate
versioned manifests and regenerated proof/ELF comparisons reject
cross-profile substitution. No new dependencies or unsafe Rust.
See INPUT_OPTIMIZATION.md and BENCHMARKS.md for scope and evidence.


## M7.6 — proof-checked arithmetic rewrite

A separate input-rewrite profile performs bottom-up checked constant
folding and zero/one arithmetic simplification. The exact target tree
and stack code are independently checked using 15 axiom-free generic
lemmas and three generated theorems. The original source proof is
required first, including discarded operands. The backend uses M7.5's
unchecked body arithmetic only under the new universal theorem.
Proofs are external and replay compares exact regenerated executable bytes.
See INPUT_REWRITE.md and BENCHMARKS.md for scope and measured data.


## M7.7 — compact native library and selected instruction plan

The compact input profile builds on original source and rewrite proofs.
Four generic axiom-free abstract selection lemmas plus two generated
theorems bind the exact plan to the rewritten tree and prove result and
no-carry agreement under the original precondition. The compact direct
ELF backend implements register arithmetic with checked immediate
width selection, balanced stack spills, short/near conditional branches,
and a minimal internal decimal input/output/exit library. Native
instruction/register semantics and admission/I/O adapters remain trusted.
Separate versioned certificate/manifest and exact byte regeneration
preserve the previous profiles. See INPUT_COMPACT.md and BENCHMARKS.md.

## M7.9 — bounded repetition

- Opt-in source-bound `repeat_bounded` profile with exact shape and
  invariant admission, Lean replay, bounded runtime count and direct
  compact ELF encoder using a backwards branch.
- Separate loop and byte-count certificates, atomic bundle publication,
  exact regeneration and tamper rejection. Encoder, actual counter and
  native admission/I/O semantics remain trusted.
- Unit and integration coverage of zero, limit, invalid inputs, unsigned
  immediate boundaries, false proof witness and forged binary hashes.
- Reproducible sustained recurrence benchmark with size/speed
  comparators and raw samples. See INPUT_LOOP.md and BENCHMARKS.md.

## M8.1 — developer-defined bounded invariants

An opt-in profile parses the exact `repeat_verified` call shape and
proposes a conservative interval witness for every transition expression;
Lean checks the source-bound witness and inductive theorem. A separate
compact native loop emitter handles user-defined arithmetic and one
conditional using checked forward/backward relocations; it shares the
source-bound M7.9 bundle publication/replay infrastructure with a
distinct manifest version. Negative tests cover seed, preservation,
overflow, underflow, false postcondition, count limits, false proof and
forged artifact hashes. Native encoder and adapters remain trusted.
See CUSTOM_LOOP.md.

## M8.2 — simultaneous two-state conservation

The opt-in repeat_pair profile proposes relational donor-bound witnesses and
Lean checks conservation, abstract U64 arithmetic, count and projection.
The direct ELF uses two distinct state registers and one countdown register;
its source-bound bundle uses a separate manifest version and exact byte
replay. Native encoding and I/O are trusted. See PAIR_LOOP.md.

## M8.3 — ranked while and nested countdown

The while_verified profile checks a natural descending state measure and
optional inner countdown, and returns the actual outer iteration count.
An independent Lean loop-core byte decoder checks register/immediate and
branch encodings and binds them to the source plan. Full native semantics,
source bridge and platform adapters remain trusted. See WHILE_LOOP.md.

## M8.4 — decoded instruction-level loop correspondence

The separate while-machine profile independently decodes actual core
bytes into instruction offsets, lengths, operands and branch targets.
Lean proves a finite sequence of deterministic checked register/flag
steps agrees with the abstract iteration count and preserves RSP. The
source bridge, core region, hardware conformance and I/O remain trusted.
Prior while certificates and ELF bytes are unchanged. See WHILE_MACHINE.md.

## M8.5 — decoded bounded stack memory

The separate stack-machine profile emits a 16-byte two-local stack
frame, stores, loads, checked-model addition, conditional result and
a shared release. The independent Lean decoder and instruction-model
safe trace prove per-access ownership, bounds, initialization and
cleanup. Source/region bridge, actual stack backing and adapters are
trusted. See STACK_MACHINE.md.

## M8.6 — variable frame and logical leases

A separate frame-machine profile checks a source-bound lease compiler
and symbolic expression plan, then independently decodes a matched
8–64-byte frame and RAX/RCX calculation body. Lean proves the finite
safe trace, initialized aligned accesses, checked arithmetic, result
and cleanup. Moves reuse the same slot and revoke the old owner;
borrows are non-escaping value reads. General references, allocator
and wrapper memory remain trusted or out of scope. See FRAME_MACHINE.md.

## M8.7 — bounded native dynamic heap lease

An opt-in source profile lowers a single input-sized mapping to a 121-byte
Linux x86-64 mmap/write/read/munmap ABI block. Independent Lean template
decoding binds exact emitted bytes to the abstract lease model and proves
size, initialized last-word access and success/failure outcomes. The
whole executable is regenerated during verification. No new Cargo
dependencies; Linux and ISA conformance remain trusted. See HEAP_MACHINE.md.

## E1 — execution graph and bounded streaming host prototype

The separate dag-run and stream-square commands provide Kahn rank plan
replay and sequential weighted-node computation, fixed partition workers,
deterministic least-witness selection, and an exact divisor-9999 symbolic
shortcut. They use Rust std/OS threads today, do not emit native proof
bundles, and are explicitly marked host prototypes. The Lean model's
restricted propext policy is separate from strict profiles. See
EXECUTION_GRAPH.md for algorithms, constraints, and trust boundaries.

## E2 — compiler-generated typed scalar dependency DAG

The existing stack IR is translated into unique immutable scalar slots
with explicit data and ordered-fault edges. Kahn planning and independent
rank replay are coupled with pinned Lean exact plan reconstruction and
forward type/edge audit. dag-eval checks concrete stack/graph outcomes
against the host AST evaluator. Runtime scalar parameters and inlined eager
helpers are supported; non-eager control flow, contracts and heap
references reject. Native parallel lowering and universal correspondence
are pending. See COMPILER_DAG.md.

## E3 — bounded native fused stream

A narrow source profile admits a runtime U64 bound and a literal positive
divisor. It emits a 73-byte register-only block for a deterministic
first-square stream, with independently decoded abstract loop
correspondence and an axiom-free universal source specification.
The standalone ELF is regenerated exactly during verification.
No runtime array, heap, allocator or scheduler. General DAG fusion,
native synchronization and parallelism are pending. See NATIVE_STREAM.md.

## AI1 — experimental native packed ternary matrix-vector

Dedicated source kernel declaration, bounded metadata, two-bit
packed matrix, signed i8 input and exact i32 output, scalar/AVX2
dispatch and safe Rust reference. The direct ELF has no external
runtime; verification regenerates the exact bytes and replays the
abstract arithmetic/shape certificate. Standard Lean axioms are
explicitly admitted in this isolated research model, not in strict
native profiles. See AI_KERNEL.md for trust boundary and future
full-inference work.

## IO1 — compact decimal adapter hardening

Every compact bundle build and verification now requires exact independent
ELF/header and parser/printer instruction decoding, axiom-free bounded
U64 conversion, canonical round-trip, and individual printer digit-loop
instruction reachability. The separate io.lean certificate is hashed and
regenerated; a forged hash does not substitute. No emitted byte changes.
See NATIVE_IO.md for covered profiles and remaining trust boundaries.
