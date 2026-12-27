# Mathematical model — strict closed-main slice

Core.lean specifies a typed closed-expression model with de Bruijn-indexed immutable variables, checked U64 arithmetic, Bool, conditionals, short circuit and let bindings. A separate contract evaluator uses natural-number arithmetic (no executable-width wrapping). The model defines a functional outcome relation and theorems about its determinism, total outcome including faults, and bounded successful numeric values. These general model theorems alone are not proofs of any Rust implementation.

The Rust proof bridge embeds this module, translates a single statically checked closed main and its contracts into model expressions, and asks Lean to check one concrete theorem of six conjuncts:
1. The body has its declared type.
2. The precondition has Boolean type.
3. The postcondition has Boolean type in a context containing the result type.
4. The precondition evaluates to true.
5. The body evaluates successfully to the proposed typed witness.
6. The postcondition evaluates to true with that witness.

The witness is proposed by an untrusted Rust evaluator; actual Lean acceptance requires all conjuncts and an axiom-free report. The generator never interpolates raw source identifiers or proof text into Lean. Parameters, helper functions, calls and contract literals above U64 are outside strict scope at present; natural-number intermediate contract arithmetic is supported. The parser and AST-to-model translation are still trusted, not formally proved. Thus source-model assurance is conditional on those trusted components.

Run with pinned Lean 4.19.0: `cd proofs && lean Core.lean`. Integrated theorem and native bundle tests: `NIYAM_LEAN=/path/to/lean cargo test --workspace --locked -- --ignored` from repository root. Default proof checker uses PATH; pin the trusted executable using NIYAM_LEAN if necessary.

The next slice must model universal function inputs, modular callees, unbounded contract literals, canonical typed IR and formal or independent source-lowering validation. No claim of general verified Rust or native binary equivalence.

## Universal helper extension

See [UNIVERSAL_PROOFS.md](../UNIVERSAL_PROOFS.md). Numeric helper theorems quantify over every finite U64 parameter tuple, establish precondition definedness and successful result/postcondition for the valid domain. The model contains axiom-free evaluation lemmas for +, -, * and interval certificates; explicit call guards model concrete pre/postcondition checks in main. The final generated theorem includes the proposition and proof of every helper, including unused helpers. This replaces the earlier strict-main-only scope; general helpers beyond this fragment remain unsupported.

## Experimental bounded ownership model

Memory.lean is the separate M2.1 model. Run `lean proofs/Memory.lean` with the pinned checker. The model has axiom-free accounting, scope cleanup, prefix-budget and permission/range-predicate lemmas. The generated closed trace theorem must prove a successful run, prefix bounds and final cleanup. See [memory prototype](../MEMORY_PROTOTYPE.md) for semantics, tests and limitations. No native heap correspondence is established.

## Experimental runtime stack model
Runtime.lean depends on Core.lean; concatenate the two files and check with pinned Lean. The runtime certificate checks execution of the concrete structured stack IR from an empty stack to the singleton source witness and requires both source and runtime theorems to have no axioms. It does not prove x86 encoding. See RUNTIME_BACKEND.md.

## Native calculation byte model
Native.lean is appended after Core.lean and Runtime.lean. It defines a independent decoder/semantics for the bounded unsigned x86-64 subset with forward jumps and Boolean operations. A structural scan checks instruction-group boundaries and matching stack depth at joins on both normal branch paths. The source, stack and decoded calculation results share the same numeric or Boolean witness; the byte budget remains separate. General arithmetic lemmas and the concrete native_ok proof are required to be axiom-free. The actual loader and output adapter are not modeled. See NATIVE_VERIFICATION.md.

NativeControlFlowTests.lean is appended after Native.lean in CI to check six concrete CFG assertions by kernel reduction, including invalid dormant paths and a mutation that preserves the taken-path result.

Input.lean follows Core.lean and Runtime.lean. It proves arithmetic-tree-to-stack compilation for any saved operand prefix and input slot, conditional on successful source evaluation. The input profile binds the actual lowered source and the exact stack body and checks input_ok for every permitted U64 argument. Native adapter and guard semantics remain trusted.


InputOptimize.lean follows Core, Runtime, Input and Native. Four generic
axiom-free lemmas establish equivalence of successful checked arithmetic
and unchecked abstract word evaluation, including false carry/borrow at
every operation. The generated optimized_ok theorem binds the exact
structured body under the universal source precondition. Native admission
guards and encoding remain trusted; see INPUT_OPTIMIZATION.md.


InputRewrite.lean follows the InputOptimize model. Fifteen generic
axiom-free lemmas implement a compositional successful-evaluation
preservation relation. The generated rewrite_ok, rewrite_compile and
rewritten_ok theorems bind the source, rewritten tree, emitted stack
body, abstract word result/no-carry flag and original postcondition.
Faulty original source must be rejected before rewriting. See INPUT_REWRITE.md.


InputCompact.lean follows InputRewrite. Four axiom-free generic lemmas
establish successful source evaluation agreement and no abstract
carry/borrow for selected immediate, register-right and general binary
plan nodes. selected_expand binds the exact plan to the rewritten tree;
selected_ok proves the universal common result/postcondition. Actual
x86-64 opcode/register/ABI correspondence is not yet proved.

InputLoop.lean is standalone. Its two generic axiom-free lemmas
`safe_step` and `loop_ok` prove a bounded conditional recurrence's
abstract unsigned arithmetic, result range, agreement and count by
induction on the remaining iterations. The generated `program_ok`
instantiates the exact accepted constants under the runtime count
limit. Native backwards-branch encoding, countdown register and I/O
adapters remain trusted. See INPUT_LOOP.md.

CustomLoop.lean is standalone. Eight generic axiom-free theorems
establish range witnesses for state/literal/add/multiply/literal-subtract,
preservation for assignment and conditional steps, and induction for
abstract checked source agreement and exact iteration count. Generated
`preservation` and `program_ok` specialize the parsed transition and
invariant; the source bridge, compact lowering and actual native
instructions remain trusted. See CUSTOM_LOOP.md.

PairLoop.lean is standalone. Ten axiom-free generic theorems establish
transfer conservation, checked arithmetic correspondence, complementary
donor bounds, preservation, loop induction with exact count and projection
bounds. Generated preservation and program_ok bind the admitted plan to
its declared total. Native and source-to-model correspondence remain
trusted. See PAIR_LOOP.md.

WhileLoop.lean proves eight axiom-free generic theorems for non-increasing
checked transitions, strict decrease, inner-countdown induction, bounded
abstract outer termination and decoded-loop-core termination. Generated
program_ok, exact_decode and native_core_ok bind the source and actual core
byte list. Template interpretation as real x86 semantics, region boundaries,
source bridge and platform adapters remain trusted. See WHILE_LOOP.md.

WhileMachine.lean, concatenated after WhileLoop.lean, adds 13 generic
axiom-free theorems for step composition, register/flag semantics, actual
branch paths and inner countdown, termination/result correspondence and
RSP preservation. Generated exact_machine_decode and machine_program_ok
bind the actual byte list to the instruction-map proof. The hand-written
subset semantics, region boundaries, source bridge and platform adapters
are still trusted. See WHILE_MACHINE.md.

StackMachine.lean independently decodes the 49-byte calculation region
and contains 16 axiom-free generic named theorems proving live frame
access, per-access alignment/bounds/initialization, finite safe trace,
result and frame release. Generated exact_stack_decode and
stack_machine_ok bind actual bytes to the source plan. Stack backing,
CPU conformance and wrapper adapters remain trusted. See STACK_MACHINE.md.

FrameMachine.lean checks a concrete lease plan and symbolic word-body
plan and independently decodes native frame bytes. Its 12 generic
axiom-free theorems establish lease revocation, monotone source bounds,
slot disjointness, checked symbolic/concrete step correspondence,
finite safe trace and matched allocation/release. Generated exact
lease/symbolic/decode and frame_machine_ok theorems bind the selected
source plan and actual instruction region. See FRAME_MACHINE.md.

HeapMachine.lean independently decodes the exact dynamic heap ABI block
and has 18 axiom-free generic named theorems for allocation size,
alignment/bounds, ownership revocation, initialized access and distinct
allocation/release outcomes. Generated exact decoder and outcome theorems
tie the concrete bytes to the admitted source plan under the abstract
Linux syscall contract. Not a full ISA or kernel proof. See HEAP_MACHINE.md.

ExecutionGraph.lean (E1 experimental host execution) checks 26 rank,
partition, least-witness and symbolic optimization theorems. Ten have
no axioms and sixteen rely only on Lean's standard propext; CI checks
that exact restricted policy. This does not modify strict profile
axiom-free admission or prove Rust/parallel machine correspondence.
See EXECUTION_GRAPH.md.

CompilerDag.lean (E2, append after Core.lean and Runtime.lean) independently
compiles stack IR to typed scalar dependency nodes and separately audits
parameter order, earlier dependencies, types and fault edges. Nine
generic theorems are axiom-free. Generated graph_ok and concrete run_ok
theorems must also be axiom-free. Source lowering, host execution, full
universal semantic correspondence and native/parallel execution remain
trusted or pending. See COMPILER_DAG.md.

OptimizationLaws.lean seeds the E5 track with three axiom-free laws:
ordered associative reduction across concatenation, distributivity and
witnessed near-base complement multiplication. No compiler rewrites are
enabled. See MATH_OPTIMIZATION.md.

NativeStream.lean (E3) independently decodes the fixed 73-byte native
stream core and proves fourteen axiom-free generic first-match, bound,
progress, test-count, abstract register-loop and decoder theorems.
Generated exact stream decoder, admitted/rejected input, word safety
and (when applicable) full-scan certificates are also axiom-free.
CPU instruction semantics, source admission and platform adapters
remain trusted. See NATIVE_STREAM.md.

TernaryKernel.lean (AI1) checks eight abstract signed arithmetic
theorems, with the precise standard Lean axiom reports pinned.
Concrete generated shape/layout bounds are axiom-free. This isolated
experimental profile does not change strict admission policies or
establish x86/AVX2 instruction correspondence. See AI_KERNEL.md.

NativeIO.lean (IO1) independently decodes the full compact ELF
header and both decimal adapters, with 33 axiom-free generic
theorems for parser block semantics, digit conversion, bounded
reads, canonical round-trip, printer instruction-loop reachability,
and returned-write status. Six generated theorems bind the actual
ELF to the I/O model. CPU/ABI, setup/exit block semantics and
source/guard/core correspondence remain trusted or profile-specific.
See NATIVE_IO.md.
