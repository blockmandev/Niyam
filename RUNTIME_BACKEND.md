# Experimental M7.1 — proof-checked structured runtime IR

The original `build-tiny` specializes a proved closed result and has a
222-byte benchmark. This distinct `build-runtime` profile emits actual
x86-64 arithmetic, stack loads and branches, using the existing v0.1 source
semantics. The full M1, M2, M6 and M7 acceptance gates remain open.

## Usage

```sh
export NIYAM_LEAN=/path/to/lean
cargo run --locked -p niyam-cli -- build-runtime examples/runtime_arithmetic.nym 512
cargo run --locked -p niyam-cli -- verify-runtime target/niyam/runtime-build-... 512
target/niyam/runtime-build-.../program
```

The example evaluates its conditional and multiplication at runtime, converts
the actual U64 register to decimal, and prints 42. It is still a closed
program: no external arguments or inputs, effects exposed to user code,
allocator or foreign libraries. The 512-byte file certificate limit and
explicit user byte budget are enforced; exceeding either rejects a build.
An additional 128 AST visit limit bounds inlining/expansion. The constant
profile, original Rust backend and ownership checker remain unchanged.

## Structured IR and verification

The Rust lowering in niyam-proof/runtime.rs creates a structured stack IR:
numeric/Boolean pushes, lexical stack loads, binary operations, logical
not, removal of local slots beneath a result, sequencing and branching.
Runtime short circuit uses branches rather than eager Boolean evaluation.
Supported helper calls are inlined, with arguments evaluated left-to-right
and lexical parameter bindings. No x86 CALL/RET ABI is implemented yet.
The existing source proof checks reached pre/postconditions in mathematical
arithmetic and verifies all supported numeric helpers universally; the
runtime profile erases these proved contracts, not the computation.

The Lean model Runtime.lean, appended after Core.lean, defines a deterministic
stack result function with checked arithmetic, correct operand order,
branching, local cleanup and type faults. It provides an axiom-free generic
determinism theorem. The runtime certificate includes the original
source-model theorem and a new theorem:

```lean
theorem runtime_ok :
    NiyamRuntime.run runtimeCode [] = .ok [witness] := by rfl
```

Both the source theorem and runtime theorem must report no axioms. Their shared
witness binds this concrete stack execution result to the proved source
result. The stack model requires exactly one final value. The arithmetic
model reuses Core.lean checked natural arithmetic mapped to U64 and Bool.
The mathematical checker does not run machine code.

The backend maps code nodes to a native stack machine: push, load, discard
locals, unsigned checked +, -, *, /, %, comparisons, not, conditional jumps
and short circuit. Addition/subtraction/multiplication branch on unsigned
carry/borrow, division/remainder guard zero, and arithmetic errors exit 2.
The decimal formatting loop operates on the actual computed register; Bool
formatting branches on the actual result. The fixed output adapter checks
the write count and exits nonzero on failure. The emitted ELF is ET_DYN
with one RX load segment, no interpreter or linked runtime, and an RW
non-executable stack declaration. OS syscall behavior is a trusted boundary.

The separate exact byte-count certificate and explicit budget are unchanged.
Verification reparses and rechecks the source and stack model, regenerates
the executable byte for byte, checks the actual bounded file, regenerates
the size proof, and compares the manifest. The bundle contains program.nym,
runtime.lean (including source proof), size.lean, program and manifest.txt.

## Scope and next steps

This is per-program concrete stack-result validation, NOT a generic theorem
of source-to-IR preservation or machine instruction semantics. The Rust
parser/lowerer, IR serializer, native encoder, stack layout, output formatting
code, ABI, kernel, hardware, proof checker/environment, and file-to-list
correspondence remain trusted. Runtime checks are defense in depth, not
machine-code proof. Differential tests support but do not replace proofs.
No external inputs, general call ABI, native resource operations, runtime
sandbox or general verified backend are yet implemented.

The next step is to define formal native instruction semantics and prove
translation correspondence for the supported instructions (including stack,
register and control-flow invariants), then add universally bounded runtime
inputs and non-inlined calls. Integrate resource operations only after their
memory/allocator semantics have been established.
