# Experimental M7.3 — independent native calculation and control-flow validation

This slice advances from verifying a stack IR result to verifying the
actual encoded calculation prefix of a Linux x86-64 ELF. It is opt-in:
`build-runtime`, `build-tiny` and the existing source/ownership profiles
remain unchanged. M7.3 extends the M7.2 arithmetic decoder to bounded
forward control flow. The output adapter is still outside the model; full
machine-code equivalence is NOT claimed.

## Usage

```sh
export NIYAM_LEAN=/path/to/lean
cargo run --locked -p niyam-cli -- build-native-checked examples/universal_add.nym 512
cargo run --locked -p niyam-cli -- verify-native-checked target/niyam/native-checked-build-... 512
target/niyam/native-checked-build-.../program
```

Both commands require the same pinned checker and explicit byte budget as
the runtime profile. Unsupported source, inability to check any required
proof, unknown encodings, unsupported control flow and budget violation
fail closed. The program prints 42. The calculation bytes are exactly those
emitted by the runtime profile; the extra certificate is external to the
ELF and adds no executable bytes.

## Mathematical scope

`proofs/Native.lean` is appended after Core.lean and Runtime.lean.
It models a bounded x86-64 subset with a byte-offset program counter,
RAX/RCX/RDX, carry and zero flags and abstract stack slots. Registers and
flags begin unknown; reads of unknown values or flags reject. Arithmetic
models word results, carry/borrow, multiplication high word, unsigned
division with zero/quotient guards, and logical shift-free stack operations.
An undefined arithmetic flag is represented by none (rather than inventing
a value). The stack pointer adjustment models stack slots but deliberately
invalidates its arithmetic flags because the actual machine address is
not modeled.

The decoder recognizes actual instruction bytes in the complete image:
positive sign-extended immediate pushes, movabs, register push/pop,
RSP-relative stack loads, aligned stack drops, add/sub/mul, test, xor,
div, remainder move, unsigned comparisons (CMP/SETcc/MOVZX groups), Boolean
negation, TEST RAX, forward JZ and JMP, and conditional fault guards. The guard's
encoded displacement must point to the final exact exit-2 stub, and the
successful model path must not take it. Unsupported opcodes, out-of-range
stack access, uninitialized register/flag use, decoding across the end
of the calculation, bad division or a taken fault branch reject. Forward
conditional and Boolean code (including Boolean results encoded as 0/1)
is now supported within the bounded closed-source fragment. Helpers are
inlined, not CALL/RET.

Twelve named model theorems report no axioms: three no-wrap/borrow theorems,
three carry/borrow theorems, three general arithmetic agreement theorems
for add/sub/mul against the Core checked numeric semantics, one
determinism theorem, a Boolean negation lemma and a depth-join consistency
lemma. Division/remainder are checked by concrete execution,
not a general source-to-native refinement theorem.

The generated native.lean certificate includes the source and runtime
theorems and literal bytes of the emitted executable. A new native_ok
theorem checks independent decoding from offset 176 up to the exact
calculation boundary, with successful singleton stack result agreeing with
the numeric or Boolean source witness. All required named axiom reports are checked
by the pinned Lean process. The separate size proof remains mandatory.
The calculation boundary is recorded in the manifest. Verification
reads the actual bounded image, repeats source and stack checking,
regenerates the expected image and boundary, compares bytes exactly,
replays the native and size certificates, and compares the manifest.
No new runtime dependency or proof-checking code travels with the executable.

## Forward control-flow structural certificate (M7.3)

The checker runs two independent passes over the supplied bytes:
1. Scan every instruction in the calculation prefix, including untaken
   arms, with a 128-instruction-group limit. Every forward ordinary jump
   must land at a decoded instruction-group boundary or the exact
   calculation end. No branch into an immediate or the middle of a
   comparison group is allowed. Arithmetic fault guards may point to
   the exact fault stub only; the stub is matched separately.
2. Propagate stack depths from entry depth zero along both normal
   successors of each conditional branch, with strictly forward edges.
   Each instruction must have a reachable incoming depth in this
   structural graph, each load/pop/drop must fit, and joins must agree.
   The sole normal exit must have depth one.

The native_ok equality reduces both the structural certificate and the
concrete interpreter inside the Lean kernel. The interpreter follows the
actual flags of the closed program and checks its result; it does not
prove arithmetic safety or initialized registers for all hypothetical
untaken branches. Short-circuiting can legitimately skip a division by
zero. Structural graph validation is not a universal source-to-native
refinement theorem. The 512-byte image bound is unchanged.

The separate NativeControlFlowTests.lean kernel-reduced fixtures prove
that the valid structural graph passes and four untaken-arm mutations
fail, including one whose concrete taken-path interpreter still yields
42. CI checks these fixtures independently of the Rust encoder.

Native bundle manifests are now v2; rebuild old v1 native-checked bundles
because the embedded model and proof have changed. This is distinct from
the Rust-backed v3 bundle format.

## What is not yet proved

The proof is concrete validation of the supported computation prefix,
not a generic theorem for translation of arbitrary IRs or all x86-64
instructions. The independent byte decoder and its mathematical
instruction semantics are reviewed specifications, not a formal CPU
implementation. ELF loader/entry layout, real stack-address mapping,
register/flag semantics outside the supported subset, formatter and syscall
adapter, ABI, OS, toolchain, parser and source lowering, byte serialization,
and emitter-supplied calculation boundary remain trusted assumptions.
The output adapter is not included in native_ok. Exact regeneration
protects its integrity against a changed bundle but is not a semantic proof.

The decoder tests deliberately mutate an arithmetic opcode, immediate,
guard displacement, unknown opcode and fault stub; Lean must reject each.
An adapter-only mutation can still satisfy native_ok, precisely because
that region is excluded; CLI verification must reject it. Tests do not
substitute for proof. No external inputs, backward jumps, native calls or actual allocator
verification yet.

Next: universally bounded runtime inputs (M7.4), proof-driven runtime
check elimination (M7.5), and verified optimization (M7.6). The output
adapter and general instruction preservation remain separate proof tasks. Do not advertise a fully verified native compiler
before proving those links.
