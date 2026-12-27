# M8.5 — native two-slot stack-memory verification (experimental)

The opt-in `build-stack-machine` and `verify-stack-machine` commands
admit regular existing source syntax in a restricted shape, not a
general-purpose stack allocator or native heap.

```niyam
fn main(n: U64) -> U64
    requires n <= 10000000
    ensures result <= 10000003
{
    let saved = n;
    let raised = saved + 3;
    if saved < 50 { raised } else { saved }
}
```

One unary U64 main, two distinct immutable locals (first equals the
input; second equals first plus a nonnegative signed-32-bit literal),
a comparison of either local against a nonnegative signed-32-bit
literal, and either local returned from each arm. The literal input
bound plus the increment must fit U64 and the result bound must cover
both possible return values. No additional bindings, recursion,
arbitrary pointers, user-directed offsets, or loops in this profile.

## Actual machine core and proof

The emitter allocates a 16-byte stack frame using SUB RSP,16. It
initializes two distinct 8-byte words at offsets 0 and 8, reloads the
selected guard/result local with MOV, branches, and releases the same
16 bytes at the common exit using ADD RSP,16. The core is 49 bytes.
The independent Lean instruction decoder checks actual opcodes,
RSP-relative displacements, immediate values and relative branch
targets. It rejects any displacement outside the two slots.

The partial instruction model explicitly represents ownership of
the live frame and each slot's initialization. Successful loads
require a live frame and initialized word; stores require a live
frame and a bounded word. Every successful memory access is in
the frame (including the full eight-byte width), with aligned
base and offsets and no address overflow. The two slots are disjoint.
The source-bound theorem establishes a finite safe trace for
every admitted input and every abstract aligned frame base with
a non-wrapping end address, returns the mathematical result, restores
RSP and revokes ownership of the frame on the common exit. A missing
instruction marks the modeled core boundary. The 16 generic named
theorems are axiom-free; negative model cases include use before
initialization, access/release after cleanup, duplicate allocation,
and invalid displacements.

The frame model assumes that the initial stack region is mapped,
writable, aligned and exclusively available to the core. It models
two U64 words, not arbitrary byte-aliasing or external pointers.
The hand-written x86 subset model, actual CPU conformance, source
bridge, ELF/core boundary, input parser, output adapter and OS
remain trusted. Stack bytes are not zeroized on release, and no
claim about secret erasure or general memory safety is made.
No heap allocation occurs in this core; arbitrary heap ownership,
dynamic allocations, general spill allocation, caller frames and
wrapper memory are future work. The entire ELF is independently
regenerated exactly; a wholly replaced valid bundle still needs
an external trusted digest or publisher signature.

## Reproduction

```sh
export NIYAM_LEAN=/path/to/lean
cargo build --release --locked -p niyam-cli
bundle=$(target/release/niyam build-stack-machine examples/stack_locals.nym 512)
target/release/niyam verify-stack-machine "$bundle" 512
"$bundle/program" 49
# 52
```

Run `NIYAM_LEAN=/path/to/lean bash benchmarks/stack-machine-size.sh`
to reproduce the measured binaries, including a U64 boundary fixture.
