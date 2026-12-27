# M8.6 — generalized native word frames and logical leases

This opt-in profile extends M8.5's two-slot frame to 1–8 owned
U64 word slots (8–64 bytes); at most 16 total bindings, including
moves. It deliberately does not change the previous profiles.

```niyam
fn main(n: U64) -> U64
    requires n <= 1000000
    ensures result <= 3000017
{
    let first = n;
    let second = borrow(first) + 7;
    let renamed = move(first);
    let combined = borrow(second) + borrow(renamed);
    let extra = combined + 3;
    let total = extra + second;
    total
}
```

One unary U64 main, first local equals input. Remaining immutable
locals may be a U32 literal, a read of any live local, sum of two
live locals, addition of a nonnegative signed-32-bit immediate to
a live local, or `move(local)`. Final result is a live local directly
or through `borrow(local)`. The precondition and postcondition
are literal upper bounds. Each addition must fit U64 for the entire
admitted input range. All binding names are unique, even after move.

`move(x)` transfers the logical lease of the same physical slot
to a fresh name, revoking x with no copy or new slot. Plain local
reads and `borrow(x)` are non-escaping immutable **value reads**;
they do not create references, pointer aliases or borrow objects.
Copies/expressions create new slots. There is no general mutable
borrow, pointer, heap allocation, nested control flow or allocator.

## Proof boundary

Lean independently evaluates the concrete lease plan, obtaining the
exact native instruction plan, frame size, and mathematical source
expression. A move explicitly removes the old owner and rejects
later use; slots are distinct aligned words. The checked symbolic
interpreter independently evaluates the emitted body plan and
proves its symbolic result equals the source expression. Its
interval upper bounds establish every checked arithmetic operation
and stored/loaded word fit U64. The generated source theorem proves
the postcondition for every admitted input.

The direct ELF encoder emits matching SUB/ADD RSP for the variable
frame size and XOR ECX,ECX, then RAX/RCX loads, RAX stores, ADD
immediate/register and MOV EAX literal. The independent decoder
checks exact allocation/release pair and initialization prefix,
all instructions, offsets and immediates. A finite safe trace
proves every load initialized and aligned, full-width access inside
the owned frame, agreement with the source expression, and no
modeled arithmetic fault. Allocation and release transitions
model restoration of RSP and revocation of the frame. The initial
frame backing must be mapped, writable, exclusive, aligned, and
non-wrapping. Other hardware registers/flags are not observed by
this branch-free profile.

The 12 generic named theorems are axiom-free; generated theorems
bind the checked lease plan, symbolic result and actual decoded
bytes. This is a bounded word-level model, not a formal general
allocator, arbitrary Rust interop, general register allocator or
heap ownership proof. Frame bytes are not zeroized. Source-to-plan
bridge, hand-written instruction semantics, actual stack backing,
hardware/OS, core region, and admission/I/O adapters remain trusted.
Full ELF byte regeneration rejects executable/hash substitution;
a wholly replaced valid bundle needs an external trusted identity.

## Reproduce

```sh
export NIYAM_LEAN=/path/to/lean
cargo build --release --locked -p niyam-cli
bundle=$(target/release/niyam build-frame-machine examples/frame_locals.nym 512)
target/release/niyam verify-frame-machine "$bundle" 512
"$bundle/program" 49
# 164
```

Run `NIYAM_LEAN=/path/to/lean bash benchmarks/frame-machine-size.sh`
to reproduce both measured examples, including a maximum-U64 output.
