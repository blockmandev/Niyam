# E3 — bounded native fused square stream

E3 is an opt-in Linux x86-64 profile, not the general E2 DAG compiler.
It fuses range creation, square mapping, divisibility filtering and
ordered first-match selection into one native register loop. No array
of candidates, heap allocation, allocator, Rust runtime, dynamic
loader, thread pool or external scheduler is linked into the emitted ELF.

```nym
fn main(n: U64) -> U64
    requires n <= 1000000000
    ensures result <= 1000000000000000000
{
    stream_first_square(n, 9999)
}
```

Use `niyam build-stream-machine examples/native_stream.nym 512` and
`niyam verify-stream-machine <bundle> 512`. The artifact's sole
argument is an unsigned decimal integer; output is an unsigned
decimal followed by newline. A value outside its contract exits 2.
The divisor must be a positive source literal; the input bound L must
not exceed U32_MAX and declared result bound must be at least L².
Positive roots 1 through n are visited in ascending order. Return
the square of the earliest divisible root, or zero on an empty range
or miss. This is deterministic first-match, not find_any.
No arbitrary closure, runtime divisor, symbolic shortcut, quantum
execution or native parallel worker support is admitted in E3.

## Proof and resource boundary

A 73-byte x86-64 register-only core includes the admission guard,
multiply/divide, branch, increment and result selection. It has no
memory operands or stack mutation. The reused fixed argv/decimal
adapters use at most 40 bytes below entry RSP (32-byte output buffer
and an 8-byte temporary); the kernel-provided argv/initial stack,
virtual mappings, kernel storage and build-time proof memory are
not included. Working state is independent of n: O(1), not zero
process memory. Worst-case time is O(n); early hits stop the scan.

The independent Lean decoder matches the complete core template,
validates every byte and decodes the embedded limit and divisor.
Fourteen generic theorems are checked without axioms. They cover
the source first-match specification, least witness, bounded
arithmetic, progress/termination and result/test counts, the
abstract register-loop agreement, and decoded admission/rejection.
Generated certificates require exact decoding and universal
admitted result/word safety. When L² < divisor, the generated
full-scan theorem certifies exactly n abstract tests and a miss
for every admitted input. Verification regenerates the entire ELF
and proof, checks a size budget, and compares exact bytes before
checking consistency of recorded hashes. A swapped executable with
a matching forged hash is rejected.

This is a fixed-template decoder and abstract register-loop model,
not a proof of every individual ISA step, ELF loader or syscall.
The CPU semantics, source-to-plan admission, wrapper/encoder
semantics and OS are trusted. The certificate covers the source
in the bundle, not external authorship or source confidentiality.
No claim of zero memory use, quantum speedup, universal memory
safety or superiority over Rust is made.

## Reproduce measurements

```sh
cargo build --release --locked -p niyam-cli
NIYAM_LEAN=/path/to/lean python3 benchmarks/native-stream.py target/release/niyam
```

The separate full-scan fixture sets the divisor to U64_MAX,
which is above all squares at its admitted bound of one billion.
No optimization replaces the loop; the native execution actually
visits all roots. The original divisor-9999 fixture only tests
through root 3333 when the bound allows it. The benchmark compares
matching full scans to E1 host one-worker mode, not arbitrary
programs or a separately optimized Rust baseline. See BENCHMARKS.md.
