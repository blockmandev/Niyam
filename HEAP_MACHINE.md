# M8.7 — bounded dynamic native heap lease (experimental)

The opt-in Linux x86-64 profile allocates one anonymous private writable
mapping whose requested size depends on a checked runtime U64 input.
No linked allocator, Rust standard library or garbage collector is needed.

```nyam
fn main(n: U64) -> U64
    requires n <= 1048575
    ensures result <= 1048582
{
    let block = alloc_words(n + 1);
    let owner = move(block);
    let written = write_word(owner, n, n + 7);
    let value = read_word(written, n);
    let released = free(written);
    value
}
```

Only this straight-line shape is admitted: five distinct immutable bindings,
one move, one initialized last-word store/read and release of the current
owner. The upper input bound is at most 1,048,575 and the nonnegative
increment at most 2^31−1; the post-bound must equal their sum.
Requested bytes are 8*(n+1), from 8 to 8,388,608. Actual kernel page
rounding, resident memory and virtual-address overhead are not bounded by
this payload measure. No arbitrary indexing or general pointers yet.

```sh
export NIYAM_LEAN=/path/to/lean
cargo run --locked -p niyam-cli -- build-heap-machine examples/heap_word.nym 512
cargo run --locked -p niyam-cli -- verify-heap-machine target/niyam/heap-machine-build-... 512
```

## Verification boundary

HeapMachine.lean has 18 axiom-free generic named theorems: size/last-word
bounds, non-wrapping address under the mapping contract, allocation,
transfer and revocation, initialized write/read, and release outcomes.
An independent exact ABI-block template decoder checks the actual bytes,
including mmap/munmap syscall numbers, arguments, registers, arithmetic,
error checks and branches. Generated proofs bind these bytes to the abstract
lease plan and cover each outcome. Verification also regenerates the
complete executable and rejects changed bytes, even with a forged manifest.

The modeled ownership sequence is allocation → transferred owner →
initialized owner → released. A successful release (munmap returns zero)
precedes successful output. mmap's reserved negative errno return range
exits with code 3 without accessing the mapping. Nonzero munmap exits
with code 4 without successful output; the abstract model conservatively
retains the lease on that path. Process-exit reclamation is a trusted Linux
property, not a proof that the failed release succeeded.

The syscall contract requires an exclusive valid aligned mapping, no
address wrap, and syscall/ABI conformance. Linux, the CPU, process-exit
cleanup, the source bridge, wrapper and correspondence of the fixed
decoded block to actual ISA behavior remain trusted. This is not a full
ISA or kernel proof, zeroization guarantee, general heap manager or
100% security claim.

## Reproduction

Run `bash benchmarks/heap-machine-size.sh` for size, hashes and checked
boundary outputs. Run `python3 benchmarks/heap-failure-check.py /path/to/program`
on the verified heap_word binary to test actual Linux allocation failure
(RLIMIT_AS) and release failure (child-only seccomp errno injection;
requires unprivileged seccomp support). Raw results are in benchmarks/.
