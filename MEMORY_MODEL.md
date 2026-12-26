# Niyam memory and resource model — proposed

## Scope

v0.1 exposes no pointers, heap, mutable reference, allocator, IO resources or concurrency. Host/compiler memory and Rust-generated infrastructure are not yet formally verified. Later releases introduce a linear resource system with a formal semantics before implementation. Memory safety and absence of leaks, bounded memory, and termination are different properties.

## Resource semantics

Model a heap H mapping allocation identities to live storage and a linear ledger L mapping unique ownership tokens to resource identities. Borrow permissions are tracked separately. A resource may represent a buffer, file, socket, thread handle, lock or device allocation. Model acquisition failure explicitly as a typed Result. Specify allocator, allocation size, alignment and arithmetic without overflow.

Invariants:
- Every live owned allocation has exactly one owning token; tokens cannot be copied or forged. Transfer consumes the source token and creates the receiver's ownership.
- Access uses live, in-bounds typed provenance and valid permission. Mutable access is exclusive; shared access cannot mutate. A borrow cannot outlive its owner, survive a move/release, or be silently extended by foreign code.
- Release consumes the owner exactly once, with no outstanding conflicting borrows. It invalidates the identity; address reuse does not revive old references.
- On every proved terminating path, obligations track each acquisition as released, explicitly transferred to a surviving owner, or intentionally retained under a declared lifetime/budget. Transfer does not establish eventual release by itself.
- Do not expose forget/leak operations in verified code, implicit strong ownership cycles, raw-pointer dereference, unchecked arithmetic or arbitrary destructor escape. Resource graphs with cycles require a separately specified lifetime/region or verified reclamation mechanism.
- Failure, early return and cancellation have explicit cleanup semantics. Do not rely on an unconditional assumption that Rust Drop always runs. Process crash, power loss, OOM and abrupt termination are outside normal cleanup guarantees; separately define recovery and OS reclamation behavior.

For each resource class track acquired = released + transferred_out + live_local (plus incoming transfers in accounting). Count live bytes with size-preserving accounting; distinguish total allocation volume, peak live bytes and unreachable storage. Scoped cleanup proves that local live obligations are empty on scope exit, not that every long-running process uses bounded memory. Prove bounds for service loops when required.

## Planned syntax and stages

Use affine read borrows where safe and linear owned resources with explicit cleanup/transfer obligations. Begin with uniquely owned bounded buffers and non-escaping borrows, then introduce regions, composite structures and approved collections. No garbage collector is mandatory; a future optional memory strategy requires its own proof contract. All syntax for owned values and lifetimes is TBD through a spec revision.

## Rust boundaries

Foreign resource handles are opaque and tied to versioned acquire/release contracts. Direct linking requires an explicit trusted/verified classification and no silent assumption about allocator compatibility, raw pointers, callbacks or destruction. Unverified crates must be isolated to protect the core; isolation does not prove their internal absence of leaks. Enforce quotas and reclaim worker-owned resources on teardown where the OS supports it.

## Acceptance gates (post-v0.1)

Positive: unique allocation, exclusive borrow, move to new owner, release, early-result cleanup, nested resources and scoped regions. Negative: use-after-free, double release, copying ownership, aliasing mutable borrows, escaping borrow, leaked token, unaccounted failure path, cycles, out-of-bounds and integer overflow in size calculation. Require model theorems plus executable positive/negative and adversarial tests; sanitizers supplement proofs, never replace them.
