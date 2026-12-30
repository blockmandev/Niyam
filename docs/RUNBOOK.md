# CLI runbook

## Index

- Local verification: how to check a known example
- Monitoring and failures: how to reproduce findings

## Local verification

Use the [pinned tools](STACK.md) on Linux x86-64. Set `NIYAM_LEAN` to the trusted Lean 4.19.0 executable and run from the repository root.

```sh
timeout 120s cargo run --locked -p niyam-cli -- check examples/universal_add.nym
timeout 120s "$NIYAM_LEAN" proofs/HeapMachine.lean
timeout 120s "$NIYAM_LEAN" proofs/Memory.lean
timeout 120s cargo run --locked -p niyam-cli -- build-heap-machine examples/heap_word.nym 512
timeout 120s cargo run --locked -p niyam-cli -- verify-heap-machine target/niyam/heap-machine-build-... 512
```

`build-heap-machine` and `verify-heap-machine` enforce M1 contract typing (`niyam-core`), M2 ownership/borrowing/branching cleanup (`proofs/Memory.lean`), M8.7/M8.8 multi-mapping bounds, indexing, and ABI-block decoding (`proofs/HeapMachine.lean`), IO1 decimal adapter checks (`proofs/NativeIO.lean`), and exact byte regeneration within the 512-byte compact ELF limit on Linux x86-64. For artifact replay, use the [root README build and verify example](../README.md#universally-checked-function-and-native-program). Run the [verification suite](TESTING.md) before reporting proof evidence. Capture the command, revision, exit status and relevant diagnostics.

## Monitoring and failures

Watchman runs the workspace checks defined in [its monitor file](../.incord/watch.toml) serially with explicit time limits. For a failure, reproduce the named command with the pinned tools and timeout, then record the output. For proof failures, preserve the failing artifact and repeat the relevant invocation under the pinned Linux setup with the original checks enabled. For P1, follow the [handover protocol](../NIYAM_MASTER_HANDOVER.md#p1-actionable-benchmark-protocol).
