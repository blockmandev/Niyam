# CLI runbook

## Index

- Local verification: how to check a known example
- Monitoring and failures: how to reproduce findings

## Local verification

Use the [pinned tools](STACK.md) on Linux x86-64. Set `NIYAM_LEAN` to the trusted Lean 4.19.0 executable and run from the repository root.

```sh
timeout 120s cargo run --locked -p niyam-cli -- check examples/universal_add.nym
```

For artifact replay, use the [root README build and verify example](../README.md#universally-checked-function-and-native-program). Run the [verification suite](TESTING.md) before reporting proof evidence. Capture the command, revision, exit status and relevant diagnostics.

## Monitoring and failures

Watchman runs the workspace checks defined in [its monitor file](../.incord/watch.toml) serially with explicit time limits. For a failure, reproduce the named command with the pinned tools and timeout, then record the output. For proof failures, preserve the failing artifact and repeat the relevant invocation under the pinned Linux setup with the original checks enabled. For P1, follow the [handover protocol](../NIYAM_MASTER_HANDOVER.md#p1-actionable-benchmark-protocol).
