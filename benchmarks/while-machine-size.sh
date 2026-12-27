#!/usr/bin/env bash
# Measure actual runtime-input while executables after proof replay.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
: "${NIYAM_LEAN:?Set NIYAM_LEAN to pinned Lean 4.19.0}"
export NIYAM_LEAN
cargo build --release --locked -p niyam-cli >&2
cli="$(cargo metadata --format-version 1 --no-deps | python3 -c 'import json,sys;print(json.load(sys.stdin)["target_directory"]+"/release/niyam")')"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cd "$work"
printf 'fixture\tbytes\tsha256\tinput0\toutput0\tinput1\toutput1\tinput2\toutput2\n'
for fixture in while_loop while_loop_nested; do
    bundle="$("$cli" build-while-machine "$root/examples/$fixture.nym" 512)"
    "$cli" verify-while-machine "$bundle" 512 >&2
    if [[ "$fixture" == while_loop ]]; then max=10000000; stride=3; else max=2500000; stride=12; fi
    a="$("$bundle/program" 0)"
    b="$("$bundle/program" 13)"
    c="$("$bundle/program" "$max")"
    [[ "$a" == 0 && "$b" == "$(((13+stride-1)/stride))" && "$c" == "$(((max+stride-1)/stride))" ]]
    printf '%s\t%s\t%s\t0\t%s\t13\t%s\t%s\t%s\n' "$fixture" "$(stat -c '%s' "$bundle/program")" "$(sha256sum "$bundle/program" | cut -d' ' -f1)" "$a" "$b" "$max" "$c"
done
