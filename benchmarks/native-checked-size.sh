#!/usr/bin/env bash
# Compare native-byte-checked and runtime profiles with identical source/output.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
: "${NIYAM_LEAN:?Set NIYAM_LEAN to pinned Lean 4.19.0}"
export NIYAM_LEAN
cargo build --locked -p niyam-cli >&2
cli="$(cargo metadata --format-version 1 --no-deps | python3 -c 'import json,sys;print(json.load(sys.stdin)["target_directory"]+"/debug/niyam")')"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cd "$work"
printf 'fixture\tprofile\tbytes\tsha256\n'
for fixture in universal_add native_arithmetic native_control_flow native_boolean; do
    "$cli" check "$root/examples/$fixture.nym" > expected
    for profile in runtime native-checked; do
        bundle="$("$cli" "build-$profile" "$root/examples/$fixture.nym" 512)"
        "$cli" "verify-$profile" "$bundle" 512 >&2
        "$bundle/program" > actual
        cmp expected actual
        printf '%s\t%s\t%s\t%s\n' "$fixture" "$profile" "$(stat -c '%s' "$bundle/program")" "$(sha256sum "$bundle/program" | cut -d' ' -f1)"
    done
done
