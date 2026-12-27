#!/usr/bin/env bash
# Native runtime input: build/verify once, execute multiple distinct values.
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
printf 'fixture\tbytes\tsha256\tinput1\toutput1\tinput2\toutput2\n'
for fixture in input_add input_square; do
    bundle="$("$cli" build-input "$root/examples/$fixture.nym" 512)"
    "$cli" verify-input "$bundle" 512 >&2
    out1="$("$bundle/program" 41)"
    out2="$("$bundle/program" 100)"
    if [[ "$fixture" == input_add ]]; then
        [[ "$out1" == 42 && "$out2" == 101 ]]
    else
        [[ "$out1" == 1681 && "$out2" == 10000 ]]
    fi
    printf '%s\t%s\t%s\t41\t%s\t100\t%s\n' "$fixture" "$(stat -c '%s' "$bundle/program")" "$(sha256sum "$bundle/program" | cut -d' ' -f1)" "$out1" "$out2"
done
