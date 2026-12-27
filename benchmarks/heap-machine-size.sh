#!/usr/bin/env bash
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
printf 'fixture\tbytes\tsha256\tmax_payload_bytes\tinput0\toutput0\tinput1\toutput1\tinput2\toutput2\n'
for fixture in heap_word heap_word_small; do
    bundle="$("$cli" build-heap-machine "$root/examples/$fixture.nym" 512)"
    "$cli" verify-heap-machine "$bundle" 512 >&2
    if [[ "$fixture" == heap_word ]]; then max=1048575; a=7; b=14; c=1048582; else max=31; a=0; b=7; c=31; fi
    x="$("$bundle/program" 0)"; y="$("$bundle/program" 7)"; z="$("$bundle/program" "$max")"
    [[ "$x" == "$a" && "$y" == "$b" && "$z" == "$c" ]]
    printf '%s\t%s\t%s\t%s\t0\t%s\t7\t%s\t%s\t%s\n' "$fixture" "$(stat -c '%s' "$bundle/program")" "$(sha256sum "$bundle/program" | cut -d' ' -f1)" "$((8*(max+1)))" "$x" "$y" "$max" "$z"
done
