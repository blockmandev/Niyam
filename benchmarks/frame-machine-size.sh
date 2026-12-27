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
printf 'fixture\tbytes\tsha256\tframe_bytes\tinput0\toutput0\tinput1\toutput1\tinput2\toutput2\n'
for fixture in frame_locals frame_boundary; do
    bundle="$("$cli" build-frame-machine "$root/examples/$fixture.nym" 512)"
    "$cli" verify-frame-machine "$bundle" 512 >&2
    if [[ "$fixture" == frame_locals ]]; then max=1000000; a=17; b=164; c=3000017; frame=40; else max=9223372036854775807; a=1; b=99; c=18446744073709551615; frame=32; fi
    x="$("$bundle/program" 0)"; y="$("$bundle/program" 49)"; z="$("$bundle/program" "$max")"
    [[ "$x" == "$a" && "$y" == "$b" && "$z" == "$c" ]]
    printf '%s\t%s\t%s\t%s\t0\t%s\t49\t%s\t%s\t%s\n' "$fixture" "$(stat -c '%s' "$bundle/program")" "$(sha256sum "$bundle/program" | cut -d' ' -f1)" "$frame" "$x" "$y" "$max" "$z"
done
