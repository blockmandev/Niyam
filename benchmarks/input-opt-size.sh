#!/usr/bin/env bash
# Compare guarded and proof-optimized native input profiles.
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
printf 'fixture\tguarded_bytes\toptimized_bytes\tsaved_bytes\tguarded_sha256\toptimized_sha256\tinput1\toutput1\tinput2\toutput2\n'
for fixture in input_add input_square input_affine; do
    guarded="$("$cli" build-input "$root/examples/$fixture.nym" 512)"
    optimized="$("$cli" build-input-opt "$root/examples/$fixture.nym" 512)"
    "$cli" verify-input "$guarded" 512 >&2
    "$cli" verify-input-opt "$optimized" 512 >&2
    out1="$("$optimized/program" 41)"
    out2="$("$optimized/program" 100)"
    [[ "$out1" == "$("$guarded/program" 41)" && "$out2" == "$("$guarded/program" 100)" ]]
    case "$fixture" in
      input_add) [[ "$out1" == 42 && "$out2" == 101 ]];;
      input_square) [[ "$out1" == 1681 && "$out2" == 10000 ]];;
      input_affine) [[ "$out1" == 62 && "$out2" == 180 ]];;
    esac
    a="$(stat -c '%s' "$guarded/program")"
    b="$(stat -c '%s' "$optimized/program")"
    printf '%s\t%s\t%s\t%s\t%s\t%s\t41\t%s\t100\t%s\n' "$fixture" "$a" "$b" "$((a-b))" "$(sha256sum "$guarded/program" | cut -d' ' -f1)" "$(sha256sum "$optimized/program" | cut -d' ' -f1)" "$out1" "$out2"
done
