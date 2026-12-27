#!/usr/bin/env bash
# Compare M7.6 and compact native M7.7 on the same runtime sources.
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
printf 'fixture\tm76_bytes\tm77_bytes\tm76_sha256\tm77_sha256\tinput1\toutput1\tinput2\toutput2\n'
measure() {
    local fixture="$1" original compact out1 out2
    original="$("$cli" build-input-rewrite "$root/examples/$fixture.nym" 512)"
    compact="$("$cli" build-input-compact "$root/examples/$fixture.nym" 512)"
    "$cli" verify-input-rewrite "$original" 512 >&2
    "$cli" verify-input-compact "$compact" 512 >&2
    out1="$("$compact/program" 41)"
    out2="$("$compact/program" 100)"
    [[ "$out1" == "$("$original/program" 41)" && "$out2" == "$("$original/program" 100)" ]]
    case "$fixture" in
      input_add) [[ "$out1" == 42 && "$out2" == 101 ]];;
      input_square) [[ "$out1" == 1681 && "$out2" == 10000 ]];;
      input_affine) [[ "$out1" == 62 && "$out2" == 180 ]];;
      input_rewrite_identity) [[ "$out1" == 41 && "$out2" == 100 ]];;
      input_rewrite_fold) [[ "$out1" == 61 && "$out2" == 120 ]];;
      input_rewrite_zero) [[ "$out1" == 0 && "$out2" == 0 ]];;
    esac
    printf '%s\t%s\t%s\t%s\t%s\t41\t%s\t100\t%s\n' "$fixture" "$(stat -c '%s' "$original/program")" "$(stat -c '%s' "$compact/program")" "$(sha256sum "$original/program" | cut -d' ' -f1)" "$(sha256sum "$compact/program" | cut -d' ' -f1)" "$out1" "$out2"
}
# Two independent samples at a time; outputs stay in fixture order.
fixtures=(input_add input_square input_affine input_rewrite_identity input_rewrite_fold input_rewrite_zero)
for ((i=0; i<${#fixtures[@]}; i+=2)); do
    a="${fixtures[i]}"
    b="${fixtures[i+1]}"
    measure "$a" > "$a.tsv" & pa=$!
    measure "$b" > "$b.tsv" & pb=$!
    wait "$pa"
    wait "$pb"
    cat "$a.tsv" "$b.tsv"
done
