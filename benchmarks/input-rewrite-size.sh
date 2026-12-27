#!/usr/bin/env bash
# Compare guarded, no-carry and proof-rewritten input profiles.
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
printf 'fixture\tguarded_bytes\tm75_bytes\tm76_bytes\tguarded_sha256\tm75_sha256\tm76_sha256\tinput1\toutput1\tinput2\toutput2\n'
for fixture in input_rewrite_identity input_rewrite_fold input_rewrite_zero; do
    guarded="$("$cli" build-input "$root/examples/$fixture.nym" 512)"
    optimized="$("$cli" build-input-opt "$root/examples/$fixture.nym" 512)"
    rewritten="$("$cli" build-input-rewrite "$root/examples/$fixture.nym" 512)"
    "$cli" verify-input "$guarded" 512 >&2
    "$cli" verify-input-opt "$optimized" 512 >&2
    "$cli" verify-input-rewrite "$rewritten" 512 >&2
    out1="$("$rewritten/program" 41)"
    out2="$("$rewritten/program" 100)"
    for baseline in "$guarded" "$optimized"; do
        [[ "$out1" == "$("$baseline/program" 41)" && "$out2" == "$("$baseline/program" 100)" ]]
    done
    case "$fixture" in
      input_rewrite_identity) [[ "$out1" == 41 && "$out2" == 100 ]];;
      input_rewrite_fold) [[ "$out1" == 61 && "$out2" == 120 ]];;
      input_rewrite_zero) [[ "$out1" == 0 && "$out2" == 0 ]];;
    esac
    printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t41\t%s\t100\t%s\n' "$fixture" "$(stat -c '%s' "$guarded/program")" "$(stat -c '%s' "$optimized/program")" "$(stat -c '%s' "$rewritten/program")" "$(sha256sum "$guarded/program" | cut -d' ' -f1)" "$(sha256sum "$optimized/program" | cut -d' ' -f1)" "$(sha256sum "$rewritten/program" | cut -d' ' -f1)" "$out1" "$out2"
done
