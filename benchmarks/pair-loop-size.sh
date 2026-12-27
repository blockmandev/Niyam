#!/usr/bin/env bash
# Exact size and differential correctness of two M8.2 pair loop artifacts.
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
for fixture in pair_loop pair_loop_swap; do
    bundle="$("$cli" build-pair-loop "$root/examples/$fixture.nym" 512)"
    "$cli" verify-pair-loop "$bundle" 512 >&2
    a="$("$bundle/program" 0)"
    b="$("$bundle/program" 3)"
    c="$("$bundle/program" 10000000)"
    case "$fixture" in
      pair_loop) [[ "$a" == 20 && "$b" == 29 && "$c" == 50 ]];;
      pair_loop_swap) [[ "$a" == 80 && "$b" == 20 && "$c" == 80 ]];;
    esac
    printf '%s\t%s\t%s\t0\t%s\t3\t%s\t10000000\t%s\n' "$fixture" "$(stat -c '%s' "$bundle/program")" "$(sha256sum "$bundle/program" | cut -d' ' -f1)" "$a" "$b" "$c"
done
