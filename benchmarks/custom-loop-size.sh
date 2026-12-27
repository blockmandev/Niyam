#!/usr/bin/env bash
# Exact size and differential correctness of two M8.1 custom loop artifacts.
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
for fixture in custom_loop custom_loop_saturating; do
    bundle="$("$cli" build-custom-loop "$root/examples/$fixture.nym" 512)"
    "$cli" verify-custom-loop "$bundle" 512 >&2
    a="$("$bundle/program" 0)"
    b="$("$bundle/program" 3)"
    c="$("$bundle/program" 10000000)"
    case "$fixture" in
      custom_loop) [[ "$a" == 3 && "$b" == 31 && "$c" == 3 ]];;
      custom_loop_saturating) [[ "$a" == 0 && "$b" == 3 && "$c" == 10 ]];;
    esac
    printf '%s\t%s\t%s\t0\t%s\t3\t%s\t10000000\t%s\n' "$fixture" "$(stat -c '%s' "$bundle/program")" "$(sha256sum "$bundle/program" | cut -d' ' -f1)" "$a" "$b" "$c"
done
