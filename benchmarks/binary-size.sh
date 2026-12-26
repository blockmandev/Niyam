#!/usr/bin/env bash
# Closed constant-output benchmark only. All executables must print 42 + LF.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
: "${NIYAM_LEAN:?Set NIYAM_LEAN to pinned Lean 4.19.0}"
export NIYAM_LEAN
cargo build --locked -p niyam-cli >&2
cli="$root/target/debug/niyam"
# Respect Cargo's configured target directory via cargo metadata.
cli="$(cargo metadata --format-version 1 --no-deps | python3 -c 'import json,sys;print(json.load(sys.stdin)["target_directory"]+"/debug/niyam")')"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cd "$work"
echo "# $(uname -sm)"
echo "# $(rustup run 1.101.0 rustc --version)"
echo "# $(gcc --version | head -1)"
echo "# $(g++ --version | head -1)"
if go_version="$(go version 2>/dev/null)" && [[ "$go_version" == "go version "* ]]; then
    echo "# $go_version"
    have_go=1
else
    echo "# Go compiler unavailable; skipped"
    have_go=0
fi
echo "# $(ld --version | head -1)"
printf '42\n' > expected
printf 'name\tbytes\tsha256\tlinkage\n'
report() {
    local name="$1" bin="$2" linkage="$3"
    "$bin" > actual
    cmp expected actual
    printf '%s\t%s\t%s\t%s\n' "$name" "$(stat -c '%s' "$bin")" "$(sha256sum "$bin" | cut -d' ' -f1)" "$linkage"
}
tiny="$("$cli" build-tiny "$root/examples/universal_add.nym" 222)"
"$cli" verify-tiny "$tiny" 222 >&2
report niyam-tiny "$tiny/program" "no interpreter, no shared library; ET_DYN"
standard="$("$cli" build "$root/examples/universal_add.nym")"
report niyam-rust-backend "$standard/program" "dynamic libc, libgcc"
printf 'fn main() { println!("{}", 42u64); }\n' > main.rs
rustup run 1.101.0 rustc --edition=2024 -C opt-level=z -C strip=symbols -C panic=abort -C lto=fat -C codegen-units=1 main.rs -o rust-lto
report rust-lto ./rust-lto "dynamic libc, libgcc"
cat > main.c <<'C'
#include <stdio.h>
int main(void) { return puts("42") < 0; }
C
gcc -Os -s -fPIE -pie main.c -o c-dynamic
report c-gcc ./c-dynamic "dynamic libc"
if gcc -Os -s -static main.c -o c-static; then
    report c-gcc-static ./c-static "static libc"
else
    echo "# static C unavailable" >&2
fi
cat > main.cpp <<'CPP'
#include <iostream>
int main() { std::cout << 42 << '\n'; return !std::cout; }
CPP
g++ -Os -s -fPIE -pie main.cpp -o cpp
report cpp-gcc ./cpp "dynamic C++ runtime, libc"
cat > main.go <<'GO'
package main
import ("os")
func main() { if n, err := os.Stdout.WriteString("42\n"); err != nil || n != 3 { os.Exit(1) } }
GO
if [[ "$have_go" == 1 ]]; then
    CGO_ENABLED=0 GO111MODULE=off GOTOOLCHAIN=local GOPROXY=off go build -trimpath -ldflags="-s -w -buildid=" -o go-bin main.go
    report go ./go-bin "static Go runtime"
fi
cat > main.s <<'ASM'
.text
.global _start
_start:
  mov $1, %eax
  mov $1, %edi
  lea message(%rip), %rsi
  mov $3, %edx
  syscall
  cmp $3, %rax
  setne %dil
  movzbl %dil, %edi
  mov $60, %eax
  syscall
message: .ascii "42\n"
.section .note.GNU-stack,"",@progbits
ASM
as --64 main.s -o main.o
ld -s --build-id=none -z noexecstack -o asm main.o
report gnu-asm-ld ./asm "no shared library; fixed ET_EXEC"
