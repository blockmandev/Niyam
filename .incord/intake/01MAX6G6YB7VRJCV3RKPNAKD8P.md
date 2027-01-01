# Existing issues

Collected at Go (1 issues). They are the run's first work.

## Area .

- test-root-cb1534f6 [test] area .: `cargo test --quiet` failed, exit 101 | etimes stdout ---- |  | thread 'heap_machine::tests::heap_admission_and_lifetimes' (8160) panicked at crates\niyam-proof\src\heap_machine.rs:235:13: | fn main(n: U64) -> U64 |     requires n <= 1048575 |     ensures result <= 1048582 | { |     let block = alloc_words(n + 1); |     let owner = move(block); |     let written = write_word(owner, n, n + 7); |     let value = read_word(written, n); |     let released = free(written); |     value | } |  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace |  | ---- while_loop::tests::rejects_non_decreasing_and_unsafe stdout ---- |  | thread 'while_loop::tests::rejects_non_decreasing_and_unsafe' (25740) panicked at crates\niyam-proof\src\while_loop.rs:286:13: | fn main(n: U64) -> U64 |     requires n <= 10000000 |     ensures result <= 10000000 | { |     while_verified(n, state > 0, state, |         if state < 3 { 0 } else { state - 3 }, iterations) | } |  |  |  | failures: |     heap_machine::tests::heap_admission_and_lifetimes |     while_loop::tests::rejects_non_decreasing_and_unsafe |  | test result: FAILED. 13 passed; 2 failed; 18 ignored; 0 measured; 0 filtered out; finished in 0.03s |  | warning: variable does not need to be mutable |   --> crates\niyam-proof\src\lib.rs:72:21 |    | | 72 |             let mut builder = fs::DirBuilder::new(); |    |                 ----^^^^^^^ |    |                 | |    |                 help: remove this `mut` |    | |    = note: `#[warn(unused_mut)]` (part of `#[warn(unused)]`) on by default |  | error: test failed, to rerun pass `-p niyam-proof --lib` (fix: fix_check).

## Not looked at

- 5 more checks were not run: at most 40 run at Go
