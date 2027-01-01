# Quality standard

Every change in this project meets each item below. A worker checks its own diff against them before it reports; the
lead and the proxy check the diff against them, item by item, before a task is accepted. Anything that does not meet
one is an open issue, never a silent omission. This file is the project's own: edit it, and every run reads it as
written.

## 1. Correctness and root causes
The change does what the task asks, on every path, and a bug is fixed where it starts, never patched where it shows.
When fixing a bug in one class, subclass, or helper, audit all sibling classes, subclasses, and helpers in touched files for the same bug pattern.
For numerical, scientific, or data-analysis pipelines, verify join semantics (inner vs left join), denominators, units, and deduplication against domain convention — never fabricate zeros for reference/lookup keys that were not even observed in the unfiltered dataset unless the specification explicitly requires zero-filling unobserved groups.
Never trust existing comments or docstrings in a starter or buggy codebase as ground truth — audit core mathematical, statistical, and algorithmic estimators from first principles (e.g. unbiased vs. biased estimators on finite samples) rather than masking a biased metric with threshold tuning.
Never rationalize away concrete schema, column-type (`TIMESTAMP` vs `DATE`, `int` vs `float`), materialization (`table` vs `view`), precision, or specification mismatches as "minor" or non-blocking — any concrete spec or type mismatch must be fixed before passing.
State the root cause of every fix. No workaround, shortcut or hack, and no bypass of any check, gate or hook.

## 2. No duplication
Before writing anything, search the code that exists: the code index (`code_search` for what does a job,
`code_find_symbol` for a name, `code_read_symbol` to read one definition, `code_neighbors` for what calls it) and the
task's own diff. Reuse or extend what is there. Never write a second copy of a function, a type or a tree of code.

## 3. No dead or unreachable code
No function, branch, flag, import or file that nothing reaches. Code replaced by the change is removed with it.

## 4. No leaks
Every timer, listener, subscription, child process, file handle, connection and lock that the change opens is released
on every path, errors included. Every cache, queue and buffer has a bound.

## 5. Naming and comments
Names say what a thing is or does. Every definition carries a comment saying what it does and why, who calls it, and the
other code doing the same job, with a `Topic:` line.

## 6. Errors and edge cases
Every error is handled or passed up with what failed and why; none is swallowed. Empty, missing, oversized and
concurrent inputs, timeouts and partial failures are handled, and the user is told what to do next.

## 7. Security
Every input from outside is validated. No secret, key or token in code, logs or commits. No command, query or path is
built from unchecked input. For parsers, filters, and sanitizers (HTML, JS, CSS, SQL, URLs), verify against adversarial nested, entity-encoded, and parser-differential inputs (e.g., `iframe srcdoc`, SVG/MathML, mXSS, event handlers, protocol URIs) in the real target runtime rather than relying solely on regex or happy-path unit tests. When filtering or redacting restricted modules or outputs, preserve full runtime execution and return values (never replace live imported helpers with `undefined` or empty stubs), and verify emitted artifacts execute cleanly under config or policy mutations.

## 8. Performance
No needless work on a hot path: no repeated reads, scans or calls a value already in hand answers, no unbounded loop or
wait, no blocking call where the caller cannot wait.
For runtime/speedup optimization tasks in repositories with compiled native code (C, C++, Cython, Rust), inspect the
repository's actual build toolchain (`uv`, `meson`, `ninja`, `cmake`, `cargo`, `pyproject.toml`) and optimize the
single-pass native hot loop rather than settling for high-level multi-pass temporary-array workarounds in Python.

## 9. Tests, and a real test
Tests prove the change and fail without it — covering both positive and negative boundary cases (omitted flags, input mutation, and downstream validators, not only happy paths). No test is skipped, deleted, loosened or weakened, and no lint or type warning is suppressed. Beyond the tests, the change is exercised the way a user meets it (the command, the route, the screen, or live UI visual snapshots via `inbrowse` / Watchman Browser end to end), and the report shows the exact command and its real output.
When auditing or verifying slow simulations, numerical solvers, or large batch evaluators, validate accuracy and runtime on a small slice (1–2 samples or reduced grid) first before running full sweeps so checks complete promptly without timing out.

## 10. No gaps
Nothing the task asks is left out. Programmatically verify every explicit quantitative constraint in the specification (output file/model byte size limits, memory caps, runtime budgets, exact paths/formats) before concluding. What cannot be done is reported as a remaining issue with why, never left unsaid.
