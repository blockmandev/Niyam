# Mathematical model — first slice

`Core.lean` specifies a small closed-expression language (checked U64 arithmetic, Boolean operators, comparisons, short circuit, conditional selection) and defines its evaluation as a total function returning a value or explicit fault. It includes determinism/total-outcome/bounded-numeric-value theorems for that model and concrete examples. Total outcome is not the same as fault-free successful evaluation. Theorems do not yet cover named functions, contracts, typed environments, the Rust AST, parser, or machine code.

Run with pinned Lean 4.19.0: `cd proofs && lean Core.lean`. The next milestone must formalize typing, environments, calls, contracts, and prove correspondence or independently validate the lowered program. Never label the Rust interpreter as verified from this file alone.
