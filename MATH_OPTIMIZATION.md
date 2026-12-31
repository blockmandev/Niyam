# Proof-driven mathematical optimization (E5 roadmap)

Optimization is accepted only when it preserves the original typed
operation, error behavior, ownership/effects and numerical semantics.
A cost model must show benefit on the target; mathematical equality
alone is not an optimization. E2 supplies a data/effect DAG to transform.
The Lean proof layer (`proofs/OptimizationLaws.lean`) checks both the original
foundational laws (`NiyamOptimizationLaws`) and bounded active checked-word
rewrite and tree-reduction proofs (`NiyamActiveOptimization`). Active rewrites
are not enabled inside `niyam-cli` native compilation until lowering and P1
cost-benefit gates pass.

| Track | Method | Required proof and benefit |
| --- | --- | --- |
| E5.1 | Associative monoids and ordered reductions | Associativity, identity, closure, valid intermediate representation; balanced reduction depth O(log N) with O(N) work, ordered chunks for noncommutative ops |
| E5.2 | Closed-form summations | Induction and overflow/fault equivalence; e.g. n(n+1)/2 in a safe widened or divide-first representation, no loop |
| E5.3 | Matrix/recurrence exponentiation | Associative exact matrix or semiring product and checked recurrence equivalence; O(log N) matrix multiplications for fixed dimension |
| E5.4 | FFT/NTT | Exact convolution/moduli and reconstruction bounds, or explicitly specified floating approximation; O(N log N) transform ring operations, threshold-based selection |
| E5.5 | Affine/polyhedral loop transformations | Dependence, index and ownership/effect proofs; legal tiling, fusion, interchange, SIMD and parallelism |
| E5.6 | Bounded equality saturation | Verified rewrite side conditions and independently replayed equivalence witness; bounded e-graph nodes/time/memory; cost extraction |
| E5.7 | Base-complement arithmetic | Proof of exact deficits, widened intermediates, no underflow, equivalence; use only where target cost supports it |

## Reduction laws

Proposed syntax, not implemented:

```text
law combine_associative(a, b, c)
    ensures combine(combine(a, b), c) == combine(a, combine(b, c))
    proven_by assoc_proof;

let total = data.reduce(combine);
```

A fully admitted monoid also proves an identity, closure, termination,
purity and relevant representation/resource constraints. The compiler
can balance the ordered tree without commutativity; permuting elements
needs commutativity or another explicit law. Floating-point addition
is not generally associative. Checked bounded integer operations are
partial: regrouping can introduce or remove overflow unless justified
by a range proof or exact intermediate domain. Wrapping arithmetic
requires an explicitly modular type. Reproducibility can also be
specified using a fixed reduction tree or exact accumulator followed by
one rounding, but these are different semantics from arbitrary
sequential floating-point addition.

OptimizationLaws.lean proves (axiom-free) that an associative operator
with a left identity permits combining reductions of adjacent lists.
It is a mathematical starting point, not a Rust worker/ISA proof.

## Near-base multiplication

For exact a,b,B, deficits da=B-a, db=B-b:

  a*b = B*(a-db) + da*db

because a-db = a+b-B. For natural arithmetic require a,b <= B
and a+b >= B (or use a signed representation). For example:
97*96 = 100*93 + 3*4 = 9312.
The axiom-free complement_product theorem uses exact nonnegative
witnesses c=a-db, a=c+db, b=c+da, B=c+db+da; no truncated
subtraction or wrapping is assumed. Widen intermediate products or
prove bounds, then prove final checked-word equivalence. B a power
of two can enable a shift and a smaller deficit product, but normal
machine multiplication can be faster. Benchmark before selecting.

## Active checked-word rewrite proofs and bounded E5 scope

`proofs/OptimizationLaws.lean` is checked strictly axiom-free under pinned Lean
4.19.0 (zero `sorry`, zero `admit`, zero axioms across all 29 named theorems),
and `niyam r9-certify opt` replays the bounded `NiyamActiveOptimization`
certificate envelope:

- `NiyamOptimizationLaws` (3 axiom-free theorems): `reduce_append`,
  `add_mul_exact`, and `complement_product`.
- `NiyamActiveOptimization` (26 axiom-free theorems):
  - **Checked-word boundedness & fault-preserving rewrites:** `chkVal_lt`,
    `evalBin_bounded`, `evalOpt_bounded`, axiom-free `nat_div_one`,
    `add_zero_right_sound`, `add_zero_left_sound`, `sub_zero_right_sound`,
    `mul_one_right_sound`, `mul_one_left_sound`, `div_one_right_sound`,
    `const_fold_add_sound`, `const_fold_mul_sound`,
    `complement_mul_checked_sound`, `simplifyAdd_sound`, `simplifySub_sound`,
    `simplifyMul_sound`, `simplifyDiv_sound`, `rewriteOnce_sound`, and
    `rewriteBounded_sound` (proving up to `fuel` bounded rewrite passes
    preserve both exact U64 values and ordered `overflow`/`underflow`/`divZero`
    faults).
  - **Tree-shape-independent ordered reduction:** `reduceTree_eq_seq` and
    `reduceTree_shape_independent` (proving any balanced parallel/distributed
    reduction tree matches sequential `reduce` over the flattened sequence).
  - **Negative counterexamples & quota rejection:**
    `unsafe_mul_zero_masks_fault` (proving `0 * (1 / 0)` raises `divZero` and
    cannot be rewritten to `0` without a totality proof),
    `unsafe_reassoc_changes_overflow` (proving unchecked `(u64Max + 1) - 1`
    vs. `u64Max + (1 - 1)` alters overflow behavior),
    `rejects_rewrite_budget_nodes` (`> 4,096` e-graph nodes), and
    `rejects_rewrite_budget_steps` (`> 256` rewrite steps).

### Deterministic resource bounds, thresholds, and TCB boundary

- **Resource bounds (fail-closed):** Bounded E5 rewriting and equality
  saturation cap e-graph nodes at `<= 4,096`, e-classes at `<= 1,024`, rewrite
  iterations at `<= 256`, proof-replay memory at `<= 64 MiB`, and Lean replay
  at `<= 30 s` target (`90 s` hard cap). Exceeding any budget fails closed
  without silent partial rewrites. Parallel associative reductions enforce
  `1 <= P <= 64` workers with `O(P)` auxiliary coordination state
  (`P * 64 B + 64 B`) and `256 KiB` host worker stacks (not zero total RSS).
- **Target promotion thresholds:** `100%` exact value and ordered arithmetic
  fault parity across original and rewritten programs verified before timing;
  any active compiler rewrite must demonstrate `>= 10%` measured compute-time
  or static instruction/byte reduction on pinned Linux x86-64 (P1 protocol,
  warmup + `>= 15` samples) without increasing peak RSS by `> 5%`; parallel
  associative reduction is dispatched only above break-even granularity where
  sync overhead stays `<= 15%`.
- **Explicit TCB boundary:** `proofs/OptimizationLaws.lean` proves abstract
  checked-expression and reduction-tree semantics only. Host Rust rewriters,
  parallel reduction thread scheduling, OS runtime/memory accounting, SIMD
  intrinsics, and any rewrite not yet lowered and decoded to emitted native
  machine bytes remain outside proved machine-code guarantees.

## Research references

- Parallel scan/reduction: https://www.cs.cmu.edu/~guyb/papers/Ble93.pdf
- Equality saturation: https://blog.sigplan.org/2021/04/06/equality-saturation-with-egg/
- LLVM Polly: https://polly.llvm.org/
- Verified polyhedral compilation: https://arxiv.org/abs/2612.08368
- Exact NTT convolution: https://doi.org/10.1002/cpe.7882
