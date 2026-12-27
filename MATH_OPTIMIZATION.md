# Proof-driven mathematical optimization (E5 roadmap)

Optimization is accepted only when it preserves the original typed
operation, error behavior, ownership/effects and numerical semantics.
A cost model must show benefit on the target; mathematical equality
alone is not an optimization. E2 supplies a data/effect DAG to transform.
These capabilities are planned except the two abstract law families
checked by OptimizationLaws.lean. They are not active compiler rewrites.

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

## Research references

- Parallel scan/reduction: https://www.cs.cmu.edu/~guyb/papers/Ble93.pdf
- Equality saturation: https://blog.sigplan.org/2021/04/06/equality-saturation-with-egg/
- LLVM Polly: https://polly.llvm.org/
- Verified polyhedral compilation: https://arxiv.org/abs/2612.08368
- Exact NTT convolution: https://doi.org/10.1002/cpe.7882
