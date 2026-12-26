# Universal numeric-function verification — first implementation slice

Universal verification means quantifying over all permitted inputs, not testing boundary values alone. The current accepted fragment is deliberately incomplete; rejection may mean the proof generator lacks sufficient reasoning, not that the program is necessarily incorrect.

## Supported

- One or more U64 parameters and U64 return in a helper; main takes zero arguments and may return U64 or Bool.
- Helper body consists of parameter/literal expressions using +, -, *; no local bindings, branching, division, remainder or calls in universal helpers yet.
- Preconditions: true or conjunctions of a parameter compared with a U64 literal (less, greater, inclusive, equality); no relational bounds between parameters, disjunction or arbitrary negation.
- Postconditions: true or conjunctions of numeric comparisons over result/parameters/literals and +, -, *. Equality of symbolically identical arithmetic expressions, or equality/ordering inferred from proven intervals. Mathematical contract evaluator uses Nat; universal interval bounds themselves are currently limited to U64. More general mathematical identities are not inferred.
- All helper functions, including unreachable ones, require proof. Calls from main lower from left-to-right argument evaluation to nested lets and an explicit guard that checks precondition, evaluates body, then checks postcondition. Calls in main may be nested. Guard failures block the concrete theorem. The checker conservatively rejects inter-helper calls and unsupported predicates/body syntax.

## Mathematical obligations

For each helper f the generated Lean theorem quantifies over Fin limit (limit = 2^64) for each parameter. It establishes body/pre/post typing, precondition definedness for every typed input, and: if the precondition is true, there exists a bounded numeric result whose model evaluation succeeds and whose postcondition evaluates to true. A body containing arithmetic that could overflow or underflow under an allowed input cannot produce an interval certificate.

Parameter ranges begin at [0, 2^64-1]; precondition proof yields narrower bounds. Arithmetic bounds are propagated using monotone Nat addition/multiplication, and subtraction requires the proved lower bound of the left side to be at least the proved upper bound of the right. Subtraction bounds are conservative. Each result bound, precondition consequence, expression evaluation and postcondition is justified by explicit Lean lemma application. Host numeric computations only propose proof terms; Lean verifies these. Neither solver answers nor test samples stand in for a universal proof.

All helper theorem statements are conjoined in program_ok with concrete main typing, successful execution and contract obligations. The Lean checker requires an axiom-free program_ok report and successful exit. The model guard and all checked theorem statements refer to the actual lowered expressions, not an unrelated symbolic formula. The parser and formal lowering are still trusted; they are not proved to preserve arbitrary source semantics. No new axioms were added to the trust policy.

## Evidence and limits

Use examples/universal_add.nym for a U64 domain-bounded increment. Tests include multi-argument addition, bounded squaring, decrease, max-value identity, contradictory bounds, unguarded overflow/underflow, false postconditions, invalid calls, unused unsafe helper, unsupported helper syntax and altered proof text. Native execution still specializes the closed main result and uses trusted Rust 1.101.0, not a verified general-function backend. Bundles use version 2; prior-model bundles are not silently treated as valid against the updated proof model.

Next: richer relational/symbolic constraints and safe division/remainder, branches and lets in universal helpers, modular helper-to-helper verification, broader parameter types and canonical typed IR with verified lowering.
