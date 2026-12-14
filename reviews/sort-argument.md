# Review of the five-node test

14 December 2026 · [Issue 96](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/96) · [C068](../research/claims/C068.md) · [Proof 8ecd967](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/8ecd967bec7101610a15c010143cc0816977487b) · [Question](../research/problem.md)

## Independent readings

A mathematical reader accepted the case with an R-sorted product and exact domain e. Their first objection was that the product used to type g e might differ from a typable product below W. They withdrew it after checking [the argument](../formal/FrontierResearch/SortArgument.lean#L43-L69). Comparing the reducts forces the other domain to reduce to e. The [neutral substitution theorem](../research/claims/C031.md) applies even when e cannot have that domain as its R type. The reader agreed that any assignment to the second product suffices by [C067](../research/claims/C067.md).

The reader also suggested that no independent codomain was needed in the converse for the whole product. This was too strong. In [box](../formal/FrontierResearch/PairWitness/Fork.lean#L10-L22) the weakening makes the new variable unused. Recovering an instance of a body does not supply a typing under a free parameter. We separated the [dependent theorem](../formal/FrontierResearch/SortArgumentProduct.lean#L70-L81), which recovers only a reduct of the specialized body. The [whole-product converse](../formal/FrontierResearch/SortArgumentProduct.lean#L93-L115) is proved for the first, nondependent product. An arbitrary later product need not bound every assignment. The [later control](../formal/FrontierResearch/SortArgumentControl.lean#L30-L38) disproves that strengthening. It does not disprove existence of a typed reduct.

A separate reader audited the Lean definitions and imports. They found no gap in the historical orientation, the direct-call bridge, the two instances or the size theorem. They distinguished the call premise from an ordinary typing of the fixed lambda and from the exact assigned type in the conclusion of EP. They also confirmed that the whole-product equivalence depends on the specialized theorem through the unused parameter case. The lift to all specifications uses [HeadCall.universal](../formal/FrontierResearch/HeadCall.lean#L73-L75). There is no claim of a converse for every specification taken separately.

## What the five nodes count

[Issue 74](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/74) proposed the one-sort expression and the root step hiding an unused product. The [earlier notes](../notes/parallel-readings.md#five-nodes-and-a-dependent-change) remain a record of the proposal. This release verifies the one-sort fixed-subject test and the conditional size bound. Neither an example of a failing context nor the other proposed changes of declarations follows. No minimality result for all systems is asserted. In particular [C054](../research/claims/C054.md) uses three nodes and two additional sorts. [C047](../research/claims/C047.md) counts assignments.

The [size theorem](../formal/FrontierResearch/SortArgumentSize.lean#L131-L169) supplies inference in the original context under Reforms and R validity. It does not infer the exact target type from small subject size. To use the historical final expansion, check the syntactic condition also on the target. To discharge the R validity premise this way, check every declaration. No condition is placed on intermediate terms in the given ordinary derivation.

A mathematical reader reconstructed the size argument before opening the new Lean. They flagged a false shortcut through closure under substitution. For example, (λx:★.λz:★.x) (f a) can pass the syntax test and contract to λz:★.f a, which fails it. Take f:★ → ★ and a:★. Our induction uses only subexpressions of the original subject. It makes no closure assumption.

They also required a local lifting argument for the restricted theorem. Applying a global equivalence of EP statements to this class of inputs would be unjustified. The proof uses [reflection on one derivation](../formal/FrontierResearch/Reflection.lean#L196-L206). This gives an actual R assignment in the original system convertible to the requested type. The final join is taken in that original system. The matching upper bound uses [the direct-call encoding](../formal/FrontierResearch/SortArgumentTest.lean#L24-L67) and [diagonalFixed](../formal/FrontierResearch/SortArgumentFixed.lean#L42-L66) independently of the lower bound. Its declarations are R-valid and need not pass the syntax test.

## Controls and verification

The [dependent control](../formal/FrontierResearch/SortArgumentControl.lean#L16-L28) and the [inhabited root case](../formal/FrontierResearch/SortArgumentControl.lean#L40-L52) derive actual typings without assuming any of the tests. The control on the specialized result is negative for the proposed assignment bound only.

All six modules passed individual Lean checks. Of 36 new exact axiom reports, three use no axioms, one uses propext, 26 use propext and Quot.sound, and six also use Classical.choice. The count and normality proofs use no axioms.

The full check uses a clean clone at 8ecd967 with the previous Lake build cache. Run `LEAN_NUM_THREADS=1 python3.12 scripts/check_formal.py` from the root. This checks the entire axiom inventory and invokes fresh kernel replay. [Issue 96](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/96) records the final counts, integrated revision, clean reproduction and CI. The finite probe has a separate status.
