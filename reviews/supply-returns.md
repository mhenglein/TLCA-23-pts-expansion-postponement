# Review of the C090 substitution exclusions

14 December 2026 · [Claim](../research/claims/C090.md) · [Approach](../research/approaches/A116.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

## Scope and readback

The approved problem and earlier results are unchanged. R and D are the existing judgments. All new results are about the historical problem. The [printed rule](../research/claims/C001.md) has a separate counterexample.

* [C087](../research/claims/C087.md) allows a higher-order first domain under a no-call restriction. The new [control](../formal/FrontierResearch/SupplyReturnControl.lean) applies that argument. Its R-typed lambda fails Ready and fails Fits at every convertible type. The new rank decreases on function inputs and can stay fixed along any finite string of outputs. No rank is inferred from a count of reductions.
* [C088](../research/claims/C088.md) uses the closed specialization hypothesis to represent ordinary judgments. C090 does not assume that closed hypothesis. The new closed equivalence restricts exactly that question. It does not justify the entire representation induction unconditionally.
* [C089](../research/claims/C089.md) uses two different substitution notions. The sufficient conditions take general supplies in an R-valid context. The smaller equivalent tests use the more restricted maps with closed actuals and a local suffix. A positive result in Ω⁺ implies universal EP via C089. In ★ the conclusion is only for ★.
* The earlier [one-development question](../research/questions/Q005.md) allows an original lambda redex. C090's [direct-call translation](../formal/FrontierResearch/SupplyReturnLayer.lean) deliberately leaves such redexes in place. Its equality with complete development needs a normal source subject and normal images. The [right-branch condition](../formal/FrontierResearch/SupplyReturnRight.lean) differs from the [earlier arrow test](../formal/FrontierResearch/FamilyRoute.lean) by allowing normal domains containing lambdas and by controlling individual alternative assignments in an R derivation.

## Independent challenges

A preliminary reader challenged iteration of the development comparison. An unmarked image initially distinct from a lambda can develop to a lambda. The one-step comparison evolves the images, and the iteration in [Cofinal](../formal/FrontierResearch/SupplyReturnCofinal.lean) requires the images to be fixed. That is proved for the single normal actual and the remaining variables. Inner comparisons do not assume that a recursive argument is normal.

A separate reader traced the first thirteen modules through [Normalize](../formal/FrontierResearch/SupplyReturnNormalize.lean), including the change of declaration, exact assignment of marked spines, ordinary subject reduction and the rank recursion. The review found no hidden functionality or normalization assumption. It confirmed the distinction between preserving the original sort for all allowed inputs and obtaining some sorting when the last input is arbitrary.

A third reader checked the two shortening methods, direct-call substitution law and reduction to the fixed subjects. The old target and the entire remaining supply stay fixed when one source declaration is removed. The target lower bound does not measure essential variables. The direct-call method needs normality of the translated body too in the closed test. The readers checked the Lean source statically. The separate replay below checked the proofs.

The final follow-up review traced the [mixed alternatives](../formal/FrontierResearch/SupplyReturnMixedTyping.lean) and stronger [remaining case](../formal/FrontierResearch/SupplyReturnResidual.lean). Each replacement type is lifted from outside any new binder. At application only the function's replacement propagates. The exact sort conclusion is for one developed instance. No cofinality follows from this argument. The reader confirmed that the [original polymorphic example](../formal/FrontierResearch/SupplyReturnBoundary.lean) is repaired, and that the new example with dependent target codomain really satisfies every residual condition of Five for lower bound zero. The explicit target derivation in the latter uses no assumption of EP or success of the restricted test.

## Checked revisions

Base `4992e95f6204361d818d82cad049c732b182b253`. Lean 4.33.1, one worker, `python3.12 scripts/check_formal.py`. Both runs checked the compiled import coverage and actual axiom sets and replayed the local modules with a fresh kernel.

| Local proof revision | Formal tree | Audit and fresh replay |
| --- | --- | --- |
| `f5193ac70892c87c2f477b070ead1c58e8fd2013` | `27806bf798f823598e452bd81cffa8a0b188f902` | PASS, 2,979 declarations, 473 modules |
| `06096203a6abe7de4bad3b41901ca621be464957` | `f04ccea2b934cbd1a419a2c0f5a05c3d1a81fb2d` | PASS, 3,006 declarations, 478 modules |

Across the 177 new audited theorems, 17 use no axioms, 13 use propext alone, 115 use propext and Quot.sound, and 32 also use Classical.choice. No new axioms or proof holes. The second run rechecked the first results against the generalized assignment-change proof. The new conclusions depend on no bounded search. **The general sorted-reduct test and historical EP remain open.**
