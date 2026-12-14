# Review of normal forms at first loss

14 December 2026 · [A130](../research/approaches/A130.md) · [C104](../research/claims/C104.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

## Readback

* [The frame](../formal/FrontierResearch/NormalLossFrame.lean) freezes only the body. The domains may reduce and are reopened before inverting the lambda. Both products are sorted in the original context. The original C089 supply gives exact typings at convertible assignments, enough for each application. The lifting over x:H preserves the actuals because they are closed. The [pointwise endpoint](../formal/FrontierResearch/NormalLossCriterion.lean) uses C096 only at formal variable arguments. It does not require normalization of the specialization. Empty Z gives a zero-length copy.
* The [shorter product](../formal/FrontierResearch/NormalLossPrefix.lean) may recover a different domain and arbitrary codomain sort. For [round four](../formal/FrontierResearch/NormalLossEdge.lean), e → U is sorted at e by the left mixed rule. Sortability at three uses the uncontracted redex. Contracting it in the formal copies reaches normal syntax. No general preservation under contraction is used.
* The [shorter mask](../formal/FrontierResearch/NormalLossFast.lean) needs the two domain sortings at e. The first attempt used only ★. The [recasting proof](../formal/FrontierResearch/NormalLossRecast.lean) obtains both under the mixed rules. It does not ascribe a sorted type to an arbitrary supply entry. C095's closedDrop gives a normal lambda and its sorted introduction product, with loss for that very argument. The transformed supply meets C089. The [dummy path](../formal/FrontierResearch/NormalLossLift.lean) goes from the new specialization to the lost one. Projection carries any sorting of a reduct forward. Lifting increases the path level at each binder.
* At [round three](../formal/FrontierResearch/NormalLossThree.lean), development commutes with substitution only at non-lambda images. The same check is required in the [two-round delay](../formal/FrontierResearch/NormalLossDelay.lean). Success at rounds 0–2 is uniform. The [seven-round shift](../formal/FrontierResearch/NormalLossShift.lean) preserves normality at the indicated endpoint and gives the length and eligibility predicates on the same sample. Earlier exact typings exclude earlier permanent loss there. A lower bound of ten for all Long tests does not follow.
* The [two alternatives](../formal/FrontierResearch/NormalLossFinal.lean) are disjoint by Six. The quantifiers are per ℓ, j and success bound n, with an existential sample inside. The [suffix lemma](../formal/FrontierResearch/NormalLossSuffix.lean) assumes Six and an actual loss. It concludes failure of weak normalization of some local domain after the supplied parameters, with preceding local variables kept. It does not deduce loss from divergence.

## Independent review

Read-only review found no gap in the first proof, suggested replacing y:A by z:e → A and using C075 projection, and reviewed the implementation separately. It confirmed the removal of the one-sort assumption and the two different lower bounds.

## Verification

The initial proof at `e407434da43b0e8106075ffe8f0a9edec2915409` passed the formal gate with 4,164 audits and 661 replayed modules. The strengthened proof is `8fc54aedf295b49a08d58f421de4e2f73047a4fa`, formal tree `f73bec25ed1f07c9ebb4b858a95501230bb4a64f`. Its umbrella build passed. Of the 99 new theorem audits, three use no axioms, one uses propext, 72 use propext and Quot.sound, and 23 also use Classical.choice.

For the strengthened tree, Lean 4.33.1 with one worker passed `python3.12 scripts/check_formal.py`, auditing 4,181 declarations and replaying 664 local modules in a fresh kernel. No proof holes or new axioms. Registry and index validation passed. All 38 infrastructure tests passed in Python 3.12.4. The clean reproduction receipt is recorded on the issue.
