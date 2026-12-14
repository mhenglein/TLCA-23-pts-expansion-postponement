# Review of the two-identity test

14 December 2026 · [C100](../research/claims/C100.md) · [A126](../research/approaches/A126.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

## Readback

* [The pair](../formal/FrontierResearch/TwoActualPair.lean) has order [h,x] in de Bruijn notation. Its supply sends index zero to the identity at Y and index one to the polymorphic identity. The reduction in the second assignment proceeds from the request toward the introduction product. In [consume](../formal/FrontierResearch/TwoActualSpine.lean) the inner supply is extended beyond Z by the desired renaming. Only the positions of Z are used as arguments. Scope of the lookup types gives their unchanged assignments. Thus the index of x after the two local binders is exactly two.
* [The suffix](../formal/FrontierResearch/TwoActualSuffix.lean) is a normal telescope in its own source. The unused variable binding C forces a sorting of C through product formation. Seven uses the final g,k, and its fixed declarations allow the entire tail to be typed independently. This construction bounds no essential context length. Empty inner Z leaves L equal to the sort, B equal to E and both spines empty.
* [The sixth round](../formal/FrontierResearch/TwoActualSix.lean) uses C093 at the outer pair. Just one development of I L B gives id(L) B. The outer application of h has no redex before replacement. Its new redex at id(Y) u persists at the end of six. FeedDev uses normality of all arguments and the original head being syntactically a non-lambda.
* [Inversion](../formal/FrontierResearch/TwoActualRead.lean) keeps two distinct conclusions. For the wrapper it uses the C096 analysis of all reducts and all R assignments. For the checker annotation an exact sorting gives an exact input sort of some kind. At a reduct one extracts only a sorted reduct of that input. The extraction removes u by the closedness inherited from U, without assuming a closed typing of the reduct. [Restoration](../formal/FrontierResearch/TwoActualWrite.lean) joins two independently chosen compatible assignments at the application to t. Both mixed rules are available. Even a sorted reduct of Eσ at a sort different from e suffices.
* [The time shift](../formal/FrontierResearch/TwoActualGap.lean) starts at seven conditional on the successful sixth round. The inner development needs some sort for exact e on the outside. For the outer round-nine exclusion, an inner typing at e is enough to contradict a miss. [All](../formal/FrontierResearch/TwoActualFinal.lean) asks only for a sorted reduct at each round. The restriction to Eligible is justified via failure of cofinality of the same sample. No assumption about a first miss is used.
* [Iteration](../formal/FrontierResearch/TwoActualIterate.lean) starts with an arbitrary well-typed normal body in the one-variable context. The corresponding inner supply is exact. The new body is again such a seed by C092's introduction calculation. Repetition produces the required initial interval. The final sample is eligible by noncofinality. The contradiction in the converse uses the lost round on that very sample.

## Independent checks

A read-only reviewer checked the pairing, inversion, restoration, shift, strict length requirement and global tests. The same reviewer read the additional delay proof separately and confirmed the quantifier order, shift and absence of a prescribed first failure. No gap found. The reviewer identified the obstacle to forcing the later failure back into the sixth round. C088 gives a representative above a requested reduct. Sorted reducts of that representative need not lie below the request by this proof.

## Verification

Proof commit `468f3b112960f83e8fb0c67a919fe3290e2d9d15`, formal tree `1ef96706411e9111fb4f2e9d13d1792e98119145`. One-worker Lean 4.33.1 passed the umbrella build. Of the 86 new audits, ten use no axioms, one uses propext, 53 use propext and Quot.sound and 22 also use Classical.choice. No proof holes or new axioms.

`python3.12 scripts/check_formal.py` passed with 3,858 audited declarations and fresh kernel replay of 612 local modules. Registry, generated index and 38 infrastructure tests passed. Clean reproduction is recorded on the issue.
