# Review of the visible argument proof

14 December 2026 · [C097](../research/claims/C097.md) · [A123](../research/approaches/A123.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

## Readback

* [C073](../research/claims/C073.md) allows arbitrary expansions ending in h z under different hypotheses. Here Y itself is R sorted and firm. The side condition on C can be met by functionality. No claim of inclusion of all of C073. The three added exports of its internal reasoning leave existing proofs and statements unchanged. The graph importing them was rebuilt.
* [Shows](../formal/FrontierResearch/VisibleArgumentProject.lean) requires a whole argument at a variable head. If a copy of the term supplied for z contracts with an argument, the displayed occurrence cannot be that crossing. The generic term in the projection need not be a reduct of the original generic term. It may incorporate other reduced copies. Projection returns the exact target and one reduct of the selected argument, even in this case.
* [Trace](../formal/FrontierResearch/VisibleArgumentTrace.lean) needs conversion between the instances. In h z z, one copy of a redex can reduce to a literal while the other copy stays unchanged. One cannot generally reverse that change. Moving a trace requires both an ordinary substitution and a map of the available products. The latter fixes the head up to a variable and supplies the whole shifted family under binders. At an application, the product with a changed codomain retains a literal common domain. The family case joins the two domain assignments separately.
* [Transfer](../formal/FrontierResearch/VisibleArgumentTransfer.lean) quantifies over R proofs. At a lambda it reuses the sort of the old product to rebuild the product at the changed assignment. No R subject reduction on arbitrary terms is used. The endpoint tests for the [C093](../research/claims/C093.md) walk are checked explicitly in [Separate](../formal/FrontierResearch/VisibleArgumentSeparate.lean). At the first arrival at a product a whole endpoint would be needed. The example uses the C093 tower itself as C, with the argument ★ in z ★. Its product has no normal reduct by product inversion. The earlier walk fails even with unlimited length.
* [Position](../formal/FrontierResearch/VisibleArgumentLocate.lean) specializes the older variables before the selected call and keeps exactly the younger suffix. The last k cannot fail. Under the extra k binder the old g has index two before the dummy binder, so equality with the finished seven nodes at that intermediate step would be false. [Final](../formal/FrontierResearch/VisibleArgumentFinal.lean) uses the shifted argument, drops the fresh binder and joins product domains.
* The forward implication uses [C089](../research/claims/C089.md) with its exact map and strict length bound and the closed [C096](../research/claims/C096.md) call on the same data. The reverse implication follows from the lost specialized term and ordinary substitution alone. The two specifications give separate equivalences. These results do not force a missed sort at a particular round in [C092](../research/claims/C092.md).

## Independent reading

A read-only review of the projection, substitution and witness construction found no gap. It confirmed the distinction between an R-typable residual redex and the original selected redex. It also identified the finite length of the literal leading arrows and suggested excluding k. The route was corrected, and the exclusion was subsequently proved and read back. The separation and the tower control were checked directly against the earlier definitions.

## Verification

Proof commit `bca4aa1e66d21dce20cf253bf18cb072ee3cbb23`, formal tree `5ca9d1b21b90de31f620639661571101a90dd6ae`. One-worker Lean 4.33.1 passed `lake build FrontierResearch` and `python3.12 scripts/check_formal.py` with 3,602 audited declarations and fresh kernel replay of 573 local modules. Of the 90 new audits, 21 use no axioms, 49 use propext and Quot.sound, and 20 also use Classical.choice. No proof holes or new axioms. No bounded search decides the result.

The generated index, registry and 38 infrastructure tests passed. The clean reproduction result is recorded on the issue.
