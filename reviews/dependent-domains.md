# Review of assignment changes through dependent applications

14 December 2026 · [C093](../research/claims/C093.md) · [A119](../research/approaches/A119.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

## Readback

* The [projection proof](../formal/FrontierResearch/DependentDomainProject.lean) uses the exclusion of lambda reducts. It allows the replacement to be convertible without imposing a reduction direction. The alternatives are weakened under binders. This is what licenses plugging, even in a duplicated or erased argument.
* [Advancing a judgment](../formal/FrontierResearch/DependentDomainAdvance.lean) uses two separate instances of induction on the original product premise. Changing a domain never invokes subject reduction for R. Ordinary reduction and conversion enter through context maps and comparison of ordinary assignments. [The arrow condition](../formal/FrontierResearch/DependentDomainRange.lean) needs one independent exposure when a product is reachable. It asks for no sort on the exposed product. The result remains in the set. There is no rank on the length of a possible continuation.
* [Walk.product](../formal/FrontierResearch/DependentDomainWalk.lean) projects the last pass across the product exposed by the preceding passes. It keeps the supplied argument fixed. Individual passes admit simultaneous changes to the argument. The raw substitution theorem allows arbitrary images. The developed version uses normality, with totalization outside the lookup range in the telescope application.
* [Gap](../formal/FrontierResearch/DependentDomainGap.lean) considers the oldest missed lookup in the developed test. C089 gives a normal closed value or a local variable. [The obstruction](../formal/FrontierResearch/DependentDomainFrontier.lean) quantifies over every convertible R assignment and all its reducts. The disjunct can vary. A lack of firm sorted reducts implies permanent loss of sorting in a functional system. Transferring that implication to Ω⁺ would require an additional argument.
* [sixMiss](../formal/FrontierResearch/DependentDomainSix.lean) concerns the second actual in declaration order on the same input at the sixth round. C092 gives the timing. Neither a bound on the later rounds nor a converse follows. The local suffix in the equivalent tests retains its arbitrary strict lower bound.

## Independent checks

One read-only reviewer checked projection, the two product inductions and the exact dependencies of substitution, then reread the extended endpoint condition, obstruction and sixth round. An initial suggestion led to allowing object assignments with product reducts under functionality. The object itself must still exclude product and lambda reducts. No outstanding gap was found.

A second read-only reviewer traced [the control](../formal/FrontierResearch/DependentDomainControl.lean) back to C018. The modified final map takes X to ★ → X. Each stage is typed separately. The proof uses confluence and increasing right depth and assumes no fixed point equation. The two declarations are incomparable under reduction. The variable misses its old exact assignment but can still meet historical EP by using a common reduct and the sorted old declaration for final expansion. The example tests general transport outside the normal source class. It establishes no instance of failure.

## Evidence

Proof revision `d0c568289b4f629140d95861ab4aa36a2003526a`, formal tree `44ecd2a2d1dc803c1667221cddf78fbd5b515324`. Lean 4.33.1 with one worker passed `lake build FrontierResearch` and `python3.12 scripts/check_formal.py` with 3,301 audited declarations and fresh kernel replay of 527 local modules. Of the 146 new theorem audits, 17 use no axioms, eight use propext alone, 95 use propext and Quot.sound, and 26 add Classical.choice. No new axioms or holes. **EP remains open.**

The registry regenerated and passed its consistency check. All 38 infrastructure tests passed. Reproduction and the separate formal check are distinguished on the issue.
