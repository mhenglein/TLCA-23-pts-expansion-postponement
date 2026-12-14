# Review of actual identity substitution

14 December 2026 · [C096](../research/claims/C096.md) · [A122](../research/approaches/A122.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

## Checks on the argument

* [C032](../research/claims/C032.md) already changes a declaration in one contraction on a variable. [C095](../research/claims/C095.md) closes the declaration and gives a normal inhabitant of its replacement. C096 adds an actual normal identity, a forced normalization of the declaration through R-sorted types, and a joint failure test after one development of a closed product and of a closed application. The resulting normal wrapper grows with the supply.
* [C089](../research/claims/C089.md) is used with its exact two-block map. The length bound is strict on Γ, including g,k. The equality after substitution is literal on Seven. Γ need not be normal and σ need not be exact on all lookups. Closedness of the two abstractions used in the copy argument comes from R derivations in the empty context.
* [Plug](../formal/FrontierResearch/ActualIdentityPlug.lean) uses agreement on the scope of each typed expression, so the product domains of Γ, the actuals and I do not change. The lifted substitution maps the index for h to q by closedness, and fixes u. [AfterSupply](../formal/FrontierResearch/ActualIdentitySpine.lean) covers both reducts. A typing of the identity has to use the normal Y → Y. No extra product exposure before a chosen reduct is available here, in contrast to the gap recorded in C095.
* A [Cut](../formal/FrontierResearch/ActualIdentityCut.lean) allows only one redex. The root contracts a normal lambda applied to a variable, the surrounding function spine has normal arguments and each surrounding product has normal domain. The single-step relation used in uniqueness contracts under all constructors and in annotations. [Route](../formal/FrontierResearch/ActualIdentityRoute.lean) lifts this step through the same application and product positions. The last application cancels weakening on both the term and its assigned type. All reducts are accounted for by single-step iteration.
* [Restore](../formal/FrontierResearch/ActualIdentityRecover.lean) checks the direction of assignment reduction. The declaration X descends from A, so every spine assignment reduces from I. Reduce the checker's assigned domain accordingly. This gives the original C at the literal sort e in the intermediate context. [Exact](../formal/FrontierResearch/ActualIdentityFinal.lean) gives an actual step between adjacent stages and loss under all later stages. Existence of either kind of lost development refutes EP by ordinary reduction at the literal sort.
* The use of [C092](../research/claims/C092.md) only compares equivalent propositions. Neither input nor index is held fixed in that comparison. C086 and C087 use cofinality of the full product. The new failure criterion requires its failure.

## Independent reading

A read-only reviewer checked the definitions, route, restoration and actual substitution proof. No gap found. In particular, X can be intermediate and V need not be the final assignment. The reduction used by the identity call can take several steps. Determinism holds for the declaration alone. The argument spine itself can still have an assignment when the normal wrapper has none. The simpler closed tests at the end are corollaries of Exact and ordinary reduction, read back separately.

## Verification

Proof commit `51884157ceccb9f5e9478be328b2b71c404acea9`, formal tree `20fa3b03056faca184e0768ae788c46f84824c59`. Lean 4.33.1 with one worker passed `lake build FrontierResearch` and `python3.12 scripts/check_formal.py`. The audit covered 3,512 declarations and fresh kernel replay of 560 local modules. Of 76 new theorem audits, 15 use no axioms, one uses propext, 49 use propext and Quot.sound, and 11 also use Classical.choice. No new axioms or proof holes. No finite computation decides EP.

The registry and generated index checks passed along with 38 infrastructure tests. The clean reproduction receipt is recorded on the issue.
