# Review of failure at every reduct

13 December 2026 · [Original investigation](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/76) · [Follow-up and independent audit](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/78) · [C049](../research/claims/C049.md) · [Initial proof](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/e51463fe67ad0c034318f4ffafdddf5b9a55ba6d)

## What was disputed

The independent finite-obstruction investigation in issue 76 proposed the two-input graph on joint pairs and the two five-sort controls. Its later argument retained ordinary domain typings through substitutions. The first adversarial reading accepted comparison in D but objected that confluence gives no R proof, a diagonal pair may lack inhabitants, a change of context can require conversion, and the application case might iterate on a larger contractum. It suggested the earlier asymmetric route in [C026](../research/claims/C026.md), where an exact missed sort can stop at an application.

These objections exclude several invalid shortcuts. The original exact-sort route is not the new theorem. For C049 the premise excludes **every reduct**. The ordinary joint calculation is available for both children because the initial join is used only in D. The conclusion exhibits both a path and an actual bad instance. The path alone cannot provide the instance.

## Resolution

The integrator formulated recovery over all ordinary substitutions into R-valid targets and proved the stronger D-input result. The same reviewer read the Lean implementation independently and explicitly withdrew the main objection.

* [Recover](../formal/FrontierResearch/PairedSort.lean#L27-L50) composes ordinary maps. It obtains a failure instance at a diagonal only under the failure premise.
* [Product formation](../formal/FrontierResearch/PairedSort.lean#L52-L76) extends the target with the **repaired** domain. The new variable gets the old type only in D. The two R conclusions already have their final contexts.
* [Application](../formal/FrontierResearch/PairedSort.lean#L95-L128) substitutes through a finite stored comparison. Neither syntax induction nor well-foundedness of reduction is applied to the contractum.
* [The two controls](../formal/FrontierResearch/PairedSortTest.lean#L34-L71) show why the strong premise is essential. An application misses q on its exact syntax while its reduct has R sort q, even in the table admitting a path to an active diagonal.

The reviewer assented to the conditional result and reported no surviving objection. This leaves active diagonal instances open. The proof provides no actual example of failure at every reduct.

## Checks and corrected failure

The first clean attempt at [8c4eb2f](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/8c4eb2f9fd1228480905d8ae958276d4e86b6d9a) passed the research gate and Lean compilation. The checker then reported `audit declaration 'FrontierResearch.PairedSort.Test.excluded' is outside module 'FrontierResearch.PairedSortTest'`. The audit and replay did not pass on that run. The [correction](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/0c0994c) aligned the four control names, imports and inventory with the module. I compared the diff and rechecked the file. No proof or proposition changed.

Seven new audits cover the three implications and four controls. Two checks have no axioms, two use propext and Quot.sound, and three also use Classical.choice. See the [combined reproduction](paired-fit.md#combined-check) for the corrected run and guard corollary.
