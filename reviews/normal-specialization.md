# Review of the normal-source substitution tests

14 December 2026 · [C089](../research/claims/C089.md) · [A115](../research/approaches/A115.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

## Proof review

Two independent static readers examined the four modules from [Blocks](../formal/FrontierResearch/NormalTelescopeBlocks.lean) through [Substitution](../formal/FrontierResearch/NormalTelescopeSubstitution.lean). Neither found a mathematical gap. The first checked that ordinary conversion is justified by the previous declaration sortings, that lifting really fixes the required indices, and that insertion followed by substitution restores the actual declaration of g. The lower bound is on the length of the target, which may include unused declarations.

The second traced the reverse implication. The auxiliary checker uses an R-sorted predecessor obtained by closing and applying the whole telescope. No R sorting of the exposed product is assumed. A weak-head path reaches the specified product, which suffices to force every assignment of g e below its codomain instance. Arbitrary conversion alone would not do so. Thus the closed specialization premise of the representation induction follows from the test itself. The final use takes the original declaration W in the given context.

A third reader checked the [necessary call](../formal/FrontierResearch/NormalTelescopeObstacle.lean), [control](../formal/FrontierResearch/NormalTelescopeControl.lean) and written argument. The older parameter has the larger de Bruijn index. The short-telescope result bounds the whole source, including any local variables. The positive control has indices 0 and 1, with index 2 under the binder. Its failure of exact lookup follows from variable inversion and normality of the actual declaration. The fixed five-node subject still has both typings.

## Relation to earlier work

* [C068](../research/claims/C068.md) fixed the same five nodes but allowed an ordinary input typing. C089 has an R input typing of that subject in a normal context.
* [C071](../research/claims/C071.md) forced the seven nodes as the unique assignment of another application. C089 uses them as an unchanged subject. No uniqueness or new size bound follows.
* [C079](../research/claims/C079.md) tested substitution into a body. [C080](../research/claims/C080.md) used an exact identity map and allowed the body to acquire its first typing after substitution. Here the body is already R-typed. The map permits convertible assignments.
* [C088](../research/claims/C088.md) is used for its representation induction with the closed hypothesis, plus the reflection to Ω. No success of the normal-call criterion or solution of the general problem is assumed.

## Validation

Lean 4.33.1, one worker. On the new proof files of `c009cdf652c880fe7945c44703062756efa9221e`, formal tree `29b59edd667f01e13909d0bd052ff33a0db17589`, `python3.12 scripts/check_formal.py` passed all 2,820 exact axiom inventories and a fresh kernel replay of 445 local modules. This was 31 additional theorems beyond C088.

The control and obstruction commit `e56d6e5dd8cb39ccd47d5921b32dbb0aeb8b4892` has formal tree `0c97b551b83cfd843b0826fdacc6ba947cd7614a`. On these proof files the same checker passed for 2,829 declarations, including nine more theorems, and replayed all 447 local modules. Across the 155 new NormalTelescope theorems in C088 and C089, 38 use no axioms, one uses propext alone, two use Quot.sound alone, 84 use both and 30 use those two together with Classical.choice. No new axioms or proof holes. The Lean audit is independent of the bounded experiments run by the repository reproduction command.
