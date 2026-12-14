# Review of the sixth-round equivalences

14 December 2026 · [A129](../research/approaches/A129.md) · [C103](../research/claims/C103.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

## Readback

* [ClosedSpecializes](../formal/FrontierResearch/NormalTelescopeSpecialization.lean) asks for one reduct at some sort with no context. The [C100](../formal/FrontierResearch/TwoActualFinal.lean) equivalence uses eligibility only for the universal test. The [pointwise comparisons](../formal/FrontierResearch/PrincipalSupplyClosed.lean) use every inner input. The terms F and Q are closed and normal, including the domains Y and K. The empty parameter sequence is allowed. Inverting the product Q forces the lambda typing, and every spine assignment reduces from Eσ.
* [Copying](../formal/FrontierResearch/PrincipalSupply.lean) uses only the normality of real domains and literal dummy sort. Level one on the last application follows by weakening the domain from level zero. In [application](../formal/FrontierResearch/PrincipalSupplyRecover.lean), downgrading to level zero is permitted. Under the lambda the copied body needs level one. A level-zero path on its own would not justify that use.
* The original telescope stays unchanged when [generic parameters](../formal/FrontierResearch/PrincipalSupplyLocal.lean) are added. Their supplied values are closed, and the actuals of [the new parameters](../formal/FrontierResearch/PrincipalSupplySelect.lean) are normal abstractions with R typings obtained using the recovered assignments. The new parameters are supplied at convertible assignments. The checker is used after closing the unchanged telescope. C075 projects its subject path across an arbitrary sorting request. [Readback](../formal/FrontierResearch/PrincipalSupplyTag.lean) uses the declared type of the checker to keep conversion to the desired type. No sort uniqueness is needed.
* [The induction](../formal/FrontierResearch/PrincipalSupplyNormal.lean) is on normal syntax. It uses C088 under the assumed ClosedSpecializes and independently for the generic types. A sort without an axiom may be returned bare. No recovered product sort is silently identified with an ordinary sort. [NormalJudgments](../formal/FrontierResearch/PrincipalSupplyCriterion.lean) assumes normality of all lookups and no initial R validity beyond what is derived. The [weakly normalizing context extension](../formal/FrontierResearch/PrincipalSupplyContext.lean) explicitly assumes R validity. The map back only reduces assignments of variables.
* [The spine theorem](../formal/FrontierResearch/PrincipalSupplySpine.lean) needs weak-head paths, which factor competing product reductions. Normal arguments may be open. [The shift to six](../formal/FrontierResearch/PrincipalSupplyFinal.lean) uses ordinary subject reduction before normal recovery. It may change the input completely and gives no index bound on loss for a general nonnormalizing term.

## Independent review

A separate read-only review checked both directions, the W₁ path, selector typing, projection and strengthening, weak normalization and the quantification over eligible inputs. It found no gap. A proposed extension recovers a sorted assignment for some reduct of a nonnormal subject. Iterating this argument would still require a way to copy a nonnormal child.

## Verification

Proof `18536a6e6d202cda78e1238cc0f936faf27202bb`, formal tree `11dfd1dcedcbd0176fb41870fb558ac7bc9167aa`. The umbrella build passed. Of the 65 new audits, four use no axioms, one uses Quot.sound, 34 use propext and Quot.sound and 26 also use Classical.choice.

Lean 4.33.1 with one worker passed `python3.12 scripts/check_formal.py`, auditing 4,082 declarations and replaying 648 local modules in a fresh kernel. No proof holes or new axioms. The registry, generated index and all 38 infrastructure tests passed. The issue records the clean reproduction receipt.
