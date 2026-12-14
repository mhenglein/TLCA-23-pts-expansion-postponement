# Review of applied arguments at an isolated sort

14 December 2026 · [C099](../research/claims/C099.md) · [A125](../research/approaches/A125.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

## Readback

* The [clash proof](../formal/FrontierResearch/FreshApplied.lean) tracks only the final two sorts. After inversion of an application both chains must have positive length and their tails survive single substitution. Joint is an upper bound. The proof requires no realization theorem for pairs of sorts.
* In [backwards projection](../formal/FrontierResearch/FreshAppliedBackward.lean), changing the body of the introduced lambda appends to the stored left path. Its later contraction substitutes into that whole path. This direction has no typing hypothesis. At an application the common-domain result compares the function assignments. The clash is for the **argument**, including when the function assignment is cut to e → e.
* [Forward projection](../formal/FrontierResearch/FreshAppliedProject.lean) uses ordinary typing on the right, ruling out a cut that would put e or a product in function position. Its assignment version separately treats the literal-sort exception to regularity. In [Link.up](../formal/FrontierResearch/FreshAppliedLink.lean) a protected function remains a weakening. Strengthening its old typing need only produce some assignment. Rigidity at e → e recovers the right type.
* [Formation](../formal/FrontierResearch/FreshAppliedFormation.lean) uses the original product rule for unchanged input sorts. Otherwise the two mixed rules at e suffice. The auxiliary property Domain accepts ordinary component sortings separately. This avoids assuming ordinary formation of the candidate product at an arbitrary body assignment. For a literal sort as assignment, typedAssignment uses the old codomain sorting to find the axiom when the cut preserves the sort.
* In the [trace](../formal/FrontierResearch/FreshAppliedTrace.lean) the modified instance is ordinarily sorted. No such premise is required for the generic term after splitting holes. At the stop h t we have ordinary typing of t at e. The C073 extraction needs only this, rigidity, the raw path to the mark and the R sorting of the modified instance. The original sort is restored by firmness at h t.
* [Use](../formal/FrontierResearch/FreshAppliedUse.lean) gets the source declaration sorting by inversion and reduces any convertible assignment to the displayed normal form. Images.up uses the same binder on both sides. Weakening the family shifts the head index. The C097 and C095 conclusions use respectively the residual call and the original codomain sorting. They apply in arbitrary contexts.
* [Controls](../formal/FrontierResearch/FreshAppliedFinal.lean) check separation for extensions by case analysis on the new axiom and rule rows. The mixed example is nonfunctional and lacks one product input pair. The overlapping example has the mixed rules but no separation. It defeats the comparison of domains, without refuting transport.

## Independent check

An independent static reviewer checked the simulation, domain comparison, formation including literal sorts, projection, transport, system instance and both controls. No proof gap found. The reviewer suggested projecting sorted reducts in the reverse direction of a cut to strengthen the necessary conditions on failures. That consequence is separate from this claim.

## Verification

Proof commit `4d56d940d5542bb898b9823c200ab5867f4509d3`, formal tree `4b188177ef78ba4abbb4cce0f82034986bbeb30e`. Lean 4.33.1 with one worker passed `lake build FrontierResearch` and `python3.12 scripts/check_formal.py`. The latter checked 3,772 declarations and replayed all 597 local modules in a fresh kernel. Of 91 new audits, 19 use no axioms, six use propext, 55 use propext and Quot.sound, and 11 also use Classical.choice. No proof holes or new axioms.

Registry, generated index and 38 infrastructure tests passed. Clean reproduction is recorded on the issue.
