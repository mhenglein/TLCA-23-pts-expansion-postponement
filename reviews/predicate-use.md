# Review of occurrence bounds for the comparison

14 December 2026 · [A134](../research/approaches/A134.md) · [C108](../research/claims/C108.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

## Definitions and proof dependencies

1. [Rescue](../formal/FrontierResearch/PredicateUse.lean) takes a head path on the delayed side. This gives the original product e → I below that endpoint. Sorting is obtained by projection along a C075 walk, with no R preservation assumption on the other path. The projected target is still a product by reduction inversion. The weak-head path on the immediate side then forces that target to descend from e → L.
2. [The first type argument](../formal/FrontierResearch/PredicateUseType.lean) need only reach a stable endpoint on the delayed side by a walk and on the other by reductions. The closure check uses shifted stability inside both remaining lambdas. Stability at depth zero and at positive depth differ. An open variable bound on the way in can receive a reducible argument. The [structural check](../formal/FrontierResearch/PredicateUseCover.lean) does not separately inspect components of the first argument when using its special rule.
3. [Count](../formal/FrontierResearch/PredicateUseCount.lean) includes annotations and shifts the index on entering bodies. The function uses returns zero by convention away from a syntactic lambda. It is used there neither to count the eventual binder of an arbitrary application nor to infer absence of a use. The general lower bound [first exposes the lambda](../formal/FrontierResearch/PredicateUseFinal.lean). For normal p, generation of the exact arrow and normality of its annotation justify substitution. At an outer product the weak-head endpoint is exact. In [the application proof](../formal/FrontierResearch/PredicateUseLinear.lean), the function cannot expose a lambda after substitution unless it uses the parameter. Thus the other child is independent under the single-use bound.
4. [Two occurrences](../formal/FrontierResearch/PredicateUseSharp.lean) use the recast at the shorter sorted prefix, with an arbitrary recovered codomain sort. Scoping makes the occurrence counts additive under the formal binders. The statement about a prior applied lambda only concerns this construction, even when other failing normal predicates might exist. The C075 argument at the actual needs normality of the final actual to fix the projected endpoint.
5. [The one-redex alternative](../formal/FrontierResearch/PredicateUseShare.lean) has a normal operator p and normal B. The erased binder equation uses scope under the single parameter of p. The direct unrestricted example comes from a C096 crossing at any original length bound, and the converse uses C107. There is no unconditional example of failure.

## Independent review

An independent read-only proof review found no gap. It checked the asymmetric requirement on the common endpoint, quantifiers across the three classes, precise counting convention, and scope of the active-variable conclusion. It also observed on paper that under Six a direct crossing needs C without a normal form. This follows by reducing the two copies of X and the single C in the direct predicate. Each remaining application is variable headed, and the identity argument is normal.

## Verification

Proof commit `bb37e6fdfdc029c4446d8b625a89911d5ab9fe55`, formal tree `c89de440e655d998f46b246dd9b1640681b9bbc2`. Single-worker Lean 4.33.1 umbrella build passed. Of 62 new theorem audits, four use no axioms, four use propext, 28 use propext and Quot.sound, and 26 also use Classical.choice.

`python3.12 scripts/check_formal.py` passed with 4,502 audited declarations and fresh kernel replay of 726 local modules. Registry build and validation passed. All 38 infrastructure tests passed via `python3.12 scripts/check.py` on Python 3.12.4. The issue separately records reproduction of the committed revision.
