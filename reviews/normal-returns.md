# Checks for normal returns

14 December 2026 · [C087](../research/claims/C087.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

## Independent readings

A static reader traced [the first proof](../formal/FrontierResearch/NormalReturnCofinal.lean) from the parallel round count to the final translated sorting. They checked that translation fixes older declarations, contracts below binders and handles duplication, and that the R proof uses the changed product domain. No preservation of R by arbitrary subject reduction enters. At their suggestion the development proof uses a constructive split on the function's outer constructor. Ready quantifies over **all** raw inputs, including ill-typed ones. Hence it alone does not cover λz:e.z. Supply λy:e.y y to see the obstruction.

A separate reader checked the [arrow proof](../formal/FrontierResearch/NormalReturnChainCofinal.lean) and [criteria](../formal/FrontierResearch/NormalReturnCriterion.lean). In ordinary typing a suffix is tracked up to conversion. In R the suffix is exact and sorted. Changing a declaration first permits reduction to the normal codomain before instantiating. Instantiating first would leave the normality of the instance unjustified. The reader verified the convertible-assignment join and both directions with the original context length. Neither reader reported a substantive gap. These were internal readings, separate from the executed checks.

## Controls

* [success](../formal/FrontierResearch/NormalReturnControl.lean) passes all positive case 3 premises at lower bound zero. Substituting λz:e.Πy:z.z duplicates e under a binder. The open two-lambda example is a raw computation and a Ready proof.
* [applied](../formal/FrontierResearch/NormalReturnControl.lean) checks λz:(e → e).z e. Translation under a call with the identity creates a second redex. The source is normal. The proposed development direction would require e to reduce back to a redex. The instance still has a sorted normal form.
* [exposed](../formal/FrontierResearch/NormalReturnChainControl.lean) reuses the C086 product boundary and proves cofinality there. The [changed annotation](../formal/FrontierResearch/NormalReturnChainControl.lean) checks the local contraction with L = (λz:e.e) e. The function λt:L.t has assignment e → e. Its argument e cannot have assignment L. This function itself has a nonnormal annotation. The test concerns the local rule used inside the proof.
* The controls use the multivalued Bool table [P](../formal/FrontierResearch/RequestSupportControl.lean), with all axiom and rule entries.

## Validation

Base `d5ffc42d26658f9278216e1efcda4b8c745dfef3`. Proof commit `92106c6276e3b0c16eb61e7fc3e3a92741fd7c2b`, formal tree `b85af29db25ab7606b9b952962c454330fa21a78`. Lean 4.33.1, one worker. `python3.12 scripts/check_formal.py` passed the exact inventory of 2,674 declarations and fresh kernel replay of all 425 local modules. Of the 72 additions, seven depend on no axioms, ten on propext alone, 53 on propext and Quot.sound, and two also on Classical.choice. No new axioms or proof holes.

The proof starts from the [provisional idea in issue 83](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/83#issuecomment-7691870975). The arrow argument uses [C031](../research/claims/C031.md) and reaches the failed lifting control of C086. The [five-node identity substitution](../research/claims/C080.md) permits a first typing after substitution. There the input product required here need not exist. A targeted literature search for expansion postponement, normal forms and pure type systems found no verified unrestricted resolution. [Poll's theorem](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7012C229AB8920E2241988163C817B51/S095679689700292Xa.pdf#page=6) uses a normalization hypothesis. See the [source comparisons](../sources/README.md) for qualifications. No priority claim.
