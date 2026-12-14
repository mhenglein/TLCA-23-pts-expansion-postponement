# Review of the two positions and predicate head demands

14 December 2026 · [A136](../research/approaches/A136.md) · [C110](../research/claims/C110.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

## Readback

1. [SoundBelow](../formal/FrontierResearch/PredicateHead.lean) concerns every reduct, with a further response at any assignment. It differs from merely starting at an R type and from asking for the original R assignment at every step. In particular C096 supplies the former hypothesis on p but precludes SoundBelow. Its implication from upper membership uses the empty lower test in the R-valid empty context.
2. The [pullback](../formal/FrontierResearch/PredicateHeadSplit.lean) permits a variable image to cause either the next head step or the final constructor. Arity uses the ordinary derivation after reducing the outer annotation to the normal B. Commuting substitution with weak-head computation does not justify commuting any demand on the supplied variable itself.
3. In [sync](../formal/FrontierResearch/PredicateHeadProduct.lean) the first response supplies a reduced actual and an assignment reachable from the first recovered annotation. The second starts with that assignment in annotation position. The first actual remains usable at the further reduced domain. The function body may have changed. A product at the generic head survives these changes. Weak-head factorization precedes removal of the unused binder. This proof does not use R subject reduction.
4. [Active](../formal/FrontierResearch/PredicateHeadDemand.lean) includes further demands on z and a failure of Link on the actual itself. The [duplication](../formal/FrontierResearch/PredicateHeadDuplicate.lean) conclusion removes those options under explicit independence of F and a. It counts in the exposed head with its arguments. Neither the count before evaluation nor a bound on uses in X follows.
5. [The fork](../formal/FrontierResearch/PredicateHeadFork.lean) changes exactly one of the two copies. The shifted abstraction is written using weakening because the declaration z was added at the front. Its lost typing follows by dropping this declaration, recovering a sorted product body, and moving back to V. Parallel contraction of the same annotation puts the complete development below that loss.
6. The delayed actual reduces to an identity, so it would be incorrect to use neutrality of the actual. [Apply it to u first](../formal/FrontierResearch/PredicateHeadIdentity.lean). The uncontracted case transfers by tracking all assignments and the contracted case uses a new application giving exactly Y. The whole expression now reaches u by head steps and cannot reach a lambda. Normality of all later arguments preserves the exact assignment in [moveSpine](../formal/FrontierResearch/PredicateHeadReturn.lean). The forbidden open wrapper in C096 is needed for the threshold.
7. [Both tests](../formal/FrontierResearch/PredicateHeadTests.lean) omit any failure hypothesis. The conclusion of ShiftTest allows any sort below the changed instance. BeforeTest involves only the delayed operator. Necessity of the latter joins at a product and pulls a weakening back, using EP only to retain the sort below the original codomain. Sufficiency in Ω⁺ and ★ uses [the exact crossing](../formal/FrontierResearch/PredicateHeadFinal.lean), including an arbitrary lower bound on local context length. There is no claim of sufficiency for any other individual mixed system.

## Independent review

A separate read-only review of the approach and proof modules found no gap. It checked both alternatives involving nested parameter use or a failed link at the actual, distinguished exposed duplication from a syntactic count on the input, and confirmed that the one-step instance and threshold use the full C096 shape. The review also checked the quantifiers in both stand-alone tests.

## Verification

Proof commit `01dc10d3c38f6713b300c8e1f507f8f2f3ac50ac`, formal tree `a2988807e513f350ae489ad5ca89a5e70ff4e051`. The Lean 4.33.1 single-worker umbrella build passed. Of 74 new theorem audits, 13 use no axioms, two use propext, 49 use propext and Quot.sound, and ten additionally use Classical.choice.

`python3.12 scripts/check_formal.py` passed with 4,641 audited declarations and fresh kernel replay of 757 local modules. Registry build and validation passed. All 38 infrastructure tests passed via `python3.12 scripts/check.py` on Python 3.12.4. The issue separately records reproduction of the committed revision.
