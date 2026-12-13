# Review of the three-corner reduction

13 December 2026 · [Issue 93](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/93) · [C066](../research/claims/C066.md) · [Proof 15c597c](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/15c597cbdf59e443f212ade492642102b41d031b) · [Exact target](../research/problem.md)

## Objections and changes

An independent investigator checked an initial construction with an extra Πw:e around the expression headed by h. The variable w was unused. The reader agreed on the typing of all three terms under h, subject to the explicit weakening of the inner annotation and body. They flagged two issues.

* The source requires its own typing. Expanding a term known to be R-typable would assume an unavailable rule. The [three proofs](../formal/FrontierResearch/TypedDiamondTest.lean#L36-L51) use the exact bound variable for the inner argument. Only the applications to a reduce a domain to L.
* The checker variable and all declarations of Γ are still free. The proof now [closes the entire context](../formal/FrontierResearch/TypedDiamond.lean#L59-L69) and [restores it in order](../formal/FrontierResearch/TypedDiamond.lean#L74-L83). The extra Πw:e is unnecessary. The right term already retains head h. The two redexes in the source are nested and the bound z occurs twice. No disjointness or linearity claim is made.

The reader regarded this as an equivalent test, with no proof that every input passes. A second suggestion would add (a,q,a) to the system of [C064](../research/claims/C064.md) to re-sort the packed fork. Such an extension would require new comparison and projection proofs. Even without adding a rule, a literal q product in the earlier fork can use (e,e,e) in place of (e,e,q), giving sort e and then the loose outer formation. For arbitrary a,b inputs the wrapper Πw:a with fresh w admits either body in Q at sort a. Inverting any typed common reduct of those wrappers gives a typing of a common body under w, then strengthening removes w. These observations motivated a direct test in Ω. No extra-table claim is used or counted as Lean evidence.

## Source audit

A separate reader checked all three files at 15c597c and the imported interfaces. They found no direction or quantifier error. The exact [condition](../formal/FrontierResearch/TypedDiamond.lean#L11-L18) is W ↠ Z for each common reduct Z. It implies [the pointwise equivalence](../formal/FrontierResearch/TypedDiamondTest.lean#L29-L34). Closing synchronizes the two reduced domains by literal equality at the common endpoint. Reopening uses only the original R validity and [backStep](../formal/FrontierResearch/ContextForce.lean#L211-L221). Neither step uses R subject reduction.

The reader confirmed the separation of ordinary subject reduction in the forward implication from the return through the [direct-call theorem](../formal/FrontierResearch/HeadCall.lean#L73-L75). The latter is a dependency. The three new files do not reprove it. All four criteria are universal. In particular, equivalence at the universal level does not turn an arbitrary reduct typing on one input into an exact typing of that fourth corner.

The [positive and negative controls](../formal/FrontierResearch/TypedDiamondControl.lean#L34-L93) are independent of the claimed universal implication. The first constructs the four R derivations directly despite the domain mismatch. The second excludes every common endpoint after the upper typing hypotheses have been removed. It gives no counterexample to EP.

## Verification

All three modules checked separately. Of 20 additional exact reports, one uses no axioms, three use only propext, twelve use propext and Quot.sound, and four also use Classical.choice. A clean source clone at 15c597c with Lake cache reuse passed `LEAN_NUM_THREADS=1 python3.12 scripts/check_formal.py` using Lean 4.33.1. All 1,964 reports matched and the fresh kernel replay covered all 313 modules. [Issue 93](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/93) records integration and CI. The [paper task](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/94) covers a separate reading of the final exposition.
