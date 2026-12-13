# Review of disjoint contractions

13 December 2026 · [Issue 95](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/95) · [C067](../research/claims/C067.md) · [Proof 1166427](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/1166427e3443da2064760ca6ac46a2567b623bcc) · [Target](../research/problem.md)

## Scope and objections

The square has four closed products. X changes the outer declaration only, leaving the annotation of the abstraction in the body unchanged. Y changes the body only. In a common reduct the products must still be visible. One may choose the path of the domain from X and the path of the body from Y. This proves the raw factorization. It does not type the result.

The exact-domain condition in [Exact](../formal/FrontierResearch/DisjointProduct.lean#L51-L65) concerns existence of a pair of local typings, with a product for the function. A derivation of S need not have been given with those premises. In the [encoding](../formal/FrontierResearch/DisjointProductTest.lean#L72-L87) the two calls can actually use these exact assignments. F a inside I may still have to reduce its assigned domain, as [the control](../formal/FrontierResearch/DisjointProductControl.lean#L16-L38) proves. Incomparability is checked in both directions and the fourth typing is constructed without assuming the test.

Two distinct context operations matter. Reopening the prefix restores a larger declaration from its reduct when the larger declaration has an R sorting. Then the old variable assignment can reduce to the new one. Strengthening removes k from a reduct of a weakened subject, allowing the assigned type to change. Neither operation permits arbitrary forward transport of R typings across a change from G to J.

The individual proof does not obtain a typing of D by reducing I as a subject. From the hypothesized meeting point it obtains an arbitrary typing of a reduct of D. The special sort of Ω then lets the proof choose sort e there. This still leaves the existence of the meeting point open. No conclusion about all specifications follows from testing one square.

## Independent readings

A mathematical reader reconstructed the square from [the rules](../research/problem.md), C029, C032 and the [three-corner paper](../paper/three-corners.tex), before opening the new proof. The reader insisted on the codomain e of the introduced function, exact variable arguments, prefix validity and a structural proof of factorization. These points are explicit in [C067](../research/claims/C067.md). The universal criterion takes all three upper typings. The individual result uses only the two side typings of this precise family. Validity of the open context follows by opening the products. The reader saw the need to reduce the assignment of k and left the detailed sort reconstruction to be checked.

Two qualifications to that reading matter.

* The reader proposed also proving that the X body must fire its root. That is unnecessary. Its path supplies only the common domain. The Y path already supplies the entire body reduction from C. The [Lean square](../formal/FrontierResearch/DisjointProduct.lean#L25-L32) needs only inversion of products.
* The reader objected to putting k before g. That changes this square. It is possible in [C056](../research/claims/C056.md), where U is independent of g and the application is formed under both declarations. Here the order places the entire product over k inside the body contracted in the second step. The earlier theorem uses a different prefix.

A second reader audited the five Lean modules at 1166427 against [the historical rule](../formal/FrontierResearch/Rules.lean#L87-L93), [C066](../formal/FrontierResearch/TypedDiamondTest.lean#L85-L108) and [HeadCall.universal](../formal/FrontierResearch/HeadCall.lean#L73-L75). They found no logical gap. They distinguished [pointwise](../formal/FrontierResearch/DisjointProductPoint.lean#L60-L70), with four explicit premises, from [exactOnSides](../formal/FrontierResearch/DisjointProductSides.lean#L49-L63), which derives all four. They confirmed the exact variable typings, context shifts, special sort argument, mismatch and incomparability. The sort argument requires the Ω rules. The control has an answer and gives no negative example against postponement.

## Verification

The five modules passed their individual checks. Of 23 additional exact axiom reports, four use propext only, eighteen use propext and Quot.sound, and the universal criterion also uses Classical.choice. The first combined replay was interrupted and gave no verdict.

The completed run in a clean source clone at 1166427 used the prior Lake cache, one Lean worker and `LEAN_NUM_THREADS=1 python3.12 scripts/check_formal.py` with Lean 4.33.1. All 1,987 exact reports matched and the fresh kernel replay covered all 318 local modules. [Issue 95](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/95) records the combined revision, clean reproduction and CI. The [three-corner article](../output/pdf/three-corners.pdf) covers C066. No paper changed in this check.
