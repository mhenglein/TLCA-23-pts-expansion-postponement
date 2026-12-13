# Reading One unused binder

13 December 2026 · [issue 37](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/37) · [paper](../output/pdf/one-unused-binder.pdf) · [C024](../research/claims/C024.md) · [C025](../research/claims/C025.md)

## Scope

The paper and three appendices prove an equivalence. The variable b in the root test ranges over arbitrary terms. There is no termination, injectivity or sort-uniqueness requirement. A failure of the stronger exact-assignment property on page 1 is compatible with the open conjecture. The test on page 4 uses only one specified contraction under the outer erasing application. The argument need not normalize. Neither criterion is claimed to be true here.

The independent [definition and Lean review](constant-call.md) and [finite-table review](universal-table.md) cover the formal proofs at d305cef and 16351a0. The paper links to the same declarations on integrated main at 06149d4. A separate fresh reader received only the original problem, Poll and the four-page draft, followed by the expanded paper.

## Integrator checks

The two paths from the K call and the outer application are kept distinct. At the latter a reduct of the argument changes the instantiated codomain. The derivation in R uses confluence on this changed type. At the former only the first domain of the type of K is reduced to accept b. The codomain needed for H is unchanged. The final check of sorting on page 2 occurs after induction. The fresh sort restrictions on page 3 are used only after substitution has returned to an old subject in an old context. On page 4, exact decoding of the target expression recovers the original context and subject.

## First reading and revisions

The paper-only reader of [f433030](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/f4330303c9f3b2867fef6dd750e031450750bcb2/output/pdf/one-unused-binder.pdf) confirmed the rule direction and the strict example. They withheld endorsement of the equivalence. The draft did not say enough to check inversion under weakening, recovery of the product rule, reflection when removing the new sort or possible leakage from other tables.

In [fa93336](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/fa933366d3c3e91c231790219d86f8221591aeee/output/pdf/one-unused-binder.pdf), Appendix A proves substitution and generation including weakening and type reductions. Appendix B recovers one actual triple, determines the two possible new codomain sorts, proves reflection by induction and spells out the unused binder formulation. Appendix C checks the three maps on rules and judgments and gives the closing and reopening argument.

## Second reading

The reader reconstructed generation, the two possible codomain sorts, removal of the fresh sort and the transfer to Ω. They accepted the equivalence as a proof sketch and asked whether an unlisted number inside the output derivation could break decoding. They also asked which slots of the new triple must be fresh and whether the application test returns exactly the input sort.

The [final paper](../output/pdf/one-unused-binder.pdf) addresses all three points. Page 3 quantifies the application test and proves the stronger same-sort conclusion in the forward direction. Page 6 specifies the first or second position. Page 7 gives a **total** map on numbers. [FiniteTable.decode](../formal/FrontierResearch/FiniteTable.lean) needs an inverse only on names used in the table. Any unlisted number also has an image, and the conclusion asks only for some sort. The exact round trip on the context and subject uses their names from the input. No extra restriction on the proof returned by the test is necessary.

On a final reading of pages 3, 6 and 7 at b7e57ea the same reader explicitly withdrew the decoding objection, accepted the two clarifications and judged the equivalence established at paper level. They also confirmed that historical EP itself remains open.

## Reproduction

Exported b7e57ea17c018edd6be85bfc9e142b4d06c094a8 with `git archive` into a new directory. Ran `python3 paper/constant.py` with the [documented dependencies](../paper/README.md). The rebuilt PDF matched byte for byte. SHA-256 was `1564755b71812a279d3340b7d54b9e55bf0b92ce00b1fa7ea75e1c2e990f2d16`. All 40 link rectangles were within the page bounds. Checked the source line targets against the pinned commit. All 15 distinct URLs before fragments returned HTTP 200 on fa93336. The full list including fragments was unchanged on b7e57ea. Inspected all seven pages rendered with `pdftoppm`. The last baseline is at least 86 points above each page bottom. No formal source changed. The exact axiom audit and replay are those of [C025](constant-call.md).
