# Review of Testing expansion postponement with a closed identity

13 December 2026 · [Issue 91](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/91) · [Working paper PDF](../output/pdf/closed-identity.pdf) · [Editable source](../paper/closed-identity.tex) · [C064](../research/claims/C064.md) · [Proof review](closed-identity.md)

## Reconstruction and revisions

An independent reader reconstructed the argument from the historical problem, the preceding closed product criterion and the new paper before seeing any new Lean file. They agreed that the call uses only one occurrence of its argument and that the changed system can type it at the displayed product. They checked the successful mismatch and the excluded control. They initially regarded the argument as conditional on two further proofs.

* The previous return theorem for P does not justify using a b-sorted reduct in Q. Pages 3–4 now include the induction on R typing in the old fragment and the induction reopening the dependent context in Q. The additional rule needs new inputs and has output a. The revised argument checks that it cannot change the b-inversion. It never claims conservativity on the whole of P.
* A typed input supplies hypotheses that are unnecessary in the individual calculation. Lemma 3 now extracts the sorted reduct without a typed input. The converse assumes an R sorting at a or b and gives the exact subject. Page 3 explains why the two annotations may change separately and where the proof uses ordinary subject reduction.

On rereading, the reader accepted both revisions. They also requested the exact strengthening statement, clarification about later declarations and an explicit universal quantifier. Page 4 now invokes [strengthening](../formal/FrontierResearch/Thin.lean#L118-L131) on the reduct of a weakened subject **before** using old-fragment reflection. It gives the identity map on the entire remaining product including later binders. Page 1 says “for every X,Y,T”. The lead checked these edits against the published proof. A separate source reader had checked the six modules and their direct dependencies. See the [full proof assessment](closed-identity.md). Neither the paper nor these readings establish an unconditional survivor.

## Publication evidence

Ran `python3.12 paper/compile.py closed-identity` with Tectonic 0.17.0 and the repository's one-worker, 120-second limit. Rebuilt the final PDF from just the TeX file in a new empty directory using its first two lines. Both copies were byte-identical. No changes to the previous 16 source and PDF pairs, author attribution or scoreboard path.

Checked four rendered pages, text, citations, margins, embedded fonts, A4, 11pt Latin Modern and annotation bounds. All 18 distinct link targets returned HTTP 200. The 16 repository targets refer to [f36723e](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/f36723e17dbce8e5673aa558c91a07c27fbf00e6) and the indicated files and line ranges were checked there. See [issue 91](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/91) for public readback.

| File | SHA-256 |
|---|---|
| closed-identity.tex | a7de34b7b703d9893b21c0ef1ac50e971c458970fb6c47189315597f2b5e05a1 |
| closed-identity.pdf | aa58045d0439afd13841e927396eac9216af7a670bd1630fabad43946de016b6 |
