# Reading the five-node paper

14 December 2026 · [Issue 97](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/97) · [PDF](../output/pdf/five-nodes.pdf) · [Standalone LaTeX](../paper/five-nodes.tex) · [Edition 22f34ee](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/22f34eeb9063270f90419c1a6b19617edf0986c1) · [C068](../research/claims/C068.md) · [Proof review](sort-argument.md)

## First reading and objections

A fresh reader started from the [question](../research/problem.md), the draft paper and the cited claim statements. Before opening Lean they reconstructed the historical orientation, the use of the [direct-call equivalence](../research/claims/C029.md), the encoded declaration W, extraction of a typing below the substituted body, the positive product case and the restriction excluding smaller one-sort failures. This reading used the earlier results as lemmas. The article does not independently prove the direct-call theorem.

1. **Which results are imported?** Page 1 now credits the [diagonal proposal](../notes/parallel-readings.md#five-nodes-and-a-dependent-change). Pages 1–2 identify [the construction of Ω](../research/claims/C024.md) and C029. Page 4 invokes the [reflection theorem](../formal/FrontierResearch/Reflection.lean#L196-L209) on one derivation.
2. **Why may we insert h?** Page 2 obtains sorts of A and B from the introduction product. Two product rules give a valid declaration for h. Weakening the sorting of A and lifting under x justify [insertion](../formal/FrontierResearch/Regular.lean#L99-L124). Ordinary subject reduction sorts the product exposed by W. Its second input sort is e. Substituting e for the unused binder gives the ordinary sorting of J.
3. **Does reduction have to start at the root?** No. For a product endpoint the root redex must eventually contract. The article replays prior body steps under substitution, then argument steps in each residual copy. Reductions of the discarded annotation are unnecessary. The Lean [factorization lemma](../formal/FrontierResearch/TwinStream.lean#L42-L49) works for a sequence of weak-head steps. The application headed by h remains headed by h.
4. **Can the proof drop h?** The reader objected that ordinary strengthening might require an additional condition on the assigned type. The revised proof explicitly states the [stronger R lemma](../formal/FrontierResearch/Thin.lean#L116-L131). After the first reading the reader checked this declaration directly. The old prefix Δ is R-valid, the newest declaration is h and the extracted argument reduces from the weakened b[a/x]. The returned assignment is lowered with the subject. We never prescribe that assignment.
5. **What is minimal?** The count includes annotations. It excludes declarations and assigned types. The one-sort minimum is conditional on failure, among ordinarily typable subjects with no R typing in an R-valid context. The separate restricted theorem specifies all declaration types, the subject, the target and the allowed specifications. Its target sort premise uses the same inference theorem on the target and irreducibility of a sort.

On rereading, the reader found no remaining mathematical or scope blocker. The [separate Lean reading](sort-argument.md) checked the proof and hypotheses at [8ecd967](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/8ecd967bec7101610a15c010143cc0816977487b). The two instantiations have different quantifiers. The paper exhibits no failure of the historical rule.

## Edition checks

The four-page article adds a paper to the existing 18. It has the same author credit, A4 paper, 11pt Latin Modern, 3 cm margins and numbered results. Its references and preamble are in the source. No figure, local style or bibliography file is required.

With Tectonic 0.17.0 the [project command](../paper/README.md#build-the-papers) and this command in an empty directory containing only the TeX source produced identical PDFs.

```sh
SOURCE_DATE_EPOCH=1797120000 RAYON_NUM_THREADS=1 tectonic --reruns 1 five-nodes.tex
```

| File | SHA-256 |
| --- | --- |
| [TeX](../paper/five-nodes.tex) | `e1e6669b43f7dd4fa1b2c5d3a682d289434056ca837b29223742d5905755e54e` |
| [PDF](../output/pdf/five-nodes.pdf) | `a257055bcbbaa4e905ce64b9c021e792d0b73bda0cd066c8b8eb8b56ef81bf1b` |

I inspected all four pages, including the changed extraction proof. Checks covered page dimensions, embedded fonts, link rectangles, extracted text, unresolved references and the compile log. All 23 distinct repository destinations matched the public tree at the cited commit. Line ranges and the heading anchor resolve. The Poll DOI and Adams sheet both returned HTTP 200. The issue records the integrated revision, reproduction and public readback.
