# Checking the test with a reduced argument

14 December 2026 · [Working paper](../output/pdf/reduced-argument.pdf) · [Editable article](../paper/reduced-argument.tex) · [C075](../research/claims/C075.md) · [Issue 108](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/108)

## What the paper proves

The antecedent in Theorem 1 is an R derivation of the **whole call**, together with an actual witness c,Y. It does not assert a match for every call. In particular, knowing a normal form of the annotation does not suffice for the path hypothesis. The restricted five-node equivalences leave the quantified test open.

| Article | Evidence on [main 9d49cc3](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/9d49cc3302a3c6e113a4143a24db229d97bf9cf8) |
| --- | --- |
| Theorem 1 | [Application](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/9d49cc3302a3c6e113a4143a24db229d97bf9cf8/formal/FrontierResearch/Pair.lean#L33-L53), [lambda](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/9d49cc3302a3c6e113a4143a24db229d97bf9cf8/formal/FrontierResearch/Repair.lean#L64-L81), [direct and matched](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/9d49cc3302a3c6e113a4143a24db229d97bf9cf8/formal/FrontierResearch/PrefixMatch.lean#L11-L35) |
| Example on page 1 | [Control.reductNeeded](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/9d49cc3302a3c6e113a4143a24db229d97bf9cf8/formal/FrontierResearch/PrefixControl.lean#L95-L124), including the negative assertion |
| Lemma 2 | [Stability](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/9d49cc3302a3c6e113a4143a24db229d97bf9cf8/formal/FrontierResearch/PrefixBounds.lean#L62-L117), [substitution](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/9d49cc3302a3c6e113a4143a24db229d97bf9cf8/formal/FrontierResearch/DelayedTreeProjection.lean#L95-L143) |
| Lemmas 3 and 4 | [Projection](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/9d49cc3302a3c6e113a4143a24db229d97bf9cf8/formal/FrontierResearch/DelayedTreeProjection.lean#L165-L235), [typing induction](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/9d49cc3302a3c6e113a4143a24db229d97bf9cf8/formal/FrontierResearch/DelayedTreeTyping.lean#L135-L258), [change of declaration](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/9d49cc3302a3c6e113a4143a24db229d97bf9cf8/formal/FrontierResearch/PrefixCalls.lean#L57-L105) |
| Section 4 | [Exact cutoff](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/9d49cc3302a3c6e113a4143a24db229d97bf9cf8/formal/FrontierResearch/PrefixRigid.lean#L113-L131), [bound products](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/9d49cc3302a3c6e113a4143a24db229d97bf9cf8/formal/FrontierResearch/PrefixControl.lean#L9-L40), [two equivalences](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/9d49cc3302a3c6e113a4143a24db229d97bf9cf8/formal/FrontierResearch/PrefixMatch.lean#L71-L114) |
| Appendix B | [Printed separation](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/9d49cc3302a3c6e113a4143a24db229d97bf9cf8/research/claims/C001.md), [accepts and remains](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/9d49cc3302a3c6e113a4143a24db229d97bf9cf8/formal/FrontierResearch/PrefixControl.lean#L43-L93) |

## First reading before Lean

A fresh Codex reader used the [original problem](https://tlca.di.unito.it/opltlca/opltlcasu30.html), its [project transcription](../research/problem.md) and the first article draft. The reader requested an explicit generation argument. Inverting the application gives a lambda at Πx:X.E, even when the lambda itself was introduced at a different Πx:A.B. The proof on page 4 now gives both A ↠ X and B ↠ E, hence B[a/x] ↠ E[a/x] ↠ T. The new context is R-valid by the domain sorting. Conversion is used only for its ordinary substitution map.

The reader also requested an explicit plug, a description of the parallel reduction and the simultaneous induction. In particular an output map 1 → 0 can replace index zero by **any** term. Only the older indices must stay variables. Appendix A now gives these maps, the three substitution cases, the moving images and the typing invariant. We kept derivations in sentences, with the six common rules and both assignment rules in Appendix B. That appendix gives the printed counterexample separately.

The reading treated some forward references as missing definitions. The products A,N are defined in Section 4. The revised paper gives the arrow convention at first use and defines the disjoint copies in Ω. It uses the prior [C068 equivalence](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/9d49cc3302a3c6e113a4143a24db229d97bf9cf8/formal/FrontierResearch/SortArgumentTest.lean#L56-L67) and its [two-product lemma](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/9d49cc3302a3c6e113a4143a24db229d97bf9cf8/formal/FrontierResearch/SortArgument.lean#L55-L68). It proves why the further exclusions preserve the answer in both directions. The objection that the article does not prove unrestricted historical EP is correct. The abstract and conclusion make the open status explicit.

The first reader returned to Lemma 4 and asked whether the argument was at A or only at a reduct X. The final version writes Aσ ↠ Xσ ↠ U and Aσ ↠ T. Confluence and the absence of a distinct reduct of T give U ↠ T. The reader found no remaining substantive error in the revised passages. We also distinguished the maps ρ from the arbitrary initial images σ and specified e = ★ in the first example. The proof of the prior five-node criterion is cited, not repeated.

## Separate reading against Lean

A second reader checked the exact rule directions, context order, the two product premises, the two conclusions combined in Theorem 1, the example and the three exclusions against the named Lean declarations. It found no mathematical blocker. The negative control uses the hypotheses e:e and (p,e,e) for every p, as required in the paper's two systems. It does not assert uniqueness of types.

That reader reported a difference between source and PDF during edits to Appendix A. We compared **the same commit** [b335658](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/b3356582478f59a64ca68df1c71f3af52d0ae7e1) on both sides. The text of page 5 and its source give the two index equations for the lifted substitution and specify that the lifted images and available indices come from the very same data. The previous paragraph gives the set operation explicitly. Both clean builds below reproduced the PDF. The discrepancy is absent from this revision.

## Build and verification

At [the article commit b335658](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/b3356582478f59a64ca68df1c71f3af52d0ae7e1) a clean single-branch clone and an empty directory with the TeX file alone produced the committed PDF byte for byte. Each build used one Tectonic 0.17.0 process with a 120-second limit.

```sh
python3.12 paper/compile.py reduced-argument
# In the directory containing the standalone source
SOURCE_DATE_EPOCH=1797120000 RAYON_NUM_THREADS=1 tectonic --reruns 1 reduced-argument.tex
```

| File | SHA-256 |
| --- | --- |
| LaTeX | `01553cef94660b538ff0e86d9e099c113d9587f1d4c596cf72021d905bf527d4` |
| PDF | `3cea571661cea50c43c63da7b6c52959baa1e5700ebab1e04c76da52f93ddea2` |

Inspected the four pages and both appendices. The article uses A4, 11 pt Latin Modern and 3 cm margins. All fonts are embedded. The build reported no overfull boxes, missing glyphs or unresolved links. The 20 pinned GitHub targets matched the public file contents at the proof revision. Each line range is valid. The DOI returned HTTP 200 and the TLCA print sheet returned a PDF on a range request. No earlier source or PDF changed.

The proof, audit and verification inputs match [9d49cc3](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/9d49cc3302a3c6e113a4143a24db229d97bf9cf8). Its [formal run](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/actions/runs/49206035520) passed 2,259 exact axiom checks and replayed 354 modules in a fresh kernel. This paper adds no Lean declarations. See [the proof review](prefix-calls.md) for the scope of that evidence. The [next question](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/83#issuecomment-7686716275) concerns variable arguments of a function whose assignment changed.
