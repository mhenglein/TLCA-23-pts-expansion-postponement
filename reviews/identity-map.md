# Identity substitution and new bodies

14 December 2026 · [Issue 115](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/115) · [C080](../research/claims/C080.md) · [PDF](../output/pdf/sorted-body.pdf) · [Editable LaTeX](../paper/sorted-body.tex)

## Scope

This review concerns Appendix A, pages 5–7. [Pages 1–4](sorted-body.md) retain their original content, authorship, layout, links and scope. The [original display](https://tlca.di.unito.it/opltlca/problem23.pdf) and [historical formulation](../sources/README.md#which-way-does-the-arrow-go) differ. The question of universal historical EP remains unresolved. The two new tests are equivalent to it in Ω and separately to the one-sort problem in ★.

On 14 December 2026 we checked [the TLCA entry](https://tlca.di.unito.it/opltlca/opltlcasu30.html) and [Villatoro, Theorem 1, pp. 2–3](https://hexagonmath.org/pdf/2612.00120v1#page=2) again. His input is a cut-free proof. The substitutions here concern the ordinary and reduction-only natural deduction rules. Renewed searches for unrestricted expansion postponement, identity maps, cut elimination and public formalizations found no verified general solution. The [source limits](../sources/README.md#limits-of-related-results) still apply. No priority claim.

## Paper-first reconstruction

A fresh Codex reader started from [Adams's PDF](https://tlca.di.unito.it/opltlca/problem23.pdf) and the [first appendix](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/cc9462ef844f7d774a61af4c30cef6f3b88e5e75), before opening Lean or the previous reviews. The reader reconstructed extraction from the probe, conversion in the new context, substitution, the use of EP and the converse construction with V = e → I₀. The two-step path to e → J and the last use of h were identified correctly.

The reader found the exposition too compressed to stand on its own. We made the following changes in [36aa097](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/36aa097e973534de11f28d2b7f0ac2c7bcdaa3c4).

* Page 5 repeats the historical orientation. It states where every variable goes. The forward proof displays the two transported assignments, ordinary conversion and the direction of the result reduction. We convert the argument to the type already declared for x. No separate context-conversion principle for R is needed.
* Lemma 6 gives the precise hypotheses of the extraction and links the product, inversion and strengthening lemmas. Page 6 spells out the sortings of W and V, with the product rules and the reduction of each function domain. Example 2 reuses the explicit preceding construction for the source probe and the exact map. It states both the new body assignment and the result.
* Page 7 isolates the step argument as Lemma 7. Proposition 8 gives the matching relation and explains the parallel beta case and the two exposures needed under the binder.

The source and PDF changed together. The proof files did not change.

## Independent source reading

A separate read-only Codex reviewer inspected the five new Lean modules, the extension of WeakHead and the relevant dependencies. These are the sources committed at [bcf1bd0](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/bcf1bd065ea580625d24602fb795e7c106d98099). The reader checked [Poll, pp. 2–4](https://kar.kent.ac.uk/21695/1/expansion_postponement_for_normalising_poll.pdf) against the printed rule. The historical [Final](../formal/FrontierResearch/Rules.lean#L88-L99) sorts the requested assignment A and takes A ↠ B. The printed rule sorts the existing assignment B and takes B ↠ A. In each case the premises have no expansion. Only the first rule figures in the equivalences.

The reader confirmed that [AllMaps](../formal/FrontierResearch/IdentityMap.lean#L21-L25) retains NoPi I, dropping only NoPi (I.sub σ). The body and result type range over all R typings in the new extended context. In the [restricted test](../formal/FrontierResearch/IdentityMap.lean#L29-L37), the source list starts with the declaration of g, then F and the prefix. Its target starts with the declaration H W and retains the prefix. The map [really gives g that type](../formal/FrontierResearch/IdentityMapFrame.lean#L28-L45). The sufficient construction takes convertible V,W. A directed reduction is unnecessary.

The reader distinguished three exclusions. First the old domain precludes typing the displayed call. The [literal preimage calculation](../formal/FrontierResearch/IdentityMapFrame.lean#L81-L96) alone says nothing about reduction after specialization. Finally [fresh](../formal/FrontierResearch/IdentityMapReflect.lean#L103-L136) even excludes a convertible image with an ordinary source typing. In a newly created contraction the argument receives ordinary type e. Only a root contraction can be new, since a further call needs a product. The reader found no blocking error and emphasized that the [strict example](../formal/FrontierResearch/IdentityMapControl.lean#L13-L55) satisfies the desired conclusion.

## Objection about the last variable

An independent attack considered reading off the result directly by [readResult](../formal/FrontierResearch/SortArgumentProduct.lean#L33-L46). That works under g:H W **if** the conclusion has already supplied a typing of λd:e.g e. [The actual premise](../formal/FrontierResearch/IdentityMapTest.lean#L15-L33) has a later declaration x:H V. The body calls x. It exposes the codomain of V, with no typing for the codomain exposed by W. When V = e → I₀ we already had a sorting of I₀. The first result alone cannot be applied to the other variable. The implication back to the five-node criterion is therefore [conditional on the test](../formal/FrontierResearch/IdentityMapTest.lean#L37-L60). It extracts a typed reduct of J under that assumption, restores its sort, and rebuilds the lambda under g:W. It assumes no R subject reduction or context conversion.

## Verification

The combined Lean 4.33.1 build passed at [bcf1bd065ea580625d24602fb795e7c106d98099](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/bcf1bd065ea580625d24602fb795e7c106d98099), formal tree `6cb230aea93ac66260ce900f121f1564122df07a`. A clean clone with a private copy of the build cache passed `LEAN_NUM_THREADS=1 python3.12 scripts/check_formal.py`. It checked 2,423 declarations and replayed 382 local modules in a fresh kernel. The previous 2,402 [audit records](../formal/audit.json) are unchanged. Of the 21 new public theorems, two use no axioms, one only propext, sixteen propext and Quot.sound, and two also Classical.choice. Those last two are the universal equivalences. The [individual commands](../formal/AxiomAudit.lean) include the strengthened exclusion and the new standardization lemma.

The [article](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/36aa097e973534de11f28d2b7f0ac2c7bcdaa3c4) was rebuilt from a clean committed checkout with `python3.12 paper/compile.py sorted-body`. Compiling only `sorted-body.tex` in an empty directory with its header command gave the same bytes. Tectonic 0.17.0 used a single Rayon thread and a 120-second bound. PDF SHA-256 `6caf27e7b2f7a0f61667b090846a1fbe56ff8cb6d09f4ab7bd1c8f582732a619`. The first four rendered pages matched [the preceding edition](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/1e235fef22221b3e1aaa5abd8fea4b8dc98a63e5) byte for byte. We inspected pages 5–7 and checked the seven A4 pages for embedded fonts, annotation bounds and resolved references. All 24 earlier destinations remain. Of 35 distinct links, 33 match files at the two public proof revisions. The other two returned Poll's article page and the TLCA sheet.

The release, reproduction receipt status, public readback and CI results are recorded on [issue 115](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/115). The proof uses no search or termination assumption.
