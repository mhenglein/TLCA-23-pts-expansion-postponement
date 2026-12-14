# Review of one typed test for uniform tracking

14 December 2026 · [C078](../research/claims/C078.md) · [Issue 113](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/113) · [Appendix C](../output/pdf/tracked-applications.pdf) · [Source](../paper/tracked-applications.tex) · [Lean revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/c6d915c425c4a05f5b9ca8417b1f6f6afc80c931)

## First mathematical reading

A fresh Codex reader read [the original problem](../research/problem.md), the full article, the new appendix and the rendered PDF before opening any formal proof or earlier review. The reconstruction used the stated path and inert substitution results. The reader recovered the necessary contraction at the leaf, the inverse shifts, renaming, weakening past q and inversion at N. The reader confirmed the orientation of the two-link projection diagram.

The reader requested explicit freshness and target validity, a named structural path lemma, the zero-level stability argument, inversion of the assignment at q and a definition of finite sequences. [The revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/0128c471469748e344274b228fc68fa16dc716cc) supplies these points. Validity follows from the R premises. The reader suggested replacing ordinary subject reduction by W₀ preservation. Both are sound here. Every W₀ path implies compatible β reduction, so ordinary subject reduction suffices to exclude lambda endpoints. The article now states both reasons. The formal proof uses the ordinary one.

Two qualifications matter for the reconstructed proof. First, the two successive W₀ paths in the path case combine because W₀ is transitive. In the product case the proof keeps the common domain and recurses, without assuming transitivity of ▷. Second, a renamed copy of a need not be a variable or stationary. We apply the new substitution lemma to the path to its renamed endpoint. The older variable rule alone would not cover that step.

## Independent source comparison

A second Codex reader compared the problem and the five new modules at [c6d915c](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/c6d915c425c4a05f5b9ca8417b1f6f6afc80c931) and found no semantic objection. The reader verified that [Uniform](../formal/FrontierResearch/ArgumentCriterionSort.lean#L12-L14) includes every variable map and target context, with the renamed argument typed at some reduct of the domain. The R premises supply validity. [Transfer.apply](../formal/FrontierResearch/ArgumentCriterion.lean#L58-L65) joins independent domain reductions without requiring a sorting of the argument.

The reader checked the fixed probe in the extended context with the explicit shift, the three controls, and the use of ordinary subject reduction to exclude lambda reducts. The proof supports one change by [criterion](../formal/FrontierResearch/ArgumentCriterionSort.lean#L78-L88) and treats sequences separately in [sequenceIff and uniformRunIff](../formal/FrontierResearch/ArgumentCriterionSort.lean#L90-L104). No unconditional claim about historical EP follows. For the raw equivalence of Transfer and Ready, [transferIff](../formal/FrontierResearch/ArgumentCriterionProbe.lean#L83-L86) needs the explicit absence of lambda reducts. For Stops and Transfer, [stopsIff](../formal/FrontierResearch/ArgumentCriterionSort.lean#L29-L37) needs only ordinary sorting. The reviewer read source and audit declarations. The lead ran the formal checks below.

## Separate attempts and objections

A parallel reader proposed deriving Tσ W₀ Uτ just from T W₀ U and paths σi W₀ τi, without a condition on τ. Structural induction on terms gives Tσ W₀ **Tτ**. The extra step to Uτ needs a proof. If one takes every image path to be reflexive, the proposal would give arbitrary substitution. In the typed example with a = A we could then transport the change inside the three products and derive the tracked result at q A. [The product control](../formal/FrontierResearch/ArgumentCriterionControl.lean#L27-L35) rules out even a sequence. We retained [the inertness hypothesis on the final images](../formal/FrontierResearch/ArgumentCriterion.lean#L33-L45).

Another reader independently checked the normal lambda against finite sequences by projecting each leaf change onto the call with annotation A. The projected call is fixed, contradicting the required normal endpoint. The formal argument uses [a shorter order](../formal/FrontierResearch/ArgumentCriterionRun.lean#L48-L73). Because the endpoint is an application, no product could have occurred at the leaf. Combine the paths there and project once. The two routes agree. Neither proves transitivity of one change.

The short example on page 7 separating one change from two is an ordinary corollary. Put J = (λw:e.e) e. The [retained rule and product path](../formal/FrontierResearch/PrefixCalls.lean#L126-L141) take Πx:J.A to Πx:e.A. Use [the strict example](../formal/FrontierResearch/VariableArgument.lean#L83-L89) inside the latter product to reach Πx:e.N. The unchanged-domain constructor cannot give the whole change. By [product path inversion](../formal/FrontierResearch/VariableArgument.lean#L58-L80) a W₀ path would give A W₁ N. The identity map from one to zero would give A W₀ N, contrary to [noJoin](../formal/FrontierResearch/PrefixControl.lean#L20-L30). The last product is normal. This is also a failure to reach any reduct of it with one change. We do not claim a separate Lean theorem for the combined example.

## Proof checks

A combined build succeeded. A clean clone of [c6d915c425c4a05f5b9ca8417b1f6f6afc80c931](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/c6d915c425c4a05f5b9ca8417b1f6f6afc80c931) reused a private copy of the build cache. With Lean 4.33.1 and `LEAN_NUM_THREADS=1 python3.12 scripts/check_formal.py` the audit and fresh kernel replay passed for the full formal tree `1e9b6c2fff439039b28cc69d0c7fe1eaea08d65f`. There were 2,370 audited declarations and 371 replayed local modules. GitHub checks the combined release from source without this cache.

All 2,338 previous inventory entries are unchanged. The 32 new public theorems have [exact entries](../formal/audit.json). Run.under, slimSort and Test.sequence use no axioms. Seventeen use propext and Quot.sound. The other twelve add Classical.choice. No new axiom is declared. The controls check a genuine proper step, a normalising product that fails, and a lambda with no reduction to a distinct term that still fails the stronger rule.

## Paper checks

The [previous edition](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/0e5687ba5902057ff66cab34c52dbeccde4f59d0/output/pdf/tracked-applications.pdf) has six pages. The [revised article](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/0128c471469748e344274b228fc68fa16dc716cc) adds two. We checked A4 size, Latin Modern, source margins, embedded fonts, text extraction, all annotation rectangles and the rendered pages. The first six pages have identical layout text and identical renderings at a height of 1,110 pixels. All 26 old link destinations are present. The five new links point to the proof revision. All 29 repository targets resolve in the pinned GitHub trees and line ranges were checked. The Poll DOI and Adams PDF responded to live requests.

Both a clean clone with `python3.12 paper/compile.py tracked-applications` and a directory containing only the LaTeX file with the command in its header produced the same PDF bytes. We used Tectonic 0.17.0, one Rayon thread and a 120-second limit per build.

| File | SHA-256 |
| --- | --- |
| Source | `762adf1b2b7f8cb38ecf45a61c1c9b54431d0ebb09fad1c2dc2fce21e301f4ee` |
| PDF | `fc0731fcd0c1121c86bcf0ca07035e14ab673def5c9bf78ca1d8d093dab91216` |

The [release issue](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/113) records integration and public readback. The separate experiment E001 remains UNKNOWN. The historical problem stays open.
