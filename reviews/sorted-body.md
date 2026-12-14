# Independent readings and checks of the five-node substitution test

14 December 2026 · [Issue 114](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/114) · [C079](../research/claims/C079.md) · [PDF](../output/pdf/sorted-body.pdf) · [LaTeX](../paper/sorted-body.tex)

## Scope

The historical conclusion keeps the entire original judgment. Only the auxiliary tests allow reducing the subject. The individual equivalence allows exact substitutions which send variables to arbitrary terms, provided the resulting domain has no product reduct. The argument itself may have no type. The global test and its conditional size bounds assume an argument typing. The condition on the argument size is additional to that on the body. There is no example here of a failure of EP.

## Paper-first reconstruction

A fresh Codex reader started from [Adams's sheet](https://tlca.di.unito.it/opltlca/problem23.pdf) and the [paper](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/d222a84a2a07ab833011f0cba229434546c63405) before opening Lean. The reader distinguished the two arrows, reconstructed the four conditions and the common choice of argument reduct, then checked the reduction using h and g. The persistent head h excludes a product or sort by confluence. EP in the other direction applies to the ordinary sorting of J. The reader confirmed the conditional bounds and the one-sort example.

The reader asked for the final exclusion after Proposition 3 in the exact terms used by [Input](../formal/FrontierResearch/SortedBodyTest.lean#L15-L25). We added the negated existential, a link to Run and the reason to use Y = U when the excluded witness exists. Each change implies reduction and preserves sorting, so this U has sort e and is convertible to I. The same edit makes explicit that the pointwise theorem requires no initial typing of a. We compared the [revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/a2c9b34790e1a920c1ba569a4a0e994ab3fe14ee) against [the criterion and test](../formal/FrontierResearch/SortedBodyProbe.lean#L58-L102) and checked the updated render. No unresolved objection remains.

## Independent Lean reading

A separate Codex reader checked the original problem against the six new modules and their critical imports at [b4c71e2](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/b4c71e2c67cc21eb4487921f7afa311be95751ee). The reader found no soundness issue. The report highlighted the reversed order of the de Bruijn context, the two orientations of the arrow, the scope of the lower bounds and the meaning of the successful strict control. We read [Final](../formal/FrontierResearch/Rules.lean#L88-L99) back in full. The exact branch is R m:A. In the expansion branch the old typing is **R m:B**, the other premise is R A:s and A ↠ B. Both R derivations have reduction as their sole type change. The printed branch tests B:s and B ↠ A.

The reader flagged the scope of the common choice. In [weak](../formal/FrontierResearch/SortedBodyProbe.lean#L86-L102) one reduct v of **the argument** serves every substitution and body. Each [Infer](../formal/FrontierResearch/Repair.lean#L8-L11) supplies its own result type. In [bare](../formal/FrontierResearch/SortedBody.lean#L30-L33) the hypothesis on the subject is the absence of lambdas in b. There is no such restriction on a. This review used source inspection. The integrator ran the checks below.

## Earlier checks on the approach

Two read-only Codex investigators worked from [321aa2f](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/321aa2f627c0b64b135852252a1a46ecf748ae88). One independently obtained I = (λy:A.h y m) u and W = (λy:A.Πw:e.h y m) u. The contractions at the root expose J and e → J. The reader correctly noted that the root test in [an extended system](../formal/FrontierResearch/ExtraArgument/Early/Short.lean#L57-L89) uses different quantifiers. That earlier result by itself does not give this Ω and ★ test. Here [reduceCall and calls](../formal/FrontierResearch/SortedBodyTest.lean#L58-L109) make the two root contractions work with no new sorts.

A second investigator cautioned that [the earlier five-node argument](../research/claims/C068.md) uses Reforms for its general lower bound on final subjects. The suggested route via a lambda-free result would also require control of the argument after substitution. The new [plan proof](../formal/FrontierResearch/SortedBody.lean#L12-L60) checks a lambda-free **source** body with no syntax restriction on the argument. It covers repeated uses of x, including x x if typable. In product formation it keeps the new bound variable exact. The claim does not classify every body of size exactly five.

## Proof checks

[Proof commit b4c71e2c67cc21eb4487921f7afa311be95751ee](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/b4c71e2c67cc21eb4487921f7afa311be95751ee) has formal tree `e97cbeb4f89d79fa1cdac0492e7a12b8caf01e99`. A combined build passed. In a clean clone of that commit with a private copy of the Lean build cache, `LEAN_NUM_THREADS=1 python3.12 scripts/check_formal.py` passed with Lean 4.33.1. It checked 2,402 declarations and replayed 377 modules in a fresh kernel. The main workflow checks from source.

The previous 2,370 [inventory entries](../formal/audit.json) are unchanged. All 32 new public theorems have [individual audits](../formal/AxiomAudit.lean). The counts, stability, step and strictness theorems use no axioms. Eighteen use propext and Quot.sound. Ten also use Classical.choice. No additional axioms are admitted. The [control](../formal/FrontierResearch/SortedBodyControl.lean#L13-L48) proves all five premises including the universal negative about tracking. The [proof](../formal/FrontierResearch/SortedBodyTest.lean#L42-L50) recovers the original sort even if we ask only for some typed reduct.

## Paper checks

This is a new, self-contained article. The earlier papers are unchanged. We checked [the paper revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/a2c9b34790e1a920c1ba569a4a0e994ab3fe14ee) from a clean checkout with `python3.12 paper/compile.py sorted-body` and in an empty directory with only the source using the command in its header. Both gave the committed bytes. Tectonic 0.17.0 used one Rayon thread and a 120-second limit. The PDF SHA-256 is `d8520d0e3aaac1a5a550798bdd0f26a6aa729e391e9a47c934d759af8ea54470`.

We inspected all four rendered pages. Checks included A4, 11pt Latin Modern, 3 cm margins, embedded fonts, text extraction and link rectangles. The PDF has 24 unique destinations. All 22 repository targets matched the pinned GitHub tree and their line ranges were checked. The Poll DOI and Adams PDF responded to live requests. The worked example is a paper calculation. The stricter control uses the larger annotation from C075.
