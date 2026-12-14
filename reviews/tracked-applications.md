# Checks of Changing a function type under a binder

14 December 2026 · [Issue 110](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/110) · [PDF](../output/pdf/tracked-applications.pdf) · [LaTeX](../paper/tracked-applications.tex) · [C076](../research/claims/C076.md)

## Reconstruction before Lean

An independent Codex reader read the [problem](../research/problem.md), [source notes](../sources/README.md), [article revision 99f49b8](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/99f49b8b80603229eb407966bf751a252f16041f) and the [preceding paper](../paper/reduced-argument.tex) without opening Lean or previous reviews. The reader obtained the product type by inversion, joined the two domain reducts without changing the assigned codomain and used a variable substitution in the body. For the product argument the reader recovered the forced normal leaf and the blocked call. The reading was conditional on the cited path results. There was no claim to reprove those results independently.

The reader asked whether the argument must be fresh. It may already occur elsewhere in the codomain. Identification of two variables is allowed by [Change.ren and Change.plug](../formal/FrontierResearch/VariableArgument.lean#L30-L44). Page 1 now distinguishes this from changing a bound name. The reader also asked for explicit product inversion and precise assumptions on the images. Page 2 states componentwise reduction, and page 3 specifies an assignment relation for every image with the declaration in its full source context. These changes are in [af38ead](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/af38ead900dfd83def67cc0d57661f78852e401d). The unrestricted historical problem stays open.

## Source comparison

A second Codex reader compared the first revision against the original rules, source notes, C075 and the Lean modules for C076. The reader confirmed the statement, the formation premises, the argument test, both examples and the difference between Ω and ★. The reader requested clearer scope, including the absence of a general cut-elimination assumption, the failure of the path to reach a common reduct, and the difference between a finite proof test and completeness. [The last revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/578a21fbfe4849e3ccd686a9f9b0d4ef3e9d847d) states those points and identifies the fourth exclusion as specific to the five-node test.

The lead checked both changes against the proof. We explicitly retain R inputs where required. We use no transformation from arbitrary ordinary input to such an input. The facts about W₀ used on page 2 follow from [C075](../research/claims/C075.md) and [the substitution counterexample](../formal/FrontierResearch/VariableArgument.lean#L87-L101). In particular the argument A makes the domain of the inner call reducible and unable to move by W₀. Page 3 checks the argument after substitution, as in [Check.app](../formal/FrontierResearch/VariableArgumentReplay.lean#L29-L35). The [direct case](../formal/FrontierResearch/VariableArgumentTest.lean#L44-L68) can take any B. The [five-node case](../formal/FrontierResearch/VariableArgumentTest.lean#L70-L103) takes B equal to the prescribed sort. The later investigation of wider classes of arguments in [issue 111](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/111) is separate.

## Build and readback

These hashes describe the [four-page edition](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/e921b427e95e1dca3faae9b2e873636e4d52e40e/output/pdf/tracked-applications.pdf). See [the appendix checks](#appendices-on-stationary-arguments) for the six-page edition and [the latest review](argument-criterion.md) for the current files.

The [revised article](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/578a21fbfe4849e3ccd686a9f9b0d4ef3e9d847d) built byte-for-byte from a clean branch clone and again from just its TeX in a separate empty directory. Use `python3.12 paper/compile.py tracked-applications` for the former and the command at the top of the source for the latter. We used Tectonic 0.17.0, one process at a time, one Rayon thread and a 120-second limit. We inspected all four A4 pages, extracted the text, checked font embedding, link rectangles and the absence of undefined references and overfull boxes. All 16 pinned targets resolve in the verified Git tree, including the cited line ranges. The Poll DOI and the Adams PDF responded to live checks. There are 18 distinct external link destinations.

| File | SHA-256 |
| --- | --- |
| Source | `f0b6273bc83461e80b1cb14a78482099873da934508b6c75f7a607600f48cba3` |
| PDF | `35cf0ae61421ab090ea4f088751c1daba918f5d74e54aa1a016720b77d8c1719` |

No previous paper changes. Formal tree `9c694098e2ec339c9eddd0fabddea17ba17533c1` is identical to [the green Lean revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/actions/runs/49209244961). The proof check and [audit details](variable-arguments.md) apply without repeating a formal build for this publication. The separate experiment E001 remains UNKNOWN. See [the issue](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/110) for the integrated revision and remote verification.

## Appendices on stationary arguments

[Issue 112](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/112) · [Updated PDF](../output/pdf/tracked-applications.pdf) · [Editable source](../paper/tracked-applications.tex) · [Proof and prior audit](stationary-arguments.md) · [Previous four-page edition](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/e921b427e95e1dca3faae9b2e873636e4d52e40e/output/pdf/tracked-applications.pdf)

**First reading.** A fresh Codex reader reconstructed both appendices from the problem and papers before seeing any Lean or previous review. The reader verified the parallel pullback, the factorisation and the condition on later substitutions. The reader also recovered the example at a sort, the failure at H and the ordinary final expansion. The paper now defines the arrow, explains how to rename free indices without capture, specifies simultaneous replacement and explains stability at zero.

The reader questioned the count of four product binders. Four is correct for P, including its outer h. Only f, a and d remain in B(h) or after application in B(H). The paper now counts them separately. The reader proposed projecting the whole product first. Following the formal proof, the revision strips the three products first, then projects the reduction of the remaining annotation. The final body f a on the right is normal, so this produces exactly the obstruction on page 2.

**Independent Lean comparison.** A separate Codex reader compared the appendices with the exact problem, the path substitution lemma and the five new proof files. The reader confirmed the application hypotheses, the failure with the closed normal lambda, and the separate successful R typing. The reader asked us to spell out the capture-free doubling, the arbitrary variables at unused odd slots and the sort constant. Appendix B now explicitly permits additional product rules.

The reader distinguished the specific q e witness from the formal conclusion. [exampleSort](../formal/FrontierResearch/StationaryArgumentApply.lean#L56-L63) proves existence of a tracked typing of this exact application and the impossibility of giving q type A. The type C[e/v] displayed in the paper is obtained by the ordinary calculation. Likewise [boundary](../formal/FrontierResearch/StationaryArgumentTyping.lean#L55-L70) gives the successful assignment C(H) and the impossibility of the tracked result. The final historical expansion is a paper corollary of formation, [product inversion](../formal/FrontierResearch/Pair.lean#L54-L73), [exact substitution](../formal/FrontierResearch/Regular.lean#L91-L97) and weakening. No broader formal coverage is claimed.

**Edition check.** The [updated article](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/d5fd1ae92bd0501fe274f49c8cc4c1047529d8b5) preserves the four original pages and adds two. In the first draft the displayed pages rendered correctly but the extracted turnstiles and prime symbols were wrong. Two new glyphs in the symbol font coincided with the loss of its Unicode mapping. Using renaming notation and spelling out the implication in the new pages restored the mappings. We compared the first four page images at a height of 1,110 pixels and the complete extracted layout text with the previous edition. Both matched byte for byte. We inspected both new pages as well. All 18 previous link targets remain. The eight added links point to the checked proof revision. All 24 GitHub targets resolve and both external sources responded. All pages are A4 with the original author, typeface, margins and title.

The clean checkout and standalone commands above both reproduced the revised PDF exactly. This remains a document-only change on the [C077 revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/bf403c890942c6cf6e829c7f0583e41c68dabf58). [The release issue](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/112) records the public readback.

| [Six-page edition](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/0e5687ba5902057ff66cab34c52dbeccde4f59d0/output/pdf/tracked-applications.pdf) | SHA-256 |
| --- | --- |
| Source | `f1b2916f1f9a48634c9d2a9323586cd7af64a7c4c5ca0b1c4d73bd9e337c4e77` |
| PDF | `cfc63bc26cbc210b908908cc0737ac15903c6472ef8c4a8645437e14c4391d13` |
