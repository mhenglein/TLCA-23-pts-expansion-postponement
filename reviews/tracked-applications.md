# Checks of Changing a function type under a binder

14 December 2026 · [Issue 110](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/110) · [PDF](../output/pdf/tracked-applications.pdf) · [LaTeX](../paper/tracked-applications.tex) · [C076](../research/claims/C076.md)

## Reconstruction before Lean

An independent Codex reader read the [problem](../research/problem.md), [source notes](../sources/README.md), [article revision 99f49b8](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/99f49b8b80603229eb407966bf751a252f16041f) and the [preceding paper](../paper/reduced-argument.tex) without opening Lean or previous reviews. The reader obtained the product type by inversion, joined the two domain reducts without changing the assigned codomain and used a variable substitution in the body. For the product argument the reader recovered the forced normal leaf and the blocked call. The reading was conditional on the cited path results. There was no claim to reprove those results independently.

The reader asked whether the argument must be fresh. It may already occur elsewhere in the codomain. Identification of two variables is allowed by [Change.ren and Change.plug](../formal/FrontierResearch/VariableArgument.lean#L30-L44). Page 1 now distinguishes this from changing a bound name. The reader also asked for explicit product inversion and precise assumptions on the images. Page 2 states componentwise reduction, and page 3 specifies an assignment relation for every image with the declaration in its full source context. These changes are in [af38ead](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/af38ead900dfd83def67cc0d57661f78852e401d). The unrestricted historical problem stays open.

## Source comparison

A second Codex reader compared the first revision against the original rules, source notes, C075 and the Lean modules for C076. The reader confirmed the statement, the formation premises, the argument test, both examples and the difference between Ω and ★. The reader requested clearer scope, including the absence of a general cut-elimination assumption, the failure of the path to reach a common reduct, and the difference between a finite proof test and completeness. [The last revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/578a21fbfe4849e3ccd686a9f9b0d4ef3e9d847d) states those points and identifies the fourth exclusion as specific to the five-node test.

The lead checked both changes against the proof. We explicitly retain R inputs where required. We use no transformation from arbitrary ordinary input to such an input. The facts about W₀ used on page 2 follow from [C075](../research/claims/C075.md) and [the substitution counterexample](../formal/FrontierResearch/VariableArgument.lean#L87-L101). In particular the argument A makes the domain of the inner call reducible and unable to move by W₀. Page 3 checks the argument after substitution, as in [Check.app](../formal/FrontierResearch/VariableArgumentReplay.lean#L29-L35). The [direct case](../formal/FrontierResearch/VariableArgumentTest.lean#L44-L68) can take any B. The [five-node case](../formal/FrontierResearch/VariableArgumentTest.lean#L70-L103) takes B equal to the prescribed sort. The later investigation of wider classes of arguments in [issue 111](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/111) is separate.

## Build and readback

The [revised article](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/578a21fbfe4849e3ccd686a9f9b0d4ef3e9d847d) built byte-for-byte from a clean branch clone and again from just its TeX in a separate empty directory. Use `python3.12 paper/compile.py tracked-applications` for the former and the command at the top of the source for the latter. We used Tectonic 0.17.0, one process at a time, one Rayon thread and a 120-second limit. We inspected all four A4 pages, extracted the text, checked font embedding, link rectangles and the absence of undefined references and overfull boxes. All 16 pinned targets resolve in the verified Git tree, including the cited line ranges. The Poll DOI and the Adams PDF responded to live checks. There are 18 distinct external link destinations.

| File | SHA-256 |
| --- | --- |
| Source | `f0b6273bc83461e80b1cb14a78482099873da934508b6c75f7a607600f48cba3` |
| PDF | `35cf0ae61421ab090ea4f088751c1daba918f5d74e54aa1a016720b77d8c1719` |

No previous paper changes. Formal tree `9c694098e2ec339c9eddd0fabddea17ba17533c1` is identical to [the green Lean revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/actions/runs/49209244961). The proof check and [audit details](variable-arguments.md) apply without repeating a formal build for this publication. The separate experiment E001 remains UNKNOWN. See [the issue](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/110) for the integrated revision and remote verification.
