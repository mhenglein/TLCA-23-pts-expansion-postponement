# Review of One open call tests cofinality

13 December 2026 · [Four-page paper](../output/pdf/one-open-call.pdf) · [Statement](../research/problem.md) · [C011](../research/claims/C011.md)

## Independent readings of 0147b06

One fresh Codex reader read the original question, its printed sheet and the paper without opening Lean. They reconstructed both projections, the use of the incompatible annotations and the extension to arbitrary paths. They checked the derivation of the identity call and the unique possible R type of its result. They stressed that the raw hypotheses are strong. One cannot assume every proposed proof of EP starts with a selection of paths obeying those laws.

The reader objected that Theorem 3 does not answer the printed question. Both the arrow and the type being sorted differ. They gave an immediate separation using q, W and V from page 3. The draft already had a different example on page 4, but the reader did not take it as a disproof. This matters because the two rules are inequivalent. No implication from Theorem 3 to the printed rule is intended.

A separate Codex reviewer compared the mathematical statements with the sources and Lean. They confirmed the direction of projection, the arbitrary substitutions into the two annotations, the empty sort case, the one-sort control and the inversion at q. They checked the abstraction premise and the final sort premise for historical EP. They identified no formal gap. The raw statement uses no typing condition on substitutions. The typed test concerns a single one-sort system. It does not refute EP.

## Integrator checks

Revision 867d6b0 makes the negative answer to the printed replacement explicit on pages 1 and 4 using the reader’s q example. D and historical expansion both give q : W. The printed expansion is subsumed by reduction. Variable inversion and normality leave q only type V. See the general printed rule lemma in [Rules](../formal/FrontierResearch/Rules.lean) and the separate checked counterexample in [C001](../research/claims/C001.md).

Theorem 3 is about existence of a relation. Under EP the entire reduction relation is one witness by ordinary subject reduction and EP on a sort judgment. This imposes no requirement on the method of proving EP. In the reverse implication [Probe.criterion](../formal/FrontierResearch/Probe.lean) uses Theorem 1 for the common codomain and [Repair](../formal/FrontierResearch/Repair.lean) for the reconstruction. In particular, cofinality alone cannot justify a new product premise.

The first reader returned to pages 1 and 4 of 867d6b0 and confirmed the counterexample and the separate historical question. They found no remaining gap in the negative argument. The product condition for historical EP is unresolved.

## Reproduction

Rebuilt with `python3 paper/probe.py` in clean exports of 0147b06 and 867d6b0876517ac6a79d9c74769a98fbf0ac6822 using [the paper environment](../paper/README.md). Both matched their respective committed bytes. SHA-256 of the revised paper is `bb6b46a02d1fe124f7739ad159198f404ab3465c828424fb89536a8ffd5243dc`. Inspected Poppler renders of all four pages in each version. All 20 distinct PDF destinations have in-bounds link rectangles. Checked 17 declaration anchors and the source notes at 619d73a. All nine distinct URLs before fragments returned HTTP 200 on the draft check. No destination changed in the revision. No Lean files changed. The previous [proof checks](probe.md) apply.
