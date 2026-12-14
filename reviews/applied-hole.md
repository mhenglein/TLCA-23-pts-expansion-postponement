# Review of transport through an applied occurrence

14 December 2026 · [C098](../research/claims/C098.md) · [A124](../research/approaches/A124.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

## Readback

* [Trim](../formal/FrontierResearch/AppliedHole.lean) replaces arbitrary terms by ★, the fixed point argument o, or C = ★ → ★. A protected function b becomes λ_:★.b o. Under a binder both o and protected inputs weaken. The two substitutions in Trim.sub must agree on protected inputs. That agreement follows from weakening at a β step, and from using identical substitutions in Trace.move.
* At a crossing the two-step simulation on the constant side ends at M[o]. On the other side is M[t]. This is a cut in the instantiated body, including in annotations. It demands no ordinary typing of t in the outer context. In [project](../formal/FrontierResearch/AppliedHoleProject.lean) ordinary typing on the right forbids a sort, product, or o as operator. The ordinary derivation for the modified generic term comes from the original product before any copy separation.
* [Link](../formal/FrontierResearch/AppliedHoleLink.lean) distinguishes the renaming of the original R proof into Z from its comparison with Δ. Protected functions start in the shared prefix. Their R typability survives a change of local binders by strengthening and weakening. At applications the [induction](../formal/FrontierResearch/AppliedHoleTyping.lean) rules out a function assignment o by its no-product hypothesis. This restriction would be missed by looking only at operators in the subject. The proposed arbitrary-o version without that hypothesis has no proof here.
* [Projection of the assignment](../formal/FrontierResearch/AppliedHoleTrace.lean) applies C073 to the modified side. The selected reduct t may differ from b o. Retaining conversion suffices for the final join. No ordinary typing is assumed for the generic expression obtained after separating copies. Its instance has ordinary typing by subject reduction. The shift in Trace.cod preserves the original point under an additional local binder.
* [Literal and literalMove](../formal/FrontierResearch/AppliedHoleTest.lean) need no formation premise on the old variable beyond what follows from the given R derivation. The more general endpoint requires the R-sorted point and family. [Reflection](../formal/FrontierResearch/AppliedHoleFinal.lean) gives substitution, with the old conversion hypothesis retained in the original system. It does not infer reflection for Ω⁺.
* [Control](../formal/FrontierResearch/AppliedHoleControl.lean) checks the R derivations and both β steps and proves by inversion that every C074 step is reflexive on this input. The C093 separation uses persistence of dependence under conversion. The only assignment of the fresh variable is the normal product, and its only argument of h is an application. This excludes a C097 trace from the expanded application. A second control refutes the untyped cut rule.

## Independent criticism

A read-only reviewer checked the projected crossing, protected terms, typing induction, application, substitution, C073 and C074 comparison and extra hypotheses for o. No gap found for ★. The reviewer separately suggested a raw simulation for reflecting old ending sorts. That idea is left for the next investigation. The concrete negative controls and reflection corollary were read back separately.

## Verification

Proof commit `7c4166e8b8cfa041a7fc24a5999f7f4bae58e2e1`, formal tree `f2b017e1283f28ba4a82794b9ffa8f2a14ee9a40`. One-worker Lean 4.33.1 passed `lake build FrontierResearch`. Of the 79 new audits, nine use no axioms, 53 use propext and Quot.sound, and 17 also use Classical.choice. No proof holes or new axioms.

`python3.12 scripts/check_formal.py` passed with 3,681 declarations audited and fresh kernel replay of 584 local modules. The clean reproduction result is recorded on the issue.

Registry, generated index and 38 infrastructure tests passed.
