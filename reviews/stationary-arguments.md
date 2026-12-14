# Checks of C077

14 December 2026 · [Proof revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/53f5b0e0a7679b4cdee493ea494a31c70da187e0) · [Claim](../research/claims/C077.md) · [Issue 111](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/111)

## Scope and boundary cases

A separate preliminary reading warned against concluding that a normal non-lambda is stable at every level. The same variable that stays a variable at zero can receive a lambda at one. [The checked control](../formal/FrontierResearch/StationaryArgumentMap.lean#L67-L79) uses the simpler z e and replaces z with λu:e.e. This led us to check the high images after every later level map. A separate source comparison distinguished [C031](../research/claims/C031.md)'s restriction on a declaration type and [C073](../research/claims/C073.md)'s restriction on a family. Neither implies this lemma about the supplied argument.

### Substitution and the positive theorem

One Codex reader checked the [reduction pullback](../formal/FrontierResearch/StationaryArgument.lean#L35-L81), [factorisation and quantifiers](../formal/FrontierResearch/StationaryArgumentMap.lean#L11-L65), the generalized private induction and the [application statement](../formal/FrontierResearch/StationaryArgumentApply.lean#L22-L63). The reading confirmed the two index ranges, the need to remove the newest image when lifting the later map, the level-one test and the old specialization. A simultaneous substitution of inert images is enough at zero. At higher levels the hypothesis used is the one quantified over subsequent maps.

The reader confirmed the exact strength. There must already be a tracked assignment to the function and an argument typed at a reduct of the domain. There is no unrestricted substitution principle. The old finite test still checks the variable image and no theorem here asserts that it can decorate any particular proof.

### Normal lambda

A separate Codex reader reconstructed the lambda example from the [definitions](../formal/FrontierResearch/StationaryArgumentLambda.lean#L9-L42) and [proofs](../formal/FrontierResearch/StationaryArgumentTyping.lean#L13-L70). It checked indices 1 and 0 for F,z inside H. The external h has index 4 inside T, 5 in the next copy and 7 in the annotation below f,a,d. The outer change descends through the four declarations h,f,a,d. After application only three product binders remain. Inverting both reductions still permits domain changes. The reader confirmed the projection across the two internal contractions and the fixed right-hand side. No objection to the conclusion remained.

The reader also noted why historical expansion works on the example. The final call contracts to give B(H) ↠ C(H). Invert formation of P to get a sorting of B(h) and substitute H:G exactly. The resulting R sorting of B(H), weakened under q, and the R typing at C(H) supply the historical final step. This is an ordinary corollary, distinct from the statement of [boundary](../formal/FrontierResearch/StationaryArgumentTyping.lean#L55-L70).

## Verification

The lead compared the updated [substitution proof](../formal/FrontierResearch/DelayedTreeProjection.lean#L95-L119) with [its original](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/e921b427e95e1dca3faae9b2e873636e4d52e40e/formal/FrontierResearch/DelayedTreeProjection.lean#L95-L108). Only two properties of the old output maps had to be factored out. The original theorem is now the old specialization of the generalized proof. No earlier public proposition, definition or axiom set changed. The two C075 source ranges were adjusted. All links in the preceding article still point to the original proof revision. The finite proof test has not changed.

Formal tree `86f83fb0a23c70a476a3142237faa3a75b22c3d7`. The combined Lean 4.33.1 build passed. A clean single-branch clone with a local Lake compilation cache passed `LEAN_NUM_THREADS=1 python3.12 scripts/check_formal.py` from 04:16 to 04:18 UTC. It checked [exact axiom sets](../formal/audit.json) for 2,338 declarations and replayed 366 modules in a fresh kernel. Of 31 new entries, 11 have no axioms, three use `propext` and `Quot.sound`, and 17 also use `Classical.choice`. The old stability and root contraction lemmas already use choice. None uses a new mathematical axiom. See [audit commands](../formal/AxiomAudit.lean).

The negative answer concerns the tracked rule with one condition removed. The example is typed. It gives no failure of historical expansion postponement.
