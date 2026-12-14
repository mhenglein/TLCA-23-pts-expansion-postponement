# Checks of C075

14 December 2026 · [Problem](../research/problem.md) · [Proof and examples](../research/claims/C075.md) · [Issue 107](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/107) · [Lean commit 2f82472](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/2f82472d4f91ac74700ad6a4987394be58763758)

## Independent attempts to break the argument

The first exploratory reader confirmed the open-variable case and flagged [C011](../research/claims/C011.md). In that argument the substitution acting on the variable at index 3 must be arbitrary. At level zero the new paths permit only renamings. At level four they permit the substitution but no longer contain the probe. This resolves the apparent conflict.

Two stronger suggestions from that reading do not hold as stated.

- Having no distinct reduct need not mean having no redex. For a raw example put D = λy:e.y y. The only contraction of D D returns D D. No typing of this example is needed. The proof only uses equality of endpoints.
- A normal reduct of the domain need not be reachable by the specified paths. [The two closed products](../formal/FrontierResearch/PrefixControl.lean#L9-L40) have R sort e. The first has a single redex and the second is normal. Even so, `noJoin` excludes any common endpoint by a permitted path from the first and a raw path from the second. No conclusion about weak normalization of a whole specification follows.

An independent reader proposed a second closed test. In ★ take F = ★ → ★, Q = q ★ and

    Πq:F.Πh:(Q → ★).Πw:Q.(λr:Q.h r) w.

At depth three the allowed substitution q ↦ λs:★.s defeats stability of Q. Skipping fails because r survives in h r. This is a paper calculation. The checked control uses the simpler variable v under four binders. The observation that the two path exclusions can hold on a success proves neither that the restricted question fails nor that it is insufficient as a universal *test*. [The exact equivalences](../formal/FrontierResearch/PrefixMatch.lean#L80-L114) remain valid.

## Mathematical check before Lean

A separate Codex reader reconstructed the rule changes from the problem and C074 before opening any Lean. It challenged composition. If the range restriction is dropped, at level 1 one can send variable 1 to variable 0, then replace variable 0 by a proper redex while leaving variable 1 alone. Both individual maps send high variables to variables. Their composite need not do so.

The [range check](../formal/FrontierResearch/BareResult.lean#L80-L81) requires a map from k to l to send indices i ≥ k to variables j ≥ l. The first map in the objection is allowed from 1 to 0 but fails from 1 to 1. After a map into level zero every variable must stay a variable. The [composition proof](../formal/FrontierResearch/PrefixBounds.lean#L81-L103) uses both inequalities. Plugging an argument goes from k+1 to k. The newest variable is then unrestricted and all indices i ≥ k+1 drop to i−1 ≥ k. The [change of declaration](../formal/FrontierResearch/PrefixCalls.lean#L70-L105) shifts old paths up before doing this. The reader also asked about restoration for open endpoints. Restoration from ordinary typing is still restricted to trees. A retained domain is transformed from a source domain with its own R sorting. Stability is used to orient a join.

On rereading the claim, the mathematical reader accepted composition, the plug and the cutoff. It asked for clarity about the inclusion of old chains. [Walk.includes](../formal/FrontierResearch/PrefixCalls.lean#L29-L35) does prove inclusion of **every C074 chain** at **every k**, including chains on open expressions. Only the retained endpoints in the older rule have to be fixed. The new open retained endpoints need not be stable at every k. No inclusion in the opposite direction is used.

## Independent Lean reading

A separate Codex reader checked the printed and historical orientations against the [definitions](../formal/FrontierResearch/Rules.lean), the assignment projection, the scope of the shifted declaration and the single plug, the quantifiers on c and Y, the two equivalences and the negative controls. The reading confirmed the proof scope and did not establish the remaining test. Three editorial or coverage concerns received a separate check.

- Mathematical contexts append to the right, oldest first. Lean conses the newest entry to the left. Thus Γ,x:A is encoded by A :: Γ. Index 0 is x in either notation. The approved problem text is unchanged.
- The C074 line references now use the old revision where those precise definitions were checked.
- The reader described the example q:A as prose only. [Control.reductNeeded](../formal/FrontierResearch/PrefixControl.lean#L95-L124) covers its substance at the proof commit. Its three conjuncts assert the typed outer identity, a match and the impossibility of a match using the unchanged argument. The local proof constructs that match using q by a genuine β step. The auxiliary inversion lemma proves that every assignment of the inner identity application reduces from its annotation. This is separate from the two examples involving F and z.

## Scope and dependencies

The historical judgment remains the [one in the problem](../research/problem.md), including both premises of the exceptional final step. No inference rule was changed. The printed orientation has its own [negative result](../research/claims/C001.md). On 14 December we rechecked [Adams](https://tlca.di.unito.it/opltlca/opltlcasu30.html), [Poll](https://kar.kent.ac.uk/21695/), [Villatoro](https://hexagonmath.org/pdf/2612.00120v1) and indexed results for the named problem. We found no new verification of unrestricted EP. The [source notes](../sources/README.md) record the hypotheses of prior results and limits of access, including Song. No priority claim is made.

C074 is recovered at the optional level `none`. The three subsequent C074 modules are unchanged. The old proof's line links now point to its exact pre-change version. The C074 theorem statements, operations used by existing proofs and audited axiom sets were checked again. This generalizes an inductive type. Code explicitly naming its constructors should refer to `Scoped` for the relation and `Environment` for its typing data.

## Local verification

At [2f82472](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/2f82472d4f91ac74700ad6a4987394be58763758) the formal tree is `0c320a6ac7561773e518be44572cfdb112676b2d`. A clean single-branch clone with a local Lake compilation cache passed `LEAN_NUM_THREADS=1 python3.12 scripts/check_formal.py` from 03:22 to 03:23 UTC, with Lean 4.33.1. All 2,259 exact axiom audits passed, including 69 new entries. No earlier set changed. The check replayed 354 local modules with a fresh kernel. Of the new declarations, 12 use no axioms, one uses only `Quot.sound`, 49 use that and `propext`, and seven additionally use `Classical.choice`. See [the full inventory](../formal/audit.json). Build, replay and automated tests do not settle the remaining quantified mathematical test.
