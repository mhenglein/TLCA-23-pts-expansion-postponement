# Two upper arguments in the same context

13 December 2026 · [Issue 51](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/51) · [Checked revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/903a4eb045de067823db5bb49cdb3d06891627bd) · [C037](../research/claims/C037.md)

## Integrator readback

The target is [historical EP](../research/problem.md), preserving Γ,m,A. [Final](../formal/FrontierResearch/Rules.lean) permits reduction alone or one expansion from R proofs at the old type and of the new type's sort, with the new type reducing to the old. The separate printed replacement is false. The test of C037 concerns a reduct of the contractum and an optional list. The characterization of EP in [Alternating](../formal/FrontierResearch/Alternating.lean) returns to the exact original judgment, using [Spines.sufficient](../formal/FrontierResearch/Spines.lean#L350-L363) and the uniform sorting argument in [Repair.finish](../formal/FrontierResearch/Repair.lean#L30-L36). We assume no product totality, functionality or normalization.

- [FirstGap.first](../formal/FrontierResearch/FirstGap.lean#L23-L67) tests upper functions at every permitted map. If there is no failure in any R-valid context, ordinary formation and substitution sort the application result. Move the two triples by the same map to supply the test. To consume a U list, change each intermediate type to the chosen sorted product. The ending conversion needs no new sorting. The empty L test then gives handling there.
- [GapTerm](../formal/FrontierResearch/GapTerm.lean) reflects exposure through arbitrary renamings, including noninjective maps. Each upper argument handles requests in a valid context. When its function cannot reach a lambda, every reduction factors through the two components. A domain join suffices. Thus a gap must reach a lambda.
- [FirstGap.matched and occurs](../formal/FrontierResearch/FirstGap.lean#L76-L114) use both paths to the new domain. They are now explicit conclusions of [Functions.matchBinder](../formal/FrontierResearch/Functions.lean#L105-L125). The original proof of [C013](../research/claims/C013.md) still uses the same body and codomain projections. The argument's own binder need not equal the domain of its assigned product. The first function has the exact R formation and body premises. Its application and immediate contractum both have the displayed R assignment.
- [GapWalk](../formal/FrontierResearch/GapWalk.lean) keeps the two type fields fixed. Each argument admitted via the extra triple moves by ordinary subject reduction. The induction permits changing the starting type by conversion while preserving the ending type. If the new test passed, confluence would return handling to the old applied term. The proof selects one reduct per eligible vertex by classical choice. It discards the initial pair of walks since source validity is automatic only at incoming targets. No witness cycle or common failed list for different arrows is assumed.

## Independent readings

The mathematical reader reconstructed the proof from the question, Poll and C037 with C013, C033 and C035, without Lean or prior reviews. They accepted both directions of each equivalence, the two binder requests, replacement of repeated arguments and the controls. I made their suggested distinctions explicit. A renaming maps variables to variables. The product proof gives validity. L,U are the original classes, with the edges of the maximal refinement included by [Interval.original](../formal/FrontierResearch/Interval.lean#L96-L103). Only the local matching step is imported from C013.

The reader initially attributed the historical rule to the TLCA sheet. I checked a fresh rendering of [the sheet](https://tlca.di.unito.it/opltlca/problem23.pdf) against [its recorded digest](../sources/sha256.txt). On seeing the enlarged rules the reader confirmed the printed second premise B:s and direction B ↠ A. This is a real discrepancy between sources. A derivation using only the two displayed rules can discard expansion by relabelling. Starting from the original **ordinary** derivation, replacement by those rules is [false](../research/claims/C001.md). C037 concerns only the historical question.

A separate reader checked both source hashes, [Rules](../formal/FrontierResearch/Rules.lean#L69-L100), the new definitions, proofs, control cases, and coverage of the audit at 903a4eb. They found no mathematical gap. They flagged the pending registry entries, now included in the integration. Their initial report wrote F(high) for the upper class. After checking [the two equations](../formal/FrontierResearch/Alternating.lean#L34-L49) they corrected this. Upper is F(low) by definition, and F(high) equals low by mutual inclusion. The two upper hypotheses and the lower test in Pair are unchanged.

Both were independent agent readings of 903a4eb. No external peer review or priority claim. I checked the subsequent clarifications against the same declarations. The formal sources are identical.

## Controls

[GapTest](../formal/FrontierResearch/GapTest.lean) checks four cases. The first forces a strict reduction of a binder to accept the second lambda at that binder. The second uses one added triple twice and checks failure of the list over the empty class. The third identifies two free variables and rules out a lambda head. The fourth applies two actual upper lambdas in a system with EP. It has both R typings and no failed test. None is presented as a counterexample to EP.

## Verification

I ran the standalone check from a clean source clone with installed Python 3.12.5 and Lean 4.33.1. From the root at 903a4eb use an unused output path outside the checkout.

```sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal --output ../TLCA-23-replay-903a4eb
```

- PASS on 35 infrastructure tests, 768 exact axiom sets in [the audit](../formal/audit.json) and kernel replay for 112 modules. All 117 tracked formal files other than the guide matched the fresh receipt after merging the paper. The infrastructure label in the receipt concerns what the checks can certify. Its formal, infrastructure and gate fields all say PASS.
- Of the 29 added audit entries, 3 have no axioms, 17 use only propext and Quot.sound, and 9 also use Classical.choice. Both final equivalences belong to the last group.
- Experiments NOT RUN. There were no registered experiments. No search or external theorem is used as an axiom.

The [next question](../research/questions/Q035.md) asks whether a failure can have both upper memberships and no lower arguments afterwards. This remains open along with the historical question in general.
