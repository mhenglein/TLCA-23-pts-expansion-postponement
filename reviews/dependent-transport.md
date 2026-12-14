# Review of dependent applications and normal representatives

14 December 2026 · [A117](../research/approaches/A117.md) · [C091](../research/claims/C091.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

## Dependency check

* The proof imports C090 at base `3c132dca51dfebf49b5de2397b394fef1c185eee`. [C087](../research/claims/C087.md) and [C090](../research/claims/C090.md) supply translations which preserve both the term and assignment up to reduction. A mere existential typing of the contractum would not suffice. The new argument uses those results on the actual argument of a call, which may differ from the supplied parameter.
* [C088](../research/claims/C088.md) tests normal endpoints. Here absence of a sorted normal representative allows absence of any normal endpoint. A normal return without an R sort would refute EP by ordinary reduction and exactness at sorts. This direction needs no assumption about Ω⁺.
* [C089](../research/claims/C089.md) permits assignments merely convertible to the specialized declarations. All actuals in the general theorem are normal on the lookup range. In the one-development proof values beyond that range are filled by variables. The two-block condition is needed only for the fixed subjects and the final tests. All target suffixes and their arbitrary lower bounds are preserved.
* The syntax theorem applies to D and includes annotations. The derivation proof instead follows R through intermediate product typings, even with pre-existing redexes. Nothing uses subject reduction for R. No single-specification converse to the Ω⁺ equivalence is inferred. The previous claims and their proof interfaces remain unchanged.

## Independent static reviews

One reviewer checked the normalization induction, the lift under a reduced declaration and ordinary conversion at the new variable, including recovery of sorts without functionality. The reviewer identified the possibility of a lost normal representative even when the developed instance is R-sorted, and suggested the fresh dependent checker. The suggestion has been formalized in [Check](../formal/FrontierResearch/DependentTransportCheck.lean) and [Return](../formal/FrontierResearch/DependentTransportReturn.lean).

A second reviewer traced the application joins, direct contractions, path induction, fixed-subject restrictions, checker inversion, strengthening and the two system-level equivalences. The reviewer found no gap and flagged two limits. A blocked path can refute EP at another subject in a larger context. The transition in [Trace](../formal/FrontierResearch/DependentTransportTrace.lean) need not be the earliest loss if an intervening step restored a normal representative.

I checked the [control](../formal/FrontierResearch/DependentTransportControl.lean) against C090. It discards the target proof from the old conjunction before applying the new criterion. This is a positive case with a genuinely dependent assigned product. It is insufficient evidence for EP.

## Checkpoint

Local proof revision `c1e7c63f5354a4203f0f6aa5e2bc959ba291c911`, formal tree `ddf01b7134dfe59bce9acc609092e638364c45ec`. Lean 4.33.1, one worker. Of 78 added theorem audits, six use no axioms, three use propext alone, 32 use propext and Quot.sound, and 37 also use Classical.choice. No new axioms or proof holes.

`python3.12 scripts/check_formal.py` passed the axiom and import checks for 3,084 audited declarations and fresh kernel replay of 495 local modules at that proof revision. No bounded search supports the proof. **Historical EP remains open.**
