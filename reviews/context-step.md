# Review of one contraction in a declaration

13 December 2026 · [Issue 44](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/44) · [Lean revision f6bf67a](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/f6bf67ab531af5a621ec60f84e31c64564858e77) over 6961765 · [C032](../research/claims/C032.md)

## Integrator readback

The product step uses the contraction with argument z under one binder. The old and new products have the same domain. The type assigned to the actual argument a may be a proper reduct of that domain. No R sorting of the intermediate domain or of the instantiated result is required. The new declaration is independently sorted. The sort of the result of the body's application is extracted from lambda introduction, after an arbitrary reduction of its argument. Substitution in the second argument of h follows all copies of the original argument. Its rigid head gives an independent reduction of that argument of h. The typing needed after dropping two declarations has no prescribed type.

The test with two successive typings asks even less of the form of the second assignment. Its input includes an R sorting of the earlier assigned type in both contexts and an R assignment in the new context. The earlier type contracts once to the new type. No rule for R subject reduction is assumed. The example has a historical final derivation, with no R assignment at the original type after the change.

## Independent readings

A fresh reader reconstructed both directions from the rules and the mathematical note without opening Lean. They checked that ordinary narrowing and the last expansion go the right way, verified both examples and requested explicit quantifiers, formation of H at the two input sorts, freshness, product inversion, duplication of the argument and both strengthening steps. C032 now includes these details and distinguishes a reduction of an assigned type from an unproved step of R subject reduction.

The Lean reviewer checked the declarations from ContextStep through ContextTest at f6bf67a, including weakening under the binder, strictness, the auxiliary variables, the universal equivalences and both controls. They found no semantic gap. Recovery permits a reduct and any assigned type. The universal equivalence in a fixed Ω does not imply a separate converse in every specification. The failure extraction uses classical logic. It does not exhibit a failure. Neither reviewer reported outstanding dissent.

## Reproduction

Ran `LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal` from the clean revision above, using isolated scratch and output directories. The 35 repository tests, 623 exact audits and fresh kernel replay passed with Python 3.12.5, Lean 4.33.1 and macOS 15.7.9 arm64. Infrastructure and formal checks passed separately. No experiments were registered. The proof files and audit inventory are unchanged in the accompanying documentation update.

Of 45 new checks, ContextStep.single, ContextForce.spine, ContextForce.rigid and ContextTest.strict use no axioms. ContextForce.rules uses propext. Another 33 use propext and Quot.sound. ContextForce.criterion, singleOmega, moveOmega, singleCriterion, moveCriterion, twoCriterion and failure also use Classical.choice.
