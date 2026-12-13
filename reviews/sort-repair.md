# Review of the two tests in a fixed system

13 December 2026 · [issue 39](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/39) · [checked Lean revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/82694565559a57722dd5f0445f03386bc5154e4f) over a14d516 · [C027](../research/claims/C027.md)

## Integrator readback

Thin.move splits agreement on the assigned type from the conditional typing in the target. In the lambda case this gives agreement on the codomain before the new domain has a typing. The latter comes from the product induction. Images never asks for a typing of the removed index zero. MoveBinder.undo accounts for the two new declarations followed by the instantiation at index one. Inverting the answer, rather than using just convertibility with the original type, gives a directed reduction needed for dropping f.

The transport of the second context to the first in Along.back occurs only in D. The main induction uses the unmodified right syntax, even after choosing a new domain on the left. It may apply the binder lemma to an uninhabited product. The right rule results in the required q. The remaining comparison involves two applications or one application and one product, in either order. No use of EP occurs on the sufficiency route.

The strict example rules out the original subject at the new sort even in D. It gives an explicit reduct in R, with two changed declarations. The dependent case checks that the codomain may involve the newly bound variable. The missing rule concerns one chosen sort of the new domain. That domain can also have another sort.

## Verification

Ran `LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal` on clean 82694565559a57722dd5f0445f03386bc5154e4f in isolated scratch and report directories. On macOS 15.7.9 arm64, Python 3.12.5 and Lean 4.33.1 the 35 infrastructure tests, 457 exact axiom checks and kernel replay passed. No experiments were registered.

The 14 added audits all include propext and Quot.sound. Six also include Classical.choice. These are SortRepair.repair, sufficient, criterion and mixedCriterion and SortRepairTest.both and moved. The main induction uses classical equality of arbitrary sorts. The strengthening and binder proofs need no choice.

## Independent reading

A read-only adversarial review of 8269456 reported no substantive objection. The reader reconstructed the directed path at f x, removal of f without an inhabitant and transport across an arbitrary number of corresponding declarations in D. They checked the three allowed pairs of constructors, the different roles of the two contexts, all 14 new audits and both controls. They stressed that Reach allows a reduct of the subject and the theorem leaves open whether the first test implies the second in an arbitrary fixed system. This reading was independent of the replay.
