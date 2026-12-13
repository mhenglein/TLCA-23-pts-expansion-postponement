# Review of the product body criterion

13 December 2026 · [issue 40](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/40) · [Lean revision c267c8b](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/c267c8b199be16e4646de68addeb99302a3d4fd7) over 56cb44d · [C028](../research/claims/C028.md)

## Integrator readback

The R judgment in ProductHead.Test has arbitrary input and output types. The returned body is checked in the original context extended by the returned domain. Neither reaching a product nor typing an application alone supplies both premises. The first example uses a product that cannot be reached from the one named in the input. The other two check each premise separately.

Ordinary subject reduction and generation supply a D sorting of the exposed body. ProductHead.someSort also needs the R typing. Erasure forgets sort names and proves only that the assigned type reduces to some sort. The proof does not identify it with the D sort.

In ProductHead.move the declaration of the returned body supplies the domain sorting. The target can lack inhabitants. Root.fromApp, Root.fromLam, substitution and Root.arg in belowRoot allow steps before the first outer contraction. The two shifts in HeadPair.original descend on raw reductions. The undo lemma accounts for instantiation at index one and the final weakening. Only the type of the function reduces to the product with a joined domain. Formation at that domain is never required.

HeadTable.atTable uses the output path to exclude unrelated tags in both components before reflecting the body typing. It does not presume that the type chosen by the test is fixed. HeadTable.transfer requires decidable equality. The equivalence with universal EP uses C024 across universes. HeadPair.single applies to ★:★. HeadTable.fixed applies to the countably infinite Ω. There is no general pointwise converse in this result.

## Independent proof reading

A separate read-only review of c267c8b found no gap in the universal reduction. The reader reconstructed the two sort arguments, the wrapper and its root step, reflection, cancellation of the two shifts, instantiation under the two declarations, table decoding and the obstruction with universal quantification over output products. They checked the 27 added audit entries and the absence of proof placeholders in the four files. The review was independent of compilation and replay.

The reviewer stressed the use of extensions and the dependence on C019, C002 and the earlier finite-table criterion. C028 distinguishes the universal proof from the two separate pointwise corollaries and identifies the equality assumption in transfer. No substantive objection remains.

## Independent attack

A read-only attempt obtained ordinary sorting of each body and identified a strict mismatch at the first head contraction. The argument may have only a reduct of the domain needed for substitution. The attempted inference from ordinary sorting to R typing would use the missing premise of someSort. A reduction in function position may reveal another lambda before a product. The binder lemma already assumes the proposed criterion. Taking the body of the function to be its variable simply repeats the question on the argument, which already has an R typing. No witness or direct proof resulted. The investigator described Ω once as a one-sort system. Inspection of Universal.Code and the two separate Lean statements resolves the terminology above.

## Verification

Ran `LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal` on clean c267c8b199be16e4646de68addeb99302a3d4fd7 with separate temporary and report directories. All 35 infrastructure tests, 484 exact axiom audits and fresh kernel replay passed on macOS 15.7.9 arm64, Python 3.12.5 and Lean 4.33.1. No experiments were registered. This checks a fresh source checkout with installed tools.

Of the 27 additional audits, ProductHead.previous uses no axioms. HeadTest.early uses only propext. Twenty-two use propext and Quot.sound. HeadTable.criterion and sortedCriterion and HeadTest.failure also use Classical.choice. The equivalences between the universal statements and the two pointwise equivalences use no choice. Classical equality enters the transfer from one fixed system to arbitrary sort sets. The negative extraction also uses classical logic.
