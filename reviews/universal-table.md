# Review of the closed erasing test

13 December 2026 · [issue 35](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/35) · [checked Lean revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/16351a047a4027b37b9f737a6d9d79e8a7a0b818) over 7a8d977 · [C024](../research/claims/C024.md)

## Independent challenges

A read-only attack on the proposal flagged the shared sort e, the order of product inversion, the use of arbitrary source sorts and the need for genuine one-step iteration. In particular the outer synthetic product has sort e and cannot itself be reflected. The implementation peels it first. The proof of retrieve applies to the resulting subject in its original encoded context.

A separate reviewer checked the source orientation, changed definitions and proofs at 16351a0. They found no substantive proof error. They checked finite support, the projection of the other tables to one sort, weakening and reduction in reflection, the actual domains required by the application, iteration under all six positions, the order of the telescope, the lift across universes, the axiom dependency for arbitrary sorts and the controls.

The reviewer questioned whether the comment saying that extendBy adds exactly one fresh sort still applies to general predicates. It does. The sort set is Option S. The two predicates vary only the product rules with one old and one fresh input. They do not add further sorts. Guard.spec takes both predicates to be equality with the old parameter, as in C019.

## Integrator readback

Checked Rules.Final, the reduction and sorting premises in Repair.sufficient, ordinary subject reduction, the typing of every example and the proof boundaries. The source sort p provides the unused decoding value. No choice of a globally inhabited sort set is needed. Numbering covers names in Γ and the requested output subject U, besides all rule entries. This suffices for exact recovery of those two expressions. A global inverse on unmentioned names is neither needed nor asserted. Equality tests on the tagged codes are executable. Manual evaluation returned true for (0,1) and (0,0,2) in the example table and false for the mixed triple with its middle index in the empty table. These evaluations are controls only.

The reduction test quantifies over all T and U and contracts a single beta redex in T. It permits a nonnormalizing argument. A closed outer term with a normal form in one step says nothing about the system-wide normalization premise of Poll.

## Verification

Ran `LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal` from committed 16351a047a4027b37b9f737a6d9d79e8a7a0b818 using a clean source checkout and separate scratch and reporting directories. On macOS 15.7.9 arm64 with Python 3.12.5 and Lean 4.33.1, all 35 infrastructure tests, 381 exact axiom checks and fresh kernel replay passed. There were no registered experiments. The existing pair-test modules and proofs were included in the replay.

Of 53 additional audit entries, four need no axioms, eight use only propext, 35 use propext and Quot.sound, and six additionally use Classical.choice. These six are UniversalTest.sufficient, criterion, erasing, oneStep, finiteTables and failure. The first five use classical equality to handle arbitrary sorts. The last also extracts an obstruction by classical contradiction. The conditional withEquality and the fixed-system finiteCriterion do not use choice.
