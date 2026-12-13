# Review of the constant function test

13 December 2026 · [issue 36](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/36) · [checked Lean revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/d305cef690b2a74a75e2a55b7065f1bb88a134d7) over b595ee2 · [C025](../research/claims/C025.md)

## Integrator readback

Checked all three new modules, Rules.Final, the generation results and C024. The root contraction is the first step of K, with one copy of the argument under a fresh binder. At an application of H the assigned codomain is allowed to depend on the argument. Parallel substitution and confluence in ofRoot recover the exact original sort. The inversion proof keeps the domain path from H and the path from the introduced product of its argument. Their common reduct yields conversion, which survives instantiation with the fresh sort. The extra sort can be discharged because it has a self-axiom. Reflection is used twice, first to see that the new assignment to b is old and then to rule out its sorting at the fresh sort.

The converse through an unused binder uses the implication in the extension for each q. It does not turn the test for an arbitrary individual P into EP for P. In the fixed-system proof, transfer of the syntactically prescribed pair of expressions handles the fresh extension of Ω itself. It recovers the complete context, subject and sorting for the second expression. C024 then handles arbitrary sort universes. No inference about self-application, unrestricted subject reduction or normalization is required.

The negative control excludes all R proofs at one specific type after a genuine contraction. A different type and a final proof at the old type are both exhibited. This prevents confusing exact type preservation with the root test. Neither failure theorem produces an unconditional witness.

## Checks

Ran `LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal` at d305cef690b2a74a75e2a55b7065f1bb88a134d7 with a clean source checkout and separate scratch and report directories. All 35 infrastructure tests, 423 exact axiom checks and kernel replay passed on macOS 15.7.9 arm64, Python 3.12.5 and Lean 4.33.1. No experiments registered.

Of 42 additional audit entries, three need no axioms, six use propext, 28 use propext and Quot.sound, and five additionally use Classical.choice. The latter are ConstantTable.criterion, openCriterion and rootCriterion, plus ConstantTest.failure and rootFailure. The general equivalences in ConstantCall and the fixed-system equivalences with EP for Ω are free of choice.

## Independent review

The independent reader of d305cef found no substantive error. They verified the exact position of the contraction, the role of Par.inst in a dependent application result, gate, the two uses of reflection, the triple reused in Repair, finite coding and universe levels. They checked the scope of both contrapositives, the negative control and the recorded axiom dependencies. They stressed that equivalence leaves the actual preservation assertions open. In particular the unused binder criterion ranges over all specifications. Only the two stated tests on Ω are needed as fixed-system criteria. No theorem of general EP is claimed.
