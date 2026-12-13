# Review of directed walks with opposite parity

13 December 2026 · [Issue 48](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/48) · [Lean revision 27c96f5](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/27c96f52368f749670a8e5c97a53e418b94359b3) over 9f2baf5 · [C035](../research/claims/C035.md)

## Integrator check

The proof applies to the [historical statement](../research/problem.md). The operation F quantifies over every permitted renaming, all finite lists and every requested reduction. A single failed test only uses finitely many entries. The list of possible dependencies may be infinite. The upper and lower classes of C033 bound the chosen interval. An arrow in this interval is therefore also an original arrow, using the same class and same failing test.

Both walks from a chosen starting point have positive length. The construction can even share the first edge. No fixed target independent of the source is needed. Repetition follows by choice over the remaining triples. It permits revisiting the same triple and does not prove a directed cycle. The converse uses the special collapse under EP. It cannot be inferred for a general graph from its parity pattern.

## Independent readings

The mathematical reader reconstructed the written proof from C033 and C035 without Lean. They accepted the chain-union and refinement argument, the endpoint and finite support checks, the parity colouring and positive walks, and the three abstract controls. They asked to state the order on pairs explicitly and to name the converse. Both clarifications are in C035.

A separate Lean reader checked the definitions and audit coverage at 27c96f5. They confirmed the maximality construction, the positive and negative decisions, both interval equalities, passage to the original arrows, and the quantifiers and examples. They stressed the source-dependent target and the difference between walks and cycles. Neither reader identified a mathematical gap.

## Objections tested

An adversarial proposal used a finite triangle with an attached loop, starting from the entire interval of undecided vertices. A first count treated a five-edge return as even. It is odd. Shortening it to four edges allows a fixed point, so the all-undecided interval is not maximal. The reader withdrew that objection. The strict order on the naturals does show why one cannot deduce a cycle from continued forward moves. The [controls](../formal/FrontierResearch/DirectedTest.lean) also give the one- and two-step restriction with a fixed point.

For actual typed arguments, an incoming arrow places its target term in a failing argument list. An outgoing arrow starts a fresh test. Their two lists need not compose as syntax. No conclusion about the normalization of any one term follows here. [Q033](../research/questions/Q033.md) asks how much of the actual lambda structure can be recovered.

## Verification

The clean run of `LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal` at 27c96f52368f749670a8e5c97a53e418b94359b3 used isolated output and scratch directories, Python 3.12.5, macOS 15.7.9 arm64 and Lean 4.33.1. All 35 repository tests, 704 exact axiom audits and fresh kernel replay passed. Both gates passed. No experiments were registered.

Of the 27 new audited theorems, ten use no axioms, one uses only propext, six use propext and Quot.sound, and ten also use Classical.choice. The latter include maximality, iteration and [Directed.criterion](../formal/FrontierResearch/Directed.lean#L112). No new dependencies or unproved assumptions were introduced.
