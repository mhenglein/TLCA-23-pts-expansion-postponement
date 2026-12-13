# Review of alternating argument tests

13 December 2026 · [Issue 45](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/45) · [Lean revision e6bca40](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/e6bca4078665e1af9a71b18d39708be737116dca) over 36ca42c · [C033](../research/claims/C033.md)

## Integrator readback

The input to F includes D typing and sorting of the assigned type. Spines.sufficient asks for those hypotheses only at admission. It returns historical EP at every ordinary judgment. The class U passes against L, and L passes against U. The single addition that changes the answer is relative to an intermediate class. The arrow need not mean that the argument alone breaks a test. The witness excludes every repair of a particular reduct below the specified ending type and works in the future context of the argument.

There is no bound on the number of vertices, admissible classes or reductions. Induction on the finite list suffices to detect a change in F. The two inclusions for the mixed class use opposite choices of the smaller and larger classes. The walk theorem allows a single self-loop and edges traversed against their orientation. A choice of representative for each connected component suffices, with no decidability premise.

The sufficient rule condition concerns ordinary sorts. The actual argument type at every step has the opposite colour by formation and substitution. The use of application generation compares codomains even when the initial assignments to the function differ. The four-sort control has both a strict expansion and repeated use of a lambda. The diagonal rule is excluded, and failure to colour the rules does not imply an actual edge.

## Reproduction

Ran `LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal` from the clean revision above with isolated scratch and output directories. The 35 repository tests, 659 exact axiom checks and kernel replay passed. Python 3.12.5, Lean 4.33.1, macOS 15.7.9 arm64. The separate infrastructure and formal gates passed. No experiments were registered.

Of the 36 additions, 17 require no axioms. Alternating.fixed, collapse and criterion, SortColour.uniqueColour and ColourTest.notNecessary use propext and Quot.sound. The other 14 also use Classical.choice. See [the inventory](../formal/audit.json).

## Independent reviews

The fresh reader reconstructed the proof from the original rules and the mathematical notes without opening Lean. They found no counterexample. They requested the stronger justification for L = U under EP, the product comparison and substitution proof, and all formation choices in the example. C033 now makes these explicit. For a general order-reversing operator, existence of a fixed point would not alone prove that the two extreme classes agree.

The Lean reviewer compared the original and historical rule directions, the model in Spines and the five new files at e6bca40. They checked the intermediate classes, universe of finite lists, exclusion of every repair, reversal of walks, product rules with multiple results, both colour controls and audit inventory. They requested explicit notice that the colouring from paths is noncomputable and the sort condition is only sufficient. Both points are in the paper. The reviewer read the code and the integrator ran the replay. No outstanding dissent was reported.
