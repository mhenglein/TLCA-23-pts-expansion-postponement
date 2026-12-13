# Review of the condition on closed product walks

13 December 2026 · [Issue 49](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/49) · [Checked proof 56491e1](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/56491e1c0b1f3418b8cd2ac5556e0bb03ed28e76) over 8c4d57f · [C036](../research/claims/C036.md)

## Scope and integration check

The conclusion uses [Pollack and Poll's direction](../sources/README.md#which-way-does-the-arrow-go). From an ordinary derivation of Γ ⊢ m:A we keep the exact triple. With a final expansion the premises are Γ ⊢R m:B and Γ ⊢R A:s with A ↠ B. Both R premises use the ordinary six rules and type reduction only. The [printed replacement](../research/claims/C001.md) has a different direction.

One table suffices for a given derivation. A failure entails an odd closed walk in **every** finite table giving that same judgment. Even for a finite table the gap graph of typed arguments may be infinite. The selected start in the graph of sorts needs only finitely many possible strict successors. A final move uses an input of one of the finitely many rules. The two graphs play different roles.

## Independent readings

The mathematical reader worked from the original question and the ordinary proof before reading any Lean. They accepted the finite support argument, choice of starting sort, failed list, substitution in the product case, comparison under the lambda, application case and maximality contradiction. They checked the simple types example. They asked for the meaning of closed walk and parity to be explicit, and for a clear warning about the converse. Both are in C036.

A separate Lean reader checked the proof revision and imported definitions, including the direction of Final, restriction to a supporting table and lifting both R premises. They confirmed that the table condition only uses product rules. The comparison under typed substitution uses the annotation sorting in the application case. The finite witness in the maximality argument concerns one failed list. The reader found no correctness gap and stressed that the direction of the printed replacement must remain separate.

## Falsification and limits

The product Πz:X.i with X:i in the three-sort example gives opposite signs without reducing to a tree. It refutes using the tree conclusion of C034 here. The new argument needs equality of admitted lists after typed substitution. A variable of a lower sort is covered even if substitution changes its shape.

The simple types example has a genuine application, an odd closed walk and EP. The [checked examples](../formal/FrontierResearch/SignedTest.lean) rule out a converse, a strict rank assignment for the three-sort example and a single global colouring for that same example. The one-sort system ★:★ with rule (★,★,★) remains outside the theorem. [Q034](../research/questions/Q034.md) and [C032](../research/claims/C032.md) separate a possible extension from the unrestricted question. Neither reader claimed an unrestricted solution.

## Verification

The clean run of `LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal` at 56491e1c0b1f3418b8cd2ac5556e0bb03ed28e76 used separate scratch and output directories, Python 3.12.5, macOS 15.7.9 arm64 and Lean 4.33.1. All 35 repository tests, all 739 exact axiom audits and fresh kernel replay passed. Both infrastructure and formal gates passed. No computational experiments were registered.

Of the 35 new audited results, ten use no axioms, two use only propext, ten use propext and Quot.sound and thirteen also use Classical.choice. The last group includes [supported, obstruction, postponement and ranked](../formal/FrontierResearch/SignedRules.lean#L20-L73). No new package or additional axiom was introduced.
