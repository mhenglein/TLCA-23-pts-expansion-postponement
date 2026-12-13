# Review of the two-variable test

13 December 2026 · [C019](../research/claims/C019.md) · [Code under review](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/af1236fb74d423248c18b26c4fcb44b7b1288f3d)

## Independent source and proof review

A separate read-only reviewer compared the TLCA sheet, Poll's author copy pp. 1–4, Rules.Printed and Rules.Final. They confirmed the two opposite directions and the sort checked in each. They read Pair, Companion, Guard, GuardTest and PairTest at the revision above, including the imported abstraction criterion, and checked the declaration inventory. They found no issue with the order of declarations, the use of substitutions, rigidity, or reflection of the extended typing. They found no assumption of functionality, injectivity or normalization in the uniform theorem. No separate build was requested of this reader.

They emphasized the quantifier distinction. For a single arbitrary P, the sufficient theorem also tests every Guard.spec P q. The controls and the equivalence do not prove the universal test. This qualification appears in C019. No substantive dissent on the proof.

## Integrator's checks

Compared the input and both finals in Rules with [the rule comparison](../research/problem.md). Pair.Test sorts the two declarations in their original common prefix. It requires a sorting for the new result even if the original result is a bare sort. Pair.appSort proves this is sound for applications without assuming an axiom for every sort. The application uses the original variable as argument. The newest declaration is the function, so it is removed first. Only its declaration, not an arbitrary function, is used to prove agreement. Re-reading Repair.criterion confirmed that the required body type needs to be convertible to the intended codomain. It need not be a reduct of it. The last expansion still has a reduction-only proof of the requested type's sort.

In GuardTest, reduction can occur before either lambda is used. Inversion gives only a path from an introduced product. Extract composes the inner and outer paths before using the result type. The domain h (λz:•.x) has no redex even in annotations. The extension has one new axiom and three new rules. Recovery uses purity of old subjects, contexts and their reducts. The map sending the extra sort to q would not by itself preserve arbitrary typings. No functional specification, normalization premise, or inhabitation of a sort is implicit in PairTest.criterion. The local use of b to discharge x is explicit in transfer.

## Reproduction

At the code revision above, ran `LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal` in a separate output directory. Fresh source checkout on macOS 15.7.9 arm64 with Python 3.12.5 and Lean 4.33.1. PASS for the 35 infrastructure tests, all 225 exact axiom audits and kernel replay. All 18 additions use exactly propext and Quot.sound. There were no registered search experiments. The top-level infrastructure status is separate from the formal PASS. The example uses C016's ordinary impossibility result for Y at 1 in the mathematical explanation. The new Lean control checks the two sort assignments and the direct repair, without assuming EP in the extension.
