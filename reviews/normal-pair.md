# Review of seven nodes as the unique assignment of two variables

14 December 2026 · [Issue 100](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/100) · [C071](../research/claims/C071.md) · [Proof 6ebd9d7](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/6ebd9d76d9a9ee3a748af0bc046aef6bd78db201)

The two-variable result counts the assignment of an application in an R-valid context. It does not bound the size of the function declaration. Both steps may be under constructors. The example uses a root contraction and a codomain contraction. The only requirement on the common reduct is its existence.

The critical difference from [C070](../research/claims/C070.md) is the position of k. Dropping f leaves k before g. [The exact substitution](../formal/FrontierResearch/NormalPairTest.lean#L24-L46) is available in the constructed case, without any such assumption on the arbitrary input. The proof uses [principal assignment](../formal/FrontierResearch/PairWitness/Principal.lean) on the literal product. The direct [control](../formal/FrontierResearch/NormalPairControl.lean) checks a nontrivial join as well as rejection of another assignment.

[Joint release evidence](seven-checks.md)

**Independent reconstruction.** A mathematical reader confirmed both strict joins, normality, the output test and the order of the two removals. They queried whether the arbitrary input requires a visible product accepting e at the common reduct, or a fixed sort for U. Neither is an extra hypothesis. The sorting of F already types the body under z. The two reductions suffice to type f g, then ordinary sorting of an application assignment supplies some sort. Only the reverse direction constructs the special common reduct e → L. The exact map removes k after extracting the lambda. Uniqueness concerns the raw term assigned to f g, with no uniqueness of derivation or sort.
