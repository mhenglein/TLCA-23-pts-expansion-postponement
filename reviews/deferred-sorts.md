# Review of substitution with an inhabited sort test

14 December 2026 · [Issue 98](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/98) · [C069](../research/claims/C069.md) · [Proof bde166f](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/bde166fe069a884de88502b1bcacd5c142766063)

One mathematical reader initially inferred a sorting of U from T:q and T ↠ U in R. They withdrew that step after checking which side of the colon can change. Their second objection concerned the source of T:q and of a nested inhabitant. [The abstraction case](../formal/FrontierResearch/DeferredSortSubst.lean#L86-L95) obtains the first by inversion of the retyped product. [The codomain case](../formal/FrontierResearch/DeferredSortSubst.lean#L11-L24) applies the existing inhabitant to the fresh variable. Neither argument assumes R subject reduction.

A separate source reader confirmed orientation, map and list transport, induction, and exact use of the original rule. They requested an explicit statement of both premises of the terminal theorem. [The correction](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/b885f178572e03b253f271d3ce8c39be9b2a3ca0) distinguishes all maps used in the Q041 hypothesis from fixed-prefix extensions witnessing failure of safety. The reader's warning about reversing the terminal implication stands. The [control](../formal/FrontierResearch/DeferredSortControl.lean) separates the new condition from the old and refutes preservation of the exact assignment. The general substitution question is open.

[Joint release evidence](seven-checks.md)
