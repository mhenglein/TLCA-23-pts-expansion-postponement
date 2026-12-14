# Review of one changed declaration

14 December 2026 · [C095](../research/claims/C095.md) · [A121](../research/approaches/A121.md) · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122)

## Comparison and readback

[C027](../research/claims/C027.md) and [C055](../research/claims/C055.md) already use a variable in the open codomain of an application. [C032](../research/claims/C032.md) already changes just one declaration, even by one contraction. The closed criterion here requires a common normal domain, an introduction typing of a specific closed normal lambda and permanent loss of all sorts for an entire product body. Its comparison of the two declarations is by conversion. There is no one-contraction bound. The separate marked criterion locates a change inside C089's specialization and keeps the count of the surrounding products. The infinite path of [C094](../research/claims/C094.md) is unnecessary for the equivalences.

* In [start](../formal/FrontierResearch/SingleChangeLocate.lean) the last product binds k. Inverting a sorting of a reduct recovers the normal Seven. The arbitrary assignment of its argument weakens back past k in the sense needed by strengthening. No claim that the checker's declaration was unchanged is needed.
* The transition through the closed prefix uses an introduction product from generation, before any assignment reductions. A closed normal non-lambda has a literal sort at some reduced assignment. C093 transport at that literal rules out loss of the instance. At a local change the map extends by lifting. At both kinds of change take **any** sorted product reduct of the preceding instance. The total length bound guarantees that substitution fixes the last two variables.
* In [selection](../formal/FrontierResearch/SingleChangeSelector.lean), u takes σ then λZ.E. Application at joined domains changes only assigned types. The result before assignment reduction is (λZ.E) σ. The codomain after assignment reduction is independently sorted. No derivation for Eσ is used.
* In [readProbe](../formal/FrontierResearch/SingleChangeChecker.lean) the argument drawn from a sorted reduct uses the **original** context under all the binders through Γ. The inverse map takes old variables to themselves at reduced assignments. Nothing relies on arbitrary reduction of an R-sorted subject. Weak-head factorization at W applies only after feeding all variables in order. Closing an independent dummy product makes removal of the older block valid without a formation rule for an arbitrary recovered sort on the right of every intermediate product.
* The [direct-call construction](../formal/FrontierResearch/SingleChangeFinal.lean) uses C068's domain reduction A ↠ X. It consumes only the forward step I ↠ J and first product of W. Inversion of the rigid tagged return needs no sort uniqueness. C088's representation is invoked only after proving closed specialization from absence of Trial. The reflection argument is specific to Ω⁺, and the ★ proof is separate.

## Independent reading

One reviewer supplied the direct selector construction for the closed branch. A separate read-only review of the completed proof found no gap in the definitions, counts, branches or inherited assumptions. The reader stressed that Trial leaves h as a variable. After replacing it by the normal lambda, the type before assignment reduction may have other exposures. LambdaDrop makes a stronger assertion about a different witness. The two statements have been kept separate.

## Checks

Proof commit `e44a0172a5c4a9ce45bedc25dd5e7165e7e121b9`, formal tree `92ab725a81a31bafdc3d23b86c32a6caab7722e9`. Lean 4.33.1 with one worker passed `lake build FrontierResearch` and `python3.12 scripts/check_formal.py`, auditing 3,436 declarations with fresh kernel replay of 549 local modules. Of 63 new theorem audits, nine use no axioms, one uses propext, 32 use propext and Quot.sound, and 21 also use Classical.choice. No holes or new axioms. No bounded computation decides either criterion.

The generated index passed the consistency check and all 38 infrastructure tests passed. The separate clean reproduction receipt is recorded on the issue.
