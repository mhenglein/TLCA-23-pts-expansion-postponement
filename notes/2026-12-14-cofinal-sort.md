# When can a term lose all its types?

14 December 2026 · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124) · [Reproduction and review](../reviews/cofinal-sort.md) · [Problem](../research/problem.md)

Fix any one specification P. Write R for typing with reduction of assigned types, D for ordinary typing, and →* for any finite number of compatible beta contractions, including zero. A term is R-sorted when R gives it a literal sort. Call it **cofinally sorted** if each of its reducts has a further R-sorted reduct in the same context. The sort may change. Put A → B for an unused product binder, with B lifted under it.

The following are equivalent in P, with no change of specification.

1. Historical expansion postponement (EP).
2. Every R-sorted term is cofinally sorted.
3. For every R-sorted N → B with lambda-free N and every B →* C, some reduct of N → C has an R type.
4. For the same initial arrows, some reduct of N → dev(B) is R-sorted. Here dev is one complete parallel development of the redexes of B.

In particular, **failure** is equivalent to an R-sorted N → B with lambda-free N such that N → dev(B) and all its reducts lack every R type. This single development can contract many redexes. No bound is imposed on how far to look for a successful repair.

## Why an unused binder suffices

[The proof of repair and persistence](../supplements/persistent-sorting/CofinalSortTest.lean#L11-L54) uses C002 and C051. EP immediately gives R sorting at every reduct by ordinary subject reduction and exactness at literal sorts. Condition 2 implies 3 by reduction under the unused binder.

For the reverse direction start with R formation of Πx:A.B by a rule (a,b,s). After B →* C, C002 asks for an R-sorted Πx:A.E with C →* E. The old domain A must stay fixed.

Keep x:A in the context of B. Apply the normal domain representative construction to A:a with that context as target. In a further extension Ξ it gives a lambda-free N:a such that each R sort of N in Ξ is an R sort of A in the original context. Only these sort choices matter. No conversion between A and N is assumed.

Weaken B along the inclusion ρ into Ξ and form N → Bρ at s. By 3 a reduct of N → Cρ has some R type. Its domain is still N. Ordinary subject reduction and product generation recover an R sort. Invert formation, remove the fresh unused binder, then pull the remaining extension back along ρ. This gives E in the context with the original x:A, with C →* E. Transfer the new domain sort to A and use the recovered rule to form Πx:A.E. This proves the C002 condition even for a dependent B.

[Reduction to one development](../supplements/persistent-sorting/CofinalSortTest.lean#L67-L130) uses the triangle property. Count a path as parallel steps. After B ⇒ U we have U ⇒ dev(B). Let V below dev(B) supply the next successful arrow. Project the remaining k parallel steps from U across U →* V. This gives k steps from V to a reduct of the intended endpoint. Induct on k. At no point do we need intermediate subjects along the original path to type. Conversely a typed reduct of the arrow recovers an actual sorted arrow by inversion and reflection of the lifted reduction.

## Where the loss can happen

[The exact split](../supplements/persistent-sorting/CofinalSortOrder.lean#L251-L324) gives two ways to witness failure.

* If B has no normal form, the one-development witness works as written. Both arrows have no normal form. To obtain the inhabited C085 witness at any context length threshold, [extend by a variable at the original arrow](../supplements/persistent-sorting/CofinalSortTest.lean#L132-L171), reduce its assigned type and use weakening and strengthening. The original context need not contain an inhabitant.
* In the normalizing case there is an R-sorted arrow N → B and a **single** selected contraction B → C such that C reaches a normal form Z and no reduct of N → C has any R type. One can also remove the outer arrow and find a possibly different R-sorted B′ with one selected B′ → C′, where C′ has a normal form and no reduct of C′ has any R type. Thus for every length threshold, failure is equivalent to the C085 non-normalizing inhabited loss at that threshold or this last single contraction.

Here is why a single step is possible. [First](../supplements/persistent-sorting/CofinalSortOrder.lean#L99-L175) takes weak-head steps first, visits a binder's annotation before its body, and enters an argument only after its function is normal and is not a lambda. Its extra function-position clause requires that the function can never reach a lambda. That is a mathematical premise. We make no decidability claim.

[Normalization and the boundary lemma](../supplements/persistent-sorting/CofinalSortOrder.lean#L197-L246) give a path of selected steps to any reachable normal form. A selected step projects across any reduction either by being absorbed or by leaving one selected step. For any predicate G true initially and false at the normal form, allow an arbitrary detour to a further success. Project the next selected step across it. If another success remains, recurse on the shorter original path. Otherwise this step leaves G permanently. A last success on one fixed reduction path alone would not justify this.

First take G to mean that the arrow is R-sorted. Confluence places Z below dev(B), so its arrow cannot type. Then remove the unused binder from the successful formation. If Z had any R type, ordinary sorting and retyping at normal forms would restore the original codomain sort and form its arrow. Apply the boundary lemma again with G meaning existence of any R type. Ordinary sorting gives an R sort at the new start. This proves the second assertion without asserting that the first step already had this stronger property.

## When changing the sort cannot hide a conflict

This is a separate sufficient condition on P. A [gap](../supplements/persistent-sorting/CofinalSort.lean#L12-L96) means that m has ordinary sort q and is cofinally R-sorted, yet no reduct has R sort q. Every reduct retains the gap. Weak-head exposure gives a product. A sort head would recover q. Project cofinality to the domain and, after choosing an R-sorted domain reduct X, to the codomain under X. For the latter start at Πx:X.B′ for each B′ below B, then pull the new codomain typing back from the further domain reduct to X by reducing the assigned type of the variable.

Invert ordinary formation at a rule (c,d,q). If the domain never recovers R sort c, descend to the domain. Otherwise fix a reduct X with R sort c and descend to the codomain at d under X. Recovering d there would repair the parent. The new gap lives on the original codomain syntax.

At a simultaneous R formation (a,b,p), [record a pair (p,q)](../supplements/persistent-sorting/CofinalSort.lean#L97-L168). The two sorts differ. They satisfy the joint and route conditions and lead to a diagonal failure. The next pair is (a,c) or (b,d). Both corresponding inputs are joint. The rule (a,b,q) is absent, and in the codomain case (c,b,q) is absent too.

[For any k](../supplements/persistent-sorting/CofinalSort.lean#L175-L204) choose a reduct such that **every** R sorting below it supplies a walk with k counted departures. Count only when the requested sort can occur on an application. Choose the child reduct before seeing the later R labels. Lift it into the parent product, retaining the chosen domain X in the codomain case. Induct on k and then on syntax. Literal products descend to strict subterms. Applications can pay for a counted departure. Cofinality gives a sorting below the chosen reduct.

[A ranking](../supplements/persistent-sorting/CofinalSort.lean#L205-L251) uses only the signature. Replace diagonal failure by the necessary condition of reaching a non-inert sort. Bound the rank of possible pairs by a number depending on q. Require nonincrease on the edges and strict decrease when the departing requested sort is active. Taking k one larger than the bound contradicts a gap. This excludes C085 Conflict under the ranking hypothesis. It leaves Gone and AtLambda.

[The six-sort example](../supplements/persistent-sorting/CofinalSortExample.lean) has c:a and c:b. The product Π_:c.e has both R sorts p and q and has an inhabitant after extension. The possible pair (p,q) has a self-loop with inactive q. The constant zero rank works even though axiom stability and compatibility both fail. This is a control for the criterion. It does not decide EP for the example.

## Scope and next question

The equivalences use arbitrary signatures. Only the separate exclusion of Conflict assumes a ranking. The one-step conclusion requires a normalizing witness in the indicated branch. Its immediate result need not be normal. None of these proofs supplies an instance of either failure or excludes both. The next question is whether an actual loss can be forced on a subject with only one available redex, including in its annotations.
