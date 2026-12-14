# A closed identity test using contexts that can recover

14 December 2026 · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124) · [Contexts](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/b51a0ba7f6fb5ddd251d7d76f79a44cb269f2509) · [Promotion](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/2f73a775c4b147d44ac303f45df18a75d72d11e8) · [Substitution](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/56d895feeb3cad1ff08aa185d6160073fd4ecec5) · [Graph and witnesses](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/15ea16505f9ab9895c3aa948b94191a2abc47a99) · [Review](../reviews/closed-world.md)

Consider this calculation with three closed terms.

    H = ΠX:e.X → X       I = λX:e.λx:X.x       K = H → e
    I K k I  ↠  k I

Here I is first a function and later an argument. Suppose every qualifying closed k:K meets the following test. From **every** reduct of k I we can reach a term with **some** R typing, in the empty context. Even a type unrelated to e is allowed.

**For systems with e:e and product rules (s,e,e) and (e,s,e) for every s, this test is equivalent to [historical EP](../research/problem.md).** It also gives an equivalent question about a single vertex (∅,I,H) in the graph below. This graph changes the tests in [C033](../research/claims/C033.md). The original graph has a separate [result with an existential context](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/4e304761791b8b1067853d9f37ffe52b9dc7decd/notes/2026-12-14-identity-edge.md). There is no inference that the original graph has an edge at this closed vertex.

[WorldCriterion](../supplements/closed-world/WorldCriterion.lean) includes the universal equivalence using Ω⁺ at each fixed universe level and the separate statement for ★. No normalization, functionality or uniqueness of sorts is assumed. No condition here is known to fail. We use D for ordinary typing and R for reduction of the assignment only.

## Which contexts can be closed?

A declaration sequence Γ reduces to Γ′ if each declaration reduces in place. Raw reduction needs no typing premise. A **world** is an R-valid context in which every such reduct has a further R-valid reduct. New sorts need not be the old ones. This is a condition on particular contexts.

We write Γ,x:A in declaration order. Lean uses the list A :: Γ, newest first. In Γ ++ Δ the declarations of Δ come first in declaration order. Write ΠΓ.m for the product binding the variables of Γ in declaration order. For the empty sequence it is m.

* [Transport](../supplements/closed-world/WorldContext.lean) goes in two directions. From Γ to a valid reduct Γ′ we preserve D by ordinary context conversion. From Γ′ back to valid Γ we preserve R with the subject and assignment unchanged. Each old variable can reduce its assignment to the new declaration. R substitution then applies.
* [Concatenation](../supplements/closed-world/WorldAppend.lean) preserves worlds. Split a reduction of the combined list, repair both parts, and place the older context under the newer one. The newer part is moved unchanged. The older part is weakened by the length of the newer one.
* [Product inversion](../supplements/closed-world/WorldProduct.lean) separates a reduct of ΠΓ.m into ΠΓ′.m′ with independent reductions. From an R typing of this result, even at an unrelated assignment, repeated codomain inversion gives an R typing of m′ in Γ′. Transport it back to Γ. In the other direction, from a body of sort e and valid declarations one can rebuild the product at e.

In particular for valid Γ the world condition is equivalent to the recovery test on the closed term ΠΓ.e. In one direction invert each recovered product. In the other repair its declarations, keep the literal final sort and rebuild.

[Extension](../supplements/closed-world/WorldSingle.lean) needs no special rules. Suppose Γ ⊢R A:s. Then Γ,x:A is a world exactly when Γ is a world and, in **every R-valid reduct Δ of Γ**, each reduct of A can reduce further to a term with some R sort. For necessity, combine the two reductions and repair. The resulting tail may have reduced further than Δ. Transport the recovered sorting back to Δ. For sufficiency, repair the older declarations first and then the last declaration there.

Under the mixed rules, EP is equivalent to all R-valid contexts being worlds. Even just the **singletons [A] for ∅ ⊢R A:e** suffice. Indeed [C109](../research/claims/C109.md) converts failure into an open R-sorted contractum m at e with a reduct that cannot recover any R typing. Close it as ΠΓ.m. This is R-sorted at e, and recovery below the corresponding closed request would contradict product inversion and transport. Conversely EP gives an R typing below every ordinary reduction by ordinary subject reduction and dropping the final expansion. Apply this to ΠΓ.e. We use the single closed loss in the substitution proof below.

## Which functions qualify?

[Maps](../supplements/closed-world/WorldContext.lean) from Γ into Δ consist of a variable renaming preserving D into a world Δ, with each renamed lookup type reducing to the type declared there. These maps compose. They include weakening into a world and passage to a world obtained by reducing declarations. Requiring all R typings to transport forward here would leave a gap.

Call A **good** in Γ if, after every such map, every reduction of its image admits a further reduct R-sorted at some sort. Goodness is invariant under conversion by confluence. A permitted [endpoint](../supplements/closed-world/WorldSort.lean) is good or convertible to a literal sort. This allows sorts that have no sort. When an endpoint also has a D sort it is good. In the second case it reduces to a literal sort, which must then have an axiom by ordinary subject reduction and generation.

A pool M is a class of triples (context, term, assignment). Use [C033's argument lists](../formal/FrontierResearch/Spines.lean). From assignment T one can stop at any convertible assignment U. Otherwise choose a D-sorted product convertible to T, take a D-typed argument at its domain whose triple belongs to M, and continue at the codomain instance. Keep only lists ending at permitted endpoints U. A response means that each reduct of the term applied to the list has a further R-typed reduct at some reduct of U.

[Define F(M)](../supplements/closed-world/WorldTests.lean) by requiring D typing, a D sort for the assignment, goodness of that assignment, and a response to each such list after every map. Take L to be the least fixed point of F composed with F, and U = F(L). Here U names the upper pool. We have L = F(U) and L ⊆ U. The qualifying k are the members of U at K in the empty context. The outer call is closed. Determining membership still includes tests in open contexts.

## Why the closed test suffices

1. [A binder](../supplements/closed-world/WorldBinder.lean) λx:A.b at A → e is upper if it has the displayed ordinary typing premises, A is good, and the body responds at e on every lower input in every future. For the empty list, recover a reduced annotation X with an R sort. Goodness and extension make the new context a world. Its fresh variable is lower at the weakened original assignment by conversion. Variable safety follows from the lookup condition, then the neutral application rule. The resulting body response permits R introduction. For a nonempty list use the given response. A sort cannot take another argument.

2. [Closing a function](../supplements/closed-world/WorldSeal.lean) in a world Γ uses λi:H.ΠΓ.k i. To see why this is upper, supply a lower j:H in a target Δ. Any reduction of the product leaves reduced declarations and a reduced body. Repair the declarations to a world Γ′. In Γ′ ++ Δ the old k moved by narrowing followed by appending older declarations. The new j moved by weakening. Thus k accepts j there, allowing recovery of the body at e and reconstruction of the product. The substitution lemma checks the index of j, including when Γ is empty. In the other direction the closed test at I now supplies recovery for the open k I by product inversion. Here some assignment suffices.

3. [An upper pair](../supplements/closed-world/WorldCall.lean) f:A → e and d:A in a world gives the upper function λi:H.i (A → e) f d. Goodness of A makes A → e upper at e. A lower i accepts all three upper entries. Applying the result to I and reducing gives recovery at some assignment below every reduct of f d.

4. [Observe a list](../supplements/closed-world/WorldPath.lean) of upper entries after an upper m:A. Retain the literal D-sorted assignment T before the final conversion. It is good by the endpoint condition. Choose T ↠ X with X R-sorted. The extension by z:X → e is a world. [The observer](../supplements/closed-world/WorldObserve.lean) λg:A.z (g args) is upper. Ordinary conversion types the use of z. For a lower g, its upper list gives the required response. The renamed observer variable has a declaration below the renamed X → e, so neutral application works. Apply step 3 to the observer and m. Invert any resulting R typing of z (m args) and drop the fresh variable. Its declaration forces an assignment below X, hence below T. Here **T reduces to X**, the reverse of the choice in identity-edge. This [promotes](../supplements/closed-world/WorldPromotion.lean) every upper entry into L.

5. [Substitute](../supplements/closed-world/WorldEnv.lean) lower entries into the enriched ordinary derivation with explicit product premises. [Induction](../supplements/closed-world/WorldFundamental.lean) gives responses on lower lists. The domain induction supplies goodness both when extending below a binder and at application. At an application the argument therefore lies in U. Promotion puts it in L. At an unapplied lambda the codomain induction makes the body assignment a permitted endpoint and later recovers its formation. Apply this result to the closed C109 loss with the empty substitution and empty list. It would recover an R typing, a contradiction.

Conversely EP gives the closed test by ordinary subject reduction. EP also makes every ordinary typing pass every legal list, so U ⊆ L. This proves both equivalences.

## A single vertex and the precise loss

Use [the pivotal edge definition](../supplements/closed-world/WorldGraph.lean) with the operator just defined. An edge x to y means some M between L and U admits x into F(M), yet adding the upper y removes x. If EP holds the classes coincide, making such a change impossible.

If EP fails take the bad closed k and add just (∅,k,K) to L. In each world every entry of this pool accepts lists from the pool. Lower entries already accept upper lists. The extra entry can take at most one argument, and that argument must be lower because H and K cannot be convertible. [The identity](../supplements/closed-world/WorldPoint.lean) therefore passes. Its first argument supplies the sorting for a partially applied identity. From its second argument on, that argument handles the remaining list. Add the closed identity at H. The list K,k,I now witnesses failure at the same closed vertex, since I K k I reaches k I.

[WorldWitness](../supplements/closed-world/WorldWitness.lean) proves a stronger description of the failed function. Every reduct stays bad. It must expose a lambda, since otherwise neutral application to the normally typed I succeeds. Match the lambda against the exact R typing of I. Normality of H and e gives a further λi:H.b with these properties.

* i:H ⊢R b:e. The lambda, its call on I and b[I/i] all start with their exact R typings.
* In every world Δ and for each lower j:H there, b[j/i] responds at e after every reduction.
* Some reduct of b[I/i] has no further R typing at any assignment in the empty context.

Conversely these properties give a bad closed function by the binder lemma. In particular a failure at the prescribed sort alone is weaker than the last property. The open question is whether a lower j can ever reproduce the effect of I on the arguments of a bad test.
