# Retyping a body below the ordinary target

14 December 2026 · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124) · [Review and reproduction](../reviews/below-domain.md) · [Proof tree](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/c4bf9f90281cc523da28ee23a40389f5b5df4939)

For example, let m be a normal term with some reduction-only type T. If ordinary typing gives the same m a different type U, then **some reduct of U is an R type of m**. There is no need to normalize the declarations. The result holds in every pure type system, including nonfunctional ones. Here D is ordinary typing and R allows reducing the assignment only. Write m ↠ n for zero or more compatible beta steps. A type below U means any V with U ↠ V.

## Why a change of assignment can fail

[The two-binder example](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/57a18676928e428f6aaeda3592270b50cbf5f095/notes/2026-12-14-joint-check.md) showed that insisting on the original product domains can fail even when historical postponement succeeds. Allow reductions of the whole assigned type. Suppose

    Γ ⊢R M:T        Γ ⊢D M:U        no V below U has Γ ⊢R M:V.

[Locate](../supplements/below-domain/BelowLocate.lean) finds a written lambda λx:A.m in M. Search under binder annotations and bodies and in function positions, never inside application arguments. At an application, an answer on the function suffices. Its exposed domain and the original assignment of the argument have a common reduct by ordinary product comparison. Reduce the two assignments, apply and join the resulting type with the ordinary target. At a product both sorts can be requested directly. At a lambda first try the annotation and body. If both succeed, the only remaining obstruction is formation of the new product.

At the selected lambda, in its own context, the first assignment Πx:A.B is R-sorted with m:B in R. For the ordinary alternative Πx:A.C the proof has A:i in R, m:C and C:j in D under x:A, and a rule (i,j,t). At least one V below C supports m:V in R. Yet **no** R type of m convertible to C forms an R-sorted product with A, at any output sort. This is `Blocked`. Conversely a blocked lambda itself gives a missed target.

[The prefix argument](../supplements/below-domain/BelowPrefix.lean) gives one positive integer k valid for all such V. The [spine comparison](../supplements/domain-lists/DomainSpine.lean) forces B and every V to be literal chains of k products ending in a sort. Each V has ordinary sort j, but no further reduct of V has R sort j. Otherwise assignment reduction would give a usable body and the rule (i,j,t) would form its product. This excludes j alone on that assignment, not every possible sort.

The body m cannot expose k successive lambdas with normal R-sorted annotations. At each such binder the ordinary product's domain reduces to the exposed annotation by confluence and normality. Retype it at the ordinary input sort, continue under it, then form the product on the way back. The last literal sort uses its axiom. This contradicts the loss at j.

[Normal reducts](../supplements/below-domain/BelowNormal.lean) preserve the spine depth as a syntactic property. Any R-typed normal reduct of m would expose the forbidden prefix. Thus the original request succeeds if each lambda body on the search paths has some R-typed normal reduct. This proves the normal-subject example above. The existence of a normal reduct alone supplies no R typing of it.

## Recovery through arbitrary reductions

[Theorem reduct](../supplements/below-domain/BelowGood.lean) holds in every specification. Assume M satisfies [C113 Good](../research/claims/C113.md). Then

    Γ ⊢R M:T       M ↠ N       Γ ⊢D N:U
    imply    ∃ V, U ↠ V and Γ ⊢R N:V.

This includes every M whose lambda annotations are closed when read in isolation, even the annotations nested inside other annotations. Neither a bound on reductions nor a normal form is required. C113 alone preserves an assignment below T. Here the request is below an arbitrary U, which need not be convertible to T.

1. [Supplies](../supplements/below-domain/BelowSupply.lean) carry an ordinary substitution and an answer in the sense of [C112](../research/claims/C112.md) at each declaration. Such maps compose by transport, supply and transitivity of Fits. A Good domain can move to a later R-sorted representative when extending the map.
2. [Comparison](../supplements/below-domain/BelowCompare.lean) proves that if M has R sort p and a convertible term has D sort q, **every** reduct of M can reduce further to one of R sort q. First compare two typings of the same subject. Carry a saved comparison of the body across an exposed lambda. At an application use the original R argument and the Good annotation to specialize this comparison. No induction on the size of the substituted body is needed. At a product, recover the input sort and extend the map with the new binder for the codomain. The final assertion follows by confluence, ordinary subject reduction and C113 preservation of p.
3. [Row.form](../supplements/below-domain/BelowGood.lean) removes the normality condition from the prefix argument for Good bodies. Expose k leading lambdas. At each binder join its annotation with the corresponding ordinary domain. Step 2 gives a further representative with the required R sort. Use C113 to retain a typing of the shortened subject at this new binder. Ordinary substitution transports the codomain sorting. The resulting product reduct contradicts loss at j. Thus there is no blocked lambda. Apply this first on the same subject, then on any reduct using C113.

**Limit.** The first R typing is essential to this proof. Good quantifies over all instances of the written lambda annotations. Requiring safety of even a bare variable already implies EP by C113. The theorem therefore cannot justify assuming Good in general. A final expansion at U also requires its R sorting. For a [C064](../research/claims/C064.md) square, Good on the first product suffices by comparison. The open step is to recover a sorting after the two contractions without assuming that condition.
