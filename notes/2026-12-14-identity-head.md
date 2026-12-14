# When a call of the polymorphic identity type stops

14 December 2026 · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124) · [Product test](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/fd38b2a34af73259ab2646dd308f459cad7f8d44) · [Exact behavior](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/5383aebf00832dca76c1b1bfeb8168dae785d49c) · [Checks and review](../reviews/identity-head.md)

Let H = ΠX:e.X → X, I = λX:e.λy:X.y and K = H → e. For example,

    I e H  ↠  H
    I K k I  ↠  k I

The first call has a product as result. **Any ordinarily typed i:H that can produce even one product on two arguments reduces to I.** The arguments need no typing. If i is closed, it suffices that one call can stop at the head, even after supplying extra arguments. This result uses β only.

For a link to [historical expansion postponement](../research/problem.md) we need a further premise. The function i must belong to a specified lower class at H. Either of these choices works.

* Use the original [C033](../research/claims/C033.md) lower class in an R-valid context.
* Use the lower class from the [closed identity test](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/a0a9423192d0e056370a7b003e3d6a5de0319fdd/notes/2026-12-14-closed-world.md) in a world. A world is R-valid and each componentwise reduction of its declarations has a further R-valid reduction.

Here D allows ordinary conversion. R allows only reductions of the assignment. Assume e:e and both product rules (e,s,e) and (s,e,e) for each sort s. No functionality or normalization hypothesis is used.

**For either choice, EP is equivalent to the existence of such an i producing one product.** In the empty context we can replace the product condition by existence of a weak-head stop on one call, or by existence of a β-normal form for i itself. The theorems [original](../supplements/identity-head/IHeadOriginal.lean) and [product](../supplements/identity-head/IHeadLower.lean) treat the classes separately. [stops, normal and closedFailure](../supplements/identity-head/IHeadFinal.lean) permit their union in the empty context. EP supplies I in both classes.

## Why the product test works

Add fresh X:e and y:X to the context of i. The [generic call](../supplements/identity-head/IHeadGeneric.lean) i X y has ordinary assignment X. The call on arbitrary raw inputs U,a is its substitution instance. Suppose that instance reaches a product. Weak-head standardization and [reflection through substitution](../formal/FrontierResearch/PredicateHeadSplit.lean) give two possibilities.

1. The generic call itself reaches a product at the head. Ordinary subject reduction preserves its assignment X. Product generation would make this variable convertible to a sort, which is impossible.
2. Weak-head reduction reaches a variable supplied by the substitution, with a list of arguments. Older variables are unchanged, leaving only X and y. Neither can have an argument because neither e nor X is convertible to a product. X alone has assignment e and cannot have assignment X. Hence the head is y with no arguments.

Substitution in this last reduction gives i U a ↠ a for **every** raw U,a. We can also [recover the literal function](../supplements/identity-head/IHeadExact.lean). A weakened function applied to the fresh variable must expose a lambda if its result ceases to be an application. Pull the reduction back through weakening. Contracting on the fresh variable cancels the shift. Apply this argument twice to obtain i ↠ λX:A.λy:B.y. Ordinary generation, product injectivity and confluence give A ↠ e and B ↠ X. Thus i ↠ I, without eta or any typing of U and a. Conversely reduction to I gives the first calculation.

## Why lower membership matters

Lower membership requires success on lists of upper arguments in future contexts. Success at e means that every reduct of the resulting call has a further R typing at e. A literal sort has no proper reduct. The two definitions of future contexts and upper membership differ.

For the world version use the upper list K,k,I for each closed upper k:K. Move the list to the world of i. Projection makes every reduct of k I a request on i K k I. Its answer at e can be [strengthened back to the empty context](../supplements/identity-head/IHeadLower.lean) since the subject is a reduct of a closed ordinary term. This proves the hypothesis of the [closed criterion](../supplements/closed-world/WorldCriterion.lean).

For C033 suppose EP fails. [C109](../research/claims/C109.md) supplies a context Δ and an upper F:T → e and d:T with a later request on F d that can never regain e. Safety of T makes T → e upper at e. Put Δ first in declaration order, then the declarations of i. [The two embeddings and removal of the newer block](../supplements/identity-head/IHeadLift.lean) allow the list T → e,F,d to test i in this common context. Projection gives success on F d in Δ, a contradiction. This argument needs only R validity of the two starting contexts.

Conversely under EP take i = I. The original tests succeed by ordinary subject reduction and EP. In worlds the upper and lower classes coincide under EP and I is upper. The concrete pair e,H works for both.

## What failure would force

A stop means that β contraction at the root or along the function side of applications cannot proceed. It includes blocked raw applications. A term settles if some finite compatible reduction reaches a stop. [Standardization for stops](../supplements/identity-head/IHeadStop.lean) transports a trace through parallel reduction. The application case tracks whether the stopped function is a lambda. Consequently a settling term has a weak-head path to a stop. Settling passes to application prefixes and reflects through arbitrary substitution. A demand for a variable in the unsubstituted term already gives a stop there.

If any i U a followed by any finite extra list settles, so does the generic call. Its assignment X excludes a lambda, sort or product. [Generation along the function side](../supplements/identity-head/IHeadCases.lean) gives a variable with arguments. A fresh head again gives y alone. The only other possibility is one fixed **older** context variable. In that case for every pair of raw inputs the head is the same variable and its argument list is obtained by substituting into one fixed list. This second possibility requires a nonempty context.

Suppose EP fails. Projection is impossible for either kind of lower i. Thus an open i either has that fixed older head or has an infinite weak-head path from every reduct of every call on two raw inputs and any finite suffix. For a closed i only the latter possibility remains. No such call can settle. [The infinite path](../supplements/identity-head/IHeadDiverge.lean) uses choice of a next weak-head step on terms with no settling reduct. Also i has no β-normal form. Otherwise applying its normal form to variables twice preserves existence of a normal form, giving a settling call.

This does not produce a closed lower term under failure, assert strong normalization under EP, or infer EP from an ordinary i:H alone. The latter would hold trivially for I. The universal equivalence uses Ω⁺ at each fixed universe level. The separate ★ theorem concerns only that specification.

**Next question.** Can one construct a closed lower function with a single stopping call without assuming EP? A divergent example alone cannot decide the existential test.
