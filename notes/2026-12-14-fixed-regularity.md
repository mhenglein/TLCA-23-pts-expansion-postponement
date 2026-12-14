# Does the type of one fixed call have a type?

14 December 2026 · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124) · [Fixed judgments](../supplements/persistent-sorting/FixedRegularityFixed.lean) · [Checks](../reviews/fixed-regularity.md)

Write the last variables of a context in declaration order as g, k, h. Consider the following question, with no shape requirement on their declarations.

> If h e has R type k (λd:e. g e), does this seven-node type itself have any R type in that context?

**[Equivalence proved in Lean](../supplements/persistent-sorting/FixedRegularityFixed.lean#L17-L89).** In [Ω](../research/claims/C024.md) with its distinguished sort e this is equivalent to historical expansion postponement for **all** pure type systems. In ★ with e = ★ it is equivalent to EP in ★. Both answers remain open. R permits reduction of assigned types only, and D is ordinary typing as in [the problem](../research/problem.md).

Both terms are normal. Counting annotations, the call has three nodes and its assignment has seven. In ★ these sizes are [simultaneously minimal](../supplements/persistent-sorting/FixedRegularityFixed.lean#L201-L254) for a failure with a **unique** R assignment lacking any R type, if EP fails. This includes comparison with subjects other than applications. It places no bound on declaration size.

## How restricted can the question be?

Fix any lower bound on the length of the final part of the context. The same equivalences hold if the test is required **only** when

1. the displayed type is the only R assignment of h e, and
2. a suffix longer than the bound consists entirely of declarations with R sort e in their respective prefixes, each one beta contraction away from a normal form.

There is a stronger [failure statement](../supplements/persistent-sorting/FixedRegularityFixed.lean#L91-L172). For each natural n, failure is equivalent to a counterexample with 2n+1 such final declarations whose indicated normal forms all lack even a single R typing in their own prefixes. The construction alternates just two normal forms. In a prefix ending in g,k write U = k (λd:e. g e). The first form is e → U. The next form, under one further variable, is (e → U) → e, with U weakened past that variable. Repeat with the new pair. Earlier declarations are unrestricted. This gives arbitrarily long **finite** suffixes, with different contexts permitted at different lengths.

The [directed version](../supplements/persistent-sorting/FixedRegularity.lean#L297-L475) changes just **one** declaration by deleting an identity applied to a bound variable at precisely its domain. The unchanged subject is again seven nodes. Both declarations have R sort e and the same normal form after one complete parallel development. In a failure this common normal form has no R type. One cannot infer that the declaration or its immediate replacement is cofinally sorted.

## One step on a bound variable

All the following constructions work with e:e and (p,e,e) for every sort p. Arrows are independent products. Write →β for one compatible contraction, ↠ for zero or more, and idᵢ for λx:I.x. In Γ ending in g,k take

    a = g e                    U = k (λd:e. a)
    K(I) = (e → I) → e         L(x) = k (λd:e. x)

    Γ ⊢R I:e        Γ ⊢R k:K(I)        Γ ⊢R a:J        I →β J.

We use k and g at these positions even when weakening below additional binders. Define

    M = L(idᵢ a)
    V = (λx:I. e → L(idᵢ x)) a
    W = (λx:I. e → L(x)) a
    N = e → U.

The [four one-step paths](../supplements/persistent-sorting/FixedRegularity.lean#L21-L109) are

    V →β W →β N
    V →β (e → M) →β N.

The first path contracts idᵢ x inside the operator, then the root. The second contracts the root first. Both V and W develop to N in one full round. U and N are normal and W cannot reduce back to V. The arbitrary syntax of I disappears in that round.

**[Why three corners type](../supplements/persistent-sorting/FixedRegularity.lean#L111-L160).** Under x:I the variable has exactly the identity's required input type. Both versions of L have sort e there. For the two outer applications reduce the assigned domain I to J before using a. For M alone, reduce just the input of the identity's assignment I → I to J. This leaves the result I, so M has sort e and so does e → M. There is no sorting premise for J.

Now add k′:K(M) and compare the last declaration h:V with h:W, weakening past k′. Test the unchanged normal term

    B(h) = k′ (λd:e. h e).

At h:V reduce the assigned type to e → M. Thus h e:M and B(h):e by R. The product Πh:V.B(h) has R sort e. At h:W ordinary conversion of the variable still gives B(h):e in D. This is the only declaration changed.

**[Pointwise recovery](../supplements/persistent-sorting/FixedRegularity.lean#L333-L429).** Each of the following is equivalent to Γ ⊢R U:e.

* B(h) has some R type after the change.
* After also adding f:Πz:V.B(z), the sole R assignment B(h) of f h has some R type.
* N has some R type in Γ.
* Under h:W alone the sole R assignment U of h e has some R type. Here the checker k′ is omitted and U is weakened past h.

For the first implication, invert k′'s application and remove k′ by substituting the constant function returning e. The remaining lambda must have a sorted assignment for h e after removing d. As W has a root step to N, [C068](../research/claims/C068.md) puts every assignment of h e below the weakening of U. Normality forces equality. Drop h. Any R typing of U yields its exact sort e by ordinary reduction from M, correctness at a sort and retyping of a normal term. Conversely a sorting of U lets the checker reduce its domain to e → U and match the lambda. For f h use [principal assignment](../formal/FrontierResearch/PairWitness/Principal.lean) at the displayed product, V →β W and normality of B. Drop f by strengthening. For N simply open and close the unused product. The [last equivalence](../supplements/persistent-sorting/FixedRegularityFixed.lean#L27-L49) uses the same head calculation and strengthening.

## From a failure to the fixed test

[Start with the restricted C068 test](../research/claims/C068.md#the-two-restricted-tests). Failure yields a prefix Δ with R-sorted W₀ and I₀ at e, a step I₀ →β J₀ and W₀ ↠ e → J₀, such that λd:e. g e has no R type under g:W₀. The construction is in the original fixed system for the relevant equivalence. It does not require a failing test in every individual specification where EP fails.

1. [Add g then k](../supplements/persistent-sorting/FixedRegularity.lean#L162-L211) with declarations W₀ and K(I₀), weakening as needed. Now a:J₀, and U cannot have any R type. Application inversion and dropping k would give the excluded typing of the lambda.
2. Use W above as the declaration of a new h. Since W contracts at its root to e → U, the only R assignment of h e is U. If U had a type here it would already have one without h. This gives the three-node test. Conversely any R application assignment has a D sort. EP gives that R sort exactly.
3. [Repeat](../supplements/persistent-sorting/FixedRegularity.lean#L212-L295) with the new triple W,M,U in place of W₀,I₀,J₀. The new failed lambda follows by the same head calculation. W reduces to N in one step. The next checker K(M) reduces in one step to K(U). Typing either of these normal forms would type U by product inversion and strengthening. This proves the suffix statement by induction. The first two declarations added at the start need not meet this extra restriction.
4. [For the directed test](../supplements/persistent-sorting/FixedRegularityControl.lean#L149-L170), repeat at least once before making the change. The actual type J is then always the same normal U from two places earlier. The annotation I is the weakening of a previous M. The only assignment of a is J. In particular a cannot be assigned I. Neither a product nor a sort is reachable from I since its head is a variable. The simpler redex (λx:I.L(x)) a already has R sort e and contracts to the normal U. Its body and argument are normal. This also links the failure to [C079](../research/claims/C079.md).

For the [size bound](../supplements/persistent-sorting/FixedRegularityFixed.lean#L201-L254), a term smaller than three nodes is a sort or variable. In ★ each has a sorted R assignment if typable, hence its unique assignment must have a type. By ordinary regularity any assignment has a D sort in ★, including the sort itself. [C070](../research/claims/C070.md) then types every assignment of size below seven. The fixed test attains both bounds conditionally.

## Controls and limits

[Positive instances](../supplements/persistent-sorting/FixedRegularityControl.lean#L21-L147) start with W₀ = e → e, I₀ = (λx:e.x) e and J₀ = e. Iterate exactly the same construction. For arbitrarily long suffixes the argument still misses the required I and has only the indicated normal type J, but U and the changed B(h) have R sort e. Thus the mismatch and the repeated normal shapes are insufficient for failure.

This is a global reduction of the problem. It does not turn each individual [C094](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/dd7672af7a3df3c568c933c0789a0afea216863c/research/claims/C094.md) step into a sorted product case in its original context. It neither forces failure nor proves preservation at the start of the construction. The next question is whether the unbounded older prefix is needed for the fixed normal judgment.
