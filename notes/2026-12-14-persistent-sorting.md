# One closed contraction can carry a permanent loss of all types

14 December 2026 · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124) · [Lean proof](../supplements/persistent-sorting/PersistentSorting.lean) · [Review and replay](../reviews/persistent-sorting.md)

**Historical EP remains open.** For the [approved problem](../research/problem.md), universal failure is equivalent to the first case of [C085](../research/claims/C085.md) alone in the fixed Q of [C064](../research/claims/C064.md). In Q it suffices to test a single root contraction of the form below. Both terms are closed. Every reduct of either has a further weak-head step. If the contractum loses its sort, **no reduct of it has any R type**. One fixed way to inhabit it works in every R-valid context.

The first case alone also suffices in Ω⁺, using a different construction. Separately, failure in ★ is equivalent to that case in ★. There is no assertion that ★ suffices for universal EP or that the first case captures failure in each original system.

## The test in Q

Use D for ordinary typing, R for typing with only reductions of assigned types, ↠ for zero or more compatible beta steps and ≡ for conversion. Use → between types for a product with unused variable. Q extends the P of [C062](../research/claims/C062.md) by (a,a,a). In Q, a:a and b:b. We use (a,b,a) and (b,b,b). The latter is the only product rule with first input b.

Take closed X,Y of R sorts a,b respectively with X ≡ Y. Let d be the closed term of R type ΠZ:a.Z constructed below. Put

    K      = ΠZ:a.Z → a
    h      = d K
    T      = X → b → Y
    W      = (λg:(X → Y). h T (λx:X.λj:b.g x)) (λy:X.y)
    C      = h T (λx:X.λj:b.(λy:X.y) x)

W contracts to C at the root. W has R sort a. For each such input the following three facts are equivalent.

1. Some reduct of X has R sort b.
2. C itself has R sort a.
3. Some reduct of C has some R type.

All these judgments use Q and the empty context. Moreover d W has R type W, hence also C by reduction of the assignment.

**Universal criterion.** Restrict X,Y to the incomparable squares of [C065](../research/claims/C065.md). In the smaller P, take X = Πz:A.B and Y = Πz:A.B′ of R sorts a,b. Each body takes one compatible step to the same term. Require neither X ↠ Y nor Y ↠ X. Historical EP fails in some system if and only if there is such a square for which 3 fails. [Definitions and proofs](../supplements/persistent-sorting/PersistentSorting.lean#L278-L410)

## The fixed head

At any sort s with s:s and (s,s,s), there is a closed R term dₛ : ΠZ:s.Z. In the notation of the [loop in C018](../research/claims/C018.md), set

    Δ_Z   = λx:U. E x → Z
    run_Z(c,y) = c Δ_Z y (S c)
    h_Z   = λx:U. λy:σ x Δ_Z. λc:E x. run_Z(c,y)
    dₛ    = λZ:s. run_Z(c₀,h_Z)

The [certificate](../supplements/persistent-sorting/PersistentSorting.lean#L16-L38) applies the proved soundness of the R checker at fuel 32 to this one term in ★. Changing its only sort to s transports the derivation. No negative result relies on fuel.

For **any** closed R term dₛ at this type and any closed product L of R sort s, every reduct of dₛ L has a weak-head step. Such steps contract a beta redex on the left spine, without entering binders or arguments.

* In z:s the application dₛ z has type z. It cannot reduce to a lambda. Ordinary subject reduction would then give a lambda a type convertible to the variable z, which cannot reduce to a product.
* Replacing z by L cannot create a lambda head. The [reflection lemma](../formal/FrontierResearch/NeutralImage.lean) applies because neither a product nor a variable can reach a lambda. It handles reductions inside substituted copies as well.
* Every reduct of dₛ L still has ordinary type L. By ordinary generation and induction on syntax, a closed term of product type is a lambda or takes a weak-head step. Only the second possibility remains.

This property passes to applications with further arguments. It also passes backwards across one weak-head step by [projection](../formal/FrontierResearch/WeakHead.lean). In particular neither W nor C has a normal form. Furthermore a reduct of an application with such a head can only reduce its two parts. Inverting any R typing therefore gives an R typing of a reduct of its argument. [Head proof](../supplements/persistent-sorting/PersistentSorting.lean#L43-L131) · [Argument retention](../supplements/persistent-sorting/PersistentSorting.lean#L158-L164)

## Proof of the test

The type K has R sort a. Hence h has type K and h T has type T → a. Inside W the argument of h T has type T under g:X → Y. The enclosing lambda has type (X → Y) → a. The identity has type X → X. Join X and Y and reduce the two assigned types to match at the join. The join itself needs no sorting.

Given X ↠ Z with Z:b in R, reduce the type of (λy:X.y) x from X to Z under the two binders. The last argument of C then has type X → b → Z. Join Y with Z, reducing only the assignments of h T and its argument. This proves 1 implies 2. Zero steps give 3.

For 3 implies 1, retention gives an R typing of a reduct of λx:X.λj:b.(λy:X.y) x. The [extraction in C064](../formal/FrontierResearch/ClosedIdentityResidual.lean) covers both the surviving and the contracted identity, with independent reductions of its two annotations. The rule at j forces sort b on an assignment below a copy of X. Strengthening gives the required reduct in the empty context.

If 3 fails, C still has D sort a by subject reduction from W. EP at an irreducible sort would give the exact R sorting, a contradiction. Conversely, if 1 always holds on the restricted squares, extend to all squares. For X ↠ Y take Y. For Y ↠ X, ordinary subject reduction supplies X:b and [same-subject retyping](../formal/FrontierResearch/SameSubjectTest.lean) uses X:a in R to give X:b in R. This proves the [restricted criterion of C064](../formal/FrontierResearch/ClosedIdentityTest.lean), hence universal EP. Its transfer across universes is reused here.

## From a closed failure to C085

A [Loss](../supplements/persistent-sorting/PersistentSorting.lean#L150-L207) records an R-sorted W, W ↠ C, the typing dₛ W : W, divergence on both sides and absence of any R-typable reduct of C. It implies C085's Gone at every strict lower bound on context length. In any R-valid context, weaken the two closed typings and reduce W to C in the assignment. If a reduct gained a typing, remove the declarations one by one by strengthening recovery. Only C needs to be closed, which follows from its ordinary typing in the empty context. To meet any length bound, repeatedly extend by W. Conversely Gone contradicts EP by C085.

In Ω⁺ or ★, take the fixed closed call M of [C092](../research/claims/C092.md) at the distinguished sort e. If the corresponding EP assertion fails, some M ↠ V has no further R-sorted reduct. Every reduct of V has ordinary sort e, so [ProductHead.someSort](../formal/FrontierResearch/ProductHead.lean) excludes even an arbitrary R typing there. Put f = dₑ (e → e). Then f M and f V give a Loss by retention. This argument uses a finite reduction, with no single-step bound for these two systems. [Formal equivalences](../supplements/persistent-sorting/PersistentSorting.lean#L209-L268)

## Controls and limits

* [Positive](../supplements/persistent-sorting/PersistentSorting.lean#L414-L426). The C065 square has incomparable X,Y and even D fails to give X sort b at its written syntax. Both W and C keep taking head steps. A reduct of X does supply b, and C has R sort a.
* [Negative](../supplements/persistent-sorting/PersistentSorting.lean#L430-L440). X = a and Y = b give a divergent C with no R-typable reduct. Application and identity inversion would force a ≡ b from any R assignment to W. Thus this example fails the input test.
* The fixed head adds divergence independently of the obstruction. The original failed judgment need not diverge. An infinite path of requests as in [C081](../research/claims/C081.md) does not exclude other finite proofs. In particular the [indexed stages](../formal/FrontierResearch/PairWitness/Stages.lean) of the earlier loop already have R sortings. This alone does not settle arbitrary reductions from those stages.

**Next question.** For a legal square, can the typing of Y and the one-step join force a b-sorted reduct of X? Confluence gives an ordinary sorting at the join. The argument here supplies no such R sorting without one of the three equivalent conditions.

## The C018 loop recovers every ordinary sort

**Separate positive theorem.** Consider any PTS with e:e and (e,e,e), any R-valid Γ, and a term M convertible to a stage of the [C018](../research/claims/C018.md) loop with ★ replaced by e. For **any** ordinary sorting Γ ⊢D M:q and **any** M ↠ V there is a further V ↠ Z with Γ ⊢R Z:q. The requested q can differ from e. [Lean statement](../supplements/persistent-sorting/LoopSorts.lean#L111-L130)

Thus no type convertible to such a stage can witness Gone or Conflict in C085. In Gone use ordinary subject reduction from the given precursor. In Conflict the missing ordinary sort is given directly. This excludes an entire conversion class for each stage, even when the specification is not functional. It does not require a normal form of the stage. In fact [every reduct can grow more product nodes](../formal/FrontierResearch/PairWitness/Stream.lean).

### Why the indexed paths alone were insufficient

Write Wᵢ = cᵢ Δ hᵢ cᵢ₊₁ with cᵢ₊₁ = S cᵢ and hᵢ₊₁ = hᵢ⁺ as in C018. A stage reduces to

    frame(Wᵢ₊₁) = Πk:((Wᵢ₊₁ → Wᵢ₊₁) → ★). k (λz:Wᵢ₊₁.z).

Each Wᵢ has its own R sorting. Opening a finite number of these frames does not by itself address a request that has already reduced a different redex deep in an annotation. Arguing from cofinality of Wᵢ₊₁ back to Wᵢ gives no base case.

Instead, normalize the **four operands separately**, before applying them. Denote the resulting call by Nᵢ. It is generally reducible. Write Dₖ for k complete parallel developments, distinct from the typing judgment D. The proof establishes

    Wᵢ ↠ Nᵢ                ∅ ⊢R Nᵢ : ★
    D₁ Nᵢ ↠ frame(Nᵢ₊₁)
    Dₖ Nᵢ ↠ frameᵏ(Nᵢ₊ₖ).

The induction is on k. At k = 0 use the R typing of the chosen call. One development commutes with frame, including the weakened copies. By monotonicity it also preserves finite reduction paths. This proves the last line, and forming a frame preserves R sorting. Formally the choices of Nᵢ are existential and [the induction records the resulting layers](../supplements/persistent-sorting/LoopCofinal.lean#L627-L677).

Given Wᵢ ↠ V, join V and Nᵢ at J. Count the finite path Nᵢ ↠ J as k parallel rounds. The [triangle bound](../formal/FrontierResearch/Delay.lean#L7-L19) gives J ↠ Dₖ Nᵢ. Continue to the sorted layers. No restriction was placed on the initial path to V.

### Normalizing the operands

Use the abbreviations P X = X → ★, σ, τ, d, U and Ω from [C018](../research/claims/C018.md). In this section d is the shift x ↦ τ (σ x), separate from the closed inhabitant above. Write qᵢ(p) for i precompositions of p with d. Then

    σ (dⁱ x) p ↠ σ x qᵢ(p)          qᵢ(p) x ↠ p (dⁱ x).

For variables z:U, X:★, f:P(P X) → X, define

    L₀(z,X,f)     = z X f
    Lᵢ₊₁(z,X,f)  = λp:P X. σ z (λu:U. p (f (Lᵢ(u,X,f)))).

These are normal with R type P(P X). By induction (dⁱ z) X f reduces to Lᵢ. At a successor, open τ, use the first equation to move the i shifts into the consumer and use the second under its lambda. The recursive occurrence has fresh u in place of z. Consequently d⁰ z stays z, while dⁱ⁺¹ z reduces to λX:★.λf:P(P X) → X.Lᵢ₊₁(z,X,f), with R type U. [Shift and spine proofs](../supplements/persistent-sorting/LoopCofinal.lean#L15-L229)

For p:P U, the i-fold precomposition is p at zero and otherwise normalizes to λz:U.p (dⁱ z) with the shift normalized as above. The corresponding annotations, before normalizing the displayed subexpressions, are

    Aᵢ(p) = Πx:U. σ x qᵢ(p) → p (dⁱ x)
    Eᵢ(x) = Πp:P U. σ x qᵢ(p) → p (dⁱ⁺¹ x)
    Bᵢ(x) = σ x (λz:U. Eᵢ(z) → ★).

The [annotation lemmas](../supplements/persistent-sorting/LoopCofinal.lean#L230-L289) give normal reducts with their exact R sortings. The normalized cᵢ and hᵢ have the following forms. Stars on expressions below mean their indicated normal reducts.

    cᵢ* = λp:P U. λh:Aᵢ(p)*. h Ω* (λu:U. h (d u)*)
    hᵢ* = λx:U. λy:Bᵢ(x)*. λc:Eᵢ(x)*. frame(c Δ* y (λp:P U. c q₁(p)*)).

There are two separate checks. The [raw paths](../supplements/persistent-sorting/LoopCofinal.lean#L454-L545) follow the definitions of S and precomposition. [Typing](../supplements/persistent-sorting/LoopCofinal.lean#L313-L452) uses exact substitution at U or P U for the inner lambdas. For the last application in cᵢ*, the remaining arrow is nondependent. Join the two domains using ordinary typing and one-sort uniqueness. Its result still has the sorting obtained by exact substitution at Ω*. In hᵢ* reconstruct the application from its R-typable parts by the [one-sort combination lemma](../formal/FrontierResearch/PairWitness/Stages.lean#L25-L40). The same reasoning types the whole Nᵢ. This does not infer R solely from ordinary normality.

There is now only one redex in Nᵢ, the application cᵢ* Δ*. Its development and the next head steps expose a frame. The new operands include precomposition of the normalized handler and S applied to the normalized next c. Each is convertible to its required normal operand. Confluence gives the paths to those normal forms. This also identifies the separately normalized copies of cᵢ₊₁. [One development](../supplements/persistent-sorting/LoopCofinal.lean#L545-L637)

### Recovering q, including q different from e

Replace ★ by e in the R proof of the final layers and weaken to Γ. This supplies sort e. The image of a development is the development of the image. Hence the same join and round argument works from V whenever M is convertible to the indicated image. Ordinary subject reduction from M supplies q at the resulting layers.

At these particular layers we can recover q in R. Trace the written syntax of an application through its function, and of a lambda through its body. If this path ends at a variable then **all ordinary types of that subject are convertible**, by lookup uniqueness, product injectivity and substitution. No property of other terms in the system is used. The path for Nᵢ ends at h inside cᵢ*. The application inside every frame ends at k. At products, apply the result recursively on the two formation premises, with the same written binder. At a sort, use its ordinary axiom. This proves [exact retyping of the layers](../supplements/persistent-sorting/LoopSorts.lean#L13-L90).

This argument gives a further R sorting, with no promise that V itself is R-typable. The open issue is how to cover other applications where a component cannot be normalized separately or a new call requires a changed dependent domain.
