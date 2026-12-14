# Testing permanent loss on finite open unfoldings

14 December 2026 · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124) · [Replay and review](../reviews/finite-unfolding.md)

Take a recursive function that returns a product. Its body passes the next function to a variable and calls a second copy.

    T = ★ → ★                       K = T → T
    L(g) = λx:★. Πk:K. k g (g x)
    Wᵢ ↠ L(Wᵢ₊₁).

In ★, [the functions below](../supplements/persistent-sorting/UnfoldStream.lean) have R type T. **Neither Wᵢ nor Wᵢ ★ has a normal form.** Yet in every cofinally sorted open term m under g:T one can replace g by Wᵢ and retain cofinal sorting. This covers arbitrary calls, use as an argument, copies and occurrences under binders. It includes m = g ★.

The proof replaces deeper recursion by fresh variables. This gives a necessary condition for permanent loss in any pure type system, and a substitution theorem when the parameter types are simple. [Historical EP](../research/problem.md) remains open.

## What must happen in every finite test?

Use R for typing with reduction of assigned types only and D for ordinary typing. Write ↠ for zero or more compatible beta steps, including in annotations, and d for complete parallel development of the redexes present initially. Write m[σ] for simultaneous capture-free substitution. A term is cofinally sorted if every reduct has a further reduct with some R sort. It is lost if no reduct, including itself, has any R sort.

Take arbitrary sequences of supplies xᵢ and open substitutions cᵢ. The two requirements for each i and each index j are

    d(xᵢ j) ↠ (cᵢ j)[xᵢ₊₁]
    xᵢ j syntactically a lambda  ⇒  cᵢ j syntactically a lambda.

The second condition concerns the initial syntax. A non-lambda may reduce to a lambda later. Let F₀ = m and Fₙ₊₁ = Fₙ[cₙ]. The last inputs remain free in Fₙ.

**[Factorization](../supplements/persistent-sorting/Unfold.lean#L120-L154).** Suppose m[x₀] reaches v in k parallel rounds. At every n ≥ k,

    v ↠ (dᵏ Fₙ)[xₙ].

The exponent is k even when n is much larger. Zero rounds and zero depth are allowed. This calculation uses no typing.

**[Test for a counterexample](../supplements/persistent-sorting/Unfold.lean#L193-L242).** If m[x₀] is not cofinally sorted in Δ, there is one k such that for every n ≥ k and every context Γ from which xₙ is an exact R substitution into Δ, dᵏ Fₙ is lost in Γ. Indeed, take k from a path to a lost v. Any sorted continuation of dᵏ Fₙ would give a sorted continuation of v by factorization and exact R substitution. For a specific lost sort q the same reasoning excludes q at every depth from the given path length onward. There is no converse assertion that loss in an open term persists under substitution.

Suppose additionally that m has R sort q in Γ₀, cᵢ is an exact R substitution from Γᵢ to Γᵢ₊₁, and xᵢ is exact from Γᵢ to Δ for every i. Then k is positive, and for every n ≥ k

    Γₙ ⊢R Fₙ : q             Γₙ ⊢D dᵏ Fₙ : q             dᵏ Fₙ is lost in Γₙ.

The first judgment iterates substitution. Ordinary subject reduction gives the second. For a positive result [one sorted continuation](../supplements/persistent-sorting/Unfold.lean#L156-L191) of dᵏ Fₙ for some n ≥ k at each k suffices, with a typed final supply at that n. The open assignments can also be tracked up to conversion for types other than literal sorts.

### Why the reductions go this way

For one layer σ, θ, τ in place of xᵢ, cᵢ, xᵢ₊₁ the key [structural induction](../supplements/persistent-sorting/Unfold.lean#L39-L115) proves

    d(m[σ]) ↠ (d(m[θ]))[τ].

Lifting under a binder preserves both conditions. At an application, if the left function was a lambda the open one is too. Invert the reduction of the developed lambda and substitute the two paths for the body and argument. If only the open function is a lambda, reduce both children then take the extra beta step. Otherwise reducing both children suffices.

For any θ, (dᵏ m)[θ] ↠ dᵏ(m[θ]) follows by induction using [development under substitution](../formal/FrontierResearch/Development.lean) and monotonicity. Apply the one-layer result to dᵏ Fₖ and use this last path to pass from k to k+1. This gives the factorization at n = k by [the complete development bound](../formal/FrontierResearch/Delay.lean). For each extra depth first open the remaining supply, then move its open substitution inside the k developments.

[Two typed controls](../supplements/persistent-sorting/Unfold.lean#L307-L340) show why weaker hypotheses do not prove this factorization. In ★ let I = λz:★.z. Hiding the visible I in x ★ behind the open x leaves I ★ on the right after the left has become ★. Alternatively keep the non-lambda I ★ unchanged as the supply for x with open substitution x. The ordinary unfolding path exists by reflexivity, but d(I ★) cannot return to I ★. These controls refute the proposed reduction directions only.

## A sufficient condition for arbitrary open uses

Use [C090](../research/claims/C090.md)'s simple types, given by normal nonproducts and independent arrows between simple types. In a fixed context Γ take one parameter at a time, with types Aᵢ. The order and arity may vary without a uniform bound. Require each Aᵢ to be simple and R-sorted in Γ. Let bᵢ be open in Γ,g:Aᵢ₊₁. Require

* bᵢ reduces to a normal u with Γ,g:Aᵢ₊₁ ⊢R u : Aᵢ, weakening Aᵢ under g.
* d(rᵢ) ↠ bᵢ[rᵢ₊₁/g], with the same visible-lambda condition as above.
* For unboundedly many n, rₙ has a reduct with R type Aₙ in Γ.

Then [substituting r₀](../supplements/persistent-sorting/UnfoldSimple.lean#L82-L143) in any cofinally sorted m under Γ,g:A₀ retains cofinal sorting in Γ. One can restrict the allowed sorts to any subset, including a single prescribed q, in both premise and conclusion. Neither m nor any rᵢ needs to normalize.

For one step, [weaken](../supplements/persistent-sorting/UnfoldSimple.lean#L31-L80) by the next parameter below the old one. This preserves the allowed sort condition since complete development commutes with renaming. Substitute the normal u for the old parameter. To see why this works, first choose a reduct W of the open term with an allowed R sort. Use C090's [cover](../formal/FrontierResearch/SupplyReturnCofinal.lean) on the ordinary typing of W. An arbitrary reduction from W[u] can be continued to the ranked translation of an open reduct. Choose a further open reduct with an allowed R sort and apply C090's translation of that R derivation. Translation fixes literal sorts. Confluence carries the result back through bᵢ ↠ u. The proof needs no product rule over the open term. Iterate along Fₙ. At a sufficiently large n use factorization, reduce the remaining rₙ to its typed version and apply exact substitution.

## A function that repeats both uses

Use the definitions U, σ, diag, plus, step and Cᵢ of [C018](../formal/FrontierResearch/Loop.lean), with ★:★ and the unique product rule. In place of the earlier result type ★ take T above. Define

    Δ₀      = λx:U. diag x → T
    call(c,h) = c Δ₀ h (step c)
    H₀      = λx:U.λy:σ x Δ₀.λc:diag x. L(call(c,y))
    Hᵢ₊₁    = plus Hᵢ
    Wᵢ      = call(Cᵢ,Hᵢ).

1. [Initial typing](../supplements/persistent-sorting/UnfoldStream.lean#L34-L151). The certificate for W₀ gives the seed. From an ordinary typing of L(g), invert the first argument to k and replace k by the identity at T and x by ★ to get g:T. Ordinary reduction along Wᵢ ↠ L(Wᵢ₊₁) now gives every ordinary typing. Recover R typings of the three operands from the seed and precomposition, combine by joining assigned domains in ★, then reduce the resulting assignment to the normal T by ordinary uniqueness.
2. [A full development](../supplements/persistent-sorting/UnfoldStream.lean#L292-L374). The displayed raw unfolding alone would be insufficient. Choose separate normal R-typable reducts of the four pieces Cᵢ, Δ₀, Hᵢ and Cᵢ₊₁, and call their application vᵢ. Its R type is T by the same joining argument and ordinary reduction. It is syntactically an application. One development, the handler contractions and the paths for plus and step give d(vᵢ) ↠ L(vᵢ₊₁). The shared middle operand agrees by uniqueness of normal forms. Thus the sufficient condition applies with rᵢ = vᵢ and bᵢ = L(g), which is normal and R-typed. Return from vᵢ to Wᵢ by confluence.
3. [A second check](../supplements/persistent-sorting/UnfoldStream.lean#L377-L483). Each finite expression Lⁿ(g) reduces to a normal R-typed function at T. If the previous normal function is a lambda, its annotation is ★ and it is applied to a variable. The substitution preserves normality. The neutral case gives a normal application directly. This argument also works at the final input ★. Factorization gives cofinal sorting of Wᵢ ★ and recovery of T below any reduct of Wᵢ independently of the simple type theorem.
4. [No normal form](../supplements/persistent-sorting/UnfoldStream.lean#L485-L533). A normal form of Wᵢ ★ must be reachable from Πk:K. k Wᵢ₊₁ (Wᵢ₊₁ ★). The variable head k cannot contract. Hence the proposed normal form contains a strictly smaller normal form of Wᵢ₊₁ ★. Induction on size excludes this at every i. A normal form of Wᵢ would have R type T by recovery. Its application to ★ would have a normal reduct by the preceding argument, a contradiction.

**Limit and next question.** In [C092](../research/claims/C092.md) the identity has type ΠX:e.X → X. The result depends on the input X, so the simple type theorem does not apply. The general factorization still works with suitable supplies, but it does not give an R sorting of a developed finite expression by itself. Can one obtain such sortings for dependent parameters without normalizing the arguments?
