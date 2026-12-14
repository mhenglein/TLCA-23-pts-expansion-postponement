# One free variable suffices for the fixed judgment

14 December 2026 · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124) · [Replay and review](../reviews/short-context.md)

Take a context with just g:W. Can we always pass from

    g:W ⊢D λd:e.g e : T       to       g:W ⊢R λd:e.g e : some type?

**[This question alone is equivalent to historical expansion postponement](../supplements/persistent-sorting/ShortContext.lean#L446-L476).** Use Ω and e = none for EP in all specifications, or ★ and e = ★ for EP in ★. W and T are arbitrary. No separate assumption about R validity is needed here. D permits conversion to a sorted type. R permits only reduction of the assigned type. [The original problem](../research/problem.md) remains open.

In each of the two settings the following tests are also equivalent to the corresponding EP.

1. [One declaration](../supplements/persistent-sorting/ShortContext.lean#L288-L304). If W has R sort e in the empty context and g e has an R type under g:W, must λd:e.g e have any R type there?
2. [Three declarations](../supplements/persistent-sorting/ShortContext.lean#L306-L349). In exactly g:W, k:K, h:H, if h e has R type k (λd:e.g e), must that assigned type itself have any R type? The equivalence also holds if we require the displayed assignment to be unique. These expressions have 3 and 7 nodes. The context cannot be shorter for this particular judgment because its assigned type uses the third variable.
3. [One declaration and a fixed normal pair](../supplements/persistent-sorting/ShortContextPack.lean#L202-L247). Let L, M, N be the three selectors λx:e.λy:e.λz:e.x, λx:e.λy:e.λz:e.y and λx:e.λy:e.λz:e.z. In exactly p:G ask the same question for

       (p N) (p L) (p M)  :  (p M) (λd:e.(p L) e).

   Only G varies. Both expressions are normal. They have 29 and 23 nodes with all annotations. The [lower bound in ★](../supplements/persistent-sorting/ShortContextPack.lean#L266-L303) is one declaration for **any** normal subject with a unique assignment lacking every R type, if such a failure exists. There is no claim of minimal expression size here.
4. [Two closed tests](../supplements/persistent-sorting/ShortContext.lean#L351-L444). It suffices to test a projection call, or to ask about a common reduct of two closed terms which each contract to the same expression in one step. The exact inputs are given below.

None of these bounds restricts the size of a declaration. A prefix can be removed even when its entries have no normal forms.

## How to remove a declaration

A failed [C068](../research/claims/C068.md) test supplies the following data in a prefix Γ. Use a → b for an independent product in formulas and ↠ for reduction.

    Γ ⊢R W:e       Γ ⊢R I:e       I contracts once to J
    W ↠ (e → J)
    Γ,g:W has no R typing of λd:e.g e.

The last line is essential. A disagreement between two ways of writing the type is insufficient. Call these data a failure. Suppose Γ ends in y:A. All terms below are now written over the shorter prefix, with y explicitly bound. Put

    V = e → I                   K = V → e
    X = Πy:A. W → V             q = λy:A.λg:W.g
    B(h) = Πy:A.Πg:W.Πk:K. k (λd:e. (h y g) e)
    W′ = (λh:X. e → B(h)) q     I′ = (λh:X. B(h)) q     J′ = B(q).

Here W, I and hence V, K can depend on y. The annotation X and the introduction type Πy:A.W → W of q both reduce to Πy:A.W → (e → J). Under h:X the term h y g has type V, so the checker k accepts the lambda. This gives [R sort e for both W′ and I′](../supplements/persistent-sorting/ShortContext.lean#L245-L259). One root step exposes e → J′ and J′, respectively.

Suppose a reduct of J′ has any R type. [Open the products](../supplements/persistent-sorting/ShortContext.lean#L128-L149) at their original domains. The new variables can take the reduced domains by R reduction. Invert the call of k and remove k. This leaves a typing of a reduct of λd:e.(q y g) e. The projection q y g can be before the first head step, between the two steps, or reduced to g. Annotations may also have reduced. [In each case](../supplements/persistent-sorting/ShortContext.lean#L45-L124) every R assignment of the projection is a reduct of g's declaration. No reduct of q y g is a lambda. Replace the projection by g, keeping the actual assigned type for the call. To rebuild the lambda instantiate at e and weaken again. This preserves the product rule from the given typing, including its codomain sort. It contradicts the original failure.

Now a typing of the five-node lambda for W′ would give a typed reduct of J′ by [extraction](../formal/FrontierResearch/SortArgumentProduct.lean#L27-L47). Hence we have a failure in the shorter prefix. [Repeat](../supplements/persistent-sorting/ShortContext.lean#L263-L281) to the empty prefix. The projection argument replaces two variables at a time inside B, but the prefix loses exactly one entry per round.

The first test now follows by applying g at e. For the version with D, ordinary reduction of the declaration gives a sorted product. In both specifications the codomain has sort e, which gives an ordinary lambda typing. For the three-variable test add k and h to the closed instance using the [fixed regularity construction](2026-12-14-fixed-regularity.md). The reverse implications use EP, with ordinary regularity for the type of an application.

## The two closed tests

Use the X, q, B, W′, I′, J′ formulas above with no earlier variables. Quantify over the three pieces of syntax A, W, I, with the indicated binding scopes. There is no premise of failure.

* If I′ has R sort e, does J′ have a reduct with any R type?
* If W′ and e → I′ both have R sort e, do they have a common reduct with any R type?

For necessity, ordinary reduction and EP give the exact sort after a root step, or at the common expression e → J′. For sufficiency, first make a closed failure. Add two declarations by the [previous construction](../supplements/persistent-sorting/FixedRegularity.lean#L180-L210) and remove one. This ensures there is a last y:A to remove even if the initial prefix was empty.

The last removal produces I′ and W′ with R sort e, but no reduct of J′ has any R type. Every common reduct is a product because e → I′ is already one. Every product reduct of W′ lies below e → J′ by [head factorization](../formal/FrontierResearch/TwinStream.lean#L40-L49). Its R typing would give a typed reduct of J′ by codomain inversion and strengthening. Thus **no product reduct of W′ could have any R type**, even one outside the proposed common reducts. The two one-step arms do not imply normality of their endpoint.

## Why one variable can play all three roles

Start with the closed W′ and I′ just constructed. For brevity call them W and I, and write J for J′. Take

    V = e → I                  K = V → e
    F = Πz:V.Πk:K. k (λd:e.z e)
    G = Πs:(e → e → e → e). s W K F .

[Each component has R sort e](../supplements/persistent-sorting/ShortContextPack.lean#L125-L141). The three selectors let p L, p M, p N take W, K, F respectively. Join V and W at e → J to apply the third to the first. Then apply to the second. The result is exactly the fixed assigned type in test 3.

To see [uniqueness](../supplements/persistent-sorting/ShortContextPack.lean#L160-L184), any function typing used at the first application must reach a product from N W K F. Every such product lies below F. This bounds the next application too. Its result can only reduce from the displayed normal assignment. Conversely an R typing of that assignment types the lambda argument to p M. It supplies a sorted assignment for (p L) e. The same argument with L now forces this assignment to reduce from the weakened J. [Dropping p](../supplements/persistent-sorting/ShortContextPack.lean#L186-L200) gives the excluded typed reduct of J.

Consequently test 3 can even require G of this form, W and I sorted at e and a unique assignment. In the other direction the type of any R application has an ordinary sort, so EP restores that sort. The [positive control](../supplements/persistent-sorting/ShortContextPack.lean#L249-L264) uses W = e → e and I = e. A typed closed normal application would require a closed normal function of product type which is not a lambda. Induction excludes this. In ★ every other typable subject has a sorted assignment by inversion, giving the one-declaration bound in the unique case.

**What remains.** Can a closed R-sorted projection call I′ lose every R typing of every reduct of B(q)? The proof moves the complexity of the older context into closed annotations. It gives neither a bound on the search nor a proof of preservation.
