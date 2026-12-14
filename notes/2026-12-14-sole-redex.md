# Deleting a single identity tests expansion postponement

14 December 2026 · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124) · [Proof revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/a7f96882f20349cebe65fda2dac42905ac9ea651) · [Review and reproduction](../reviews/sole-redex.md)

**Historical EP is equivalent to the following test.** Use the fixed system Ω⁺ of [C089](../research/claims/C089.md) with its distinguished sort e for the universal problem. Separately, use ★ and its only sort for EP in ★.

Take one free variable p:G, where G has R sort e in the empty context. Take a term M of R sort e in this context. Its only redex is

    (λv:A.v) h  →  h

with h a variable and A normal. Deleting the identity gives a normal term N. Must N have **any** R type in the unchanged context?

The [test and both equivalences](../supplements/sole-redex/SoleRedexSorted.lean#L99-L178) use the [precise positions](../supplements/sole-redex/SoleRedexIdentity.lean#L12-L79) below. It suffices even to take the explicit family in this note. In that family h is bound, and A is exactly its declared type weakened to the occurrence. G may have redexes and may have no normal form. The one-redex and normality assertions concern the entire subject, including all of its annotations.

Here D permits ordinary conversion to a sorted type. R permits only reduction of the assigned type. We write ↠ for any finite sequence of compatible beta reductions, possibly empty. The [historical problem](../research/problem.md) requires EP uniformly over ordinary judgments. A literal sort cannot reduce. Thus EP would recover N at exactly e by ordinary subject reduction. The converse is the substantive implication.

## The single reduction

Write e → B for Πd:e.B with d unused. Put

    H = ΠX:e.X → X                         I = λX:e.λy:X.y
    D(x) = e → B(x)                        K(x) = D(x) → e
    X = Πx:H.Πh:D(x).Πk:K(x). k (λd:e. ((λv:D(x).v) h) e)
    Y = Πx:H.Πh:D(x).Πk:K(x). k (λd:e. h e).

Here B(x) is normal and has R sort e under x:H. The only redex in X is the indicated identity on h. Its annotation D(x) is normal even though D(I) can compute indefinitely. The use of k forces a lambda introduction. Such an introduction needs an actual sorted product.

First work with just g:W. The two probes are

    λu:X. u I g                  λu:Y. u I g.

[Both X and Y are closed and R-sorted](../supplements/sole-redex/SoleRedexIdentity.lean#L83-L131). Assume W has R sort e and is convertible to D(I). At X the body u I g can receive the specialized result. Indeed I fits H exactly. At g, join W and D(I) and reduce only the requested domain of the last application. The specialized result contains (λv:D(I).v) g. In that call reduce the identity's assigned domain to the join, retaining D(I) as its result. Consequently the call followed by e has assignment B(I), which has R sort e by exact substitution. The tag with k forms. The initial lambda has an R assignment T with R sort e under g:W.

At Y the identity has disappeared. Any typing of the lambda requires a sorted assignment of u I g. [Principality of the variable-headed application](../supplements/sole-redex/SoleRedex.lean#L23-L60) puts that assignment below the specialized result. Invert the product over k, invert k's application and remove unused binders. The normal argument cannot change. We recover an R typing of the fixed five-node term λd:e.g e in g:W.

## Why one free variable suffices even at a literal sort

A second use of the one-variable construction packs g and a checker into **one** declaration. T may depend on g. Define

    R₁ = λa:e.λb:e.λc:e.a                 R₂ = λa:e.λb:e.λc:e.b
    G  = Πs:(e → e → e → e). s W (Πg:W.T(g) → e) e
    M  = (p R₂) (p R₁) (λu:X.u I (p R₁))
    N  = (p R₂) (p R₁) (λu:Y.u I (p R₁)).

The third branch is unused. These are ordinary PTS terms. The selectors are arguments to a variable, so they add no redex to M or N. [The packing proof](../supplements/sole-redex/SoleRedexSorted.lean#L23-L97) uses the selectors from [ShortContextPack](../supplements/persistent-sorting/ShortContextPack.lean). Projection gives p R₁ : W and p R₂ : Πg:W.T(g) → e by reducing their assignments. Substitute the first projection for g in the typing of the lambda. This proves p:G ⊢R M:e.

Any typing of N gives a typing of its last argument, hence a typing of λd:e.(p R₁) e. By variable generation, every product assigned to p R₁ reduces from W. The proof uses weak-head factorization, since some assignments may still contain selector redexes. It therefore recovers a typing of λd:e.g e under g:W.

The inductive relation Erase starts with an identity applied to a variable. It permits going under a lambda, into a lambda annotation or product codomain, or into either side of an application with a non-lambda function. Each sibling must be normal. We require normality of the result separately. [Erase.unique, Erase.complete and Erase.only](../supplements/sole-redex/SoleRedexIdentity.lean#L31-L79) show that the only possible one-step result is N, the complete development gives N, and every finite reduct is M or N. The fixed family uses just the one indicated occurrence under the lambda annotation. If EP fails, [Miss.result](../supplements/sole-redex/SoleRedexSorted.lean#L147-L159) rules out even the historical final step on the ordinary judgment for N.

## Producing the inputs from any failure

Use [the exact request](../supplements/sole-redex/SoleRedexFixed.lean#L110-L155). Take a normal telescope Z and a normal R sorting Z ⊢ E:e. Supply the parameters in order with closed normal terms σ. Each has an R assignment convertible to its declared type after the earlier substitutions. There are no conditions on the number of parameters, including zero. Let

    L = ΠZ.e                         a = λZ.E
    f = λz:L.z σ                    B(x) = x (L → e) f a.

Use the [C092](../research/claims/C092.md) argument. All three arguments of x are closed and normal. By exact application of the identity, B(I) reduces to f a and then to Eσ. For a closed W of R sort e require a common J with W ↠ (e → J) and Eσ ↠ J. This supplies the required conversion between W and D(I).

Suppose all the normal results N in this family have some R type. Then every such request gives an R typing of λd:e.g e. [The proof uses this twice](../supplements/sole-redex/SoleRedexFixed.lean#L166-L209).

1. For any closed supply take W = (λZ.(e → E)) σ. It has R sort e and reaches e → Eσ by weak-head steps before entering the product. Thus every assignment of g e lies below Eσ, lifted over g. Invert the lambda, substitute e for the unused d, and remove g. This sorts some reduct of Eσ. We have obtained the closed specialization hypothesis for **all** closed supplies.
2. If the C068 small test failed, [ShortContext.closedFailure](../supplements/persistent-sorting/ShortContext.lean#L263-L282) gives closed W and P of R sort e with P contracting to J and W ↠ (e → J), yet g:W cannot type λd:e.g e in R. Apply [C089 factorization](../formal/FrontierResearch/NormalTelescopeFactor.lean#L48-L59) to the sorted precursor P using step 1. It gives a closed supply with Eσ ↠ P. This is a request of exactly the tested form and contradicts failure.

The [C068 small test](../research/claims/C068.md) implies the head-call criterion. The fixed-system transfer for Ω⁺ then gives EP in every specification, including multivalued and infinite signatures. In ★ the argument stays in ★. A failure elsewhere need not yield this witness in the original specification.

## Exact check for one request

Let the first weak-head product of W be Πz:A.C. Then A ↠ e by projection of W ↠ (e → J). For **each** choice of the sorted assignment T above, [the pointwise theorem](../supplements/sole-redex/SoleRedexReturn.lean#L73-L116) proves equivalence of

* p:G ⊢R N at some type,
* some reduct of C[e/z] having some R sort in the empty context, and
* p:G ⊢R N:e.

For the return direction, a sorted reduct lets us assign g e a sorted type. The checker k can accept λd:e.g e by joining assignments. Every assignment to the source lambda reduces from its principal product. The principal product reduces to the principal product for the target by the identity contraction and its specialized copy. Thus both lambda assignments join, even if T was reduced before the test. A miss implies **every** reduct of the specified J is unsorted. Success at an earlier return need not say anything about later J.

[The positive control](../supplements/sole-redex/SoleRedexReturn.lean#L118-L134) uses Z empty, E = J = e and W = e → e. The single redex is present and both sides have R sort e.

## A separate result about closed inputs

[Copies](../supplements/sole-redex/SoleRedex.lean#L131-L220) uses a different redex and keeps the target context fixed. In a normal telescope ending in h:A let D = Π_:E.e. Test the implication from typability of λu:(ΠZ.(λh:A.D) h).u σ to typability of λu:(ΠZ.D).u σ, with the inner h binding the last parameter again. For the empty telescope no test is needed.

The proof inducts on telescope length. The shorter input uses Πh:A.D. A sorting of a reduct gives a domain X and a sorted reduct of E under X. Rebuild the unused product at e, introduce the lambda at X and use the last actual at a common reduct. This provides the initial typing even if the sort of the reduct of E changed. The test then sorts some reduct of Eσ. In the other direction apply specialization directly to the normal D.

In the empty target context this condition is equivalent to [C100's uniform sixth-round test](../research/claims/C100.md) for each padding bound. This proof does not identify that closed condition alone with universal EP.

**Status.** The implications and control are proved in Lean. No failure instance or general preservation proof is known from these results. The remaining question is whether a closed R-sorted W in a request can expose a first product whose specialized return permanently lacks every R sort.
