# Can a recursive call force the next sort check forever?

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Experiment](../experiments/route-a-closure/feedback.py) · Informal. [Historical EP](../research/problem.md) remains open.

**A raw [C018](../research/claims/C018.md#a-loop-with-a-visible-identity) program can fail ordinary typing before it runs. Could reducing it first rescue it?** If a recursive call survives in the finite unfolding below, ordinary typing after any amount of preprocessing forces ordinary typing of a developed open operator at its intended type. This test allows arbitrary operators, including divergent ones. For two attempts to force [the missing pair](route-a-dependency.md#force-the-decision-at-one-lambda), it rules out permanent loss from recursion in every specification with e:e and (e,e,e).

## The two programs

Use J, A = J→J′, Y = J→J, i, j from [the argument test](route-a-dependency.md#force-the-decision-at-one-lambda). Thus A → Y and j → i. Use a sort 1. Set P = A→e and L = Y→e. Under g:P put

    H      = Πp:L.Πu:Y.1→p u
    T      = 1→1→Z
    G(g)   = λv:A. e→Πh:H.Πk:(T→e). k (λa:1.h F v)

    force    F = g                   Z = g v
    delay    F = λw:A.e→g w          Z = e→g v

Run C018 with result P, operator λg:P.G(g) and starting call W. For **either** program let B be G with all A contracted to Y. Write “recovers T” for “every reduct has a further reduct with R type T”. For any closed V, even without a normal form,

* If **any reduct** of W V has **any ordinary D typing**, then g:L ⊢R B(g):L.
* If V:Y in R and the open test passes, W V and its first exposed product both have exact R sort e.
* W V recovers e **iff** g:L ⊢R B(g):L and V recovers Y.

Both i and j recover Y. In the four-sort Q of the argument test, force fails even after arbitrary preprocessing. The neutral g v has only literal sort e. In T the inner arrow gets 2 from (3,e,2) and the outer needs the missing (3,2). In delay, e→g v can use (1,e,3) via e:1. The two arrows then get e and 2. The declaration of k, H and both enclosing products can use output e. No further unfolding is needed to check g v. Filling the hole with e also admits force.

## Extract the open operator

Here allow **any** raw G with only g free, and any closed result P reducing to a normal L with ⊢R L:e. No typing of P or G is required. Use C018 notation with Ind p for its J p, Δ = λx:U.E x→L, and p⁺ⁿ for n iterations of plus. In the raw loop take P in place of L, including the annotation of λg:P.G. Normalize just the fixed pieces and contract that wrapper. Write N for normal form on these pieces.

    Cₙ = N(cₙ)                 δ = N(Δ)
    Bₙ = N(σ(dⁿ x) Δ)          Dₙ = N(E(dⁿ x))
    u  = c δ y N(S c)
    hₙ(b) = λx:U.λy:Bₙ.λc:Dₙ.b[u/g]
    wₙ(b) = Cₙ δ hₙ(b) Cₙ₊₁

Here d is C018's shift. The terms u and its parts are normal, u has variable head c and ignores x. The fixed normal forms exist by the [C018 component calculations](../supplements/persistent-sorting/LoopCofinal.lean#L227-L284) and [cleanC](../supplements/persistent-sorting/LoopCofinal.lean#L510-L527). Specifically σ(dⁿ x) Δ reduces to σ x (Δ⁺ⁿ), and Δ⁺ⁿ normalizes to λx:U.Dₙ→L. The only change in deltaGood is to use the given normal R sorting of L at the right end. Thus W ↠ w₀(G).

**A live call.** Suppose wₙ(b) has some D typing in Γ. In D we have

    Cₙ : Πp:(U→e). Ind(p⁺ⁿ) → p(dⁿ Ω)
    Cₙ δ : Ind(Δ⁺ⁿ) → E(dⁿ Ω) → L.

The first follows by induction on cₙ₊₁ = S cₙ and ordinary subject reduction. The second uses conversion. In the actual application to hₙ(b) the domain must be convertible to Ind(Δ⁺ⁿ) by [C026](../research/claims/C026.md#why-the-test-works). This compares two product assignments of Cₙ δ and needs no functionality. This domain converts to Πx:U.Bₙ→Dₙ→L, using σ(dⁿ x) Δ ≡ σ x (Δ⁺ⁿ). Invert the three lambdas, using product injectivity and conversion to the sorted L. Thus b[u/g]:L in D under Γ,x:U,y:Bₙ,c:Dₙ.

Keep Γ. Add a fresh g:L and substitute in D

    x := Ω,   y := a⁺⁽ⁿ⁺¹⁾,   c := Cₙ₊₁,
    a := λx:U.λy:σ x Δ.λc:E x.g.

Indeed a:Ind Δ. If t:Ind p then t⁺:Ind(p⁺) since σ(d x) p ≡ σ x (p⁺). Now Bₙ[Ω] ≡ σ Ω (Δ⁺ⁿ) ≡ Ind(Δ⁺⁽ⁿ⁺¹⁾). Also E(dⁿ Ω) ≡ Πp:(U→e).Ind(p⁺⁽ⁿ⁺¹⁾)→p(dⁿ⁺¹ Ω), giving the type of Cₙ₊₁. The substituted u reduces to g. It is a reduct of the call with cₙ₊₁, Δ and the constant handler a⁺⁽ⁿ⁺¹⁾, which head-reduces to g. Use confluence since g is normal. Ordinary substitution and subject reduction give **Γ,g:L ⊢D b:L**. There is no D strengthening step.

**After arbitrary reductions.** Let dev contract all initially present redexes, Gₙ = devⁿ G. For any use M of one free name g take F₀ = M, Fₙ₊₁ = Fₙ[Gₙ₊₁/g] with a fresh final name. We have

    dev(wₙ(Gₙ)) ↠ Gₙ₊₁[wₙ₊₁(Gₙ₊₁)/g].

Only Cₙ δ contracts outside the handlers initially. Inside, development commutes with inserting u since u is normal and neutral. Cₙ has body h N(Ω) N(h⁺) after its two binders. Precomposing the developed handler with the normalized shift gives hₙ₊₁(Gₙ₊₁) by reducing the annotations alone after the first contraction. Its inner call ignores x. Contract the three handler binders on the other copy and reduce the last operand N(S c)[Cₙ₊₁/c] to Cₙ₊₂. This is the [cell step](2026-12-14-loop-body.md#proof) with no reduction required inside Gₙ₊₁.

Join any reduct t of M[W/g] with M[w₀(G)/g]. Count k parallel rounds on the second path. The supplies wₙ are applications, so [raw factorization](2026-12-14-finite-unfolding.md#what-must-happen-in-every-finite-test) gives for **every n ≥ k**

    t ↠ (devᵏ Fₙ)[wₙ(Gₙ)/g].

If devᵏ Fₙ still contains g and t has any D typing, subject reduction and generation type this occurrence of wₙ(Gₙ) in its enclosing context. Hence Gₙ:L there under a fresh g:L. Both qualifications matter. The caller (λ_:P.e) g can erase an invalid loop, and the operator (λ_:e.g) (e e) can lose an invalid subterm in one development.

## Return to the two programs

For both, Gₙ = B when n ≥ 1. In M = g V, every Fₙ reduces to a term Rₙ(V), defined by

    R₀(v) = g v
    f₀ = g                 fₙ₊₁ = λv:Y.Rₙ₊₁(v)
    Rₙ₊₁(v) = body of B at v, with g replaced by fₙ
              and the resulting applications to variables contracted.

More precisely force uses F = fₙ and Z = Rₙ(v). Delay uses F = λw:Y.e→Rₙ(w) and Z = e→Rₙ(v). The expression Rₙ(v) is normal for a variable v. It contains g, including under the rigid head h at each successor. It uses v only as an argument to a variable-headed application. Thus every reduct of Rₙ(V) still contains g and differs only by independent reductions of copies of V. Confluence excludes erasure of g in devᵏ Fₙ.

**All formation choices.** If t has any D typing, extraction gives B(g):L in D with possible extra declarations. For sets X,Z let X·Z contain every rule output with inputs in X,Z in that order. Let E₀ and O be the axiom outputs on e and 1, and let q = {e}. Use parentheses as written.

    j₀ = E₀ · ((q · E₀) · (q · q))        y₀ = j₀ · j₀
    hₛ = (y₀ · E₀) · (y₀ · (O · q))
    z₀ = q for force, E₀ · q for delay    t₀ = O · (O · z₀)
    e ∈ E₀ · (hₛ · ((t₀ · E₀) · q))       (1)

The first two lines compute the possible sorts of J, Y and H in their displayed contexts. The third computes those of Z and T with g:L,v:Y. To see necessity, invert the lambda at L. Its body product must have sort e by injectivity and conversion. Descend through each product formation. A literal output cannot change to a different literal by conversion. At the leaves X:e, f x:e, p u:e, g v:e and the call of k have only literal sort e by lookup and product injectivity. The leaves e and 1 use their actual axiom sets. This gives (1) even with extra declarations. It uses the domain of k for T and does not assume h F v has a literal sort.

Conversely pick witnesses in (1) separately at each product. Rebuild J, Y and H in R from the leaves up. The calls f x and p u are exact applications. A choice at a product uses the two already rebuilt premises and its witnessing rule. This works in each required context by weakening. Independently Y:e follows from e:e and (e,e,e).

Build Rₙ(v):e under g:L,v:Y and fₙ:L under g:L by induction. Start with g v:e and g:L. At the successor, rebuild T using the selected rules, replacing the leaf g v:e by Rₙ(v):e. Then form the declaration of k. In either program F:L by induction and (e,e,e). The assignment 1→F v of h F v reduces to 1→Z, so the rebuilt T permits λa:1 at exactly T. Apply k and finish the remaining products by (1). Introduce the function at L, giving B(g):L at the first successor. This construction needs no extra declarations.

**The original terms.** Suppose V:Y in R and the open test passes. Replay the same formation choices with g:P,v:A. Both assignments reduce to those used above. In delay use λw:A.e→g w at P, then reduce its assigned domain. This gives G:P. For the raw C018 operators take Δ₀ = λx:U.E x→P. In the base handler c Δ₀ y has assignment Δ₀(d x), reducing to E(d x)→P. As in [C018](../research/claims/C018.md#why-the-initial-type-is-legal), S c fits by joining its assignment at the domain. The body (λg:P.G) (c Δ₀ y (S c)) gets P exactly.

Introduce the three binders. At index n the raw handler has R type Πx:U.σ(dⁿ x) Δ₀→E(dⁿ x)→P, by [precomposition](../formal/FrontierResearch/PairWitness/Stages.lean#L14-L25) with d x. Likewise c₀ has R type Πp:(U→e).Ind p→p Ω by the same C018 joins. Precompose with p⁺ to type cₙ at Πp:(U→e).Ind(p⁺ⁿ)→(p⁺ⁿ) Ω. Join the handler assignment with Ind(Δ₀⁺ⁿ). The result (Δ₀⁺ⁿ) Ω reduces to E(dⁿ Ω)→P. Join with cₙ₊₁ to get the raw call at P. Thus W V:e after reducing P to L in the assignment. The first exposed product also has sort e by the same formation choices with the next raw call at P and V:Y. Both exact typings use only R.

**Closing the finite expressions.** In the other direction assume g:L ⊢R B(g):L. The same induction applies by soundness in D. We need wₙ(B):L in R. Here L is built entirely in the one-sort subsystem. This calculation also works for the separate input loop below.

1. Use [cleanC](../supplements/persistent-sorting/LoopCofinal.lean#L510-L527) for both counters. Their R assignments are convertible to the displayed D assignments by uniqueness **in the one-sort subsystem**, before inserting B. Dₙ:e and Bₙ:e in R follow from diagGood and the calculation for Δ⁺ⁿ above. Thus δ:U→e in R.
2. In the three-binder context u:L in R. As in [readInner](../supplements/persistent-sorting/UnfoldStream.lean#L250-L273), c has normal product declaration Dₙ with first domain U→e. For N(S c) = λp:(U→e).c N(p⁺), use the R typing of N(p⁺) and substitute it into the sorting of the codomain of Dₙ to justify introduction. This assignment converts to E(dⁿ⁺¹ x). At c δ y the assigned type converts to E(dⁿ⁺¹ x)→L. Join the assigned domains with the argument assignments by confluence at each application. The result reduces to normal L.
3. Substitute u exactly in the R proof of B and introduce the three lambdas at Πx:U.Bₙ→Dₙ→L. Join this with the domain of Cₙ δ. The application returns a type convertible to E(dⁿ Ω)→L, independently of the handler. Join with Cₙ₊₁ and reduce the result to L. This uses no uniqueness for B and no R subject reduction.

If V recovers Y, choose n ≥ max(k,1) in the factorization. Join devᵏ Fₙ with Rₙ(V), then bring its finitely many input copies to one common reduct V′ with R type Y by confluence and recovery. Exact substitution of V′ and wₙ(B) yields a further reduct of t at e. Conversely, if W V recovers e, apply this property after any V ↠ V′ and the first head unfolding. Every subsequent reduct retains k applied to the lambda and the call h F′ V″, with V′ ↠ V″. H is normal. R inversion forces V″:Y as Y is normal. [Remove unused binders](../research/claims/C027.md#moving-a-binder-without-an-inhabitant). This proves necessity.

For example take V itself to be C018 with result Y and operator λg:Y.λs:J.g s. Each call on a fresh s head-reduces to the next call on s, so there is no normal form of V s. Each unfolded lambda still has such a body, excluding a normal form of V by confluence and weak-head standardization. Yet V recovers Y. Use the same factorization with M = g. Each positive finite unfolding normalizes to λs:J.g s under g:Y. Close it with the preceding shell typing at Y.

## Replay

Run `python3.12 -B experiments/route-a-closure/feedback.py` with Python 3.12.5. For e = 0, fix 0:0, 0:1, 1:3, rule 000 and missing {2,3}. Give each of the other eight unordered input pairs any single output from 0 through 3. In all 65,536 tables a direct sort calculation agreed with the [batch checker](../experiments/route-a-closure/checker.py) on both open operators (original and normalized), W:P, both W j and W i at e and their first exposed products at e. The same 36,682 tables passed all seven force tests, and 41,294 passed all seven delay tests. No query was undecided. These are tests of the historical endings. An unsuccessful test alone supplies no D proof.

On Q and Q⁺ the [literal checker](../experiments/route-a-closure/audit.py) repeated 40 finite tests at depths 1 to 5. The script also checks ten shells, ten exposed products on the looping input, and the two substitution calculations on six operators at five indices. Limits are six assignments per lambda, 25,000 queries per batch and 5,000 terms per literal closure. A shared cache initially exhausted the query budget at depth five. Separate batches per depth completed. Computation does not certify the unbounded argument.

**Search consequence.** Skip both programs when looking for permanent loss on i. In a surviving candidate, even with every developed open operator well typed, the finite expressions may themselves diverge or call the supplied argument in function position. Does such a use prevent recovery at every sufficiently deep cut?
