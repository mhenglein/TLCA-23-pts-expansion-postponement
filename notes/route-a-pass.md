# Passing the actual type through a whole argument

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Replay](../experiments/route-a-closure/pass_type.py) · Informal, for review. [Historical EP](../research/problem.md) remains open.

**Result.** One finite comparison can bound the number of alternating calls even when each projected input produces products forever. The minimum bound below is exact on ordinary inputs. A new typed family forces arbitrarily many consecutive comparisons to copy and then apply a function containing a product, the obstruction in [the earlier test](route-a-delivery.md#whole-arguments-in-the-two-call-search). All still have R proofs.

Use ★:★ and (★,★,★) with h:ΠX:★.X and g:ΠX:★.(★→X)→★. Recall the [two-call attack](route-a-retention.md#what-would-settle-the-problem). Start with an ordinary typing of m(T,U) = (h T)(h U). One move takes the **first** weak-head product of T, with no computation inside it.

    T ⇝ Πa:V. g E (λd:★. a (h Z))       (T,U) ↦ (U,Z)

Keep the fresh a,d in scope for Z. An infinite run would refute EP at λw:★.m(T,U). Inverting each required introduction forces a smaller one in its assignment's sorting proof. The missing part is producing one ordinary input with such a run.

## Try to break a projection

Use untyped λ with a constant ★ and an inert unary constructor D. Let I = λx.x. Map h to I so a supplied h Z carries Z itself. Keep other variables, applications and binders of λ, dropping λ annotations. For products use the following projection P.

    P(Πa:V. s (λd:K. a w)) = D(D(P(w)[★/a,★/d]))    for any s,K,w
    P(Πa:V. b)              = D(P(V))                    otherwise.

For Q(z) = Πa:(★→★).g ★ (λd:★.a z), wrapping z in an identity does not change the projected conversion class. Wrapping the whole product body does. Under λz:★ the projections then have bodies D(D(z)) and D(D(★)), even though both source functions have R type ★→★ and are β-convertible. The mismatch survives supplying ★→★. So unrestricted conversion cannot be projected.

Nor can we fill a stopped product under a function waiting for an argument. Take T = (λz:★.Q(z)) (h ★) and U = ★→★. T makes one move. Replacing the projection of Q(z) by D(I P(U)) before application would give a common result of depth one with D(I P(U)), falsely bounding the length by zero.

## A bound from one finite term

Allowed choices on each input before comparing the projections are as follows.

* Optionally take any finite β reduction of the input.
* Starting at its root, follow **already literal** matches of the entire displayed move into Z without any steps. At the first literal product failing the match, one may replace its projection by any raw term over the original free names. This is a finite prefix check with the retained names fixed. Stop at any nonproduct. Never cut through an unresolved call.
* Optionally wrap the resulting projection once in I. Denote the two results by p and q.

**Bound.** If p and D(q) reduce to a common term J, count its leading Ds as written. With k of them there are at most k−1 moves. This direction needs no typing.

1. Each finite prefix persists under preprocessing. By confluence, head standardization and [first-product projection](../research/claims/C038.md#1-the-descent-test), a reduct reaches a first product below the old first product. The rigid g, λ, a, h persist, with a reduct of Z. Repeat. Project **after** preprocessing. We need only persistence of the rigid matches, never preservation of the broad test on failed sites. A permitted replacement cannot remove a move from this new prefix since its site is already stopped.
2. P commutes with substitution for a variable other than h. The broad product test persists **and reflects**. Every constructor on the path down to the displayed a is forced in the source, since an external image cannot contain this fresh bound name. Substitution then commutes with grounding a,d by freshness. Thus each source head step projects to a head step. At a successful move p reaches D(D(r)) by head steps, where r is the projection for the next visit on that side, with an extra I from h Z. Carry retained names as ★ in this calculation. Grounding does not disturb a successful open head path or a rigid match. For a replaced site just carry the chosen code through the earlier literal matches.
3. Write J = D(J′). If there is a move, project the head steps from p through the path to this **same** J, as for C038 with unary D. Thus D(D(r)) reduces to D(J′), so D(r) reduces to J′. Also q reduces to J′. This is the comparison for (U,Z), one D shorter. Since any comparison has at least one D, induction gives the bound.

The end of J can be a redex exposing more Ds. We never reduce J. A projected h A can expose a D when the source is stuck at h. Only successful source moves have to survive.

**Exactness with the D promise.** At every stage m(T,U) is ordinarily typable in the combined telescope. The assignments of h T and h U convert to T and U by lookup and application inversion. The outer call therefore forces T to expose a product with domain convertible to U. At a move, inversion of a (h Z) forces that domain to expose a product with domain convertible to Z. The sorting of U and Z, conversion and product injectivity give the next ordinary call. Hence even the first failed visit reaches a product.

After n finite moves, expose these first products on the two sides, entering only the selected arguments to expose later ones. Expose also the first failed product. These are finite compatible reductions, leaving all earlier rigid matches intact. There is one D of offset on the second side and two Ds per actual move on either side. Thus the stopped side has n Ds before the replacement and the other n+1. On that other side leave its last I uncontracted, using the optional wrapper if it made no moves. Call this residual W. In particular every E in the rigid g spine has been dropped and any extra computation caused by h in the remaining payload stays behind that I. Choose D(W) at the stopped product, weakening past the retained binders. Both sides now reach exactly Dⁿ⁺¹(W), with W an application. This also handles n = 0.

Thus an infinite attack requires **absence of every such join**, and conversely. The construction of a sharp witness uses the finite stopping place. It is not a decision algorithm for divergence. For example put C = ★→★, U = Q(C) and T = Πb:U.g (g ★ (λd:★.(h C) C)) (λd:★.b (h C)). There is one move, then a stop at U. The default projections P(T), D(P(U)) normalize to three and four Ds over ★ respectively. The allowed replacement at U gives depth two.

## Forced copying for an arbitrary number of visits

Take X₀:★ by R. Write Bᵢ(v) for syntax with v substituted directly. Start with B₀(v) = ★. Define

    Xᵢ₊₁ = Πx:Xᵢ. Bᵢ(x)
    Bᵢ₊₁(v) = g (Bᵢ(h Xᵢ)) (λd:★. v (h Xᵢ))
    L = ΠX:★.(X→★)→★             End = λX:★.λB:X→★.X
    F = λk:L.λX:★.λB:X→★. k (Πx:X.B x)
            (λz:(Πx:X.B x). g (B (h X)) (λd:★. z (h X)))
    Kᵢ = (λf:L→L. (fⁱ End) X₀ (λv:X₀.★)) F
    Z₀ = X₀                         Zᵢ₊₁ = Πx:Kᵢ. Bᵢ(x)
    T₀ = X₀                         T₁ = X₁
    Tⱼ₊₂ = (λz:Zⱼ. Πa:(Πu:Zⱼ.Bⱼ(u)). g (Bⱼ(z)) (λd:★. a z)) (h Tⱼ).

**Typing.** Inductively Xᵢ:★ and Bᵢ(x):★ under x:Xᵢ in R. The assigned type of v (h Xᵢ) at v:Xᵢ₊₁ is Bᵢ(h Xᵢ), sorted by exact substitution. The same calculation gives F:L→L. Thus Kᵢ:★. Each F replaces the pair X,B by its displayed next type and operation. Performing i iterations and reducing the introduced calls of B yields Kᵢ ↠ Xᵢ. So Zᵢ:★ by lookup at Kᵢ₋₁ followed by assignment reduction at positive i. Also Zᵢ ↠ Xᵢ.

Inductively Tⱼ:★ and Tⱼ ↠ Xⱼ. In the next abstraction z takes assignment Xⱼ by reduction and a z has assignment Bⱼ(z). This sorts the new product. Apply by reducing the assigned domain Zⱼ and the assignment Tⱼ of h Tⱼ to Xⱼ. Contracting the call and reducing Zⱼ,Tⱼ to Xⱼ gives Xⱼ₊₂. In particular

    λw:★.m(Tₙ₊₁,Tₙ) : ★ → Bₙ(h Tₙ)    in R.

Indeed reduce the two assignments to Xₙ₊₁ and Xₙ and use exact substitution to sort the result. The run makes exactly n moves, then stops at T₁. Without any replacement P(Tⱼ₊₂) reduces to D(D(P(Tⱼ))). The default comparison reaches Dⁿ⁺¹(P(X₀)), already sharp when P(X₀) is not D-rooted. Take [C018](../research/claims/C018.md#a-loop-with-a-visible-identity) with operator λX:★.X→★ for X₀. Every stage reaches the next arrow, also after projection by the same head computation. Both projections therefore emit arbitrarily many Ds. The one finite comparison still bounds the run.

**Why earlier comparison must copy.** At Tⱼ₊₂ the whole h Tⱼ arrives via z. In the [domain-only erasure](route-a-delivery.md#whole-arguments-in-the-two-call-search), the declaration Zⱼ starts with D around the erasure of Kⱼ₋₁ for j ≥ 3. The old edit leaves Zⱼ intact. For Tⱼ it exposes a product with a written product as domain, hence at least two Ds by first-product projection. Every common reduct must therefore expose a D from Kⱼ₋₁. This forces the application of the iterator lambda to F. Before this contraction the j−1 calls of f are stuck at f, and the erased F is normal with D in the argument passed to k. Hence at least two copies are made and a copy must be applied to get the first D. This holds for max(0,n−3) consecutive visits in the displayed presentation. It concerns the comparison on the declaration side, without a claim about every preprocessing or every typing strategy.

For X₀ = 0 and n ≥ 4 the exact table condition for ordinary typability of this subject in the displayed context is 0:0 and (0,0,0). Sufficiency is above. T₂ occurs and contains h 0, forcing 0:0. T₅ occurs and contains K₂. In F, lookup of k at the normal L requires Πx:X.B x at 0. Both inputs are forced to 0 by lookup of X and B and product injectivity. This forces (0,0,0), with no functionality assumption.

## Checks and limits

Run `python3.12 -B experiments/route-a-closure/pass_type.py` from the root with Python 3.12.5 on top of `aa652488`.

* 9,072 substitution comparisons and the controls above. On 341 finite typed pairs the default bound and the sharp construction matched 1,252 visits. Independent full projected closures checked 85 short pairs. The extra projected product in h (★→★) and a redex after a finite D prefix are deliberate controls.
* The new family checked lengths 0–8 with ★, 0–5 with the C018 input and eight unfolding equations. Batch EP checks with the displayed targets passed. An 8,000-query trial stopped at 7 and 8. With 60,000 and 20 candidates per lambda the largest used 26,832 queries. Raw size limit 500,000 nodes. Head checks use 96 iterations. The partial join search uses 48 layers of up to 100 steps per side.
* Across all 4,096 two-sort tables the batch check gave 1,400, 1,256 and 1,024 positives at lengths 0, 1 and 4. A separate literal checker agreed on the first two lengths. At length four its 5,000-term closure cap was reached on tables 17 and 4095 in a pilot. The independent argument for length four is the rule calculation above. Limits mean UNKNOWN.

This only tests the rigid two-call attack. The next target is an ordinary seed whose projections stay incompatible even when a whole argument travels through a copied function. Neither divergence nor repeated mandatory duplication alone certifies failure.
