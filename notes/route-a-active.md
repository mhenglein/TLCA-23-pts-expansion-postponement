# When can we replace a recursive function by a finite unfolding?

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Experiment](../experiments/route-a-closure/active.py) · Informal. [Historical EP](../research/problem.md) remains open.

**Result.** A caller that can see the marker can rebuild the very loop being replaced. This can invalidate every finite test. One fresh variable in the [C018](../research/claims/C018.md#a-loop-with-a-visible-identity) machinery prevents that ambiguity. For the programs below, ordinary D and reduction-only R typing at a literal sort each transfer exactly to all sufficiently deep finite unfoldings. Both the caller and the operator may use their arguments as functions. The caller need not normalize.

## A test with no terminating head computations

In ★ take A = e→…→e with m positive inputs, and vⱼ the m projections. Given any function F on these m states put

    L = A→e                 G(g) = λv:A.v (g v_{F(1)}) … (g v_{F(m)})
    Wᵢ vⱼ ⇝ Wᵢ₊₁ v_{F(j)}
    M = Πh:(ΠX:e.X). Πk:(W₀ vⱼ → e). k (h (W₀ vᵢ)).

The displayed head steps repeat forever, so [head standardization](../research/claims/C029.md#3-reaching-the-product-despite-arbitrary-extra-steps) excludes a head normal form. Yet M has D sort e iff it has R sort e iff **Fⁿ(i) = Fⁿ(j) for some n**. At depth n replace both W₀ by Gⁿ(g) for one fresh g:L. Each call reduces to g applied to its nth state. These are normal. Application inversion at h and k requires equal normal forms. Conversely join those assignments in R and form both products. The transfer below gives the result. For a chain 1→2→…→m→m the pair 1,m needs m−1 steps. A cycle of distinct states never merges.

## Programs and finite tests

Assume e:e and (e,e,e). Fix closed normal A with R sort e and set L = A→e. Let g:L ⊢R G(g):L, with only g free. Use one of these forms.

* A as in the projection example and G = λv:A.v B₁ … Bₘ with arbitrary arguments.
* A = ΠX:e.X→X and G = λv:A.v e B, again with arbitrary B subject to the displayed typing.
* A arbitrary, G = λv:A.e→B. Here require that e has only axiom output e and every product rule starting with e returns e. This holds in ★ and [Ω⁺](../research/claims/C088.md).

Write Γ for an R-valid context. Add **one fresh variable** α:e after Γ. Only the machine can mention it. Reserve g for the open test. Extend C018's U by a dummy first argument. Use P X = X→e, H = α→α and a = λu:α.u.

    U     = H → ΠX:e.(PP X → X) → PP X
    τ     = λt:PP U.λ_:H.λX:e.λf:PP X→X.λp:P X.t (λx:U.p (f (x a X f)))
    σ x   = x a U τ            d x = τ (σ x)              p⁺ = λx:U.p (d x)
    J p   = Πx:U.σ x p → p x   Ω = τ (λp:P U.J p)        S c = λp:P U.c (p⁺)
    E x   = Πp:P U.σ x p → p (d x)                       Δ = λx:U.E x → L
    c₀    = λp:P U.λh:J p.h Ω h⁺
    h₀    = λx:U.λy:σ x Δ.λc:E x.G[c Δ y (S c)/g]
    cᵢ₊₁  = S cᵢ              hᵢ₊₁ = hᵢ⁺                 Wᵢ = cᵢ Δ hᵢ cᵢ₊₁.

All arrows bind unused fresh variables. Write p⁺ⁱ for i iterations. As in [the original typing](route-a-feedback.md#return-to-the-two-programs), σ(d x) p ↠ σ x (p⁺) and σ Ω p ↠ J(p⁺). Each use of the added binder takes a:H. In R,

    cᵢ : Πp:P U. J(p⁺ⁱ) → (p⁺ⁱ) Ω
    hᵢ : Πx:U. σ(dⁱ x) Δ → E(dⁱ x) → L
    Wᵢ : L                   Wᵢ ⇝ G[Wᵢ₊₁/g].

At zero join the domain at h Ω with the assignment of h⁺. At c Δ y reduce Δ(d x) to E(d x)→L and join the domain with the assignment of S c. Substitute exactly into G. Precomposing each introduction with p⁺ or d x gives the next typing by substitution in its codomain sorting. The domain at cᵢ Δ converts to the handler type. The result after hᵢ reduces to E(dⁱ Ω)→L. Join with cᵢ₊₁.

Let M be arbitrary syntax over Γ containing marked calls Wᵢ as whole leaves. Put Mₙ in Γ,g:L by replacing each Wᵢ with Gⁿ⁻ⁱ(g), for n at least every index used. Under binders weaken both replacements.

> For either judgment separately and any sort s, M:s in Γ,α:e iff Mₙ:s for some n iff Mₙ:s for every sufficiently large n.

Thus a concrete D success with R failure requires a D success and R failure at **every sufficiently deep cut**. Conversely one D success and unboundedly many R failures suffice. A finite negative sample alone cannot do this. Both historical endings at s require exact R.

## Why a concrete comparison survives

Allow any **suspended call** f b at i as a leaf, where cᵢ Δ hᵢ ↠ f and cᵢ₊₁ ↠ b independently. Treat it like Wᵢ in a cut. All other constructors and variables except α are allowed. This grammar has a unique reading.

* The argument b is a lambda whose unchanged domain P U contains α along a path of binders only. An ordinary application of two grammar terms cannot have this argument, since in a grammar term every α lies under an application.
* Different indices give disjoint arguments. In cⱼ the normal domain of the second binder ends in p (dʲ x) normalized, by precomposition. For detail let Tᵢ(x) be the normal form of (dⁱ x) a X f at fresh variables. Then T₀(x) = x a X f and Tᵢ₊₁(x) = λp:P X.σ x (λy:U.p (f (Tᵢ(y)))). Indeed σ(dⁱ x) p ↠ σ x (p⁺ⁱ). Thus dⁱ⁺¹ x normalizes to λ_:H.λX:e.λf:PP X→X.Tᵢ₊₁(x). The strictly growing normal forms distinguish every j. The other parts normalize as in the component calculation below.

The reading commutes with substitution for ordinary variables since a leaf uses only α. **Any finite reduction in the grammar stays there and projects to reduction at all sufficiently deep cuts.** A step inside either operand of a leaf projects to equality. If its root contracts, the function is a lambda below

    λc:E(dⁱ Ω).G[c Δ hᵢ₊₁ (S c)/g],

by [head projection](../research/claims/C038.md#1-the-descent-test) to the first lambda. In the body track each occurrence of the inserted payload c Δ hᵢ₊₁ (S c) separately. Induct on steps under the lambda. Steps inside a payload change only the arguments since c is neutral. Every other step is an open step in G, since a payload cannot supply a lambda. The substituted binder is fresh for each payload, so substitution copies or erases whole payloads, also in annotations. Substituting b now gives a reduct G′ of G with each remaining g replaced by a suspension at i+1. Indeed each last operand reduces from S cᵢ₊₁. So at n ≥ i+1 this step projects to G[Gⁿ⁻ⁱ⁻¹(g)/g] ↠ G′[Gⁿ⁻ⁱ⁻¹(g)/g]. Outside a leaf, a root redex cannot take its literal lambda from an unconsumed application leaf. All other steps project structurally. This proves the assertion, including for arguments that become active. By confluence and unique reading **any concrete β-conversion between grammar terms transfers at all large cuts**. Conversely filling g with Wₙ gives terms convertible to the originals.

## Exact R transfer

**Every R assignment of a suspension is exactly L.** “Below X” means an actual reduct of X. Strip any trailing assignment reductions. Lookup starts at the written declaration. At a lambda the product is formed with the written domain and the body's actual assignment. At application, if the function assignment lies below Πx:D.B, the result lies below B[t/x] for the actual argument t, by componentwise reduction and substitution. These are directed bounds in any R system. Merely knowing convertibility to normal L would be insufficient.

1. Every assignment of a reduct of cᵢ p lies below J(p⁺ⁱ)→(p⁺ⁱ) Ω. For c₀ the two lambdas and the variable head h persist. Inversion puts every result of h Ω h⁺ below p Ω. This proves the bound both when the first application remains and when it has contracted. Induct using cᵢ₊₁ = λp.cᵢ(p⁺). For a retained application use the induction on the body at the variable p then substitute the actual, allowing its reductions. After contraction use head projection to cᵢ(p⁺) with the actual already inserted.
2. Likewise every assignment of a reduct of hᵢ x lies below σ(dⁱ x) Δ → E(dⁱ x) → L. At zero the y,c binders persist. Beneath them the last lambda keeps domain A. Its body has only literal assignment e, either by the saturated variable v with its normal declaration or by the outer product with domain e. No step of the inner code can change this. Precompose with d x as in step 1. For a reduct of hᵢ x supplied with y, the same bound gives E(dⁱ x)→L if the application remains. If it contracts, first project the function to the first lambda λy:σ(dⁱ x) Δ.λc:E(dⁱ x).G[c Δ y (S c)/g]. Its surviving c binder and the rigid result give the same bound.
3. Thus if the application to hᵢ remains, step 1 bounds its result by (Δ⁺ⁱ) Ω. Its first head product is E(dⁱ Ω)→L. Every product reduct is below this one by the same head projection, so the codomain is literally L. Otherwise the first lambda of cᵢ Δ is λh:J(Δ⁺ⁱ).h Ω h⁺, so head projection puts the function below hᵢ Ω hᵢ₊₁ and step 2 applies. Either way the last argument leaves only L by product projection and normality.

Consequently every R derivation on grammar syntax projects at all large cuts, **including the assignment**. Induct with grammar declarations after α and assume the projected context valid. At a leaf start with g:L. Given g:L ⊢R t:L, [typed substitution](../formal/FrontierResearch/Regular.lean#L77-L97) in the assumed proof gives g:L ⊢R G[t/g]:L. The image has the exact declared type, and L is closed. Iterate n−i times and weaken. Lookup of α is never required. Each variable keeps the projected declaration, and axioms are unchanged. An assigned product stays a product at projection. Application returns Bₙ[tₙ/x] = (B[t/x])ₙ, with t the actual argument. Trailing assignment reductions preserve the grammar and project by the previous argument. At a lambda project the domain sorting first to extend validity, then the body, then the sorting of its assignment. This gives the original rule at the cut. At a product project both premises in order.

**Backwards for M with whole calls.** Substitute Wₙ for g. Fold each Gⁿ⁻ⁱ(Wₙ) back to Wᵢ. At positive depth the expanded occurrence is a lambda with normal domain A and body forced to e. At zero it is the original suspension. Either way the only R assignment is L, also available for Wᵢ. Thus [folding](route-a-consumer.md#restoring-the-exact-subject) even preserves the assignment exactly. Induct on syntax. First restore each binder domain A′ to A with A ↠ A′. In the restored context the variable has type A′ by assignment reduction, so typed substitution transports the old body and any codomain sorting unchanged. Products reuse the same rule. For a lambda introduce at Πx:A.B′ and reduce the assigned domain to A′. For an application restore the function at its former product and the argument t at its former domain. Reduce B′[t/x] to B′[t′/x] using t ↠ t′. Replay any trailing reductions. This uses no R subject reduction.

## Ordinary typing can introduce unrelated types

For D, even a final conversion to a type outside the grammar is allowed. Every suspension has D type L by ordinary subject reduction from Wᵢ. All its D assignments convert to L. Join the suspension with G[Wᵢ₊₁/g]. Each reduct of the latter still has the displayed lambda and its body can only have a type convertible to e, by inversion as above. The cut images have the same uniqueness, including the variable g.

**Compare two given typings.** Use corresponding D-valid local declarations on the left (cut) and right (concrete), over Γ,g:L and Γ,α:e respectively. Write T for a grammar subject, Tₙ for its cut and U° for U[Wₙ/g]. Thus Tₙ° ≡ T. Regard each suspension as an inert variable for *symbolic* reductions, so every such path specializes on both sides. Suppose Tₙ:U and T:V. Either U° ≡ V, or for some symbolic reduct T ↠ λZ.b and literal sorts p,q,

    U ≡ ΠZₙ.p,    V ≡ ΠZ.q,    bₙ:q on the left under Zₙ,

with Zₙ and Z valid on their respective sides. A **finite list of witnesses** suffices for all cuts and derivations. Construct it from T by the recursion below. Include T at each node, even if T has infinitely many other reducts. In particular at distinct literal sorts the second case has empty Z and gives a left reduct at the right sort.

Induct on syntax, [stripping final conversions](route-a-returns.md#reflecting-ordinary-typing-through-the-neutral-call).

* Variables and suspensions have agreement. For a sort use the right axiom on the left.
* For a product compare the two actual input sorts at each of its domain and body. Keep a left premise for equal sorts. For different sorts take the left reduct at the right sort just obtained on smaller syntax. Move the body proof from the old left domain to the new one by D context conversion. Rebuild by the right rule. This uses only pairs from the two finite lists. At a lambda prepend its binder to each body choice.
* At application compare the function only. Agreement gives agreement after substitution by product injectivity and the argument equality up to conversion. Otherwise Z is nonempty. By injectivity both arguments can be converted to the respective first domains, which are sorted by validity. Substitute them through the remaining binder sortings and in the left proof of the body. This specializes the same symbolic substitution since the leaves ignore local variables. The list only needs the function choices with the original argument applied and one root contraction for each lambda choice.

Thus if T:q and Tₙ has *some* D sort for every sufficiently large n, there is **one** symbolic reduct T′ of T with T′:q and T′ₙ:q for every sufficiently large n. Join the finite list by raw confluence **before** specializing. Use subject reduction from the chosen left proof at each n and from T:q on the right. No inference from a constructor exposed by an arbitrary filling to one exposed by a variable is needed.

**Construct the cut typing.** Given T:V, find a grammar assignment U ≡ V with T:U and Tₙ:Uₙ at all large cuts. Assume the projected contexts valid there. When V is a literal we may insist on U = V. Confluence gives U ↠ V, which projects, and any nonliteral assignment is sorted by D type correctness, so its literal reduct is sorted and conversion is allowed.

Induct on T. Variables, suspensions and axioms are immediate. Products reuse both literal inputs. At application the recovered function assignment converts to the product used concretely. Join them at a grammar product below the recovered assignment. The path projects at all large cuts. Correctness and subject reduction sort the product on each side. By injectivity the recovered argument assignment converts to its domain. This conversion projects by the grammar result, so convert at the sorted domain and apply. The substituted result is in the grammar and converts to the intended type.

At λx:A.b keep the actual domain sort and the introduction rule requiring B:q. Recover a grammar body assignment C ≡ B. Join at V below C, so V:q and Cₙ ↠ Vₙ eventually. If C is a literal, V = C and its axiom works. Otherwise Cₙ is nonliteral. A cut preserves the outer constructor except at a leaf, which becomes a variable or lambda. No contraction is performed in making a cut. Hence Cₙ is sorted by correctness and Vₙ has some sort by subject reduction. The preceding comparison gives V′ below V with V′:q and V′ₙ:q eventually. Convert both body assignments and introduce at Πx:A.V′ and its cut. This avoids induction on a converted type.

**Backwards.** Substitute Wₙ for g and fold the marked occurrences as for R. At each mark all D assignments convert to L, so restore the old assignment using its sorting. Under binders use context conversion. At application the changed instance converts back. A requested assignment lacking a sort must be a bare sort by correctness. Any different convertible assignment would reduce to that sort and be sorted, contradicting subject reduction. This covers terminal sorts too.

## All reduction orders

Let G be normal. Say T recovers s when every reduct of T reaches a term of R sort s. For the original M with whole calls,

> M recovers s iff for every n and every Mₙ ↠ t, some j ≥ n makes t[Gʲ⁻ⁿ(g)/g] reach a term of R sort s.

Take n only where defined. Forward, fill g with Wₙ. This gives a reduct of M. Project its further path and R typing at any sufficiently large j. Backwards, project an arbitrary M ↠ r at n strictly above all surviving indices. Deepening rₙ gives exactly rⱼ. To transfer the resulting R witness it suffices to have r ↠ rⱼ[Nⱼ/g] with Nⱼ:L in R.

Take Nᵢ to be Wᵢ with its **four operands** normalized separately, retaining their applications. Every suspension at i reduces to G[Nᵢ₊₁/g]. Join its function with the first lambda displayed above. Inside the lambda G is normal and c neutral. Thus after applying the last argument, each inserted call still has its four operands, independently reduced from cᵢ₊₁, Δ, hᵢ₊₁ and S cᵢ₊₁. Normalize these separately. Iterate to j and use exact R substitution.

**Check Nᵢ:L without R subject reduction.** Write Dᵢ(x) for normalized dⁱ x at a variable and Qᵢ(p) for normalized p⁺ⁱ, i.e. p at zero and λx:U.p (Dᵢ(x)) otherwise. Normalizing E(dⁱ x) and J(p⁺ⁱ) gives

    Eᵢ(x) = Πp:P U.σ x Qᵢ(p) → p (Dᵢ₊₁(x))
    Jᵢ(p) = Πx:U.σ x Qᵢ(p) → p (Dᵢ(x)).

The displayed T recursion gives Tᵢ:PP X, Dᵢ:U, Qᵢ:P U and both products at e by direct formation. Ω⋆ is λ_:H.λX:e.λf:PP X→X.λp:P X.J(λx:U.p (f (x a X f))) with the final predicate application in J contracted. This has type U directly. In cᵢ⋆ = λp:P U.λh:Jᵢ(p).h Ω⋆ (λu:U.h (D₁(u))), type both uses of h by substitution into Jᵢ. The inner introduction has a sorted codomain by that substitution. Join with the domain at h Ω⋆. The result p (Dᵢ(x)[Ω⋆/x]) is sorted the same way.

Δ⋆ = λx:U.E₀(x)→L. In hᵢ⋆ the y,c domains are σ x (λz:U.Eᵢ(z)→L) and Eᵢ(x). Type λp:P U.c Q₁(p) by exact substitution in Eᵢ(x) and introduction. Its type converts to E(dⁱ⁺¹ x). Join with the last domain of c Δ⋆ y, leaving L exactly. Substitute into G and form the three lambdas. The results for cᵢ⋆, hᵢ⋆ convert to the initial assignments. Join the two outer application domains as before, reducing Δ⋆ at the first argument to expose the last arrow to L.

**What remains hard.** In ★ or Ω⁺ use [C092](../research/claims/C092.md)'s normal v:A ⊢R m(v):e with A = ΠX:e.X→X and I = λX:e.λx:X.x. Take G(g) = λv:A.v e (m(v)→g v). Now W₀ I recovers e **iff** every reduct of m(I) reaches some R sort. Necessity follows by unfolding once, reducing the first domain arbitrarily, inverting product formation and removing unused α. Conversely every cut reduces to a chain with n domains m(I) ending in g I. Join any cut reduct to the chain. Only the domain copies can reduce. Sort them independently, then use (s,e,e) and the preceding test. Thus this wrapping alone leaves the full C092 question intact. A search must still test what the argument computes.

## Falsification and replay

* **Allow a second copy outside the replacement.** In ★ use the last G with m(v) = e. Compare W₀ I to itself in M's two call positions from the first example. Replace only one side. At each finite cut that side normalizes to a finite arrow chain, while the other exposes arbitrarily many arrows so cannot normalize. The comparison fails at every depth.
* **Drop the result restriction on e→B.** Use 0:0, 1:0 and rules 000,001 with e = 0 and G(g) = λv:0.0→g v. Raw W₀ 0 has only R sort 0 by the c₀ application bound. Each positive cut admits 1 too, by 001 at the body and 000 at Πv:0.1. Even contracting four head steps inside W₀ permits this extra result. Folding arbitrary product outputs would be unsound. The original has no D sort 1 either. The variable h in c₀ forces its result to convert to p Ω by product injectivity, so the raw call still returns L up to conversion.

Run `python3.12 -B experiments/route-a-closure/active.py` (3.12.5). Results are computational checks of examples, not a certificate.

* 1,024 two-sort tables containing 0:0,000, each with 21 selector suspensions at indices 0–2, gave only L. Seed 230164 on six inputs gave 126 further assignment checks and 553 sampled steps. At depth 7, 440 projected to equality and 113 to a single step. The controls include six marker leaks and six positive cuts with an extra result. For 28 normalized calls the script checks L, then five head steps and normalization of each new call’s operands to the next stage.
* All maps on 1–4 states gave 4,356 ordered pairs. First meetings at depths 0,1,2,3 counted 1,114, 826, 504, 144. The other 1,768 never meet by finite cycle detection. A separate [literal checker](../experiments/route-a-closure/audit.py) agreed on normalized open probes at depths 0 through the state count. The script also checks 1,114 open and 20 concrete transitions.
* Blind search on eight raw chain/cycle probes decided three positives. Five were UNKNOWN, including two positive joins confirmed by directed reductions. Caps were 5,000 queries for blind probes, 40,000 for tables, 45,000 for path tests, lambda queue 6 for the last two. Limits are 5,000 terms per literal closure, 96 head steps, and 24,000 nodes, raised to 120,000 for the directed joins. A cap never implies failure.

No counterexample. The private marker and the exact result condition matter. The next test should seek ordinary typing with an unmatched R assignment at an unbounded sequence of depths, allowing a non-rigid return.
