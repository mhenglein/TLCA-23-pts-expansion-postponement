# A loop with fixed arguments can test the full problem

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Replay](../experiments/route-a-closure/buffer.py) · Informal. [Historical EP](../research/problem.md) remains open.

For these recursive calls a first permanent loss must already occur in the open update or an initial argument. Even when all actual arguments stay normal, unchanged and R-typed, the open update can carry the full problem.

## Calls and falsification

Use [C018](../research/claims/C018.md#a-loop-with-a-visible-identity) with ★ written e. Fix m ≥ 1 closed normal domains A₁,…,Aₘ and L = A₁→…→Aₘ→e. Vectors in argument position denote successive applications. F is an arbitrary m-tuple in Γ,g:L,x₁:A₁,…,xₘ:Aₘ. Initial states can use any free names. No typing is assumed yet. Inline G in h₀.

    G(g) = λx₁:A₁.…λxₘ:Aₘ. g F(g,x)
    Δ    = λz:U. E z → L
    h₀   = λz:U.λy:σ z Δ.λc:E z. G(c Δ y (S c))
    Wᶠᵢ  = cᵢ Δ hᵢ cᵢ₊₁                 hᵢ₊₁ = hᵢ⁺
    Wᶠᵢ aᵢ ⇝ Wᶠᵢ₊₁ aᵢ₊₁                aᵢ₊₁ = F(Wᶠᵢ₊₁,aᵢ).

One pass takes 5+2i+m weak-head steps without inspecting the inputs.

* Swap e and e→e each pass. The swapped pair one stage later gives a reduct. At the same starting stage the reversed inputs never join.
* F(g,x)=x and H(g,x)=e starting at e both give constant data. The calls never join. Abstracting their next functions by the same variable would hide different handlers.
* With input e e and constant update (λ_:e.e) (e e), neither types as written. Reduce the stored update to e, let it discard the input and the call recovers e.

## Where a finite reduct can stop

**Factorization.** Every compatible reduct with d applications on its left edge comes from a weak-head prefix with exactly d such applications. Its nonapplication head and d arguments reduce separately to the given ones, preserving the head constructor.

Lean 4.33.1 checked just this raw statement via stdin (`splitSpine`, axioms `propext`, `Quot.sound`). Strengthen [Sim](../formal/FrontierResearch/WeakHead.lean#L33-L104) to compare both children of products and lambdas. Renaming, simultaneous substitution, call and closure under one parallel step keep both child proofs in the same inductions. Thus reduction implies simulation. The converse is structural. Factor a simulation by prepending each head step. At application lift the left prefix past the argument and keep the right simulation as reduction. Use zero steps at other constructors.

Apply this to the displayed run. Every reduct has one of two forms at some p ≥ i.

1. Before consuming cₚ₊₁ it is f b a′, where cₚ Δ hₚ ↠ f, cₚ₊₁ ↠ b and aₚ ↠ a′ componentwise. The left edge has length at least m+1.
2. With d inputs left, 1 ≤ d ≤ m, write aₚ = (v,u), with u of length d. The reduct is (λy₁.…λy_d.V) u′ with the last d domains unchanged, u ↠ u′ and V a reduct of Wᶠₚ₊₁ F(Wᶠₚ₊₁,v,y) under the fresh binders.

To see the address in case 1, run cₚ Δ hₚ alone to its first lambda (4+2p steps). Append cₚ₊₁ and the m data to each step. Every internal application of that function is **to their left**, so counting from the right fixes cₚ₊₁ throughout. Factorization reduces the appended operands independently and all remaining pieces together to f. The next head contraction gives G(Wᶠₚ₊₁), starting case 2. Consuming the last input starts case 1 again. No condition on the relative progress of copies inside V, f or the arguments is imposed.

## Which ordinary comparisons can succeed?

For any two **open** states over the same domains, Wᶠᵢ aᵢ ≡ Wᴴⱼ bⱼ iff **F ≡ H on free g,x and aₙ ≡ bₙ at some common n ≥ i,j**, componentwise. Sufficiency is unfolding and congruence, including in the handlers.

For necessity induct on the size of a finite common reduct, allowing open states. Its left edge forces the same case on both sides.

* Case 1. The operand at distance m+1 from the end identifies p. In the [normal form of cₚ₊₁](2026-12-14-persistent-sorting.md#normalizing-the-operands) the second binder's domain ends in r(dᵖ⁺¹ z) with strictly growing normal argument at variable z. Hence the last m arguments witness a meeting. Both functions cₚ Δ hₚ reduce to f. Thus their first lambdas are convertible, even if f itself is an application. Compare these lambdas **before** consuming cₚ₊₁. Under c their bodies are G(c Δ hₚ₊₁ (S c)) with the respective programs. Strip m more lambdas. Both heads are the **bound variable c** with three machine arguments and m outputs. Compare the outputs by rigidity. Substitute c := λ_:e.λ_:e.λ_:e.g in this open conversion. Every recursive input becomes g. This raw substitution never abstracts concrete data back to a variable.
* Case 2. Apply induction to the strict common subterm V. This compares the successor calls with y still free. Substitute u′ for y. Each side's u reduces to u′, and substitution commutes with every further update since the programs are independent of y. Thus the original runs meet up to conversion.

For h:ΠX:e.X and k:T→e, D typing of k (h S) requires S ≡ T. When S,T have R sort e that comparison also suffices in R by joining the domains. The test rejects false ordinary premises when the two runs provably never meet. This does not decide arbitrary β-conversion.

## Exactly when a reduct types

Assume e:e and (e,e,e), each Aⱼ of R sort e, and R-valid Γ. Say a term recovers A if some reduct has R type A. These are equivalent for arbitrary raw programs and states.

1. Wᶠᵢ aᵢ has a reduct with any R typing.
2. It recovers e.
3. Each Fⱼ recovers Aⱼ under Γ,g:L,x₁:A₁,…,xₘ:Aₘ, and at some p ≥ i the entries of aₚ all recover their respective Aⱼ in Γ.

**3 ⇒ 2 ⇒ 1.** Use the recovered open outputs as F′, giving G′:L. Every Wᶠ′ₚ has R type L by [C018](../research/claims/C018.md#why-the-initial-type-is-legal) with L:e at the end of Δ. The neutral c Δ y (S c) gets exactly L by reducing the input of E(d z)→L to meet the assignment of S c. Substitute in G′ and precompose as in C018. At stage p reduce the stored outputs inside hₚ and the actuals separately to the witnesses. Apply.

**1 ⇒ 3.** Induct on the size of the typed reduct over all R-valid contexts and open states.

In case 1 use the [binder argument](route-a-returns.md#separate-converse-for-reduction-only-typing) on f. Tag the displayed λc in h₀, giving all other lambdas a different tag. Use neutral wrappers on domains for raw confluence only. The first lambda of cₚ Δ hₚ is tagged. A join with the lifted f keeps this root tag, so f already contains a tagged binder. Transfer no typing across this join.

A surviving binder has domain Πr:P U.Π_:B.r v. Its body is a reduct of G with each g filled independently by c Δ′ y′ w′ where Δ ↠ Δ′. The triples use no locals of G. This survives substitution above the binder, internal steps and copying. A triple cannot supply a lambda since c is neutral. Invert the R proof down to that body. Any R assignment of a triple is exactly L. The first two applications leave a reduct of Δ′ v, whose first product ends in the normal L. Project whole triples to g:L in subjects, local declarations and assignments. This commutes with substitution for locals and projects reductions. The [lookup induction](route-a-returns.md#separate-converse-for-reduction-only-typing) keeps Γ and discards extra machine binders, now with L as leaf type. A reduct of G therefore types under g:L. Its lambdas and final g spine persist, forcing the open recoveries by domain normality.

Now f b ≡ Wᶠ′ₚ. On a common reduct D subject reduction gives both L and the product assignment used to apply f b. Only their domains need agree. By [commonDomain](../formal/FrontierResearch/SortPaths.lean#L90-L103) the domain used in R reduces to the normal A₁. Give a′₁ that exact type. Repeat with Wᶠ′ₚ a′₁ at the remaining arrow type to get all a′ⱼ:Aⱼ. This uses no functionality.

In case 2 invert the d applications and introductions. Closed normal domains force exact assignments for u′. Apply induction to the smaller, R-typed V under y. Substitute u′ exactly for y in the resulting proofs. The open program was weakened. The recovered later arguments reduce from the actual later arguments by the same substitution calculation as for conversion.

Thus when the open outputs and initial inputs have D typings at the indicated domains, permanent loss requires one of these smaller subjects to fail recovery at a normal target. Both historical endings there need that target itself.

## The same two normal arguments forever

Take [C106](../research/claims/C106.md#a-single-development)'s D₀ = J→J′, Y = J→J, i = λs:J.s and j = (λv:D₀.v) i. Then i:Y and j:D₀ in R by input reduction. Suppose v:D₀ ⊢R t(v):e. Set B = ΠX:e.X→X→X and b = λX:e.λa:X.λz:X.z.

    K(a) = Πu:B. (λv:D₀.e→u e t(v) e) a
    P    = Πu:B. (e→u e t(j) e) → e
    Z(u) = p u (λd:e.k u e)
    F(g,u,n) = (b, Z(u))           L = B→e→e
    M = Wᶠ₀ b Z(b)                 Γₐ = k:K(a), p:P.

Γⱼ → Γᵢ contracts j to i once in k's declaration. Both contexts are R-valid by exact substitution at j and reduction of the assigned input D₀ to Y in K(i). M is independent of t. It has R sort e in Γⱼ since k u e has assignment u e t(j) e, so Z(u):e. Thus M has D sort e in Γᵢ by context conversion. There k u e has assignment u e t(i) e. For u=b this reduces to e, as does the corresponding type in p's domain. Both actuals are normal and R-typed in both contexts. One pass returns exactly b,Z(b).

**Why the shortcut at b is insufficient.** Typing both actuals still leaves the recursive function to type. In any R-typed reduct, case 2 descends to a strictly smaller typed body, so eventually case 1 supplies the tagged binder. Here its body still contains the literal

    λu:B.λn:e.(c Δ′ y′ w′) b (p u (λd:e.k u e)).

The head c is bound, and Z(u) is normal. Neither an outer substitution nor a step inside the binder can replace this u by b. Thus inversion types Z(u) under a fresh u:B. This reads a subproof and never reverses substitution at Z(b).

Invert introduction. Every body assignment reduces from u e t(i) e by lookup and [first-product projection](../research/claims/C038.md#1-the-descent-test). Since u is neutral and B normal, sorting that assignment forces a reduct of t(i) at e. [Drop unused declarations](../formal/FrontierResearch/Thin.lean#L116-L131). Conversely use such a reduct in the assignment of k u e. Join with p's input via t(j) ↠ t(i). This types Z(u), hence M:e as written.

Thus **universal EP holds iff M has an R-typable reduct in Γᵢ for every such finite specification and t**. A failure supplies a negative t by C106 in Ω⁺. Keep the finite support of its proof and the two e clauses. Any repair would work in Ω⁺ too. The same test works separately in ★. What remains is whether t(i) always recovers e.

## Replay and limits

Run `python3.12 -B experiments/route-a-closure/buffer.py` with assertions (Python 3.12.5).

* Six updates at stages 0…2, including recursion and functional inputs. At 156 head prefixes two steppers agree on 4,110 compatible changes. 3,060 matched the suspended operand normal forms and 1,050 the opening or its next step. Open extraction also tested with a divergent subterm.
* All 288 maps on 1…4 states, all pairs, offsets 0…2. Graph iteration and β-normalized Church selectors agree. 7,638 meet and 5,430 repeat apart. For the chain ending at state n compare first and last via k (h S) with both declarations closed by products. Replaying a common reduct settled all 3,072 previously unknown checks positively.
* All 1,024 eligible two-sort tables and [1,024 cyclic samples](../experiments/route-a-closure/hunt.py#L12-L24) each for three and four sorts, seed 230136 + sort count. All 27,648 pairs using the nine [predicates](../experiments/route-a-closure/dependency.py#L96-L114) passed on both data and M in both contexts.
* Separately vary a dummy sort and four bodies calling g under a binder using the [declaration test](route-a-bound.md#one-occurrence-in-one-annotation). Of 36,864 trials, 35,327 had the R source. All five checks per accepted trial passed on three open operators and two changed full calls. Raising the per-lambda limit from 16 to 64 resolved 164 unknowns. Limits include 40,000 queries, 96 batch head iterations and 24,000 nodes per bounded operation.

No counterexample. The test leaves open calls with dependent input domains. Search for an open update that loses its required type there.
