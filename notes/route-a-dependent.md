# When does every reduct still admit a repair?

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Tests](../experiments/route-a-closure/dependent.py) · Informal. [Historical EP](../research/problem.md) is open.

**If EP fails, one finite system has a family of closed terms with a single redex for which cofinal R sorting is Π₂-complete.** Only one Church numeral varies. Every initial term and every complete call on the chosen computation already has R sort e. The difficult quantifier is over *other reductions*, including reductions under binders.

Write Good(T) if every compatible β reduct of T has a further reduct of R type e. Include zero steps twice. Good is invariant under conversion by confluence. This also holds if we ask for any literal sort or for any R typing. Neither statement transports a particular R derivation across a subject step.

## Where the dependent test breaks

In ★ put b:e and V = (λu:e.u) e. Then (λX:e.λy:X.e) V b has sort e in R. Reduce the assigned second domain V to e. The only assignment of b is e and it cannot expand to V. This defeats the [exact argument test](route-a-buffer.md#exactly-when-a-reduct-types) for a normal telescope with a dependent suffix. Even downward matching at **whole calls** would miss the following obstruction.

Assume EP fails. [C106](../research/claims/C106.md#a-single-development) supplies v:D₀ ⊢R t(v):e with D₀ = J→J′, Y = J→J, i = λs:J.s. No reduct of t(i) has R sort e in the empty context. No reduct of t(s) has that sort under s:Y. Work in Ω⁺, or separately in ★ for failure there. Put

    j    = (λv:D₀.v) i        j:D₀ in R by reducing the assigned input
    Box(b) = Πz:e→e.z b       C(v) = Box(t(v))
    C₀ = C(j)                 C⋆ = C(i)           C₀ ↠ C⋆
    X₀ = C₀→D₀                X⋆ = C⋆→D₀
    Γ = r:C₀, a:C₀→Y          S = λu:X⋆.C(u r).

The context is R-valid. S:X₀→e in ordinary D by conversion. Any R typing of a reduct of Box(b) forces a reduct of b at e by inversion at z and [thinning](../formal/FrontierResearch/Thin.lean#L116-L131). In particular C(i) and C(s) have no R-typable reduct, even after adding valid declarations, by repeated thinning. Thus the annotation rules out R typing at every reduct of S.

No reduct of S a types either. Before contraction S is still required. After contraction the result is below C(a r), even if the body reduced first. Replace each neutral a r by s:Y. All assignments of a r are exactly Y by lookup, and no such occurrence can expose a lambda. The [projection induction](route-a-returns.md#separate-converse-for-reduction-only-typing) applies with this one leaf. It ignores local binders, so projection commutes with substitution for locals and acts on declarations and assignments too. This would give a typed reduct of C(s), impossible.

Use [C018](../research/claims/C018.md#a-loop-with-a-visible-identity) with Δ = λw:U.E w → L and the wrapped operator λg:L.G(g). Call its raw stages Tᵢ. Take

    L = ΠX:e.Πf:X→e.Πu:X.Πz:e.e        k = λ_:e.e
    G(g) = λX f u z. g e k e (z → f u)     (domains from L).

Here G is normal and has R type L under g:L. So Tᵢ:L in R by the [same application joins](route-a-data.md#a-computation-that-keeps-its-input-until-it-stops). In Γ,

    T₀ X₀ S a e   ↠   (λu:X₀.λz:e.T₁ e k e (z → S u)) a e.

The start has D sort e. On the right contract S u under the two binders. Now u r:D₀, giving C(u r):e by exact R substitution. Introduce both lambdas and reduce the assigned X₀ to C₀→Y for a. The result has R sort e.

No complete call has even separately R-typable reducts of all its arguments. The first needs S. Every later one carries S a inside the last argument under permanent arrows. In fact only the pause with u,z pending permits a repair. By [spine factorization](route-a-buffer.md#where-a-finite-reduct-can-stop) every reduct lies below some weak-head prefix by separate reduction of its head and operands. Before the step consuming S it remains an operand.

After consuming a the next call under λz has last input A₀ = z → S a. With z consumed start instead at A₀ = e → S a. Set Aᵢ₊₁ = Aᵢ → (k e). Throughout a weak-head pass the last operand is Aᵢ until it is replaced by Aᵢ₊₁. This follows by substituting the four inputs into G. Factorization applies to the call inside λz too.

Every independent reduct of Aᵢ still contains a reduct of S a, with the appropriate shift. At zero invert reduction of a product and take its codomain. At a successor take its domain and use induction. Invert the typing at the same positions and thin out the extra binders. This would type a reduct of S a, including when S has already disappeared by contraction.

Thus sufficiency of checking whole calls even for this fixed transition, on D-sorted starts of this form, would imply EP. Conversely EP types the start itself. This is conditional. A raw bad annotation alone does not work, since (λ_:Box(e e).e) a can discard it.

## A single redex can ask about all inputs

Fix any finite table with e:e and (e,e,e). Set H = ΠX:e.X→X and I = λX:e.λx:X.x. Choose any closed normal h with R type H→e. We will build Bₚ such that

> Good(Bₚ) ⇔ every reduct of Bₚ reaches some R sort ⇔ every reduct reaches some R typing ⇔ Good(h I) or program p halts on every input.

Use Church numerals N = ΠX:e.(X→X)→X→X and Bool = ΠX:e.X→X→X. Take a fixed closed normal q:Q in R where Q = N→N→N→Bool. The code p and counters are Church numerals. At p,n,r the test returns true for n = 0. At n = k+1 it returns true iff some s ≤ r certifies termination of p on k.

This is a bounded search on [Kleene's primitive recursive predicate](https://plato.stanford.edu/entries/recursive-functions/) (§2.2.2, Thm 2.3). Implement it in explicit System F by [iterating pairs](route-a-data.md#a-computation-that-keeps-its-input-until-it-stops) for primitive recursion. Take its typed normal form **in System F** by [normalization](https://pauillac.inria.fr/~remy/mpri/cours-sf.pdf#page=22) and the ordinary term and type substitution lemmas. Translate type binders as binders over e. Type arguments substitute syntactically, all translated types form at e and the typing rules translate directly to R. No R subject reduction is assumed.

Use fresh C018 stages for the following L,G. The names q,h in G are formal parameters. Write s(t) for the inlined successor λX:e.λf:X→X.λz:X.f (t X f z).

    L = Q → (H→e) → H → N → N → N → e → e
    G(g) = λq h v p n r a.
        q p n r (e→e)
          (λ_:e.g q h v p (s(n)) 0̄ Box(h v))
          (g q h v p n (s(r))) a.

G is normal with exact R type L under g:L. True erases a and starts the next input with a fresh Box(h I). False retries the same input with a larger bound and the same a. For the raw Tᵢ use the wrapped operator as above. Let Wᵢ be Tᵢ with its four operands normalized separately. By the [cell calculation](route-a-predicate-loss.md#removing-a-recursive-supply), with d complete development,

    Tᵢ ↠ Wᵢ = cᵢ⋆ Δ⋆ hᵢ⋆ cᵢ₊₁⋆      Wᵢ:L in R       d Wᵢ ↠ G(Wᵢ₊₁).

This calculation allows multiple occurrences of g under binders. A term of exact R type L is substituted at all occurrences, and the inserted neutral does not create redexes in G. In particular hᵢ⋆ inserts the neutral c Δ⋆ y (S c)⋆ for g in G. The only initial redex in Wᵢ is cᵢ⋆ Δ⋆. The [counter typing](2026-12-14-persistent-sorting.md#normalizing-the-operands) at zero has exact normal type K = Πb:P U.J b → b Ω⋆ in C018 notation, since J b is normal and the application of the induction hypothesis leaves b Ω⋆. K has R sort e. Below argsₚ stands for seven successive operands.

    argsₚ = (q, h, I, p̄, 0̄, 0̄, e)
    Mₚ = W₀ argsₚ
    fₚ = λu:K.u Δ⋆ h₀⋆ c₁⋆ argsₚ
    Bₚ = (λx:H.x (K→e) fₚ c₀⋆) I   ↠   Mₚ.

The three arguments of x are closed and normal. Replacing c₀⋆ by u:K preserves the same application proof, so fₚ:K→e. Thus Bₚ has R sort e and just one redex. This is [C092](../research/claims/C092.md)'s general three-argument test, with x used once. The extra suffix restrictions of its narrower test are not needed.

### Repair in every reduction order

Work from Mₚ. After any k parallel rounds [factorization](2026-12-14-finite-unfolding.md#what-must-happen-in-every-finite-test) gives a continuation to

    (dᵏ Fₖ)[Wₖ/g]       F₀ = g argsₚ       Fⱼ₊₁ = Fⱼ[G(g)/g].

Indeed each Wᵢ is an application, never a syntactic lambda, and the development condition is displayed above. Reduce Fₖ through k tests, normalizing the counters only and keeping each new box intact. It reaches

    g q h I p̄ n̄ r̄ A             A = e or Box(h I).

Join dᵏ Fₖ with this open result. The head is a variable. Every operand before A is normal, so only A can change. Refill with Wₖ. If Good(h I), repair inside the remaining box at e and apply. If p is total, finitely many further passes reach true, since each bound test stays true once it succeeds. Use Wⱼ ↠ G(Wⱼ₊₁), normalize the counters, and leave the fresh Box(h I) untouched. This gives a complete R-sorted call regardless of the incoming payload. The same exact typing works at every canonical complete call along the original run, even when p is partial.

### A permanent failure

Suppose p first fails to halt at k, and h I reaches z with no further R typing at e. Use T₀ argsₚ, convertible to Bₚ. Perform the initial reset at n=0 and all successes before n=k+1. Normalize the counters. At n=k+1 and r=0 reduce inside the new box to Box(z). Every later test is false.

Every subsequent deterministic weak-head state has **the whole Box(z) as its last operand**. Raw Tᵢ takes 6+2i steps to G(Tᵢ₊₁) before consuming data. The last binder passes a unchanged to the selection. For that selection first use two fresh variables instead of the branches and omit the final operand. The term reduces to the second variable, even with unreduced counters, by confluence and the numeral computation. [Weak-head standardization](../formal/FrontierResearch/WeakHead.lean#L32-L111) at a variable reaches that very variable. Substitute the branches in those steps and append Box(z) throughout. The retry is Tᵢ₊₁ with six inputs, so this is exactly another state with the same last operand.

By spine factorization every compatible reduct is an application with last operand a reduct of Box(z). No such operand has any R typing, since inversion would give a reduct of z **at e**. Other typings of z do not matter. This disproves even cofinal typability. The argument uses weak-head steps only on the **raw** stages. Conversion transfers the cofinality conclusion to Bₚ.

### Check against erasure inside a call

Lean 4.33.1 checked the following two implications by stdin over arbitrary tables and contexts. Let m ↠ n and Γ ⊢R n:T. Inspect every finite weak-head prefix from m, including length zero.

* `lastBoxType`. If each endpoint has form f Box(b), some b′ below b has R type e in Γ.
* `lastCarryType`. Suppose each endpoint has form f t. Build t from an innermost product with codomain a reduct of the shifted b, then zero or more products with the preceding tree as domain. Some b′ below b has an R type in Γ.

Apply [splitSpine](route-a-buffer.md#where-a-finite-reduct-can-stop) to the given path. The final operand of n reduces from the one at the selected prefix. Use product inversion as above, [application and lookup inversion](../formal/FrontierResearch/Pair.lean#L17-L53) for Box and [Thin.drop](../formal/FrontierResearch/Thin.lean#L116-L131) on the shifted operand. This needs no typing of the function at an intermediate stage. Both axiom lists contain only `propext` and `Quot.sound`. Input SHA-256 `4d71ed9a35a35dabf68cee0411e32faaa97e19e761d90aef2fd7659552c40fac`. The two prefix hypotheses for the specific programs and the rest of the reduction are informal.

## Global consequence and tests

If EP fails, C092 supplies h = λx:H.m with Good(h I) false in Ω⁺. Keep only the finite support of its R derivation and the two e clauses. Any repair over this smaller table would work in Ω⁺ too. The argument works separately for ★. For this h the set of successful p is exactly [TOT](https://math.berkeley.edu/~marks/notes/computability_notes_v1.pdf#page=72) (Prop 17.4). It is Π₂-complete. For the upper bound quantify over finite reductions and ask for a finite continuation and an R proof. For hardness, a program on k can search for a witness to any computable predicate with that k and a fixed parameter.

Conversely EP gives Good(Bₚ) by ordinary subject reduction at e. Thus EP is equivalent to the existence, **separately for each finite table and h**, of a computable test R₀ such that

    Good(Bₚ)   iff   ∃u ∀v R₀(p,u,v).

A candidate u need only survive every finite challenge v. In particular a computable sequence of guesses that eventually stays correct on each input suffices, by taking u as the stage after which all guesses are positive on a yes input. The test need not compute the stage.

Indeed TOT cannot have this Σ₂ form by [strictness](https://math.berkeley.edu/~marks/notes/computability_notes_v1.pdf#page=69). To see it directly, enumerate Uⱼ(p) saying that some u makes program j reject no (p,u,v) within any finite time. Pair v with a time bound to see the Σ₂ form. Every computable test appears via a program that rejects exactly when the test fails. Its diagonal complement ¬Uⱼ(j) is Π₂. A Σ₂ test for TOT would pull back along the reduction of that complement to TOT, giving an index for the complement in the same enumeration, a contradiction. Under EP the constant true test works. This differs from [testing one historical ending](route-a-data.md). Here all starting judgments already pass. The missing step is to find a lost reduct of h I or prove no such h exists.

Run `python3.12 -B experiments/route-a-closure/dependent.py` with assertions (3.12.5).

* A literal R checker tests the dependent mismatch and raw erasure. Over all 1,024 eligible two-sort tables and [1,024 cyclic samples each](../experiments/route-a-closure/hunt.py#L12-L24) at three and four sorts (seed 230136 + sort count), nine [predicates](../experiments/route-a-closure/dependency.py#L96-L114) gave 27,648 cases. All four calls passed at e in each case, including the partial repair and the next complete stage.
* A finite control tests n=0 or (p>0 and r>0), using h = λx:H.x (e→e) (λu:e.u) e. The script checks the first three cell pairs, their developments on the normalized side and 9,216 single-redex typings. Two substitutions agree through 1,215 head steps, with 13 resets and 23 retries on an injected raw Box(e e). That input has no D typing.
* Limits include 64 lambda candidates, 40,000 queries, 96 head iterations per batch operation, 24,000 nodes per bounded operation and 150 steps per directed pass. No timeouts. The computation uses the finite control. It tests the construction and supplies no lost h.
