# What would a repeated result type buy us?

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Search](../experiments/route-a-closure/seed.py) · Informal, for review. [Historical EP](../research/problem.md) remains open.

**Finding.** Even a finite sequence of alternating calls returning to the same result type modulo β would give a uniform fixed point in the annotated one-sort calculus. This works at every positive distance, even after a particular substitution that discards the callback. Conversely such a fixed point would give repetitions at every positive distance on examples where the calls stop and R succeeds. The search needs evidence about the continuing calls themselves.

## Try to break the cycle test

In ★:★ with (★,★,★) fix h:ΠX:★.X and g:ΠX:★.(★→X)→★. Use ordinary D and reduction-only R. The [two-call search](route-a-retention.md#what-would-settle-the-problem) seeks a D-typed m(T,U) = (h T)(h U) with infinitely many moves

    T ⇝ Πa:V. g E (λd:★. a (h Z))        (T,U) ↦ (U,Z).

Stop at the first weak-head product, with no steps inside. Retain the fresh a,d. In an R typing of λw:★.m(T,U), the introduction must sort an assignment of the call. Its rigid g spine forces a smaller introduction for the next call under the corresponding substitutions. [First-product projection](../research/claims/C038.md#1-the-descent-test) preserves this for independently reduced arguments. An infinite run would exclude both historical endings.

* Replacing g by λX:★.λk:(★→X).X reports a repeated type at **every** pair of visits in the 340 finite controls. All of them stop.
* Instead put F(X) = X → (X→★) → ★ and G = λX:★.λk:(★→X).F(X). The raw term Q Q for Q = λx:★.F(x x) contracts to F(Q Q). It already fails D at x x.
* A typed imitation using [C018](../research/claims/C018.md) gives the same observation at **every finite depth** but no return modulo β. See below.

## A necessary condition that also detects even periods

Start with any finite prefix of the search. For the calculation only, substitute a := h U and d := ★ at each move, in telescope order, using the already substituted U. Let Bᵢ denote any D assignment of the resulting call at position i, including the first call after the last move. All comparisons are back in the initial context, up to fresh names and weakening. These assignments exist, are sorted and are [unique up to β in this one-sort system](../research/claims/C015.md#a-sufficient-hypothesis-for-restoring-sort-names). Write ≡ for β conversion.

1. Assume the already substituted call types in D. The head contractions commute with these substitutions, fixing fresh a,d. Lookup and application give h T and h U assignments T and U up to conversion. Hence V ≡ U by product injectivity. Ordinary subject reduction sorts the displayed product, so inversion sorts V. Convert h U to V and apply typed substitution under the fresh d:★. The return assignment is convertible to g E′ (λd:★.(h U)(h Z′)), with a substituted in E,Z. Inverting g and the lambda gives the new body type E′. Substitute ★ for d. As d was fresh for E′, the next call has type E′. This proves the assertion by induction using ordinary subject reduction, substitution and correctness of types. No substitution is made in the raw search.
2. Replace g by G **throughout these assignments**. This is a typed substitution. Write Aᵢ for the results. Each step gives Aᵢ ≡ F(Aᵢ₊₁). In particular a later return Aᵢ ≡ Aⱼ with j > i gives Aᵢ ≡ Fʲ⁻ⁱ(Aᵢ). Comparing the original B's is sufficient too.
3. More generally put A = Aᵢ, X = Aⱼ and n = j−i > 0. Suppose there are D terms s:A→X and r:X→A with r(s a) ≡ a at a fresh a:A. Equality up to conversion allows the two identities. Close h by the [C018 construction](route-a-active.md#programs-and-finite-tests) at result ΠX:★.X with identity operator, using the original unmarked machine. Equivalently take Δ x = E(x)→(ΠX:★.X) and return the inner call itself in its handler. Indeed c Δ y has type Δ (d x), reducing to E(d x)→(ΠX:★.X), and the [same two shift equations](../research/claims/C018.md#why-the-initial-type-is-legal) give S c : E(d x) up to conversion. The final application c₀ Δ h₀ (S c₀) therefore has the desired type. This closing substitution is used only on the equations. It need not preserve the original moves. We now have closed terms with A ≡ Fⁿ(X) and the same equations.

Here is the reason for keeping both occurrences of X in F. For n ≥ 1 encode f:X→★ in Fⁿ(X) and decode it on x:X as follows, with application associating left.

    e₁(f) = λx:X.λk:X→★. f x         p₁(w,x) = w x (λ_:X.★)
    Y = Fⁿ(X) = F(C)                  u = λc:C.λk:C→★. k c   : Y
    eₙ₊₁(f) = λy:Y.λk:Y→★. k (eₙ(f))
    pₙ₊₁(w,x) = w u (λv:Y.pₙ(v,x)).

These terms type by the displayed arrows. Induction gives pₙ(eₙ(f),x) ↠ f x. With ordinary conversion at the sorted types, set

    I(f) = eₙ(λz:X.f (r z)) : A       for f:A→★
    P(w,a) = pₙ(w,s a) : ★            for w,a:A.

Then P(I(f),a) ↠ f (r (s a)) ≡ f a. This is pointwise. The function λa:A.f a need not β-convert to f. Given any closed ordinary φ:★→★, put v = λa:A.φ (P(a,a)). The closed term H = P(I(v),I(v)) has sort ★ and H ≡ v (I(v)) ≡ φ H. [C023, statements 2 and 3](../research/claims/C023.md) now gives a closed ordinary Z:ΠT:★.(T→T)→T with **directed** Z T f ↠ f (Z T f) for all raw T,f. C023 first specializes φ to its type constructor E_★, then builds the directed operator from that type equation.

Thus an infinite run either gives this fixed point or has infinitely many distinct Aᵢ, with no earlier one a retract of a later one. This is a condition on actual β comparisons. Merely computing the same labels in a finite search is insufficient.

## The converse can stop after exactly n moves

For L:★ take the [finite construction](route-a-pass.md#forced-copying-for-an-arbitrary-number-of-visits) with an arbitrary last result. Use syntax with the arguments already substituted.

    X₀ = ★                       C₀(v) = L
    Xᵢ₊₁ = Πx:Xᵢ.Cᵢ(x)          Cᵢ₊₁(v) = g (Cᵢ(h Xᵢ)) (λd:★.v (h Xᵢ))
    Rᵢ(L) = Cᵢ(h Xᵢ).

For R-sorted L, induction gives R sorts ★ for Xᵢ, Cᵢ(v) under v:Xᵢ and Rᵢ(L). Indeed v (h Xᵢ) for v:Xᵢ₊₁ has assignment Rᵢ(L), sorted by exact substitution. Thus λw:★.m(Xₙ₊₁,Xₙ) has R type ★→Rₙ(L). The call assignments along the run are Rₙ(L), …, R₀(L). It stops at X₁ because its body L does not mention its binder.

Now assume the **ordinary** Z above. Fix any n ≥ 1. The function Φ = λL:★.Rₙ(L) types at ★→★ by the open calculation. Take L₀ = Z ★ Φ. It has D sort ★ and L₀ ≡ Rₙ(L₀). By [identity insertion](route-a-completion.md#certify-the-ordinary-side-first) take an R-sorted L reducing to L₀. Thus L ≡ Rₙ(L) **before replacing g**. This proves the converse for a finite prefix with repeated result type, even requiring an R proof of the whole displayed subject. It does not construct Z or equate the two input pairs.

## False positives with an infinite tail

Instead let L = W₀, the [inlined C018 loop](route-a-overlap.md#test) for the normal template F. Here Wᵢ ⇝ F(Wᵢ₊₁). After replacing g by G the results Rₘ(L) reduce to Fᵐ(W₀). Each can expose any finite number of F layers. But a common cut at index j gives Fᵐ⁺ʲ(Y) for one variable Y. Distinct m give distinct normal forms. The [suspension argument](route-a-overlap.md#what-remains-at-the-end-of-a-finite-reduction) applies since the open expressions are normal and the hole survives. It rules out conversion, without ruling out arbitrary retractions.

At n = 2 with ★ written 0, the search finds historical endings in exactly 1,088 of 4,096 two-sort tables. All other tables fail even ordinary typing of this subject.

* As [in the table search](route-a-tables.md#searching-whole-families-at-once), extract necessary axioms and rules for W₀:0 by normalizing the assignments at lambda sites. Check R in that generated table. Projecting its 278 facts gives 1,416 tables, matching a separate R check. Lookup at the bound handler in c₀ forces W₀'s only possible literal to be 0. The two initial arguments give Δ Ω, and consuming the last one gives 0.
* The normal h,g declarations must be valid and h 0 forces 0:0. This leaves 1,160. In the subject, h X₁ requires the written X₁ = 0→W₀ at 0. Thus 0:s and (s,0,0) are necessary for some s. Exactly 1,088 remain. Direct positives match this set bit for bit. The cap alone left 1,120 unknown.

## Replay and limit

Run `python3.12 -B experiments/route-a-closure/seed.py` on Python 3.12.5 over `830f1266`.

* 340 typed pairs, 1,592 result types, 2,996 false equalities with the first substitution. Independent literal checks on 20 short pairs and a case where Z uses both local names. The raw cycle fails. Eight C018 stages have distinct normalized last operands. At n = 4 all ten pairs agree at depths 4, 6 and 7 and split at each of the cuts 0, 2 and 7.
* All 4,096 two-sort tables on three inputs, with 1,256 and 1,216 positives on the finite controls at lengths 1 and 2. The literal checker agreed at length 1. The 1,088 count uses the separate D filter above.
* Encoders and decoders through n = 9, 261 contractions checked with two substitutions. Independent literal typings through 4. With s and r free, the diagonal computation reached v (r (s (I(v)))) through 5. No η step or retraction equation was used in that test. Open Φ and its applications with a **variable** in place of Z through n = 4. These tests assume no fixed-point equation. The initial 20,000-query limit stopped at 9. A 60,000-query run used 33,804 for the retractions. An open-operator pilot through 6 hit a limit beyond 4. The run uses 500,000 nodes after the original 24,000 limit stopped the looping test. Head limit 96, literal closure 5,000. Limits mean unknown.

**Next search.** Test programs with genuinely changing result types. A finite state search merging the above β classes needs an argument for each merge. No unconditional fixed point, infinite typed run or solution of EP has been found here.
