# Which contractions can force an infinite path?

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Test](../experiments/route-a-closure/front.py) · Informal. Historical EP remains open.

**One parallel step in any PTS.** From a reduction-only proof one can contract any selection of existing redexes, including nested ones, whose arguments have no variable-headed reduct. The result cannot have an infinite guarded path as written. This covers all lambda, product and sort arguments, and arguments diverging at the head. It makes no R subject reduction assumption.

The quantitative bound can fail for one neutral argument or two successive lambda arguments. At any fixed height j+1 there are terms of size Oⱼ(n) using Oⱼ(n) source R rules whose outputs need a tower of j+1 twos above n in **every** R proof. Here each assignment reduction counts as one rule, regardless of the length of its witness. The examples still admit historical EP.

## Test the claim on a neutral argument

Use [D and R](../research/problem.md) and the [observer tables](route-a-observer.md#how-to-keep-a-single-variable). Take a with a:a, C = a→a, t = λx:a.x and H : ΠF:(C→a).F t as there. Choose a guard r. Write ↠ for compatible beta reduction. For A,V of sort a with a common reduct, try

    K(A) = (r→A)→a          P(A,u) = Πk:K(A).k (λd:r.u)
    (λx:A.P(A,x)) u     →    P(A,u).

Here A must also have a terminal sort, and u needs an R assignment joining A. If u is neutral with computed type V, the first product of V can be very different from A. The source can check the join by reducing assignments. The output lambda needs to sort an assignment of u. Can this force an infinite descent?

## What the search measures

Use the [original retained declarations](route-a-spines.md#which-paths-would-refute-ep), with [the weaker guard](route-a-observer.md#what-forces-a-smaller-proof). A neutral is a **written** variable spine y a₁ … aₙ, including y alone. Compute its return from the declaration of y, exposing the first weak-head product before each argument and substituting in the codomain. A guard r requires that every axiom r:p and rule (p,q,s) have q terminal, meaning no axiom starts at q.

For L(m) scan m as written, even at the first move. Descend only through either child of a binder and arguments of neutrals. Retain binders. At λd:B.u with B ↠ r and u neutral, move to the first weak-head product of its return. A missing product gives no move. Take the supremum of all finite path lengths. This is the retained-context version, without opening by boxes. Moving to a reduct, also in the declarations, cannot decrease L. The selected address persists, and [projection](../research/claims/C038.md#1-the-descent-test) puts each new first product below the old one. Extending a context by unused declarations does not change L.

## A restricted parallel reduction

Write p ⇒ q for ordinary reflexive parallel reduction with contraction allowed only at an original redex whose argument has **no neutral reduct**. That case sends (λx:A.b) a to b′[a′/x] using b ⇒ b′ and a ⇒ a′. All constructors also have the compatible option. No newly created redex contracts.

* The argument condition persists under reduction and arbitrary substitution. If an instance has a neutral reduct, head standardization gives a finite head computation to a neutral. Replay it on the open term. Every open head step is still a step after substitution. Stopping at a lambda, product, sort or stuck nonvariable head cannot give the specified observation. Thus the open term also reaches a neutral. Consequently simultaneous substitution preserves ⇒, by induction.
* If u ⇒ v and u ↠ w, there is w ⇒ z with v ↠ z. For a single ordinary contraction commute down the two trees. At disjoint positions retain both. If the ordinary step contracts an ancestor, use substitution for ⇒ on the residual body and argument, including erasure and duplication. If the parallel step contracts an ancestor, retain that contraction on the ordinary side since its argument condition persists. Use the inner square and ordinary substitution on the contractum side. At the same redex use substitution for ⇒ on the ordinary side. Iterate on the ordinary path, retaining **one** parallel step.
* Merely starting as a non-neutral is insufficient for this square. With u = (λz:a.a→z) ((λv:a.v) x), contract the outer step on one side and the inner on the other. The second endpoint cannot take the remaining step under that weaker policy. The first remains a product.

## Bound with arbitrary implementations

In a valid context, take an R proof π of Γ ⊢ m:T, a step m ⇒ m′, and an ordinary typed substitution σ from Γ to Δ. Require L of each image at most a finite b. For a neutral image of y:U, require the following alignment. For some U ⇒ U′, if U′σ exposes a product, its first product must be reachable from the image's computed return. The identity substitution in the same context qualifies. Non-neutral images need no alignment. No R typing of the images is required.

By first-product projection this condition covers **every product reduct** of U′σ. It allows all ordinary reductions after ⇒, including contractions left untouched there. Extending σ at a fresh variable leaves each earlier U′σ unchanged since reduction introduces no free variables. The earlier computed returns and path lengths are unchanged by weakening, too. Hence only the new image needs checking.

Then **L(m′σ) ≤ b + the number of lambda introductions in π**. Simultaneously, if m′σ is neutral, the same alignment holds for its return with T in place of U.

Induct on π, treating lookup and axioms as leaves in valid contexts. Pushing weakening to those leaves in this presentation adds no introductions. The variable case is exactly the hypothesis. Sorts have no moves. In a final assignment reduction T ↠ W use the square to transport T ⇒ T′ to W ⇒ W′ with T′ ↠ W′. If W′σ exposes a product, projection from T′σ gives the required alignment.

* At a binder with A ⇒ A′, extend the substitution by the fresh variable declared at A′σ. It has D type Aσ by conversion, length zero and the required alignment. Bound both children by induction. At a product this suffices.
* At an application kept as an application, apply induction to **both** children. Every scanned site is in a child, including all arguments of a neutral. Take the maximum of the bounds. If the result is neutral, its function is neutral. For the original function assignment Πx:D.E the inductive target is Πx:D′.E′ after ⇒. The first product of the computed function return reduces to its instance. Substitute a′σ and use E[a/x] ⇒ E′[a′/x].
* At a contracted application invert the original typing of the literal lambda. Its body has a subproof at B under x:A and Πx:A.B ↠ Πx:D.E for the product used. The induction for a gives a length bound for a′σ. It has D type Aσ by ordinary soundness, reduction and conversion. It is non-neutral, so extend σ by it with this increased bound. Apply the body induction. The two subproofs are disjoint, so their introduction counts add. For a neutral result use the square on B ⇒ B′ and B ↠ E to obtain E ⇒ E′ with B′ ↠ E′. Apply the same projection argument after substitution to E′[a′/x].
* Finally consider a move at a lambda root. Its original introduction has a body proof at W and formation subproofs for A:p and W:q under the binder for W. Since A′σ reaches r, ordinary substitution and subject reduction give r:p, so q is terminal. Then W is **literally** a product or a sort. In D, [application correctness](../research/claims/C019.md#1-applications) or lookup would sort the terminal q, even for a redex. A lambda needs a product assignment up to conversion, impossible at q by confluence. The new neutral body still has ordinary assignment Wσ in the extended substitution. Its computed return is convertible to that assignment by [spine readiness](route-a-spines.md#which-paths-would-refute-ep). As the return exposes a product, W cannot be a sort. Body alignment therefore puts the translated W′ for some W ⇒ W′ below the next first product. Persistence and induction on the separate W:q subproof bound the rest. Charge the move to the original introduction.

In particular an unbounded run excludes every R typing of every reduct by the identity cases. At a D literal sort this excludes both historical endings. For a recursive program cut out any collection of pending calls represented by a D substitution of redex-headed expressions. These all have L = 0 and need no alignment. If the resulting **open** template has any R-typable reduct, the original instance has bounded L by persistence. The bound also applies to any single such parallel development of the R-typable reduct before instantiation. No restriction on return computations, arity or dependencies is needed. The initial product must already be reached when applying this test to a run starting there.

## Why the projection cannot simply iterate

Take A = C→((λx:C.λy:C.λz:C.C) t t t) and V = C→C. Put u = [box₀(V)](route-a-observer.md#how-to-keep-a-single-variable), with computed return V. The term

    (λg:C→A.g t) (λ_:C.u) → (λ_:C.u) t → u

has R type A before the two steps by joining at C→V. Both arguments are lambdas. Every two-round descendant of A still has an application in its body, as each round can contract only one of the three successive head calls. The normal V cannot reach any of those products. Thus the simultaneous alignment conclusion with two rounds fails. The endpoint still has R type V.

## How badly the bound can fail

Define M(V) = P(V,H (λf:C.f V)) and F(v) = M(C→v). For v:a in R, C→v forms at every sort, so F(v):a directly. M returns V after applying the identity. The heads in P and M are rigid. Thus L(C→F(v)) = 1 + L(C→v) for these terms using fresh, unused parameters. Put

    S = λk:C.λv:a.k F(v)      I = λv:a.C→v
    A = C→(Rₙ t a)           T = Rₙ I a          u = H (λ_:C.T).

Use C₀ = C, Cᵢ₊₁ = Cᵢ→Cᵢ and Dᵢ = λp:Cᵢ₊₁.λx:Cᵢ.p (p x). At level zero Rₙ is D₀ iterated n times on S. At fixed level j > 0 iterate Dⱼ n times on Dⱼ₋₁ and apply to Dⱼ₋₂,…,D₀,S. Thus Rₙ:C→C iterates S a total of N times, where N is n with j+1 successive applications of k ↦ 2ᵏ. All these typings are direct in R.

To check the **exact syntax** reached by head steps, fix fresh k. At level zero let p represent b if for every v the call p v reaches k (Fᵇ(v)) by head steps. At the next level a representative of an endofunction maps representatives to representatives by application. At every level an initial head reduction can be prepended, by induction. Now k represents zero, S represents successor, and Dᵢ represents squaring by composition. This proves Rₙ k v reaches k (Fᴺ(v)) with the argument still written exactly so. Supplying k preserves this prefix. Thus T has **first product** V = C→Fᴺ(a), and A ↠ V by reducing inside. V has every sort by formation. The raw return of u also has first product V. Here L(A) = L(u) = 0, since the calls inside are headed by redexes. P(A,u) has length N+1.

The opening redex has R sort a. Give u its computed assignment E₀ = (λ_:C.T) t and reduce it and the function's assigned domain to V. The output also has R sort a by introducing at r→V and reducing k's domain to match.

**Attempted shortcut.** Could the output introduce at r→E₀, then reduce the assigned type? Formation would force E₀ to have a terminal sort. It is an application, so this is impossible. More generally any assignment used to introduce this lambda must reduce from E₀ and have a terminal sort. It cannot be a sort by confluence with V, so it is a written product below V by projection. Its separate sorting proof costs at least L(V) = N introductions by the bound with the identity step and substitution. The outer introduction costs one more. For two **successive** lambda arguments use

    (λg:C→A.P(A,g t)) (λ_:C.u)  →  P(A,(λ_:C.u) t)  →  P(A,u).

The second redex is new. In the source type the argument at C→E₀, then join at C→V. Here C has a sort unrestricted in the first slot, so the assignment E₀:a suffices. In either source the separate proofs before the final join use a fixed number of copies of the linear iteration typing. Equivalently type those pieces with a fresh Rₙ:C→C then substitute its proof exactly. Only assignment reductions need the large join. This proves the rule-count separation, with no claim about explicit witnesses.

## One fixed input

For a non-normalizing control take the [modified C018 calls](route-a-observer.md#recursion-in-every-table) Wᵢ:C with operator λX:C.λw:a.F(X w). Put Bᵢ = C→Wᵢ a and D(v) = C→M(v). Then Bᵢ reduces inside to D(Bᵢ₊₁). Set A = B₀, Vₙ = Dⁿ(Bₙ) and uₙ = H (λ_:C.(λ_:C.Vₙ) t). Thus A ↠ Vₙ and u₀ ↠ uₙ. Each Bᵢ has all R sorts by the call typing below and formation, as does Vₙ. Use the same joins as above. The one fixed R-sorted P(A,u₀) has R-sorted reducts P(A,uₙ) of exact lengths n+1. Each uₙ has length zero. Long runs in **different reducts** do not give an infinite run in one.

For clarity, use the [C018 notation](../research/claims/C018.md#a-loop-with-a-visible-identity) with the extra C argument as linked above. Write pᵢ for i applications of ⁺ to p. In R use

    cᵢ : Uᵢ = Πp:P U. J pᵢ → C → p (dⁱ Ω)
    hᵢ : Πx:U. σ x Δᵢ → C → E (dⁱ x) → C.

At zero these are the two modified introductions. For the induction substitute p⁺ or d x, respectively, using (p⁺) z ↠ p (d z) and σ (d x) p ↠ σ x (p⁺). The displayed products form directly as at zero. In particular C → p z may take a terminal sort. Thus J Δᵢ reduces to the displayed type of hᵢ, and E (dⁱ Ω) reduces to Uᵢ₊₁ by σ Ω p ↠ J (p⁺). So cᵢ Δ hᵢ t has assignment Δ (dⁱ Ω), reducing to Uᵢ₊₁ → C. Apply it to cᵢ₊₁. This avoids any assumption of R subject reduction.

## Replay and limits

Run `python3.12 -B experiments/route-a-closure/front.py`. Compare parallel squares against [full compatible closure](../experiments/pair-witness/probe.py) and compare retained-context lengths with [box scanning](route-a-observer.md). Use 96 head iterations, 180,000 nodes and 5,000 terms per finite closure. Limits invalidate a case, never certify a negative.

* Of 38,670 raw source trials, the test checked 209,692 forks with a nontrivial parallel leg. All had the required square. The weaker test failed on the displayed example.
* On the 20 table and guard choices, 60 equally typed arguments and 20 failures of two-round alignment behaved as predicted. A delayed ordinary argument enabled a previously hidden guard in all 19 choices with a nonterminal target. In the remaining case the proposed parameter context is invalid. An untyped substitution of two head redexes even gives a false raw cycle.
* The two path evaluators agreed on 64 fixed-input stages, through length three on the four-letter tables and five on the full table. Full finite R enumeration rejected the proposed r→E₀ shortcut with T=C in all 20 choices and accepted C→E₀. The 100 tower tests at (j,n) = (0,0), (0,1), (0,2), (0,3), (1,1) give lengths 2, 3, 5, 9, 5 in each choice. These check the computations and component typings. The proof for arbitrary heights and the counts of proof rules are informal.

An initial attempt to enumerate assignments inside expanded non-normalizing stages exhausted the shared checker budget. The replay checks the open request with a variable for Vₙ and verifies the substitution separately. Its typing uses the displayed R formation argument.

**Open.** Does any single D-sorted term force an infinite path? The result excludes a whole class of sources but does not give R typings of their reducts. In particular [C106](../research/claims/C106.md) still needs an actual R-typed reduct.
