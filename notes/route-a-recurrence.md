# A recurring projection forces two copies of the next type

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Search](../experiments/route-a-closure/recurrence.py) · Informal, historical EP open.

Try to feed a non-normalizing type back to one fixed declaration h. Even if the body keeps doing this, ordinary typing also forces a convertible copy **inside the domain** at every step. The two copies can be exposed at different times. Testing only one direction misses conflicts, and this test can miss a conflict on every proper subset of the starting types.

## The candidate

Use [D and R](../research/problem.md) in any PTS. Start with a D-sorted expression. Repeat this exact move at the first weak-head product, without reducing inside it. Keep all binders fresh.

    P = Πk:K. k (λd:L. y a₁ … aₙ)    ↦    Z = aⱼ

Require y's declaration convertible to Πx₁:A₁.…Πxₙ:Aₙ.xⱼ with 1 ≤ j ≤ n. Allow different choices at each step. At each move let L reduce to a sort r such that for every axiom r:p and rule (p,q,s), no axiom starts or ends at q. Only a literal product can have D type q by [generation and application correctness](route-a-spines.md#which-paths-would-refute-ep).

An infinite run would refute EP at P with its ordinary sort. Both endings there need the exact R sort. Invert R at the lambda. Formation requires a smaller proof sorting the body assignment at such a q. That assignment is a reduct of the type computed by applying y's declaration to the arguments, using first products. Open the telescope first with variables. It exposes n products then the bare xⱼ by head standardization. These steps commute with supplying the actuals. So the computed type takes head steps **to Z**, and every product reduct lies below Z's first product by [factorization](../research/claims/C038.md#1-the-descent-test). The rigid heads k, λ and y persist under reduction. Repeat inside the smaller proof as in [strict descent](route-a-spines.md#which-paths-would-refute-ep). No R subject reduction is assumed.

## Two directions at each step

**Domain.** By D lookup and application inversion K exposes Πu:A.B. The argument's introduction forces A to be convertible to Πd:L.C, with C convertible to Z by the projection calculation. Thus A exposes Πd:L′.W. Product injectivity gives L′ ≡ L and W ≡ Z after inserting an unused k on the W side. Since L reduces to r, so does L′. Both exposed products are D-sorted by ordinary subject reduction and inversion from K. Hence W has one of the required sorts q and is **already a written product**. Nothing requires B to be constant.

**Who can recur?** Some reduct of Z omits k by confluence with W. That k can never be a later y. Indeed on any reduct the next first product is a reduct of the original first product. Its rigid spine retains the same head and a reduct of the selected argument. Induct to any proposed later occurrence. No reduction or passage to the next argument can reintroduce a missing older name. Even the current y cannot equal k. In that case the type of the outer k call would convert to its lambda argument for n = 1, or to a product for n > 1. Neither converts to the required sort. A d cannot head such a projection since L reduces to a sort. Thus **every** y belongs to the initial context, strengthening [recurrence](route-a-spines.md#projection-rules-out-permanently-changing-heads) for this pattern.

**Follow either copy.** From any term convertible to P expose the first product. For direction 0 go into its body. By successive weak-head exposures find k applied to one argument, a lambda at that argument and the y spine of length n in its body. Select argument j. For direction 1 go into its domain, expose the two products as above and take W. Finish either move by exposing the child's first product.

These are raw comparisons. Match fresh k,d by depth, leaving k unused on the domain side. Confluence and head standardization give each exposure, since a product, lambda or variable spine in a common reduct forces that head and arity. Projection through these heads gives children convertible to Z. By induction, at every depth b the 2ᵇ positions have mutually convertible products. Positions are disjoint, since the two directions enter different children and further reductions are local to the chosen position. This requires a full binary tree even from a single infinite body path.

If the starting term is D-sorted, each reached product is D-sorted in **its own** context by ordinary subject reduction and inversion. On the body side this includes reducing to the lambda and y spine, then inverting the argument typing. The y declarations remain the original ones. Hence the domain argument above applies at each such product, even if the body spine first needed reductions. We compare W under d:L′ to Z under k:K,d:L only as raw terms with aligned names. No D typing of an arbitrary convertible presentation is inferred.

## A finite test that rules out infinite runs

Take any finite nonempty family of such convertible products, for instance one level. Take **one** common reduct J by confluence. A direction is covered if some member already has all required heads, including the child's product, written before any exposure along that direction. It also suffices if a different member supplies each head, testing each just after the preceding heads have been exposed.

At each position the written head persists in J. For the other members the first weak-head result reduces to this very subterm of J. The [C038 head-step argument](../research/claims/C038.md#1-the-descent-test) works unchanged for a lambda or a variable spine as endpoint, since neither admits a head step. Project to the required child and repeat. In particular the resulting family of first products has a common reduct at a **strict subterm of J**. No fresh join, extra reduction inside a first product, or replacement by a convertible term is allowed. Hence no infinite word of covered directions is possible. The same proof works for plain products with directions 0 and 1 just codomain and domain.

For a finite graph, a state encodes a class with guaranteed written heads and exact successor classes under these exposures. Starting from {0}, iterating the union of both images gives the successive levels. From any level keep **all** successors in one covered direction, even those needing reduction. A cycle reachable by these covered choices contradicts the bound. This uses no equality between terms at different depths.

Example with rows (body, domain) = (0,1), (0,2), (1,1). Only state 0's domain and state 2's body are written. Level {0,1} takes the domain to {1,2}, then the body back to {0,1}. Either direction alone stops from every level. A raw selector applied to itself realizes all three rows, but self-application at e already fails D.

## An obstruction of arbitrary arity

Here are actual non-normalizing types where the test on the displayed roots needs **every** root. Use sorts e,r,q with only e:e, r:r and (e,e,e), (e,e,q), (r,q,e). For n ≥ 2 use plain products with states Uᵢ,Vᵢ modulo n and a sink.

    Uᵢ --0--> Vᵢ --1--> Uᵢ₊₁

Every unshown edge goes to the sink. Only the two shown edges at i = 0 are written. From all U's the alternating word 0101… is covered. A wrong direction sends the entire group to the sink. Any missing U rotates the gap to index zero, breaking coverage. This lower bound is for this test at these roots. Conversion itself is pairwise.

**Realization.** For m = 2n+1 let Sel take m arguments of type e and return e. Let sᵢ be its ith projection, A = Sel→e. Given Y:A define Bᵢ(Y) as an arrow from child 1 to child 0. For an edge to j write Bⱼ(Y) itself if marked written, otherwise Y sⱼ. This terminates since written edges are acyclic. Each Bᵢ has both R sorts e,q. Put F = λY:A.λs:Sel.s B₀(Y) … Bₘ₋₁(Y).

Use [C018](../research/claims/C018.md#a-loop-with-a-visible-identity) with Δ x = E x → A and this F. Its calls Hₜ have R type A and Hₜ sᵢ exposes exactly Bᵢ(Hₜ₊₁). For typing, write p[t] for t applications of ⁺ and dᵗ for t shifts in that notation. As in C018, cₜ has type Πp:P U. J(p[t]) → p(dᵗ Ω), by applying cₜ₋₁ to p⁺. The inferred type of hₜ is Πx:U. σ(dᵗ x) Δ → E(dᵗ x) → A, obtained by repeated precomposition. It joins J(Δ[t]) by shifting σ. Likewise E(dᵗ Ω) reduces to the type of cₜ₊₁ using σ Ω p ↠ J(p⁺). This types the final call. The head computations are unchanged.

Starting at Bᵢ(Hₜ), a written edge gives Bⱼ(Hₜ) immediately. A delayed edge gives Hₜ sⱼ, whose **first** product is Bⱼ(Hₜ₊₁). The graph forgets t. It never assumes successive H's convertible. Arbitrarily deep exposed products preclude a normal form by confluence. Counting delayed edges as written would reject even a type against itself, using just one state and two delayed loops.

**Typing verdict.** Take Dᵢ = B_{Uᵢ}(H₁), h:ΠX:e.X and n copies of the same domain in K.

    K = (r→D₀) → … → (r→D₀) → e
    Πk:K. k (λd:r.h D₀) … (λd:r.h Dₙ₋₁)

Each lambda has R type r→Dᵢ since Dᵢ:q. Ordinary typing of the whole product forces Dᵢ ≡ D₀ for every i by inversion. Conversely any such join already gives R at both e and q. Reduce the assigned lambda types and k's assigned domains to agree, without needing to sort the common reduct. But the alternating word proves no joint reduct exists. This family **fails D**. Repeating one state instead succeeds in R.

## Falsification and limits

Run `python3.12 -B experiments/route-a-closure/recurrence.py` (3.12.5). Enumerate all labeled two-direction graphs on up to three states reachable from 0, with acyclic written edges. Compare subset elimination with direct enumeration of words of length 2ⁿ−1, the number of nonempty subsets. Classify at any level in the order shown. The last column overlaps the preceding counts and requires the whole state set to occur as a level.

| States | Body alone | Domain among remaining | Only mixed | Unknown | All needed |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 | 0 | 0 | 0 | 1 | 0 |
| 2 | 8 | 8 | 0 | 31 | 16 |
| 3 | 2,378 | 1,554 | 120 | 2,396 | 552 |

These counts concern graphs, not how many PTS terms realize them. Test the alternating graph for n = 2 through 12. Check the typed realization for n = 2 through 4 and the one-state control at two depths, 44 state instances. Compare two substitutions, check literal versus delayed children and 20 repeated-state positive controls at both sorts. The ordinary exclusion is the argument above.

A literal R enumerator checks 64 ways to delay six positions under binders. All start at both sorts. For all 2,080 unordered pairs including repeats, inspect every common reduct, 32,708 checks. Keep d and an older variable on both sides. Another test lets k occur but disappear in Z. Keeping k in every reduct instead blocks D by the domain argument.

Limits are 5,000 states per finite reduction closure, 128 explicit and 96 checker head iterations, 32 assignments per lambda, 100,000 queries and 320,000 syntax nodes. The default 24,000 nodes missed a positive control already at n = 2. A limit gives no exclusion.

This does not cover arbitrary EP failures. Even on these paths, can a typed recursive call delay both directions often enough that **every** finite family runs out of coverage?
