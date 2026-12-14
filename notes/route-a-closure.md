# Route A. Testing both endings of historical EP

[Issue 136](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Rules](../research/problem.md) · [Checker](../experiments/route-a-closure/checker.py) · [Audit](../experiments/route-a-closure/audit.py)

A search hit requires an ordinary derivation **and** exclusion of every reduction-only ending. The checker tests the second condition for one judgment in a batch of finite specifications. Each bit represents one table. The input code lists the axiom pairs then the product triples in lexicographic order, starting at bit zero. Terms use de Bruijn indices and the newest declaration comes first.

## Why the search can stop on some infinite graphs

For each well-scoped term in a valid R context, compute types whose sets of reducts cover its R assignments. Every type returned needs its own R typing. A missing assignment is conclusive only if the corresponding table has no outstanding uncertainty.

* A variable starts at its weakened declaration and a sort at every permitted axiom result. A product uses all available pairs of input sorts and all licensed output sorts. At a literal sort it suffices to expose that sort by head reduction. Context validity is checked separately, one entry at a time.
* For application, expose a product in each function type by head reduction. Any reachable product is below this first one. Indeed, until the head redex contracts, the other steps lie inside its components or the remaining arguments. Contracting it first reproduces those steps by compatibility and substitution, including copies of the actual argument. It must contract on any path to a product. Repeat along the computed finite head sequence. A rigid non-product head cannot expose a product.
* For a product Πx:A.B, if one argument type joins A, reduce just the domain to their common reduct. This gives the result B[a/x]. Conversely, any application proof uses a reduct of the product, so the domain joins that argument type and the result is below B[a/x]. The comparison recursively checks components at rigid heads. Distinct rigid heads cannot join. Exhausted head or depth budgets yield uncertainty.
* For a lambda, traverse the reducts of every body type. At C, check **all** possible formations of Πx:A.C. A successful formation covers every further reduct on that path by type reduction alone. If none works, keep traversing. Memoization at C is per table. Every actual introduction uses such a body type, and subsequent type reduction may also change the domain. This argument uses inversion of the R rules, including weakening. Weakening lifts the premises and commutes with substitution.
* The exact ending asks whether a generator reaches the requested type. The expansion ending asks for an R sort of the requested type and a join with a generator. A literal target sort cannot reduce. A cycle in a recursive typing request, an unfinished reduction graph or a resource cap never licenses rejection. Positive witnesses can still succeed.

## First falsifiers

Run `python3.12 -B experiments/route-a-closure/audit.py`. The direct checker enumerates full finite assignment sets using the [older beta implementation](../experiments/pair-witness/probe.py). The pruned checker agreed on 12 queries in every labelled two-sort table (49,152 decisions) and on 54,138 complete assignment sets for terms of up to seven nodes in the valid sampled contexts. Raw tests checked 7,734 terms, 3,288 product endpoints and 48,205 pairs. These are bounded regression tests.

A greedy algorithm fails already with axioms 0:0 and 0:1 and rules (0,0,1) and (1,1,1). Put A = Πx:0.0 and C = (λx:0.0) 0. In k:C consider λd:A.k. The only sort of A is 1 and the only sort of C is 0. The product at C is unavailable. Reducing k's type to 0 allows the second rule, since 0 also has sort 1. The test returns UNKNOWN at a one-node cap and finds the typing at two nodes. A raw untypable self-application and a loop with an exit check two other sources of false positives.

## Typed loop search, 14 December 2026

[loops.py](../experiments/route-a-closure/loops.py) builds the [C018](../research/claims/C018.md) family. A first transcription mis-shifted a binder. The typing check rejected it. The corrected default terms T₀, T₁ and T₂ have R sort 0 in ★ and unfold to frame(Tᵢ₊₁) in 6, 8 and 10 head steps using the second substitution implementation. Only the default operator inherits the C018 argument for non-normalization.

[hunt.py](../experiments/route-a-closure/hunt.py) takes each T₀ with a witnessed R sort 0. Test all its one-step contractions including annotations, then the prefixes through the six-step unfolding U. Also try ten subjects with the declaration x:T₀ changed to x:U and vice versa. Require both declarations R valid, retaining witnessed generator types and exposed sorts. Each requested D typing follows from [C004](../research/claims/C004.md) by soundness and ordinary subject reduction, or by substituting the same variable converted to the old declaration. These arguments do not assume EP.

Two optimizations matter. Under a valid context, discard only the oldest entries outside the transitive support of the subject and retained declarations. Lookup, substitution and reduction cannot introduce a dependency outside this set. Also try a head contraction first while retaining sibling branches. Two reducts of a recorded common ancestor join by confluence, even if neither has a head normal form. The first two-sort run left 4,261 of 181,948 requests open, all on λd:0.x after changing the declaration. Replaying those exact requests with the new comparison found an ending for each. A head-first run without the comparison was interrupted and gives no verdict.

From the repository root with Python 3.12.5, run `python3.12 -B experiments/route-a-closure/loops.py` and `python3.12 -B experiments/route-a-closure/hunt.py --sorts 2 3 4 --cap 64`. Use all two-sort tables. For each larger size n, sample 1,024 distinct tables with seed 230136+n, a cyclic axiom chain, 0:0 and both (0,0,0) and (0,0,n−1). The search uses 60,000 typing queries per batch, a 96-step head budget and a 24,000-node guard on large intermediate reductions.

| Sorts | Operators | Typed seeds × tables | Contraction tests | Context tests | EP endings found | Incomplete source queries |
|---|---:|---:|---:|---:|---:|---:|
| 2 | 9 | 8,948 | 162,269 | 20,921 | 183,190 | 39,351 |
| 3 | 14 | 12,570 | 229,322 | 30,492 | 259,814 | 45,990 |
| 4 | 19 | 16,505 | 301,116 | 40,118 | 341,234 | 54,666 |

**UNKNOWN.** All 784,238 generated requests had EP endings. Counts include repetitions. The last column counts table, direction and subject queries where more source types could have been missed. It can overlap the tested cases. Neither the source search nor the operator grammar is exhaustive.

## Opening the recursive tail in the C107 test

[Reproduction](../experiments/route-a-closure/predicate.py) · [C107 notation](../research/claims/C107.md). Write e for sort 0. We seek a closed p of R type B → e where p r reaches e → L by weak-head reduction and **no** reduct of L has an R sort. A failure also needs C107's positive path at r′. The following rejection test uses only r.

**An open test.** Take an R-valid Γ, e:e and (e,e,e). Use C107's literal B and r. Both are normal, with B:e and r:B in R by repeated formation and introduction using (e,e,e). Thus J = Πp:(B → e).p r is normal and R-sorted at e. Suppose Γ ⊢R q:B → e and q r reaches e → K by weak-head reduction. Let q₀ be any reduct of q. If Γ,h:J gives h q₀ e an R assignment V with an R sort, then K has an R-sorted reduct in Γ.

1. Write ↑ for weakening across one binder. Inverting the two applications from h outward gives (↑q₀) r →* Πd:A.U and U[e/d] →* V. This product is reachable from (↑q) r. Its first weak-head product e → ↑K dominates every reachable product by the application argument above. Hence ↑(↑K) →* U in the codomain. Substitute e for d in the raw path and compose to get ↑K →* V.
2. A reduct of ↑K cannot mention h. Lower this path to K →* W with ↑W = V. The [strengthening step used in C044](../research/claims/C044.md) drops h from the R sorting of V. For this use, prove by induction on R that the assignment and proof drop an unused declaration if the subject and later declarations do. At a lambda use the body first to recover independence of the inferred codomain, then the product. At type reduction lower the raw path.
3. An exact substitution σ supplies each declaration x:A of Γ with an R proof of σ(x):Aσ using the earlier entries. Apply it to K →* W and to the R sorting of W. This gives a sorted reduct of Kσ. Merely convertible assignments do not justify this step.

**When Six supplies the test.** In Ω⁺ or ★ assume [C103, condition 5](../research/claims/C103.md), equivalently Six there. Require Γ normal and q to have a normal form q₀. From q r:e and q:B → e, ordinary subject reduction gives e → K:e and q₀:B → e. Product inversion and substitution of e for the dummy give K an ordinary sort. In Γ,h:J, apply h to ↑q₀ and convert its type (↑q₀) r to the sorted product e → ↑K. Applying to e yields the normal subject h (↑q₀) e at ↑K. Condition 5 now supplies the sorted assignment. Nothing requires q r or K to normalize.

**Consequence for loops.** Take p = λz:B.T₀(z) with Tᵢ(z) →wh⁺ H(z,Tᵢ₊₁(z)) for every i using the same H. Require X:e ⊢R q:B → e for q = λz:B.H(z,X) and ⊢R T₁(r):e. Any finite weak-head result p r →wh* e → L factors as q r →wh* e → K with L = K[T₁(r)/X].

* A weak-head step contracts the leftmost head lambda with its first argument. It is deterministic. Substitution and appending any list of pending arguments preserve that step since the same redex stays first. In particular, all the displayed unfoldings hold after z := r.
* Run H(r,X) with X fresh. An infinite run remains infinite after filling X. If it stops at X applied to a list A(X), put Sᵢ = Tᵢ(r). For **any** pending list D, the head path from Sᵢ D reaches H(r,Sᵢ₊₁) D and then Sᵢ₊₁ A(Sᵢ₊₁) D. Each segment has positive length. The lists may grow. Iterating from i=1 and the empty list contradicts a finite product endpoint.
* Every other stopped head retains its outer form after filling X. Thus the product was already visible. The domain must be e, since the only other possibility X would require S₁ literally e despite its positive head step. Substitution cannot erase an existing occurrence of the product binder. Determinism now gives the claimed literal equality. The open test with the exact tail rules out loss under Six whenever q normalizes.

## Falsification and boundaries

Run `python3.12 -B experiments/route-a-closure/predicate.py`. Opening an arbitrary argument can hide a product, as X filled by e → e shows. The script tests that control, a constant predicate, the head X with and without pending arguments, and both operators independently. It checks the full and open products against one another with a second β implementation.

* In the nested example, decompose the [C018](../research/claims/C018.md) seed as c Δ h s. Choose its computed type C for c and put A = (λY:e.Y) C. Take H(z,X) = z A (λu:A.e → X → u Δ h s) c. The open body normalizes in 30 steps. H(r,X) exposes e → X → T₀ with the **inner** non-normalizing seed T₀. Normalizing only c, Δ, h, s in 4, 1, 9, 8 steps gives exactly the checked sorted assignment of the neutral subject above. A first draft failed by exchanging the binders without swapping their indices. The test now checks the substitution equation.
* The table test uses e:e and (e,e,e), with the ★ table, all 1,024 eligible two-sort tables and the same larger samples as above. For every triple of sorts k,v,d put A = Π_:X.(λY:d.Y) v and a = λ_:X.k. Test H(z,X) = z A (λu:A.e → Πg:((e → A) → e).g (λ_:e.u)) a. Keep only checked seeds. The 1, 2,688, 10,107 and 18,804 accepted table/template pairs respectively gave **126,400** positive product checks, open and closed at r′ and r. These direct checks use no Six.
* On the ★ instance k=v=d=e, direct comparison reached the size cap. Both h:J′ and h:J give m(p) the respective types e → I and e → L in R. Since p r′ contracts to p r, the two products join. Reduce the latter assignment to the join and use the R sorting of the former to finish by historical expansion. The cutoff was inconclusive.

**General EP remains open.** The loop argument does not cover a varying operator, a merely convertible tail assignment, or the case where q itself has no normal form and no sorted assignment has been found. The next search should force one of those failures before unrolling more copies.
