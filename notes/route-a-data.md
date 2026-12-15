# If postponement fails, normal inputs can encode the halting problem

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Experiment](../experiments/route-a-closure/data.py) · Informal. [Historical EP](../research/problem.md) remains open.

**Either EP holds universally, or in one finite specification, with one fixed R-valid declaration k:L, the following normal subjects have historical endings at the fixed sort e exactly on the halting set.**

    k false (λd:e. k true n̄ i)

Only the Church numeral n̄ varies. Every input has an effectively supplied ordinary derivation. The declaration may be non-normalizing. The same dichotomy applies separately to ★.

Thus it would suffice for a positive proof to give, for each fixed finite system and declaration of this form, an algorithm that stops exactly on the rejected inputs. The input may include the ordinary derivation. Under failure no computably checkable method of negative certificates could cover all these inputs. Individual counterexamples could still have short proofs.

## What a failed predicate would give

Use ordinary D and reduction-only R. A term recovers e if some reduct, possibly itself, has R type e. All reductions below are compatible β reductions, including in annotations. For an assignment T that is already a sort, either historical ending requires exactly T in R. Assume e:e and the rule (e,e,e). Use [C106](../research/claims/C106.md#a-single-development)'s closed J,J′ and write

    D₀ = J → J′          Y = J → J           i = λs:J.s
    j  = (λx:D₀.x) i      D₀ →β Y              j →β i.

We have i:Y and j:D₀ in R by reducing the assigned input domain. Start with **any** v:D₀ ⊢R t(v):e. Define

    Q(a) = Πz:(e→e). z a          b(v) = Q(t(v))
    c = b(i)                      c₀ = b(j).

Then c₀:e in R and c₀ ↠ c. Exactly when t(i) recovers e, c has a reduct with any R type. For necessity invert the product and the application of z, whose normal domain forces e. Conversely rebuild the product at e. An unused extension can be dropped by [thinning](../formal/FrontierResearch/Thin.lean). Hence in the negative case every reduct of c has **no R type**, also in valid extensions. All its reducts are products.

If universal EP fails, [C106](../research/claims/C106.md#a-single-development) supplies such a negative t in Ω⁺. Keep the sorts and rules appearing in the finite R proof of t, including its context, and e:e with (e,e,e). All other constructions below, including formation of L and the uniform D proofs, use that proof by weakening or substitution and just these two clauses on e. Equivalently include their finite support too. All numerals use the same two clauses. Any repair in the smaller table would still work in Ω⁺. The same witness construction works in ★ for failure there. For the converse, a lost instance t(i) has ordinary type e by conversion and substitution, contradicting EP.

## A function that discards its input

Set C = e→Y, V = λ_:e.i. For arbitrary a define

    A(a) = λd:C.d a
    E(a) = (λg:C→D₀. b(g V)) A(a)
          ↠ b(A(a) V) ↠ b(V a) ↠ c.

If a:e in R then E(a):e in R. The operator has type (C→D₀)→e by exact substitution, and A(a):C→Y fits by reducing its domain on the operator side. The displayed path to c never inspects a.

**Early stops.** If t(i) does not recover e, a reduct of E(a) has any R type iff a recovers e. The reverse follows by reducing a first. For necessity assume a is in a valid context.

* Before the outer contraction, the second operand remains λd:C.d a′ with a ↠ a′. Inverting its typing forces a′:e.
* At contraction, every inserted g is inside g V. This persists even if the operator body was reduced first. Mark g V as a unit. Inside it there is no step, and it cannot supply a lambda. Every external step transports, copies or erases whole marks. Replacing all marks by i projects the same steps from b(i).
* After contraction a surviving mark is A(a′) V or V a′ until it becomes i. The first two forms still cannot supply a lambda at the boundary. In either, R typing forces a′:e. At i stop marking and replay any later steps literally. Thus if no mark remains the result is below c, impossible.

Only marks in the **subject** are needed. An R typing types every subject subterm, including binder annotations by product formation. Extra binders at a surviving copy can be dropped since a′ uses none of them. This argument also bounds the path to a′ by the number of contractions to the typed reduct. Follow that copy back through duplications.

## A computation that keeps its input until it stops

Use N = ΠX:e.(X→X)→X→X and Bool = ΠX:e.X→X→X with the usual Church numerals and projections. Fix a closed R program H:N→N→Bool such that H n̄ r̄ reduces to true or false and

    n ∈ K   iff   some r gives true.

We can take K to be the diagonal halting set. Use the primitive recursive computation test T₁(n,n,r), where r codes a terminating computation, from [Kleene's normal form theorem](https://plato.stanford.edu/entries/recursive-functions/) (§2.2.2, Theorem 2.3). This uses no evaluator for arbitrary PTS terms. To see representability in R, zero, successor and projections have the usual exact N typings. Composition uses application. For primitive recursion iterate a pair of N values, starting at (0, base) and sending (l,z) to (succ l, step l z), with the other parameters fixed. Use ΠX:e.(N→N→X)→X for pairs. Project the second component and test the resulting numeral for zero by iterating the constant-false function on true. Negate if needed. All displayed types form at e, and these typings use just (e,e,e).

Use the [C018](../research/claims/C018.md#a-loop-with-a-visible-identity) loop with closed normal result P and operator λg:P.G(g), where

    P = N → N → e → e
    G(g) = λn:N. λr:N. λa:e. H n r e e (g n (succ r) a)
    Wⱼ ↠ G(Wⱼ₊₁)           S(n,a) = W₀ n̄ 0̄ a.

Here W₀:P in R. In C018 replace Δ by λx:U.E₀ x → P where E₀ is C018's diagonal. In the base handler c Δ y has assignment reducing to E₀(d x) → P, so the unchanged step operand gives P by the same domain join. The operator returns P exactly. The counter is unchanged. Its application to Δ and the handler gives Δ Ω, reducing to E₀ Ω → P, so the last operand again gives P.

If n ∈ K, unfold through the first true test to obtain S(n,a) ↠ e. Otherwise **every reduct of S(n,x) retains the fresh variable x**, even with reductions under binders. Merely observing an infinite head sequence would not prove this.

Indeed join the requested reduct with the version using the first cell of [the recursive supply calculation](route-a-predicate-loss.md#removing-a-recursive-supply). Write d for complete development now. Normalize only the fixed loop components. The resulting cells satisfy

    d Nⱼ(b) ↠ (d b)[Nⱼ₊₁(d b)/g].

Starting at N₀(G), use Nⱼ(dʲG) as the supply for g and dʲ⁺¹G as its open replacement. The latter may contain g. Each supply is closed since cell formation plugs the bound call c δ y N(S c) for every free g beneath its three handler binders. G has no other free names. Each cell is syntactically an application. This and the displayed step give [both Layer hypotheses](../supplements/persistent-sorting/Unfold.lean#L36-L42). Only a *literal* lambda would require a matching lambda in the replacement. These cells can and do reach lambdas later. Let k count parallel rounds on the cell side of the join. By [raw factorization](2026-12-14-finite-unfolding.md#what-must-happen-in-every-finite-test) the requested reduct continues to

    (dᵏ Fₖ)[Nₖ(dᵏG)/g]        F₀ = g n̄ 0̄ x
                              Fⱼ₊₁ = Fⱼ[(dʲ⁺¹G)/g].

Keep x and g distinct throughout. Each open substitution fixes x and keeps the g in its image available for the next step. Fₖ is convertible to Gᵏ(g) n̄ 0̄ x. Under the negative assumption the latter reduces to the normal form g n̄ k̄ x. By confluence dᵏ Fₖ reaches that same normal form. Each beta step can only lose free names, so x still occurs in dᵏ Fₖ. The final substitution is raw syntax. It replaces g, fixes x and contracts no redex. Thus x occurs in the displayed continuation, and therefore in the requested reduct.

For a = c, mark the initial copy of c. Replacing each mark by x must give a reduct of S(n,x), with each marked term a closed reduct of c. Induct on steps. A step inside a mark keeps its projection fixed. Outside, a redex cannot use a marked lambda as operator since every mark is a product. Its projection is the same redex. Capture-free substitution transports entire marks with the corresponding operands, including under binders and in annotations. It never changes a closed mark. Thus projection counts at most one step per actual contraction.

If n ∉ K a mark therefore survives. Any R proof of the reduct types that subterm by generation. Repeated [Thin.drop](../formal/FrontierResearch/Thin.lean#L116-L133) removes all declarations around the closed mark, with no restriction on its assignment. This contradicts failure of t(i) to recover e.

## One declaration and a fixed target

Take the following closed R types of sort e. In F, n is a bound numeral variable.

    F = Πn:N. Πv:D₀. E(W₀ n 0̄ b(v))
    T = e → c₀
    L = Πp:Bool. p e F (T → e).

In F the open b(v) has R sort e, so the loop call and then E have R sort e. By discarding E's argument, F reduces to the independent arrow N→D₀→c, convertible to N→D₀→c₀. No execution of H is involved. The variable p in L accepts both types exactly.

In k:L put

    Rₙ = E(S(n,c))       lₙ = λd:e. k true n̄ i
    mₙ = k false lₙ.

The head k true has R assignment F by reducing the Boolean selection. Supply n̄, then reduce just the input domain D₀ to Y, leaving the result expression intact. Thus k true n̄ i has R assignment Rₙ. Since Rₙ ↠ c ↞ c₀, D conversion gives its type c₀. This types lₙ at T and mₙ at e in D, uniformly in n. Both subjects are normal.

**Exact test.** The following are equivalent.

1. mₙ has a historical ending at e.
2. lₙ has any R typing.
3. Some reduct of Rₙ has an R sort.
4. Either t(i) recovers e or n ∈ K.

For 1 ⇒ 2 invert the application. For 2 ⇒ 3 invert introduction. The assigned type of its body before introduction must be R-sorted and below Rₙ. Indeed lookup starts at L. By product inversion and compatibility with substitution, each assignment after a Boolean argument p reduces from p e F (T→e). To expose a product from this expression with p = true or false, its three selector binders must contract in order. Steps inside the operands only reduce them. Thus every product obtained reduces from F or T→e respectively, also by [first product projection](../research/claims/C038.md#1-the-descent-test). For true the two remaining written products just substitute the fixed arguments n̄,i, carrying any component reductions along. Drop d by substituting e.

For 3 ⇒ 4, if t(i) fails, the early-stop argument forces a reduct of S(n,c) with R type e, so n ∈ K. For 4 ⇒ 1 there is a reduct U of Rₙ with R type e. If t(i) recovers e, pass through c and rebuild Q. If n ∈ K, take E(e). Introduce lₙ at e→U. Join U with c₀ and reduce only the two assignments at the application of k false. This gives mₙ:e directly. The same join gives the historical ending for lₙ at the fixed T by final expansion.

The diagonal halting set is computably enumerable and its complement is not. Otherwise dovetail the two enumerations to decide membership and define a program that halts on input n exactly when n is rejected. Run it on its own index. More generally the construction accepts any primitive recursive test H of finite certificates. Hence a single failed C106 predicate would realize every computably enumerable set by changing only that test in the declaration. The procedure for generating the D proofs is fixed even though a witness t to EP failure is unknown.

**Even a computable step bound would suffice.** In the negative C106 case suppose a computable bound in n covered, on positive instances, the shortest path from Rₙ to a term with an R sort. By early stops and the projection of copies, S(n,x) must then have a path of at most that length erasing x. Enumerate this finite tree, testing only absence of x. Absence certifies halting by the retention argument. A halting input has an R-sorted reduct E(e), so by the proposed bound the finite tree must witness absence. This would decide K. In the positive EP case zero steps suffice since Rₙ already has D type e.

## Why looking for a call in the predicate misses the issue

For the starting search, take a C106 witness t losing **all** sorts both under s:Y and at i. Here is a new witness with one occurrence of v that is only ever data. Define

    P = Πu:D₀. E(b(u))          M(v) = Πh:P. Πp:(T→e). p (λd:e.h v).

M(v):e under v:D₀ in R. The body h v has assignment E(b(v)), itself R-sorted at e. Introduce the lambda and join its assigned type with T as above. After either change v := s or v := i, no reduct of M has an R type. Invert a putative response, returning the declarations of h,p to their original syntax by R lookup and assignment reduction. The lambda would require a sorted reduct of E(b(v)). Indeed the written product P can only reduce in its parts, so h v gets only reducts of that instance. Drop unused binders. Early stops would now give recovery of b(v), excluded by the choice of t.

Even **E(M(v))** is such a witness and reduces to the closed c. Its only v is in M, as the operand of h. In all reducts each surviving copy is still data, since h is product-bound. Thus even erasing all dependence on v does not settle a search. This is a conditional construction, not a claim that the smallest witness has this shape.

## Falsification

Run `python3.12 -B experiments/route-a-closure/data.py` (Python 3.12.5, deterministic).

* An untypable input alone cannot prove loss. The constant template e erases it. For the 310 raw bodies of sizes 1, 3 and 5 over e with one variable available, both steppers agreed on all 2,584 reachable gate states with a bad marker. All 374 states without the marker were below the closed output.
* Head comparison got stuck on stream copies. The local checker tries congruence before opening a divergent head, with four root contractions per syntax path and two beta implementations. All 394 reported joins in 96,100 small pairs belonged to both independently enumerated reduction sets. Failure to find a join is inconclusive.
* The control H stops at r = n for positive n and never at n = 0. The raw loop reached e on inputs 1…4 after 73, 134, 214 and 315 head steps. Input 0 retained the marker for 600 steps (bounded evidence only). Checked three cell transitions, 48 finite cuts and 45 alternative first contractions. At depths 0…3 the final cell is closed, reaches a lambda in five steps, and raw substitution retains the marker. An initial test used ordinary instantiation for the *open* substitutions. That removed g's slot and conflated g with x. The script keeps both names there and removes g only at the final substitution. For nine recoverable predicates, including three streams, all 81 change checks and 36 normal subjects succeeded across the 1,024 two-sort tables containing e:e and (e,e,e).

These are controls, including raw terms with no ordinary typing. They do not simulate the universal halting predicate or supply a lost t(i). The question left for a positive proof is whether one can semidecide the negative cases for just the fixed-declaration family.
