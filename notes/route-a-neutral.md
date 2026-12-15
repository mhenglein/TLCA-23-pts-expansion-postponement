# Removing an identity at a neutral call

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Replay](../experiments/route-a-closure/neutral.py) · Informal. Historical EP remains open.

We can search **from reduction-only proofs**. One particular identity deletion tests the whole problem. For the infinite-path attack we get a separate search reduction to simultaneous deletions on small tables. This second test does not need to recognize arbitrary ordinary typings. There is no implication from failing to find a loop to EP.

## A single deletion for the universal problem

Use [ordinary D and reduction-only R](../research/problem.md). Write id(W) = λz:W.z. Extend [Ω](../research/claims/C024.md#how-the-fixed-system-works) by fresh r,q and only r:r, (e,e,q), (r,q,e). Let Γ be any R-valid old telescope. Use fresh names and unused binders for arrows. Put

    P(V,u) = Πk:((r→V)→e). k (λd:r.u)
    source = ΠΓ. Πx:U. P(V,id(V) x)
    target = ΠΓ. Πx:U. P(V,x).

Assume Γ gives U,V sort e in old R, V = e→I, I:e in old R, and U,V each contract in **one** step to e→J. The declared type U need only meet the expected V there. In the extension V:q, so r→V forms. Reduce the input domain of id(V) to e→J and reduce the assignment of x to match. The result keeps V. Thus the source has R sort e including the closure binders, and the target has D sort e.

**Historical EP in all systems iff each such closed target has some reduct with any R type.** Necessity follows at the literal sort. For sufficiency use the [direct-call criterion C029](../research/claims/C029.md). For an old R-typed (λz:A.b) a in Δ use [C068's construction](../research/claims/C068.md#the-two-restricted-tests) with b:B before abstraction.

    Γ = Δ,g:Πz:A.Πy:B.e        t = g z b
    U = (λz:A.e→t) a           I = g a ((λz:A.b) a)       J = t[a/z].

C068 supplies the R sortings and these two one-step joins. Reopen the products of a proposed R-typed reduct under the original declarations. Each reduced declaration is available by lookup and assignment reduction, so exact R substitution suffices. The rigid k and the lambda survive. At that lambda the rule forces a subproof at q of some reduct of U, by lookup of x. Remove d,k,x by [strengthening](../research/claims/C027.md). Only products can have sort q, by generation and [application correctness](../research/claims/C019.md#1-applications). Every product reduct of U is below e→J by [first-product projection](../research/claims/C038.md#1-the-descent-test). Map r,q to e, invert the product, and use the rigid g to obtain an R-typed reduct of b[a/z] in Δ, dropping unused declarations. This is C029. This variant of [C054](../research/claims/C054.md) keeps the contraction inside the lambda and closes the entire test at one sort.

## Two ways to follow a demand

Keep the [written scan and computed returns](route-a-front.md#what-the-search-measures). A neutral is a written variable spine with zero or more arguments. Its return starts at the declaration, takes the first weak-head product before each argument, and substitutes that argument into the codomain. To move at λd:B.u require a guard at B, neutral u, and a first weak-head product of its return. Continue at that product. To find such a lambda descend through binder children and neutral arguments only. Retain the declarations.

**Allow the guard to be supplied later.** A guard sort r means that every r:p and rule (p,q,s) have q terminal, with no outgoing axiom at q. For B require just *some* ordinary typed substitution from the context of B into a valid context making B reduce to such an r. Witnesses can differ between moves. Call the supremum of finite lengths L. Every D sorting B:p still implies r:p by substitution and subject reduction. The condition persists under reduction by confluence, and reflects through typed substitutions by composition. Pointwise reduction of valid declarations is harmless by ordinary context conversion. Unused fresh declarations make no difference, since a substitution can be extended by a fresh variable or restricted.

**Extra scan L⁺.** In the [observer tables](route-a-observer.md#which-tables) take a,C = a→a and t = λx:a.x as there. At a node already reached by the scan also allow descent to u in

    ((λz:W.λ_:C.z) u) t           (λ_:C.u) t .

The second binder is unused. Skip the annotation W. Do not use the selected u as the body of an enclosing lambda. For example λd:r.((λ_:C.u) t) itself cannot move. Never search under an arbitrary application. An erasing parent can delete every site in its argument.

Both scans persist under compatible reductions. At these two extra nodes the reduct is still such a node with reduced payload or just a reduct of the payload. Elsewhere use [rigidity and projection](route-a-spines.md#which-paths-would-refute-ep). Both lengths are finite on any R proof. Follow the address into proper subproofs, keeping a dummy binder if needed. At a move, the formation for the lambda forces a separate sorting at a terminal q of the assignment to u. This assignment must be a product or a literal sort by generation. It reduces from the computed return by spine inversion. The first product rules out a sort, and projection puts the assignment below that first product. Repeat in the strictly smaller sorting proof. Thus unbounded length at **one** D-sorted term excludes both EP endings even after further reduction.

## Cutting out recursive calls in D

Use L with guards that can be supplied later and without the two extra projection steps. Let σ be an ordinary typed substitution into a valid context. Suppose each image has length ≤ b. For each neutral image of y:A require its computed return to reach the first product of Aσ whenever that product exists. Then for any D-typed m,

    L(mσ) ≤ L(m) + b.

The guard change matters. In 19 tested cases a variable X:p can be replaced by (λ_:C.r) t. With only literal guard checks the length of a term containing λd:X.u jumps from zero to one. For L the substitution itself witnesses the guard **before** replacement, and both lengths are one.

Identifying several variables with one variable at their **identical** instantiated declaration satisfies the return condition with b = 0. For this renaming alone the literal-guard lengths are equal, since it preserves each old address and head computation in both directions. Merely reducing the declarations to the same new one can increase the length, as tested below.

This requires **no R proof of m or of any reduct**. In particular cut out any family of pending calls represented by head redexes in a D-typed template. These images have length zero and need no return check. An unbounded path in the instance would already be present with the parameters free. The template typing is essential.

To prove the bound, follow a finite path. Until its first move an address can enter an image, where at most b moves remain, or it follows the open syntax. A written neutral after substitution must have come from a variable head with a neutral image. At a move the open domain is a guard by composition. The open body has an assignment W sorted at a terminal q. The open computed return is sorted and convertible to W by [ordinary spine readiness](route-a-spines.md#which-paths-would-refute-ep). The actual return is convertible to Wσ by the same argument and ordinary substitution. Thus W cannot be a sort. It is a written product and the open return already exposes a product.

Every open head computation to a product survives substitution with exactly that first product instantiated. At the head variable use the return condition, then projection through each actual argument. The actual first product therefore reduces to the instance of the open next state. Persistence transfers the suffix there. Extend σ at retained binders by the unchanged variable at the instantiated declaration and induct on the remaining path length. No claim about L⁺ is needed here.

## Where to search on the small tables

**If any D-sorted term has unbounded L**, a closed R-sorted term in the six-letter table has unbounded L⁺ after one parallel step. It suffices to search the 13 four-letter tables for original systems of size at most four. The step removes only selected identities

    λd:B. (λz:W.z) u    ↦    λd:B.u

with W a written product and u neutral. Nested selections are allowed. Conversely a hit with unbounded L⁺ certifies a counterexample by D subject reduction and the descent above. We do not need to assume that every EP failure has such a path.

First [color the sorts](route-a-observer.md#which-tables), also mapping the guard witnesses of the chosen paths. An axiom out of every used r exists by domain sorting. Close Γ ⊢ m:s as ΠΓ.(C→m). C has an unrestricted sort. Every product that forms can take every output sort, so choose a terminal sort at each inner product to admit the next binder. Old paths survive in the codomain.

**Constructing the R source.** Use a D proof with formation premises at introductions. Translate it in any R-valid context with pointwise convertible declarations. Return an R subject reducing to the original, with an assignment convertible to the original. Sort assignments are exact by reduction. At an axiom or lookup use the available assignment. Weaken by restricting to the prefix then weakening again. At conversion keep the old translation. Form products with the original rule. In application, expose a product in the translated assignment by confluence. Join the domain with the argument's assignment, reducing only the domain in the function type. Substitution gives the required conversion. No argument needs to get the expanded domain.

At λd:B.b translate B:p and extend by its translation. Translate the body and the formation's codomain separately there, giving v:T and W:q with T ≡ W. Invert formation through any conversions first. Use these cases.

* If b is a sort or product, T reduces to a sort s. Since W reduces to s we have s:q by ordinary subject reduction and the axiom works in R. If b is a lambda, use its translated introduction product. It has every R sort. In these cases keep v.
* If p is restricted (P,B,U) and b is neutral, q is terminal. Then W is a product or a sort. In the sort case reduce T to it. In the product case insert id(W) v and mark this identity. Products have an unrestricted sort so W→W forms. The call receives W by joining T with W on the input side only. If v already has W, one may omit the mark.
* Otherwise insert ((λz:W.λ_:C.z) v) t. This gives W by the same join. Indeed C→W can take a terminal sort, so W→C→W forms even if W→W cannot.

In each case the body assignment is sorted at q and the original lambda rule works. The translation keeps the outer constructor of each subject and keeps neutral spines. This induction uses separate subproofs, with no R conversion. The remaining marked calls can all be contracted in one parallel step since each returns its argument unchanged.

**Following the old path.** After this step the only insertions left in the original syntax are the two-argument wrappers immediately inside selected lambdas. Their W annotations may be arbitrary *for this simulation only*. Label each such original lambda with its actual formation input p. Either p is unrestricted or the original body is an application with a literal lambda at the head of its left spine. A variable head with a redex in an argument would not qualify under this second condition.

The relation of decorated to plain syntax is componentwise, allowing exactly those insertions at labelled lambda bodies. It is stable under simultaneous substitution of related terms. In particular a wrapper around b becomes one around its instance with W also instantiated. A head step consuming a plain lambda is simulated by the same step and, if wrapped, two more head steps returning the substituted body before using any trailing arguments. No step enters a product. Hence first products correspond, including their annotated children. The argument applies to each computed declaration and codomain along a neutral call.

Keep the plain labels through ordinary subject reduction, generation and typed substitution as in [the labelled test](route-a-transition.md#first-try-to-break-the-test). At head contraction the actual can be given the sorted written domain by ordinary conversion, so the copied subderivations keep their domain sortings. At a return use the declaration's sorting, product inversion and ordinary substitution of each argument. Thus each retained unrestricted domain still has its unrestricted sort and cannot activate. A body headed by a literal lambda application stays non-neutral under substitution. Neither wrapped lambda can itself be the selected guard. To pass through one, use the extra free descent. All other selected addresses and heads remain written. Decorated declarations reduce to their originals, so the activation witnesses still work by context conversion and confluence. This simulates every finite path.

## Attacks and replay

Run `python3.12 -B experiments/route-a-closure/neutral.py`. Here P uses a in place of e and H : ΠF:(C→a).F t. The checker tests guard literals and domains reducing to variables declared at restricted sorts (up to reduction). For the latter, supply a guard literal by conversion and extend the remaining context by fresh variables. Repeats compare entire states up to unused new binders. They also require an independent typing check.

* The small closed example A = a = e, b = z passed both R checkers on all 12 reducts including the source. Across the observer tables a bare W:p at restricted nonterminal p prevented W→W in 19 cases. The extra argument worked each time. Checking 7,734 raw payloads gave 33,336 projection reducts. All retained the payload up to reduction. Separate controls detect erased arguments, erased annotations and hidden guards.
* With Dpol = ΠX:a.X→C→X and h:Dpol, iterate v ↦ v Dpol v t from h. All 100 neutral terms returned Dpol and the guarded tests stopped after one move. The intervening identity had domain Dpol with its last X delayed. Conversely the 20 exact raw cycles behind projections all require z z at z:a. Ordinary generation excludes this.
* To break the substitution bound without alignment, put M = P(C,H (λf:C.f C)), A = C→id(a) M, V = C→M and u = H (λ_:C.id(a) V). Then A reduces to V. In all 20 cases u has R type V but not A. The lengths of P(A,z) at z:A, u, and P(A,u) were 1, 0 and 2. With I(A) around u the length was zero. Even P(A,z₁)→P(A,z₂) has length one with separate variables of type A or one shared variable of type A, but two with one shared variable of type V. All these terms admit EP.
* Use [the modified C018 calls](route-a-front.md#one-fixed-input) with operator λX:C.λw:a.N(v). Start v at X w and apply a word of length 0–2 in c(v) = C→v, p(v) = the two-argument wrapper at a, i(v) = id(a) v and m(v) = N(v). Here N(v) is P(C→i(v),H (λ_:C.C→v)), with and without the identity at C→i(v) around the H call. Both operations type directly. Check the first product by two substitutions and compare erasing the identities before and after the unfolding. All 420 comparisons agreed. The marked stages have length zero. The unmarked lengths 1, 2, 3 occurred 280, 120, 20 times. For any word the length is one plus the number of m letters after the last i, or all m letters if there is no i. The c and p cases pass to their argument, i blocks the scan, and m exposes C→v. The recursive function pending at X has a head redex, ending this descent at X w.

The script bounds path depth at 10, head steps at 96, nodes at 180,000 and finite closures at 5,000 terms. A limit gives no negative conclusion. It checks concrete typings and reductions, not the general compilation or the infinite claim.

**Open.** Can a neutral return with no alignment keep exposing a new guarded application after these deletions? A positive hit must persist in one term. The closed universal test allows other kinds of failure.
