# Can a higher-order call force infinitely many sort checks?

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Search](../experiments/route-a-closure/functions.py) · Informal. Historical EP open.

**Result.** One typed program can delay its first product for n calls and then force n+1 checks, for arbitrary n. Making it wait forever loses the product. The two immediate ways to generate an infinite path fail ordinary typing. A finite test below also rules out such a path for a class of higher-order recursive programs, even with branching and dependent arguments.

Use the [three-sort extension](route-a-transition.md#make-one-choice-unavoidable), including its version over Ω. A move takes the **first** weak-head product Πk:K. k (λd:r.h Z) and continues at Z under the binders. Here h:ΠT:e.T is fixed in Γ. An infinite path from a D-sorted term refutes [EP](../research/problem.md). Its first product has the same ordinary sort. Either ending there needs that exact R sort. Any R typing would force a strictly smaller proof sorting a reduct of Z at q. Only a product can have sort q, so [factorization](../research/claims/C038.md) and [inversion](route-a-transition.md#search-for-an-infinite-path) repeat indefinitely.

## A finite test at the first product

Use names cᵢ with arbitrary types Aᵢ sorted in a common Γ without the names. Allow possibly infinitely many equations

    cᵢ = Gᵢ(cⱼ, …)        Wᵢ ⇝⁺ Gᵢ(Wⱼ, …).

The name dependencies are acyclic, possibly with infinite forward paths. Each right side is finite and has ordinary type Aᵢ in Γ with its references as fresh variables of their stated types. Wᵢ are actual terms in Γ. The paths are nonempty weak-head reductions. Index successive calls separately, even for the same program.

Take a finite ordinary typing of M with the names available as variables and conversions witnessed by finite chains of β and these equations in either direction. Suppose M[W] exposes a product. Select the equations used in those conversions and on the head computation up to that product. Expand all selected names everywhere in M. Leave all others as fresh variables, sharing one per name. Call the resulting term N. **Fix this single N before choosing any path length.** Only the trace to the first product matters. Later moves select no additional equations.

**Bound.** If M[W] admits b moves then N admits at least b. Thus a finite stop on N bounds the original path, even without normalization. If N has a normal form, the number of occurrences of h in that form also bounds the path. No further names need to be selected.

1. To find the head computation, use ordinary head β and unfold a name when it heads the spine. With W filled in, each action consumes at least one actual head step, including under pending arguments. A rigid stop other than a product cannot give the assumed exposure. The selected graph is finite and acyclic. Expand it also in the typing proof and conversion witnesses. Selected equations become identities and β commutes with expansion. Replace variable lookups of expanded names by their open typings with ordinary substitution and weakening. This gives a D typing of N. The head trace still exposes a product, with the name steps now identities.
2. M[W] reduces to N[W] by compatible unfolding. This can change the first product. **Every reduct retains at least as many moves.** Induct on b, with zero immediate. Suppose T has b+1 moves and T ↠ T′. Confluence with T's first product and head standardization give a first product of T′. Factorization for T puts it below T's first product. All reductions between them are internal. Neither k nor h can become a redex, and the lambda and r persist. Thus T′ moves to Z′ with Z ↠ Z′. Induction gives b moves on Z′. A step may create extra moves.
3. Reflect those moves from N[W] to N by induction on b, again trivial at zero. The open head trace already reaches a product, so substitution gives precisely its first product in N[W]. Neither the body nor its head k can be a substituted image since k is fresh. No remaining W starts literally with the displayed lambda, r, h or h Z, since each takes a head step. Thus the open body has the same pattern with Z₀. By ordinary subject reduction and lambda inversion h Z₀ has an assignment of sort q, hence a product convertible to Z₀. So **Z₀ already exposes a product before substitution**. This gives the induction hypothesis for the next move, even when a new name occurs inside Z₀. Images may contain h or r internally. The nonempty head path condition is essential here.
4. Apply step 2 to the open normal form. Each move now uses a distinct h and enters a proper subterm.

A challenge to step 3 takes V = e→e, c:V→e and Z₀ = c (h V). Supplying the function in J(V,h V) below, wrapped in an identity, indeed exposes a new product. But the **preceding** λd:r.h Z₀ has no open D typing. Its codomain would have to be a product convertible to the neutral Z₀. Only the very first exposure lacks this preceding guarantee.

**Product loss.** This separate implication works in any PTS. Suppose M is D-sorted as above, Γ is R-valid, and for each remaining variable some reduct of Wⱼ has R type Aⱼ in Γ. If M[W] has **no R-typable product reduct**, neither has N. Otherwise substitute those reducts exactly into the open R proof. This gives a typed product below N[W]. Thus the open first product itself defeats both endings. This applies to [C068's nondependent test](../research/claims/C068.md#which-product-is-relevant). It does not transfer failure at a single subject when a later product works. It needs no [complete development](2026-12-14-finite-unfolding.md) of the calls.

## Adversarial program

Write J(V,w) = (λz:V. Πk:((r→V)→e). k (λd:r.z)) w. Use a continuation of type

    C = ΠK:e. Πf:K→e. (Πk:K.f k) → e.

On K,f,w put V = Πk:K.f k. Finish returns J(V,w). Push(c) instead calls c with

    K′ = (r→V)→e,    f′ = λk:K′. k (λd:r.w),    w′ = h J(V,w).

V:e,q by the two rules on e,e. The assigned type J(V,w) of w′ and the expected Πk:K′.f′ k contract to the same product. Join them in R. Keeping w as the third argument is essential. A generic T:e cannot form r→T.

Use [C018](../research/claims/C018.md) with result e→A, where A = ΠX:e.(X→X)→(X→Bit)→X→C→e and Bit = e→e→e. Replace ★ at the result of Δ in C018 by e→A, sorted at e. Then the recursive operand has type e→A by the same domain joins. Supply D₀ = (λ_:e.t) tag, with t,tag:e. The operator first takes this argument and passes it unchanged to the next call. At state s with transition a, test b and continuation c, branch on b s.

* Wait by calling the next stage at a s and Push(c).
* Stop by calling c with e, λ_:e.D₀ and h ((λu:e.e→u) D₀).

For n waits let states be the n+1 projections on e, let a rotate them and b select Stop only at the last. Start at the first projection with Finish. After n waits the stop feeds n pushes and then Finish. Each J exposes one move with argument the previous J, ending at (λu:e.e→u) D₀. Its first product e→D₀ has R sort q. Reuse that proof at the innermost introduction, then each preceding product at the next one, joining the assigned and expected domains. All n+1 products work at e and q. Even t can be replaced by the non-normalizing loop for Y ↦ e→Y. A cycle of waiting states never reaches Finish.

For the attempted infinite paths let T be the next recursive call at the same stopping state and c. Replace the last argument at Stop by h T, or replace the entire Stop branch by J(T,h T). The first needs T convertible to a product. The second needs T:q. In the operator the recursive parameter heads T, so neither is possible even in D. Adding (r,e,e) admits the second program but also permits the lambda at r→T directly, breaking the descent.

## A concrete conversion missed at every depth

Use C018 at e→e with operator λg:e→e.λz:e.e→g z, giving Hᵢ z ⇝ e→Hᵢ₊₁ z. Put I = (λ_:e.e) e, U = H₀ I and V = e→H₁ e. The actual join is short. Contract I first, then unfold once. Both J(V,h U) and its first product have R sort e. For the product use e→H₁ e:q below U.

Name the two sequences Hᵢ I and Hᵢ e separately at type e. At any finite depths the two sides are chains of arrows ending at **distinct** fresh variables. These normal forms cannot agree. So this comparison really has no finite witness over those equations. Instead name Hᵢ at type e→e. Unfold just H₀ and the same variable occurs on both sides, applied to I and e. The conversion now holds. This is why the choice of which arguments to keep outside the name matters.

## Replay and limits

Run `python3.12 -B experiments/route-a-closure/functions.py` with Python 3.12.5. Use the three-sort base for computation, adding (r,e,e) only in the J(T,h T) control. For all transition functions and stop sets on one to three states, start at 0. Compare graph traversal with β on Church selectors, opening one layer per state visited until stopping, or the state count for a cycle. Of 234 machines, 117, 38 and 6 stop after 0, 1 and 2 waits respectively. For all 161 stopping machines, each forced product checks in R at e,q, and the final e→D₀ checks at q. The other 73 cycle. Two evaluators check the traces. Concrete loops at the three delays check the original, the non-normal instance and four raw moves for both invalid variants. Bounded typing uses three body assignments per lambda (ten in the H comparison) and 50,000 queries for enumeration, 20,000 otherwise. The independent evaluator allows 128 head steps. The H check replays the short join directly after blind comparison exceeded 24,000 nodes. It also rejects all 36 separate cuts at depths 0 through 5. Exhaustion proves no exclusion.

Three controls matter. A step under k can create a move by unwrapping an identity around the lambda. Complete development erases tag, so it cannot reach the stated next stage still containing tag. Finally compare e→W₀(args) with e→G₀(W₁)(args) for immediate stop. Replacing W₀ and W₁ separately, or by the same variable, breaks the join. Expanding W₀ on the left restores it.

**Open.** A concrete D conversion may lack a witness using the staged equations. A finite expansion can itself diverge. Can any well-typed program force the path when the required comparison cannot be restored even by sharing the underlying functions?
