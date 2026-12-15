# The choice of a body type can require an arbitrarily deep step

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Checker](../experiments/route-a-closure/demand.py) · Informal. Historical EP remains open.

**Result.** Given an ordinary sorting in an R-valid context, the search for a counterexample can use a finitely branching game with one current type. No further ordinary proof, conversion test or choice of a whole [plan](../research/claims/C081.md) is needed. This works also for nonfunctional tables. In ★, deleting a single identity from a closed term can raise the required reduction depth in this game from no steps to exactly n, for arbitrary n. One fixed input generates the depths 1, 2, 4, 8, … among its reducts. All these examples have historical typings.

## A local test for both endings

Fix a finite table P. Use [ordinary typing D and reduction-only typing R](../research/problem.md). Let F have the **same** sorts with all axioms and rules. The following promises concern D in F. Keep the real declarations with binding scopes. At the root require R validity in P. In subqueries assume the declarations locally, checking their domains on separate branches.

* A sort query on t at s promises t has **some** sort in F. Seek R type s in P.
* An argument query on t at E promises t has type E in F. Seek any R type convertible to E in P.

Read t inward through lambda bodies and function children of applications, saving each frame. Stop at a variable, sort or product. **Never head-reduce the subject.** The prover must win every challenge. The opponent may take any one challenge in place of continuing. Failure of a required test or infinite play loses for the prover.

1. At a variable put its declaration in the register, shifted to the current scope. Otherwise the output c is forced. For a sort query take s. For an argument query take d = (number of saved lambdas) minus (number of saved applications). Expose d successive products of E by weak-head reduction, entering each codomain, then expose the final literal c. At a literal require the actual axiom to c. At a product choose a rule (p,q,c) in P. Offer the domain at p and the body under that domain at q. Put c in the register.
2. Return through the frames in reverse order. For an application expose the first product Πx:A.B of the register. Offer the argument challenge at A. Continue with B[a/x] for the **written** argument a.
3. At λx:A with register U, the prover may take compatible β steps on U, one at a time, stopping at W. Choose a rule (p,q,r) in P. Offer A:p outside the binder or W:q inside. Continue outside with Πx:A.W. A new challenge reads its own syntax and domains, including any reductions in W.
4. At the end require the register to head-reduce to the requested literal for a sort query. An argument query needs no final comparison.

A finite winning tree is equivalent to the requested R conclusion in a valid context. Hence **EP fails in P iff some D sorting in an R-valid context loses**. A sort has no proper reduct, so neither ending can repair a loss. Conversely, if all these sortings win, the side premise B ↠ C of [C002](../research/claims/C002.md) gives D sorting of C at the given codomain sort by subject reduction. The context is R-valid by the body proof. The R product premise supplies the domain and codomain sorts and their rule. Win at C and use that rule again. This gives the local criterion, including recovery of the last sort premise. For universal EP finite tables suffice by [C024](../research/claims/C024.md).

## Why no comparison is needed

Follow one promised F derivation through the chain. With a variable at the bottom the assignment class is unique all the way out. Lookup fixes it, lambda wraps it in a product over the written domain, and application uses product injectivity and substitution. At a literal or product the only variation at the bottom is the literal c. At every prefix the class is then a chain of products from unmatched lambdas ending in c. A push adds a written domain. A pop consumes the first domain and substitutes the actual into the rest, leaving c. A pop with no product would try to apply a term typed by a literal, which the F promise excludes. Thus d is nonnegative in this case. Neither the remaining domains nor the argument requirements depend on c. This proves the output calculation, including a redex in the expected type. With a sort goal the final chain of products is empty. F permits changing its leaf to the requested sort.

More explicitly, every register is a possible F assignment. At a lambda it has a sort by ordinary correctness, including for a bare sort since F has every axiom. Every reduct W keeps this sort. Use conversion and the full rule table. At application [common domain](../formal/FrontierResearch/SortPaths.lean#L90-L104) and [first-product projection](../research/claims/C038.md#1-the-descent-test) give the product. Its sorted domain lets the actual take exactly that type in F. So the promises hold even at challenges which cannot win in P. By the chain calculation the argument endpoint is convertible to E. Only the final literal has to be read from E when the leaf is a sort or product.

To reconstruct R, read a winning tree from the inside out. One may first use local lookup and axioms without context formation. Product and lambda domain challenges supply validity when restoring the actual rules from a valid root. At application the argument assignment is convertible to the exposed domain by the query specification. They meet by confluence. Reduce **only the domain** in the function product and the argument assignment to the join. This leaves exactly the stated next register. Use the chosen W at introduction. In the other direction follow an R derivation, commuting weakening to lookup and axioms. The register always reduces to its corresponding proof assignment. At application every product used is below the first, so substitution preserves this invariant. At introduction stop at the actual body assignment of the proof. The offered sortings are proper subproofs. This constructs a finite tree, including the argument branches.

Thus a negative certificate can give a set of positions containing a D seed and excluding winning terminal states. Cover every legal prover move and retain one losing reply when challenged choices arise. Single contractions suffice. Conversely outside the finite winning trees these conditions hold by finite branching. From an actual D proof the prover can always make responses preserving ordinary typing in P. Follow its rules, joining the computed body type with the intended codomain and using D subject reduction at the join. A winning attack against these responses must continue forever. In the one-sort full table all choices preserve the promises, even when the prover never reduces at a lambda.

## A typed infinite play against every shallow choice

In the table ★:★ with rule (★,★,★), take G = ★→★, H = ΠX:★.X and variables g:G, h:H. Fix n ≥ 1, put Z = gⁿ ★, and write P X = X→★, Rz X = X→Z. For M:Z put

    L(M) = gⁿ ((λ_:★→Z.★) (λd:★.M))      out(M) = h L(M).

L(M):★ and out(M):Z by R when M:Z by R. But the register of out(M) is L(M). Its useful contraction to Z has depth n, counting child edges from zero. We count only optional register reductions at lambda frames. Head exposures, joining assignment domains when reconstructing R, and the size of the initial typing are separate.

Take U, τ, σ, d and p⁺ from [C018](../research/claims/C018.md#a-loop-with-a-visible-identity), with d x = τ (σ x). Use a fresh dummy binder in L. Replace the loop data as follows. Each last argument is now a continuation, so every call listed below supplies the entire written lambda prefix.

    J p = Πx:U. σ x p → Rz (Rz (p x))       Ω = τ (λp:P U.J p)
    E x = Πp:P U. σ x p → Rz (Rz (p (d x)))   Δ = λx:U.Rz (E x)
    A(p,b) = λx:U.λy:σ x p⁺.λk:Rz (p⁺ x). out(b (d x) y k)
    S(v,c) = λp:P U.λb:σ v p.λk:Rz (p (d v)). out(c p⁺ b k)
    K(v,c) = λf:Δ v. out(f c)
    B(v,y) = λc:E v. out(c Δ y K(d v,S(d v,c)))
    c₀ = λp:P U.λb:J p.λk:Rz (p Ω). out(b Ω A(p,b) k)
    b₀ = λx:U.λy:σ x Δ.λk:Rz (Δ x). out(k B(x,y))
    M₀ = c₀ Δ b₀ K(Ω,S(Ω,c₀))

In R we have σ (d x) p ↠ σ x p⁺ and σ Ω p ↠ J p⁺. Thus A(p,b):J p⁺ when b:J p. The type of c₀ is Πp:P U.J p → Rz (Rz (p Ω)). This gives S(Ω,c₀):E Ω. Likewise S(d v,c):E (d v) for c:E v. In both cases join the input assignments using those two reductions and (p⁺) z ↠ p (d z). K(v,c):Rz (Δ v) for c:E v, reducing the input for f at the call. For y:σ v Δ this gives B(v,y):Δ v up to conversion, sufficient for k by the same join. Thus b₀ has the required assignment up to conversion and M₀:Z. In each introduction with body out(N) one can reduce L(N) to Z before forming the product.

Let vᵢ = dⁱ Ω, pᵢ = (+)ⁱ Δ, bᵢ₊₁ = A(pᵢ,bᵢ) and cᵢ₊₁ = S(vᵢ,cᵢ). Write Kᵢ = K(vᵢ,cᵢ₊₁). Start at Mᵢ = cᵢ Δ bᵢ Kᵢ. On a fully applied definition with final body out(N), pass to the simultaneous instance of N. This is exactly the payload of its register if the prover makes no optional reductions. The successive calls are

    cᵢ Δ bᵢ Kᵢ  …  c₀ pᵢ bᵢ Kᵢ
    bᵢ Ω bᵢ₊₁ Kᵢ  …  b₀ vᵢ bᵢ₊₁ Kᵢ
    Kᵢ B(vᵢ,bᵢ₊₁)     B(vᵢ,bᵢ₊₁) cᵢ₊₁     Mᵢ₊₁.

This is a calculation on syntax. The first two rows each have i+1 calls of arity three, followed by two calls of arity one. No head reduction of a challenged subject occurs.

## One deletion and one fixed source

With g free and k fresh put

    Cₙ = Πh:H.Πk:((★→Z)→★). k (λw:★. (λz:Z.z) M₀)
    Dₙ = Πh:H.Πk:((★→Z)→★). k (λw:★. M₀).

Both have R sort ★ by the calculation above. Close with Πg:G. In Dₙ follow the lambda argument of k. At each saturated call continue through its three or one pushes and the matching pops. At w demand the resulting register L(N). Follow the n arguments of g, then challenge the argument λd:★.N of the eraser. Now do the same at d. Extra unused binders just weaken the terms.

This works against **all** optional reductions of depth < n. The innermost push starts with L of the open payload. The next pushes can change only domains of a product prefix around L, since the n outer heads g are variables. Popping those products discards their domains and substitutes exactly the original arguments. No surrounding binder is substituted for g. The next demand is still precisely L of the next call. This yields infinite play. Reducing L to Z instead ends this attack.

In fact Cₙ needs no optional step. The finite replay at n = 1 below supplies the base case. To extend it, replace every g u by gⁿ u recursively throughout that replay. All g occurrences are applied. Treat g u as its own constructor, leaving the lookup type G fixed. Substitution preserves this grammar and commutes with the replacement, since neither a stored argument nor a substituted term is a bare g. Head steps to products and literal sorts commute as well. At a chain starting at g the extra applications each require another argument of type ★ and return ★. Replay the old argument tree inside them. In Dₙ reuse the M₀ argument tree of the identity, continuing instead at w. The final register is L of the next call, so **one step at depth n suffices**. Its result Z has the direct variable-spine sorting. This proves the depth lower bound is sharp in this game.

For a single closed R input use the **original** C018 stages Wᵢ with answer type G→★ and operator

    F f g = Π_:C₁(g). f (λx:★.g (g x)).

Take Πg:G.W₀ g. The [stage typing](route-a-front.md#one-fixed-input) works with the new answer type throughout Δ and the handler, omitting the extra dummy argument. Explicitly p ↦ p⁺ on the c side and x ↦ d x on the b side match the same two domain reductions above, and F has type (G→★)→G→★. So Wᵢ:G→★ at every i. Each opening adds one domain C₁ at the current function and passes its square. Contract the generated calls of the iterated square at every applied g in that domain. At opening i from zero this gives Cₙ with n = 2ⁱ. Deleting its identity gives Dₙ. The prefix products and remaining applied stage all have direct R proofs. The opponent can choose that domain, so no one depth works throughout this cone. This does not give one position losing at every depth.

## Falsification and replay

Run `python3.12 -B experiments/route-a-closure/demand.py` from the root (Python 3.12.5). The [literal checker](../experiments/route-a-closure/audit.py) takes full compatible closures with separate substitution code.

* 9,700 local sort comparisons on syntax up to seven nodes and 49,152 on twelve tasks across all 4,096 two-sort tables agreed with the literal checker. These include wrong sorts, a reduced expected type, and multiple output choices. [C016](../research/claims/C016.md) needs a register change. Omitting root validity accepts x:★ with no axioms in the context x:★. Omitting the typing promise accepts y x with y:G→★ and x:★.
* At n = 0, 1, 2, 4, 8, 16 the independent [batch checker](../experiments/route-a-closure/checker.py) accepts M₀ at Z. Z is normal. The literal checker sorts L(z) for fresh z:Z. Substitution gives L(M₀). A first test asking for M₀:★ was wrong for n > 0. For each n the game accepts the source with zero optional steps and the target with one specific erasure at w. The 168 calls over four rounds agree with a separate calculation by head substitution. The fixed input test rebuilds the first five openings and wins both before and after deletion.
* At n = 2 change the w domain and its occurrence in k's type to a sort a ≠ 0, with ★ = 0. Require 0:0, (0,0,0) and some b,p,q with a:b, (b,0,p), (p,0,q), (q,0,0). Use [tables](../experiments/route-a-closure/hunt.py) on all two-sort tables and 1,024 sampled cyclic tables for each of three and four sorts (seed 230136 + sort count). Both sides win in all 640 + 1,890 + 2,888 eligible table and binder pairs, including 1,319 without a:0.
* Limits are 96 head iterations, 500,000 nodes in bounded operations, 5,000 terms per literal closure, 200,000 queries per game and 128 choices per lambda (one for directed runs). The batch check allows 10,000 queries. Blind search on a whole mask hit limits. This is **unknown**. The infinite play above uses the syntax argument, independent of timeouts.

Only the application bridge was tested in Lean 4.33.1 by stdin. For arbitrary P, Γ D f a:T, Γ D f:U and U ↠ Πx:A.B imply Γ D a:A and Γ D f a:B[a/x]. Use correctness, subject reduction, product inversion, [commonDomain](../formal/FrontierResearch/SortPaths.lean#L90-L104) and conversion at A. The test reported `propext` and `Quot.sound`. The game and lower bound are informal.

**What remains.** This excludes a fixed syntactic depth cutoff for this search. It gives no lower bound on binder depth, number of steps or runtime. A counterexample must defeat every finite choice on **one** ordinary input. Can the dependent result keep a recursive call exposed in every possible reduct while still admitting the original ordinary derivation?
