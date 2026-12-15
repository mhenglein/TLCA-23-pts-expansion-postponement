# Testing recursive callers with several possible sorts

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Experiment](../experiments/route-a-closure/sealed.py) · Informal proof for review. [Historical EP](../research/problem.md) remains open.

**Search result.** A counterexample using the private C018 machine below would give counterexamples on all sufficiently deep finite unfoldings with a fresh variable at the end. Neither the program nor its result type needs to normalize. No typing of either is assumed. This removes the [output restriction](route-a-active.md#programs-and-finite-tests), even when the caller depends on the result and uses it in declarations. It gives no computable bound on the depth needed for a negative answer.

## Break two proposed tests first

In the [first control](route-a-active.md#falsification-and-replay) take 0:0, 1:0, 000 and 001. With L = 0→0 and G(g) = λv:0.0→g v the raw W₀ 0 cannot have sort 1 even in ordinary typing. Every positive unfolding applied to 0 admits 1. Keeping the original assignment until the call runs matters.

Putting an identity at L around the unfolding fails in the other direction. In table 345 take 0:0, 1:1 and rules 000,010,100. With L = 1 and G(g) = g the raw call has R type 1. No rule accepts the inputs 1,1 needed by λz:1.z.

Use instead, for e = 0 in the examples,

    B(t) = (λp:(e→L).p e) (λd:e.t)    →    (λd:e.t) e    →    t.

The dummy d is fresh. Before the first contraction every R assignment is a **reduct of L**, even if L and t have been reduced independently inside the application. The head variable p forces that bound. The second contraction permits exact substitution of e.

## Claim and consequence for both endings

Assume e:e and (e,s,e) for all s, as in ★ and [Ω⁺](../research/claims/C088.md). Let Γ be R-valid. Use arbitrary raw L over Γ and G over Γ,g with g fresh. Use the [marked definitions](route-a-active.md#programs-and-finite-tests) verbatim with these L,G. In particular

    Δ = λx:U.E x → L                       a private α:e occurs in U
    h₀ = λx:U.λy:σ x Δ.λc:E x.G[c Δ y (S c)/g]
    Wᵢ = cᵢ Δ hᵢ cᵢ₊₁    ⇝    G[Wᵢ₊₁/g].

In Γ,α:e take any local declarations Ψ and subject M mentioning α only inside whole Wᵢ leaves. Require at least one such leaf. At depth n **strictly above** every initial index replace the leaves everywhere, weakening under binders, by

    Xₙ = g                   Xᵢ = B(G[Xᵢ₊₁/g])    (i < n).

The open context starts Γ,g:L. Use one fresh g throughout the cut. For J = D or R separately and each literal sort s,

> Γ,α:e,Ψ ⊢J M:s iff Γ,g:L,Ψₙ ⊢J Mₙ:s at some allowed depth iff it holds at every sufficiently large depth.

In particular, one D success on a cut and arbitrarily deep R failures suffice. Conversely a real literal failure survives on **every** sufficiently deep cut. Neither historical ending can change a literal.

For a D judgment at a nonliteral T with the same restriction on α, replace the subject by

    Πk:((e→T)→e). k (λd:e.M).

This has D sort e by type correctness. An R sorting at e would require T sorted and M assigned some U ≡ T, by inversion, [thinning](../research/claims/C027.md#moving-a-binder-without-an-inhabitant) and substituting e for d. Join U and T by assignment reduction and use the final rule. Thus **any failure** of historical EP in this syntax gives a literal failure to which the claim applies. The new finite witnesses may be larger and may contain independent sources of divergence.

## What a typing forces on the open program

For either J consider the two requirements

    Γ ⊢J L:s                  Γ,g:L ⊢J G:V, V:q    with V ≡ L

for some s,q,V. In D one can use V = L. No such conversion is presumed in R.

**From a cut.** Invert to an innermost written B(G). It exists even if g is absent from G. The declaration g:L supplies the first requirement. Inverting the lambda argument gives the two typings under d, and comparison with the domain e→L gives V ≡ L. Remove unused variables. Here and below use [R thinning](../formal/FrontierResearch/Thin.lean#L118-L131). For ordinary strengthening one can use the [ordinary reconstruction](route-a-active.md#ordinary-typing-can-introduce-unrelated-types) with no leaves, comparing the same syntax with and without extra declarations. Recover a type convertible to the old one using only retained variables. For a specified retained type recover its sorting the same way, then convert. A bare unsorted sort is already exact.

**From a real call.** Invert to a Wᵢ, keeping its surrounding context for now. Inversion into the product in Δ forces L sorted. Drop the binders after Γ from that sorting. In both systems the domain where cᵢ Δ takes hᵢ converts to

    J(Δ⁺ⁱ) ≡ Πx:U.σ(dⁱ x) Δ → E(dⁱ x) → L.

Here J(p) denotes the C018 product. The constant handler below uses a fresh name unrelated to the marker's dummy argument. Use the [counter calculation](route-a-active.md#exact-r-transfer) for R and [common product domains](../research/claims/C026.md) against the same canonical counter typing for D.

In D reduce hᵢ to the three lambdas at the displayed domains. Ordinary subject reduction, inversion and conversion give G[c Δ y (S c)/g]:L there. Use the [constant handler substitution](route-a-feedback.md#extract-the-open-operator) with the additional dummy argument of U. Introduce g:L, take x = Ω, y = a⁺⁽ⁱ⁺¹⁾ for a = λx:U.λy:σ x Δ.λc:E x.g and c = cᵢ₊₁. The three types match by σ Ω p ↠ J(p⁺) and σ(d x) p ↠ σ x (p⁺). The inserted call reduces to g. Reduce all copies and remove the unused declarations.

In R invert down to the **written** h₀ inside hᵢ. Its last body has some assignment T, sorted by introduction. Replace every neutral call c Δ′ u w by g, where Δ ↠ Δ′ and the operands are independent of local binders of G. The operand w can itself contain c. Stop at the complete three-argument call before looking inside it. This [neutral projection](route-a-returns.md#separate-converse-for-reduction-only-typing) gives G:V and V:q over Γ,g:L with V the projection of T. Indeed c has a declaration below E(z), meaning a reduct. Its last result after the first two arguments is below Δ′ applied to an argument. The first product has codomain below L. Thus **every** assignment of a neutral call is below L and is available for g by reduction. All assignments stay in the grammar over Γ and these calls by lookup, substitution and beta closure. This works in annotations too.

The actual type supplied for hᵢ converts to the displayed product. Each precomposition λx.hⱼ(d x) substitutes d x into the preceding codomain up to reduction. Thus T with these first parameters instantiated converts to L, by product injectivity. Map c to the raw constant function of three arguments returning g and the other machine variables to e. The neutral calls reduce to g and the map fixes Γ,L. This gives V ≡ L.

**Sufficiency at each leaf.** Choose L ↠ K ↞ V. The two introductions give

    λp:(e→L).p e : (e→L)→L    then (e→K)→L
    λd:e.G       : e→V        then e→K.

Thus B(G):L **exactly**. The left reduction leaves the second occurrence of L alone. No sorting of K is needed. For instance let L = (λz:e.e) e and V = (λz:e.z) e. Neither reduces to the other. In a:V,g:L take G = a. In ★ the R assignments of B(a) are L,e, whereas both (λd:e.a) e and a have only V,e. Inferring the assignment of the intact application from its contractum would miss L.

Iterate B by [exact substitution](../formal/FrontierResearch/Regular.lean#L77-L97). For Wᵢ use the same counter typing. In h₀ the neutral call has exact L by the usual joins. Substitute it in G:V and V:q. The last introduction uses (e,q,e), and the preceding ones use (e,e,e). Precompose as above. The handler assignment converts to the required domain. Join there and at cᵢ₊₁, leaving **exactly L**. No step reduces an R subject.

## From the cut back to the call

Given a cut typing the two requirements hold. In D substitute Wₙ for g. Replace the expanded occurrences by Wᵢ. At these intact occurrences all assignments convert to L by the counter and the head p in B. This claim need not hold after the wrapper contracts. Restore the subject by [ordinary folding](route-a-active.md#ordinary-typing-can-introduce-unrelated-types), changing binder declarations by context conversion. The instance in an application result converts back to the old type.

**R needs a directed argument.** We do not assume Wᵢ reduces to B(t). Pair cut terms on the left with concrete terms on the right. Use the same constructors and ordinary variables. Also allow

1. g paired with Wₙ,
2. (λp:(e→L′).p e) (λd:e.t′) paired with Wᵢ, where L ↠ L′ and G[Xᵢ₊₁/g] ↠ t′,
3. (λd:e.t) e paired with u whenever t pairs with u and d is unused.

Each right side converts to the left filled with Wₙ. Pairing commutes with substitution for a local variable, since the fixed calls and case 2 contain no locals.

Every left reduction can be followed on the right to another pair. For 2, ignore internal reductions. At its root unfold Wᵢ to G[Wᵢ₊₁/g]. Follow the path to t′ from G[Xᵢ₊₁/g] using the same result with **strictly smaller maximum remaining depth** n−i of case 2. Finish by 3. For 3 ignore the root step and follow reductions of t. Constructor steps use substitution at a root and induction within children. Formally induct on the depth bound, then path length, then the pairing for one step. No step increases the bound.

For **any** pair m,u under valid paired extensions and **any** left R proof m:A, there is a right R proof u:C with A,C paired. Induct on the left proof using lookup. At 1 or 2 every left result is below L and W has L. At 3 invert to a strict subproof d:e ⊢ t:T, with T[e/d] ↠ A. For the given inner pair t,u the induction hypothesis under d provides u:V with T,V paired. Exact substitution gives u:V[e/d] since d is unused in u. Follow the left path to A from the pair T[e/d],V[e/d], obtaining V[e/d] ↠ C with A,C paired. Reduce the right assignment to C. Neither T nor A needs to lie below L here. At a binder first transfer the domain sorting, then the body. At introduction transfer the sorting of the body's assignment using the pairing just obtained. At application the left assigned product pairs structurally with a product. Two images of the same domain convert by the filling observation. Reduce just the assigned domain and argument assignment to a join. The codomain instance stays paired by substitution. Replay any final reductions. Extend the local context one declaration at a time. Literal assignments stay literal.

This direction and ordinary projection below suffice for passing any concrete failure to finite terms.

## From the call to a cut

Use [the private marker and counter index](route-a-active.md#why-a-concrete-comparison-survives). A suspended call at i has shape f b with cᵢ Δ hᵢ ↠ f and cᵢ₊₁ ↠ b. The last operand has the unchanged domain P U with α reached through binders only. Its normal form determines i independently of G and L. Thus a suspension cannot also be an application of two outside terms. Outer syntax is unrestricted except that α occurs only in such leaves.

**Two stages of a suspension.** Trace the application supplying hᵢ to the counter. Until that application contracts, read the leaf as Xᵢ. Call this the first stage. Its R assignments are all below L by the directed cᵢ bound, since (Δ⁺ⁱ) Ω first exposes E(dⁱ Ω)→L. Its D assignments convert to L by inversion on the counter. More explicitly c₀ still has h as head in its body. Lookup and product injectivity force the result to convert to p Ω. Precomposition substitutes p⁺. The same calculation holds if cᵢ Δ has already consumed Δ.

After that application contracts, f is below hᵢ Ω hᵢ₊₁ by [head projection](../research/claims/C038.md#1-the-descent-test). Read the second stage as G′[Xᵢ₊₁/g] as follows.

* Follow function children and lambda bodies to the innermost handler binder λc. Before applying b, this path consists only of the precompositions, the x,y binders and their applications, some already contracted. Each step above λc substitutes in domains and arguments and keeps this binder exactly once. The operand b remains separate.
* Inside λc the body is a reduct G′ of G with each surviving g independently replaced by c Δ′ u w. Before any steps these are c Δ y (S c). Keep track of the substitutions ρ that would consume the remaining outer binders down to λc. Then Δ ↠ Δ′, hᵢ₊₁ ↠ uρ and S c ↠ wρ. At the initial hᵢ Ω hᵢ₊₁ these follow by consuming the precompositions. A contraction on that path composes the substitutions. A step within an argument reduces its residual copies after ρ. A step in a domain cannot change the path. Inside the body the neutral head c only permits steps in its operands. All other steps are steps of G′, since the payloads ignore its local binders. Substitution may copy or erase whole payloads, including in annotations.
* On contracting the final application the payloads now have four operands independently below cᵢ₊₁, Δ, hᵢ₊₁ and S cᵢ₊₁. These are first-stage suspensions at i+1. This step preserves the reading.

Consequently **every chosen reading** follows concrete reductions by reduction at all sufficiently deep cuts. At the stage change reduce Xᵢ through both wrapper steps and reduce G to the G′ already present. Elsewhere follow the preceding cases or use ordinary substitution. No suspension itself is a lambda. Two readings of the same term agree up to conversion at all large cuts, since each leaf reading converts to Xᵢ. Confluence now projects every concrete conversion between terms in this grammar. Conversely filling g with Wₙ gives a term convertible to the concrete one.

**D projection.** Only first-stage leaves are needed. A finite concrete reduct may be continued to one with only such leaves by finishing each second-stage call once, without entering the next calls. Thus a join used in reconstructing an assignment can always be taken in this smaller grammar. A literal or product at the join stays a literal or product.

Apply the [ordinary comparison and reconstruction](route-a-active.md#ordinary-typing-can-introduce-unrelated-types) with first-stage leaves as inert symbols. They have D type L by subject reduction, all their D assignments convert to L, and their cut images Xᵢ have the same property. The only nonstructural paths needed are joins of assignments and exposure of products or sorts, covered above. For clarity, in reconstructing a lambda body with recovered type C ≡ V and intended V:q, join at a first-stage term U. Then U:q by subject reduction. If C is nonliteral its cut is too, so correctness and subject reduction give Uₙ some sort for all large n. Mixed comparison on U gives one symbolic reduct with sort q on both sides eventually. This uses the finite list of comparison witnesses, without normalizing U. If C is literal use its axiom. Rebuild with the original rule. As before this recovers exact literal judgments, including each local declaration sorting in order.

**R projection.** Second-stage leaves matter here. Given a reading of the subject and declarations, produce a reading of the assignment with an R proof at every sufficiently large depth. At a first-stage leaf reuse Xᵢ:L and reduce the assignment.

At a second-stage leaf invert along the stated path to the written body under λc, obtaining an R assignment T there. The assignment of f b is below Tρ[b/c]. Indeed each lambda records the actual body assignment under a product. Each application consumes one recorded product, possibly reduced first, and substitutes its argument. Reading the path back out therefore gives the stated bound by substitution compatibility. This is a calculation on assignments, **without substituting a merely convertible argument into an R derivation**.

Project the body proof through its neutral calls, as in the open-program test. Use only payloads satisfying the three bounds with ρ above. This class is closed under internal reduction. Its occurrences cannot mention the local variables of G′, so assignment reduction and substitution preserve the class. This gives G′:T° under g:L, where T° replaces all those calls in T by g. In Tρ[b/c] each becomes a first-stage suspension. Thus T°[Xᵢ₊₁/g] is exactly one reading of Tρ[b/c]. Obtain its R proof by exact substitution and follow the remaining assignment reductions by the path property.

For ordinary syntax use the same derivation induction as in the reverse direction. Assignment reductions use the forward path property. At application, two readings of the same domain join at sufficiently deep cuts. At introduction, use the body assignment's chosen reading when projecting its sorting. All depth bounds come from finitely many premises and paths. This proves the claim.

## Checks and limit

Run `python3.12 -B experiments/route-a-closure/sealed.py` and [the earlier replay](../experiments/route-a-closure/active.py) with Python 3.12.5. The earlier default output is unchanged.

* Over all 1,024 two-sort tables containing 0:0 and 000 the extra sort in the first example was available in 0, 452, 456 and 458 tables at the initial call, just after supplying h, just before supplying the final argument and just after it. This repeated at indices 0,1,2. The outer wrapper gave 0 and after both contractions there were 458. The entire theorem assumes the specified row.
* In the 512 tables also containing 010, test all 834 raw G of size ≤5 over both sorts and g with L = 0. Compare W₀ and depths 1,2 at sort 0. All three said yes 43,451 times and no 383,537 times. Twenty raw queries were UNKNOWN, all with G = λu:1.λv:g.v. The open test rules out even D there by lambda inversion. The [literal checker](../experiments/route-a-closure/audit.py) on G agreed with both cuts in all 427,008 tests. Only 74 bodies depended on the table.
* Six fixtures test 380 inner reducts counted per input. In 370 cases the first wrapper contraction admitted an additional assignment. Each was also available after the dummy contraction, as required in case 3. Separately the script sampled 162 partially evaluated handlers (seed 230165) at indices 0–2. Of their next steps 160 kept the exposed body and two contracted one redex in it. Thirty-six typing checks per table include open declarations, a divergent result type and an operator with only a convertible assignment. Six checks over four sorts ensure that neither 2 nor 3 is mistaken for the private marker. The original and three finite forms of the following example passed. The first cut also passed the literal checker.
* The literal checker verifies the incomparable example including the intermediate assignments. The batch checker verifies exact L for three calls and cuts over all 512 tables. In the six fixtures at indices 0 and 1 take every head prefix from consumption of h up to but excluding consumption of the final b. Try **every proper redex position** in each. Of 988 steps, 960 left the exposed program fixed and 28 gave one open step. After supplying b the script compares the four operands of each surviving call with the next stage by normalizing each operand separately. This last test uses terminating pieces only.

Take 0:0, 1:0, r:r and rules 000,001,010,0r0,r10. With the first example write Tᵢ = Wᵢ 0. Test

    Πh:(ΠX:0.X). Πk:((r→(0→T₁))→0). k (λd:r.h T₀).

The lambda needs its body type at sort 1. T₀ lacks it, but reduce the **assignment** of h T₀ to 0→T₁ and use 001. This gives exact R sort 0. The enumeration uses 10 assignments per lambda and 120,000 batch queries. Other batches use up to 128 assignments and at most 100,000 queries. Literal closure is capped at 5,000 terms and weak head search at 96 steps. Bounded misses alone prove nothing.

The search can now remove the marked machine before tackling a proposed negative. A caller with access to α can still [defeat the replacement](route-a-active.md#falsification-and-replay). The remaining question is whether one can cover a caller that constructs part of the same machine internally, including through substitution in an assignment.
