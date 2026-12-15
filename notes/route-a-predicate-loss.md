# Can repeated selection destroy a predicate typing?

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Experiment](../experiments/route-a-closure/predicate_loss.py) · Informal. [Historical EP](../research/problem.md) is open.

**A smallest failure of the [one-variable test](#a-strictly-smaller-test-for-the-full-problem) cannot be the recursive controller below.** With two states alternating, the infinite test starting at 1 succeeds exactly when the two separate tests B₁ p₁ and B₂ p₂ do, provided the predicates work on a fresh variable. The predicates may themselves diverge. With any number of states, test only the entries visited before the first repeat. Each entry still asks about *all* reductions.

The size argument uses only the [finite test](#removing-a-recursive-supply) and the [orbit calculation](#which-predicate-is-responsible). The classification below explains why testing literal selectors suffices for upper predicates.

## Which inputs can break an upper predicate?

Work in an R-valid context, with e:e and (e,e,e). Use ordinary D, reduction-only R and [C033](../research/claims/C033.md#2-two-classes-of-arguments). Write “t handles A” when every t ↠ v admits v ↠ w with an R assignment w:B for some A ↠ B. This is invariant under conversion of subject or target by confluence and reduction of assignments. Handling survives any permitted variable map. A contraction in the image lifts at the same position even if names coincide, since a variable cannot supply a lambda. Map the response forward.

Upper U tests all lists of lower L arguments and L tests all U lists, including the empty list, in every permitted future context. We use L ⊆ U. Membership persists under these maps by composition and at convertible legal types by the list definition. All members handle their type.
A legal handled neutral (no lambda reduct) is lower. Indeed in each future it still handles and is still neutral by lifting paths. Each upper input handles its domain. By [neutralStep](../formal/FrontierResearch/Spines.lean#L97-L115), handling passes across one application, keeping neutrality. Both parts reduce separately. Join their returned domains by reducing *assignments*, apply and use compatibility on the codomain. No R formation of the join is needed. Iterate to pass all upper lists, giving L. This uses [C042 §2](../research/claims/C042.md#2-neutral-arguments-belong-to-the-lower-class) locally. In particular a fresh variable handles by R lookup, so is lower and upper.

For n ≥ 1 put

    H = ΠX:e. X → … → X       (n inputs after X)
    pⱼ = λX:e. λx₁:X. … λxₙ:X. xⱼ        K = H → e.

**Claim.** For ordinary t:H, upper is equivalent to handling H. Every such handled t that cannot reduce to any pⱼ is lower. Consequently for **any upper B:K**,

    B is lower  ⇔  each B pⱼ handles e.

**Proof.** In any future take fresh X:e and xᵢ:X. Each generic prefix t X x₁ … xᵣ handles the remaining normal type. Start with t. At a neutral prefix use the application argument above. Otherwise expose a lambda and reduce its outer annotation to the prescribed normal domain e or X by D subject reduction, generation and product injectivity. Request any body reduction under that lambda. Invert the response at the normal product. Before final assignment reductions the introduction used this same domain and a codomain reducing to the prescribed one. Reduce the body's assignment accordingly. Thus the body handles that codomain. Applying to the fresh variable contracts to a renaming of this body. This argument constrains only the exposed binders.

Now specialize to any handled A:e, aᵢ:A. These hypotheses hold for either class of inputs by the empty test in the chosen future. Convertible list choices give these typings and equivalent endings by product injectivity and D conversion. Let d be complete development. For a generic prefix m and this substitution σ,

    dᵏ(mσ) = (dᵏm)[dᵏσ].

Here is the induction, independent of the development bound. Every subterm in every D reduct of m has a D typing in its local context by subject reduction and generation. A subterm X b or xᵢ b requires e or X convertible to a product by lookup inversion, impossible by confluence. This includes annotations.

For one round induct on syntax. Variables use dσ, sorts stay fixed, and both binders lift σ since d commutes with shifting. In (λw:C.b) a use the two inductions for b,a and substitution composition. At every other application f a the substituted f is still syntactically a non-lambda. Only a replaced variable could change that constructor, excluded above. Apply both inductions componentwise. Repeat the one-round argument at dᵏm. Compare [Route B §50](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/8d303cd84a05bd900bfbeba6f6457018f9679ea0/notes/overnight-identity-r2.md#50-a-function-at-a-generic-type).

After any k-step request continue to the left side by [C007](../research/claims/C007.md). Handle dᵏm at its exact normal type. For each i choose dᵏaᵢ ↠ aᵢ′ with R assignment aᵢ′:Aᵢ and A ↠ Aᵢ. Join those finitely many assignments and dᵏA under A, then use handling of A at e to get a further A′ of R sort e. Reduce the assignments of the aᵢ′ to A′. Exact R substitution now gives the response with A′ replacing X. This also covers the prefix with no data.

If the full instance ever reaches a lambda, the same equality forces dᵏm to be a lambda or a substituted variable. Its D type is X, ruling out a lambda and X itself. An older head stays put under σ and cannot yield a lambda. So t X x₁ … xₙ ↠ xⱼ. This implies t ↠ pⱼ. In a path f v₁ … vₛ ↠ xⱼ with fresh distinct variables, the first step outside f must contract its first application. No later application can contract while its left child is an application, and the arguments are normal. So f exposes λw:C.b and the remaining path starts at b[v₁/w] v₂ … vₛ. Substitution here just renames the binder. In our prefix reduce C to e by generation, replay the remaining path under that binder, and induct on s with the subsequent domains X. No termination assertion is needed for other paths.

Without such a projection the full instance stays neutral and accepts every upper suffix. A projection in a renamed term lifts back since pⱼ is closed. For t ↠ pⱼ the full instance reaches aⱼ, which accepts every lower suffix when lower. This proves the claim at H. For B, every upper input is either lower or reduces to a literal pⱼ. Use B's upper test in the first case and the assumed handling in the second. There is no further argument at e. Conversely each pⱼ is upper.

**The finite list is sharp.** Suppose EP fails in the mixed systems of [C109](../research/claims/C109.md), including the universal test in Ω⁺. Take its upper F:T→e and b:T for which F b fails to handle e. Put A=T→e. It handles e in every future by forming the arrow after repairing T, so A is lower at e. The constant C=λ_:T.e is upper by the same repair and its constant return. For *any* subset S of indices form

    B = λh:H. h A f₁ … fₙ b       fⱼ = F if j ∈ S and C otherwise.

This has R type K. Specifically [C109's premises](../research/claims/C109.md#theorem) give b:T in R and both the R body and sorted product for introducing F in R. Hence all n inputs have exact R type A. Also B is upper. A lower h accepts the displayed upper list. Taking h fresh proves handling under the abstraction too. Exactly the calls indexed by S fail. Thus each pⱼ really can fail the lower test, even starting in another valid context. Extend the witness context by a fresh copy of that context, use weakening and drop unused declarations from any purported repair by [thinning](../formal/FrontierResearch/Thin.lean). Existence of F,b remains open.

## Removing a recursive supply

Keep e:e and (e,e,e). Take **any closed normal P with R sort e**, e.g. H or K. Write G(g) for an ordinary term of type P under Γ,g:P. Use the [C018](../research/claims/C018.md#a-loop-with-a-visible-identity) calls Wᵢ with Δ = λx:U.E x → P and F = λg:P.G(g), where U here denotes C018's universe term. In particular

    Wᵢ = cᵢ Δ hᵢ cᵢ₊₁  ↠  G(Wᵢ₊₁).

The original calls have D type P by the same joins as in [C018](../research/claims/C018.md#why-the-initial-type-is-legal). The last arrow of Δ now returns P, and F returns P on its recursive input. The counter definitions do not involve P. No equation between adjacent stages is assumed.

**Finite test.** Suppose G(g) handles P. Fix any argument list a and ending T in Γ. If for arbitrarily large n the open terms Gⁿ(g) a handle T under Γ,g:P (weaken a,T), then Wᵢ a handles T. In particular a failed request forces failure at **every sufficiently long finite iterate**, even if G calls g repeatedly.

Here are the details ensuring an *exact* final substitution. Use the [normalized components](route-a-feedback.md#extract-the-open-operator), writing N for normalization of the fixed parts only, s for C018's shift, and d for development.

    Cᵢ = N(cᵢ)              δ = N(Δ)             u = c δ y N(S c)
    Bᵢ = N(σ(sⁱ x) Δ)      Dᵢ = N(E(sⁱ x))
    Hᵢ(b) = λx:U.λy:Bᵢ.λc:Dᵢ. b[u/g]
    Nᵢ(b) = Cᵢ δ Hᵢ(b) Cᵢ₊₁

For G ↠ b the call reaches Nᵢ(b) by reducing the wrapper, fixed pieces and open body. For b:P in R, **Nᵢ(b):P in R**. To see this, use the following component calculations inside the one-sort fragment generated by e, then weaken.

* [Shifts, powers and domains](../supplements/persistent-sorting/LoopCofinal.lean#L218-L286) give Dᵢ:e, Bᵢ:e and δ:U→e. In the delta calculation the normalized power is λx:U.Dᵢ→P. Use the given normal R sorting of P in place of e:e on the right of this arrow.
* The unchanged [counter calculation](../supplements/persistent-sorting/LoopCofinal.lean#L370-L392) with [cleanC](../supplements/persistent-sorting/LoopCofinal.lean#L510-L527) gives Cᵢ an R assignment convertible to Πp:(U→e).J(p⁺ⁱ)→(p⁺ⁱ) Ω. Here J is C018's induction predicate. The normalized body applies h to N(Ω) and N(h⁺), leaving the codomain of the normalized J instantiated at N(Ω). Thus this calculation needs uniqueness only within the fixed one-sort code.
* In Hᵢ, applying c to δ and y leaves an assignment convertible to δ(sⁱ⁺¹ x). This reduces, after joining, to an arrow ending in literal P by normality. N(S c) is λp:(U→e).c N(p⁺), with assignment convertible to E(sⁱ⁺¹ x) by σ(s t) p ≡ σ t (p⁺). For this introduction substitute the R-typed N(p⁺) in the sorted codomain of Dᵢ, as in [wrapLam](../supplements/persistent-sorting/LoopCofinal.lean#L352-L358). Join the domains by reducing assignments. Thus u:P exactly. Substitute in b and introduce the three binders.
* The handler assignment matches J(δ⁺ⁱ) up to conversion by the same σ identity. Apply Cᵢ to δ and the handler, joining at the domain. The result is convertible to δ(sⁱ Ω), hence reduces to an arrow ending in P. Its domain matches Cᵢ₊₁'s assignment by σ Ω p ≡ J(p⁺). Join and apply once more.

For any b we have d Nᵢ(b) ↠ (db)[Nᵢ₊₁(db)/g]. Development commutes with inserting u since u is normal and variable-headed. Outside the handlers only Cᵢ δ initially contracts. As in the [cell calculation](2026-12-14-loop-body.md#proof), precompose the developed handler with the shift. After the first contraction only the binder annotations need normalization since u ignores x. The other handler copy consumes N(Ω), this new handler and Cᵢ₊₁. In each resulting u normalize the last operand to Cᵢ₊₂.

Choose b₀ below G and bⱼ₊₁ below d bⱼ, all typed exactly P in R. This uses handling of **the one open G(g)** repeatedly, since each request starts below G and P is normal. Then d Nᵢ₊ⱼ(bⱼ) reaches bⱼ₊₁[Nᵢ₊ⱼ₊₁(bⱼ₊₁)/g]. All supplies are applications. By [finite factorization](2026-12-14-finite-unfolding.md#what-must-happen-in-every-finite-test) a k-round request from Nᵢ(b₀) a continues, for any n ≥ k, to

    (dᵏ ((b₁[b₂[…bₙ/g]…/g]) a))[Nᵢ₊ₙ(bₙ)/g].

Choose such n passing the open test. Before final substitution the displayed term reduces from Gⁿ(g) a by compatibility, so use its response. Substitute the exact R supply simultaneously in every copy. T ignores g. This proves handling for the cell and hence Wᵢ. See also [System.handles](../supplements/persistent-sorting/Unfold.lean#L181-L191). No R subject reduction or normalization of G was used.

**Consequence.** Fix either class. Assume for every permitted ρ:Γ→Δ and every v:P in that class in Δ, (ρG)(v) belongs to it there. Then Wᵢ belongs too. For a test in Δ, extend the map further to Δ,g:P, weakening the entire list and ending so neither uses g. Fresh g is lower by R lookup and neutrality. All *original* finite iterates belong by induction, so they handle P and pass each weakened test from that future by membership. Apply the finite test separately to each list and ending. The selected bⱼ need no class membership. Closed P and the fixed code commute with every ambient variable map.

**Self-application at H.** Even if G merely sends lower to upper in every future, Wᵢ is upper. If G(g) reduces to a projection, Wᵢ reaches it too. Otherwise nonprojection of G(g) survives every permitted map by lifting. All Gⁿ(g) there are lower nonprojections, starting with fresh g, so Wᵢ is lower by the finite test.

For the induction, suppose G(v) projects for a nonprojecting lower v. Evaluate G(v) X x₁ … xₙ to the selected fresh xⱼ by weak head steps. This form of [standardization](../formal/FrontierResearch/WeakHead.lean#L32-L111) follows by taking a variable as the endpoint of Sim, where only the variable and head cases remain. Replay with g open until xⱼ (forcing G(g) to project) or a head g with a list. This is the only head where substitution could add a step. The list has at least n+1 arguments by D generation at X. With more, v on the first n+1 must reach a lambda, already ruled out. With exactly n+1, specialize v Y y₁ … yₙ from separate fresh names. By the same development equality, reaching xⱼ forces the generic term to develop to a variable. It cannot be xⱼ, absent from v, or Y by typing. So it is a yᵣ and v projects, a contradiction. This covers G(g) = g H g … g, since lower g takes the upper list and remains lower by concatenation. Here G(g) is neutral, so even this infinite self-call is lower.

## Which predicate is responsible?

Take any map f on the n indices and ordinary Bⱼ:K. Use unused binders for arrows.

    φ     = λu:H. u H p_{f(1)} … p_{f(n)}
    Q(t)  = Πz:(e→e). z t
    Aⱼ(g) = λu:H. Q(Bⱼ u) → g (φ u)
    G(g)  = λh:H. h K A₁(g) … Aₙ(g) h          (g:K)
    Wᵢ pⱼ ↠ Q(Bⱼ pⱼ) → Wᵢ₊₁ p_{f(j)}

First test each Bⱼ u at e under fresh u:H. If one fails, that is already a separate ordinary failure of handling. Otherwise, for every i,j,

    Wᵢ pⱼ handles e   ⇔   Bᵣ pᵣ handles e for every r visited from j by f.

For necessity unfold to any visited position. Request any reduction at that Bᵣ pᵣ. The unused products and z persist. Invert the response through product formation and application of z, whose normal domain forces exactly e. Drop the unused declarations. This prevents an early R stop on the original loop from hiding a later failure.

For sufficiency G(g) handles K. Under fresh h each arm handles K by independent repair under u. The call g (φ u) reaches the exact R term g (u H p_{f(1)} … p_{f(n)}), which is normal. Repair Q by the generic hypothesis. Introduce the arms and reassemble at the rigid head h. All fixed domains are normal. The finite test now applies. Each Gᵐ(g) pⱼ reduces to m displayed products ending in g p_{fᵐ(j)}, a normal R term of type e. Repair the m tested entries independently and form the products. Thus every finite test passes.

If all Bⱼ are upper, Wᵢ is upper. G sends upper to upper. Given lower u, φ u is lower by concatenation since H and all projections are upper. Hence each arm with upper g passes lower inputs and handles K by taking u fresh for the empty test. A lower h takes these upper arms and itself, and K is upper at e. Again use fresh h for the empty test. Apply the class consequence above. Thus Wᵢ is lower iff **all diagonal calls Bⱼ pⱼ handle e**. This bounds the number of tests, leaving reductions inside a test unbounded.

More generally take **any G at K sending upper to upper**. If Wᵢ is outside L, some literal call fails. The finite test forces that same call to fail on all sufficiently long Gᵐ(g) with fresh g. Since g is lower, the first finite iterate outside L thus takes a lower predicate to an upper one outside L. This need not be a smaller term, but requires no infinite unfolding.

## A strictly smaller test for the full problem

Use [C106](../research/claims/C106.md#a-single-development) in Ω⁺ for universal EP, or in ★ for EP there. Write D₀ = J → J′, Y = J → J and i = λv:J.v. Consider all

    y:D₀ ⊢R m:e      for which m[s/y] fails to handle e under s:Y.

Existence is equivalent to EP failure. The same holds for the separate test using m[i/y] in the empty context. C106 supplies even permanent loss in both tests if EP fails. Conversely ordinary conversion gives the new instance type e, and ordinary subject reduction gives it to the failed request. Since e cannot contract, both historical endings there require R type e.

**No smallest such m is a raw Wₖ pⱼ of the displayed form.** Allow each Bᵣ u in the arms to be any expression tᵣ(y,u) using only these two free names. No upper membership is required. Invert the *original* R proof down to z tᵣ in each arm, including arms never visited. The normal declaration z:e→e forces R type e for tᵣ. Thin to y:D₀,u:H. Hence both of the following have R type e under just y:D₀.

    Πu:H. Q(tᵣ)                 (λu:H. tᵣ) pᵣ

Apply the selected change throughout. Use the preceding test with Bᵣ = λu:H.tᵣ after the change, contracting its extra redex under the arm. If any fresh test fails, the first smaller term fails by requesting the bad reduction under the product and inverting z. Otherwise some visited diagonal fails, giving the second smaller term. Both have fewer syntax nodes than Wₖ pⱼ. The first fits inside the arm up to replacing λ by Π. The second keeps its redex so tᵣ is counted once and pᵣ has the same size as pⱼ. This excludes the controller without assuming that the bad reduction is short or that an R proof survives it.

## Falsification and remaining gap

Run `python3.12 -B experiments/route-a-closure/predicate_loss.py` (Python 3.12.5, deterministic). A type matching its own input is a false alarm already at p₁ H p₁ for n=1. The script checks the projections with literal R inference in ★. It checks 96 specialization equalities including reducible annotations and functional data. As a control the equality fails at x e with x := λv:e.v. It checks 288 transition maps and 1,114 starts for n=1…4 with distinct predicate variables, two beta substitution algorithms and batched typing in all 1,024 two-sort tables containing e:e and (e,e,e). There are 17,066 comparisons with hypothetical failure sets, 27 finite cut checks, 30 raw unfoldings and 24 normalized call checks at indices 0…2. Large substituted trees use direct instantiation of the three handler binders to avoid a size cutoff. An invalid arm returning e e can be erased at another index. Literal inference then succeeds on that reduct, but the original lacks a D typing by generation.

For [the changed declaration](route-a-calls.md) take n=1 and B₁ = λu:H.u e b. Then B₁ p₁ reaches b. On nine inputs, including three streams, the two smaller terms and the original all have R type e before and after each C106 change across the same 1,024 tables. On table 3193, six of twelve delayed examples with y:D₀ changed to s:Y are unknown at search cap 3, both directly and inside the raw and simplified recursive calls. All twelve have positive R witnesses with cap delay+2. These are finite checks only. The general arguments above are informal.

**Next question.** Can the declaration change itself cause permanent loss inside a single predicate? We still lack a failing ordinary instance or a proof that every instance recovers.
