# Recovering a product after opening a loop under a binder

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Experiment](../experiments/route-a-closure/state.py) · Informal, EP open

**Result.** The [C107](../research/claims/C107.md) comparison on the inputs below is equivalent to [Six](../research/claims/C103.md). These include inputs failing even the untyped [RawCall](2026-12-14-binder-capture.md) test. The extension allows a helper to depend on a variable bound inside a lambda. It also handles changing and branching recursive calls when their open computations meet the condition below. The proof gives no decision for Six itself.

Use Ω⁺ or separately ★, with e:e and both mixed rules. In C107 we have a closed R typing p:B→e, a successful path p r′ ↠ e→I, and p r ⇝ e→L. Here ⇝ is weak-head reduction stopping at the product. The challenge is to sort **some reduct of L** in R. Use ↠ for compatible reduction. Read e→L as a product with unused binder. D and R are [ordinary and reduction-only typing](../research/problem.md).

## A check before the first product

Use [OpenCall](2026-12-14-binder-capture.md#a-final-exact-substitution) with a more general input comparison. In a [covered context](2026-12-14-neutral-reflection.md) Γ take Γ ⊢D v:e with v ⇝ e→K and a reduct of v in [Closure](2026-12-14-head-delivery.md) at e. Take an exact R substitution σ from Γ to the empty context. **Instead of equality, require**

    p r ⇝ t   with t still an application,     vσ C t .

Zero steps are allowed, so t may be p r. Here C is the explicit safe relation of [C074](../research/claims/C074.md). In particular this permits inserting calls at closed normal domains, even under lambdas. Compare before reaching the first product. Substituting the sought L into an output-only variable after evaluation would presume the answer. A β join is insufficient.

Assume Six. Head delivery and neutral reflection in Γ give K ↠ K′ with Γ ⊢R K′:s. In detail, Closure gives a generated declaration for v, using e:e. Apply [firstProduct](../supplements/head-delivery/HeadPredicate.lean#L40-L46) to that declaration, the ordinary sorting and the head path. It follows the generating spine by one argument e. This step needs no R sorting of v. Form e→K′ at e and substitute exactly. We now have a product P with

    vσ ↠ P,     ⊢R P:e .

Project C across this path by C074. Obtain P C Q with t ↠ Q and hence p r ↠ Q. C preserves the R sort, and Q is still a product. By [C038](../research/claims/C038.md) the first product e→L reduces to Q. Invert Q's sorting and substitute e for its unused binder. This gives the required R-sorted reduct of L. **A directly verified P suffices even without Six.** Conversely C is reflexive, so the restricted comparison includes the old OpenCall test, which implies Six.

## Why the enlargement is strict

Try hiding a loop in a closed argument first. This fails to distinguish the tests because the old substitution can supply that argument as a unit. Instead, in ★, put G = B→e. For Y:e take

    D(Y)   = Πt:Y.E(T₀)
    K(z,a) = Πk:((G→e)→e). k (λF:G. D(F z) → a)
    p      = λz:B. z e (λa:e. e → K(z,a)) e .

Use [the paired marking](route-a-trace.md#mark-a-whole-judgment) at Y,t and the [C018](../research/claims/C018.md) seed. D(F z) denotes literal substitution. In every reduct of E(T₀) some redex function still mentions Y. Otherwise the grammar gives a normal reduct, which erases to a normal reduct of T₀. Every lambda uses Y and the dummy t is a variable. Replacing Y by F z or F r introduces no redex, since both are normal neutral. Steps pull back. Hence every reduct of D(F r) contains a redex function mentioning F. Every nonnormal subexpression of D(F z) uses z.

Marking gives D(Y):e in R. Thus p:B→e in R. At r′ reduce to e→K(r,e) by contracting the two extra identities, including the one in r′ under F. At r the same product appears by head steps. For the new test replace D(F z) by H (F z) with H:e→e and use v = p_open r. The open predicate and r are normal, and the first product is R-sorted in this context. Supply H by λY:e.D(Y). Its one call under λF contracts by C074 at the closed domain e. This proves the test without using Six or assuming the answer for L.

Suppose p r = mτ with m head-exposing a product and having a Made reduct. [Made](2026-12-14-binder-capture.md#precise-results) is closed under applications and substitution into normal templates by Made images. Replace all nonnormal images of τ by variables. The resulting instance still has a Made reduct by substitution stability. The whole application cannot be an image, since m would be a variable. Its operator p cannot be an image either, since a variable-headed m cannot expose a product. Under λz every nonnormal part of the body uses z, so none can come from an outer image. The operand r is normal. The replacement therefore leaves p r unchanged.

A Made reduct of p r would head-expose a Made product by confluence, head standardization and weak-head closure of Made. It lies below e→K(r,e). The variable k preserves the lambda over F, whose body retains an arrow with a reduct of D(F r) as domain. But in a Made lambda the body is a normal template with images from outside the binder. No function of a redex there can mention F. This contradicts the marked redex above. Thus RawCall fails. The older [positive Hard example](2026-12-14-binder-capture.md#making-the-input-essential) also passes the new test by abstracting its D(F z) the same way.

## Variable depth and multiple recursive calls

Here is a second sufficient check. Keep Γ, σ, v ⇝ e→K and vσ C t. In place of the Closure requirement on v use the following open computations. This extends the [single-operator replay](2026-12-14-dependent-packets.md#a-finite-first-computation). It allows different definitions and multiple recursive children, without requiring simple types.

* Take v = M[S]. Each symbol i stands for a term Sᵢ with Γ ⊢R Sᵢ:Tᵢ. Require each Tᵢ normal and R-sorted in Γ. Its internal binders may be dependent. Only finitely many symbols occur in any one expression. In Γ extended by fresh variables of these types require M:e and Fᵢ:Tᵢ in D, and Sᵢ ⇝⁺ Fᵢ[S]. A symbol can have arguments. Put all recursion in the supplied symbols, with capture-free substitution throughout.
* Expand all symbols uniformly for n layers, leaving fresh variables at depth n. For unboundedly many n require the resulting Mₙ to have a Closure reduct at e. An application tree with separately weakly normalizing leaves suffices by normalizing those leaves first and using ordinary subject reduction. Mₙ:e in D follows by ordinary substitution. The open telescope stays covered by [Covered.add](../supplements/neutral-reflection/NeutralExtend.lean) since each new declaration is normal and R-sorted.

Replay the head path symbolically. Label original symbol occurrences with depth zero. Keep labels on copies made by β, including in pending arguments. When a symbol i at depth d is demanded at the head, replace **just that occurrence** by Fᵢ with child labels d+1. Each such move specializes to a nonempty head segment even with pending arguments. A β move specializes to one head step. Determinism and the finite path from v force termination. A symbol cannot itself stand for a literal product or e because it has a positive head step. The symbolic endpoint is therefore an actual product with domain e and unused binder. Substitution cannot remove an occurrence of that binder.

Choose a qualifying n greater than every demanded depth. On the entire symbolic trace replace each remaining depth-d symbol by its uniform expansion through depth n. Each demand becomes equality, and each β step is still a head step since expansion commutes with substitution under fresh binders. This proves Mₙ ⇝ e→N for some N. The two copies of a symbol need not have been demanded equally often. Under Six, the first argument gives an R-sorted product reduct in the open telescope. Fill its frontier variables with the Sᵢ by exact R substitution. Since v ↠ Mₙ[S] by compatible unfolding, this gives a sorted product reduct of v. Apply σ and project C as before. We never identify the partially unfolded endpoint with the fully expanded one.

## Checks and limit

Run `python3.12 -B experiments/route-a-closure/state.py`. The script compares β implementations on each head step. In the capture example the two first products differ before projection, and all 13 immediate outcomes of D(Y) retain a redex function mentioning Y. A separate dependent continuation test uses equality at the continuation to deliver the literal application in 49 steps with nine normal supplies. Omitting transport at the argument makes the generic term untypable by the literal R checker. This is an implementation control. The proof above uses the existing head-delivery theorem.

The state test uses k+1 selectors for k = 1,…,4 and result type T = Dₖ → Πb:e.(b→b)→e, where Dₖ takes k+1 arguments of type e and returns e. The first transition stores a recursive call as the new b and supplies its identity. Each earlier open truncation stalls. One head step of p r gives the closed start used for t. The final product keeps both the earlier call and a later call. The script checks each required state equation, the exposed open product and the exact frontier filling directly. Thus it needs no conclusion about untested indices. In all 8,192 combinations of table, selector count and operator the original and uniformly expanded products differ, the stored copy unfolds in the required direction and R sorts both. The longest run from t to the product used 94 head steps. The 1,024 two-sort tables all include 0:0 and (0,0,0). A 24,000-node cutoff was inconclusive on an earlier version. The current run allows 120,000 nodes and 60,000 typing queries per batch. These are bounded positive controls.

**Unresolved.** A helper whose application requires an arbitrary domain conversion need not admit this projection. For instance, abstracting the whole C106 body over x:D leaves a call at D = J→J′. The closed-normal-domain rule cannot discharge the identity under the bound X inside J′. The next negative search should force this dependency in the part actually used to expose the next result.
