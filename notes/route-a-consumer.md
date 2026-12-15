# Can a recursive consumer hide an obligatory call?

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Falsification](../experiments/route-a-closure/consumer.py) · Informal. Historical EP open.

An infinite sequence **does** appear when we compute in the body of each product. Every stage has a valid R proof before we compute there. Trying to force that computation via a fourth sort failed in all 4,096 tables tested below.

The useful test is in the other direction. For the labelled streams below, **any** failure at a literal sort gives a failure on every sufficiently deep finite open expansion, on the exact expanded subject. We no longer assume an open derivation or a list of staged conversions as in the [earlier test](route-a-functions.md#a-finite-test-at-the-first-product). The proof also gives a backward step for arbitrary functional PTSs.

## Restoring the exact subject

Use [D and R](../research/problem.md). Mark disjoint occurrences of terms W in m, with proofs W:s in R in their original local contexts. Replace them by reducts W′ to give m′. Allow different choices per occurrence. For now assume every R assignment of W′ **in that original local context** is convertible to s. This holds in functional PTSs by ordinary uniqueness and [subject reduction](../research/claims/C004.md).

**Folding.** From R m′:T′ obtain R m:T in the original context. T is T′ unchanged or with one subexpression replaced by a literal sort to which it reduces. Reach the replacement by following zero or more product codomains. In particular T′ ↠ T. At a literal result T = T′, even if that sort lacks an axiom. Given an R sorting of T′ this also gives the historical final rule at T′.

* Such a change to an assignment preserves every R sorting of the assignment. Invert the products on the path. At the end use D subject reduction to the literal, whose sorting must be an axiom. Rebuild. The change survives substitution. It also follows any reduction of T′ by reducing T. Above the endpoint, products reduce componentwise. At the endpoint all reducts still reach the literal by confluence.
* Induct on the marked syntax, inverting trailing assignment reductions first and following them afterwards. At a mark use W:s. At variables and literals keep the proof. At either binder the written domain A changes by the marked steps A ↠ A′. From R A′:p induction gives exactly R A:p. Hence [backStep](../research/claims/C067.md#proof-of-the-universal-test) applies by mapping the new variable of type A to itself at A′ using the whole assignment reduction. Intermediate domains need no R proof. Move the proofs from x:A′ to x:A before body induction. Products reuse their rule. At a lambda induction changes the body assignment B′ to B. Keep its sort by the first point, introduce at Πx:A.B, then reduce the assigned domain to A′.
* At application start with R f′:Πx:A.B′ and R a′:A. Induction gives R f:Πx:A.B and R a:A₀ with A ↠ A₀. A product cannot reduce to a literal so its domain is unchanged. Use R assignment reduction on f to Πx:A₀.B, then apply to get R f a:B[a/x]. Now B[a/x] ↠ B[a′/x] by raw compatibility on every copy, since the marked steps give a ↠ a′. Use R assignment reduction again. No formation of either instance is needed. B[a′/x] differs from B′[a′/x] only by the permitted tail change.

**Exact assignment is false.** Take L = (λ_:e.e) e and h:ΠT:e.T. Then (λx:e.x) (h L) has only assignment e. Its reduct h L also has L. This difference survives any number of enclosing λx:e binders. Reducing the final L to e works.

## A nonfunctional table

Take Θ with axioms e:e, r:r and rules (e,e,e), (e,e,q), (r,q,e). Here are the ordinary facts used below.

* A q-sorted term must be a literal product and has sort e too. No axiom mentions q. An application has a sorted assignment by [ordinary correctness](../research/claims/C019.md#1-applications). At a literal sort the final conversion cannot change one literal to another.
* The only r-sorted terms are r and variables declared r. Indeed the codomain of a function has sort e or q, hence e. Its instance cannot reduce to r since r lacks sort e. Products never have sort r. A sorted declaration convertible to r must itself have sort r by subject reduction, hence be r. This also proves disjointness from sort e, by lookup and the axioms.
* Ordinary assignments agree up to conversion except for e versus q on a product, allowing conversion on the e side. Compare by syntax. At products these are the only outputs. At lambda introduction the body assignments are sorted so neither can be q. At application compare the product assignments of the functions and use injectivity. Variables and axioms are fixed.

Consequently folding applies to arbitrary R:e marks in Θ **when m is ordinarily typable**, with one exception to the assignment conclusion. At T′ = q we get R m:e and also R m:q if D m:q. At a mark these assertions follow from the preceding facts. In particular if D m:q and R m:e, product inversion has domain sort e, so we can choose the q rule. In the induction the exception cannot affect an argument domain or an introduction's body assignment since those are sorted. A product needs a q-sorted body only at domain sort r. The original ordinary product then requires q there too, since its domain cannot have sort e before reduction and r afterwards. This proves the exception clause at every product. Thus **any ordinary literal target remains exact** if we have its R proof after unfolding.

## Removing a labelled stream from a candidate in Θ

Fix an R-valid Γ with a rigid g:e→e. Use distinct closed normal labels nᵢ, namely e with i arrows from e prefixed. Apart from the actual streams, g may occur **only** inside whole g nⱼ atoms, including in declarations, erased arguments and annotations. Take a finite schematic subject M with names for Wᵢ:e in R in Γ. Assume

    Wᵢ ↠ Lᵢ[Wᵢ₊₁] = Πk:(Πz:g nᵢ.Bᵢ).Cᵢ

where each finite template Lᵢ uses g only in atoms with j ≤ i and may copy the next name. No head-step requirement. At depth n beyond all original indices, expand the names down to Wₙ. Replace Wₙ everywhere by one open term in an R-valid extension Γ,Δₙ with an exact R substitution back to Γ making this term a reduct of Wₙ. Write Mₙ for the result. Require the expansions of the **names** to have ordinary sort e and to retain q whenever the corresponding name had ordinary sort q. The example supplies this directly.

**Claim.** If Γ ⊢D M[W]:s, then Γ,Δₙ ⊢D Mₙ:s for every sufficiently large n. At any such depth R success implies Γ ⊢R M[W]:s. For this second implication substitute the exact supply and fold the original W marks. A failure in the concrete term would therefore remain an actual failure of **both** endings in the open term.

### Why actual conversions survive

In any two fixed schematic terms expand down to the same Wₙ, taking n beyond all their visible labels. If the actual terms were convertible, the expanded terms with Wₙ still filled are convertible. Even replacing Wₙ by a **fresh variable X** preserves that conversion.

Take a common reduct. Along each reduction keep a skeleton with X at each remaining copy, filled by possibly different reducts of Wₙ. Induct on the steps. A step inside a copy updates it. An outside redex copies or erases the marked subtrees by ordinary substitution. No copy can provide a lambda at its root because it has a product reduct. Protected atoms in the skeleton stay intact by neutrality and closedness of the labels.

Compare the two skeletons at the common reduct. Descend through matching constructors, treating protected atoms as units. At X against a subtree T, T filled by reducts of Wₙ is itself a reduct of Wₙ, up to weakening. Thus it exposes a product. The open head of T must reach X alone or a product. Indeed open head steps persist after filling, X with pending arguments would meet a product applied to arguments, and no other stuck head can work.

The open product is impossible. Its domain after filling would be convertible to Πz:g nₙ.Bₙ with the corresponding tail filled. Apply the same head argument to the open domain. X there would give a product **with product domain**, incompatible with the neutral g nₙ. An open product there would need its own domain to become convertible to g nₙ. No open head can do so. X gives a product, and the only visible g heads have a different fixed first argument. A cut inside a protected atom cannot match X either, since the atom stays neutral. Thus T reduces to X. Congruence finishes the comparison. Now substitute the proposed open term for X.

### Why a ground typing suffices

Here are details because a concrete proof may use types outside the schematic syntax. Use induction on the **schematic subject**, treating calls as atoms. Under binders keep declarations with ordinary sorts preserved at all large depths. Synthesize a schematic assignment U typed both concretely and at all sufficiently large cuts, with a fixed sorting e or r of U in both. Compare U to the given ordinary assignment by the uniqueness fact above, always choosing e at products. If a literal sort is requested, convert to e or r by the conversion result above. For q keep the actual product rule or use the explicit q hypothesis at a name.

* Names, lookup, the protected atoms g nⱼ and axioms give the assertion directly. At products use the two inductive sortings and the same rule, also choosing e if q was requested.
* A schematic assignment with a concrete product reduct can expose a schematic product. Follow the open head. It reaches a product or a lone name, where one expansion suffices, by the same head argument. The resulting product is reached at all large cuts. Ordinary reduction gives its sorting. Its domain has the same sort classification e or r on both sides. A change to or from r would require literal r or a variable declared r on just one side. Fixed syntax and preserved declaration sortings exclude that, and expanded names start with products.
* At application expose the synthesized function assignment. The synthesized argument assignment is convertible to the exposed domain in the actual typing by uniqueness and product injectivity. Both are sorted. Transfer this comparison, convert the argument, and return the instantiated codomain. It has sort e by generation and substitution.
* At a lambda the synthesized body assignment is convertible to the sorted codomain in the given introduction, so has sort e. Indeed its fixed sort cannot be r by disjointness at a join. At domain sort e use this assignment directly. At domain sort r the given codomain is a q-sorted product. Expose the synthesized assignment as above. Its domain has sort e by comparison with that product at a join, so the exposed product has sort q on **both** sides. Convert the body to it and introduce.

Only finitely many comparisons and head exposures occur in this induction. The threshold can depend on the subject. The same proof for an ordinary target A other than a literal uses the induction also on the ordinary sorting A:s. Transfer the comparison U ≡ A. If both open judgments satisfy historical EP, substitute and fold their R premises. The assignment obtained for the subject is below A, since the filled target is a reduct of A. It cannot be the exceptional q because A is sorted. The restored sorting of A supplies the final rule.

This is a necessary test, not a decision procedure. An open expansion can still contain unrelated non-normalizing code. No rigid g can be assumed for an arbitrary counterexample.

## The failed recursive attack

Write B = ΠX:e.X→e, A = e→B→e, Kᵢ = (g nᵢ)→B and bᵢ(k) = k (h (g nᵢ)). Define

    Pᵢ(Y) = Πk:Kᵢ. Y nᵢ bᵢ(k)
    F Y nᵢ b = b (r→Pᵢ₊₁(Y)) (λd:r.h Pᵢ₊₁(Y))
    Hᵢ ⇝ F Hᵢ₊₁                Wᵢ = Pᵢ(Hᵢ).

Use [C018](../research/claims/C018.md) with result A and this F, computing nᵢ₊₁ as e→nᵢ inside F. Pᵢ(Y) has R sorts e,q under Y:A. Thus F:A→A in R. For clarity on the stages, use the C018 notation and let p⁺ⁱ mean i iterations. Replace the result of Δ by E x→A. The two stage operands cᵢ,hᵢ have R assignments

    Πp:P U. J(p⁺ⁱ) → (p⁺ⁱ) Ω
    Πx:U. σ(dⁱ x) Δ → E(dⁱ x) → A.

The initial typings use the same C018 joins. Successors precompose with p ↦ p⁺ and x ↦ d x respectively. For cᵢ Δ hᵢ join using σ(dⁱ x) Δ ≡ σ x (Δ⁺ⁱ). For the last argument cᵢ₊₁ use σ(dⁱ Ω) p ≡ J(p⁺ⁱ⁺¹). The result reduces to A. All products in these assignments use e,e,e. So Hᵢ:A in R. At the cut use Pₙ(Y) with a single fresh Y:A and supply Hₙ. Each expanded level has both sorts by induction.

Computing **under k** in Wᵢ now gives the body bᵢ(k) (r→Wᵢ₊₁) (λd:r.h Wᵢ₊₁). This forces a q-sorted reduct of Wᵢ₊₁, but Wᵢ₊₁ already works. In particular the consumer λT:e.λf:T→e.f (h T) can use Wᵢ as T and the [receiving lambda](route-a-transition.md#make-one-choice-unavoidable) at the unfolded product as f. An infinite sequence of optional computations does not exclude either ending.

**Fourth sort t.** Insert Πu:e around the output of F. Replace eeq by eet and etq, with no axiom at t. Initially a q proof would need the body sorted at t, forcing a product. But Pᵢ(Y):q fails for neutral Y. The script toggles twelve rules and computes the exact available labels of B, Kᵢ and Pᵢ(Y) by successive images of their input sets. To type the operator some label s of Pᵢ(Y) must allow (r,s,e) for the explicit first argument to b. Conversely that same rule works for the lambda. Of 4,096 tables, 3,936 admit it. In 3,072 the open P already has q. In **all** admitted tables the unfolded product gets q by eet and etq. The raw checker confirms this at stages 0 and 1. No exclusion uses a failed bounded check of a loop.

## What breaks without the labels?

Even one shared higher-order name can lose a conversion at every depth. Define Dᵢ(f) by the C018 implementation with operator λx:e.f x. Take f = g or f = λz:e.g z. The concrete terms agree by a single contraction **inside** the second operator. After n unfoldings, replace Dₙ by a fresh function Z. The normal forms gⁿ(Z g) and gⁿ(Z (λz:e.g z)) differ. The actual comparison succeeds at e→D₀(f) in the same consumer test. Passing λz:e.f z to Z repairs this example. There is no η rule in the target.

**Replay.** Run `python3.12 -B experiments/route-a-closure/consumer.py` with Python 3.12.5. The script checks three stages and six open cuts, ten depths of the η control, and 26,919 raw protected templates by grouping normal forms. The guard fails if the surrounding term can write the current label or g is instantiated. Over 84,858 marked inputs of template size at most seven, 2,124 are ordinarily typed and pass folding. A further 146 have an R-typed later term but no ordinary starting typing. Testing the nonliteral L example in the same grammar requires a strict assignment change in 304 of 3,140 later assignments. Full compatible reduction and literal R enumeration are used for the finite tests. Larger tests use two substitution implementations and the batch checker with a four-assignment bound per lambda. Timeouts or missing positive proofs are inconclusive.

**Next search.** Seek a genuine recurrence whose earlier comparisons depend on the private implementation of the next call and survive the η repair. The unlabelled case and the general PTS remain open.
