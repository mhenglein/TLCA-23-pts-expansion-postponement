# Can a recursive return be the first permanent loss?

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Replay](../experiments/route-a-closure/returns.py) · Informal proof sketch. Historical EP open.

**A whole [C018](../research/claims/C018.md#a-loop-with-a-visible-identity) stage cannot be a smallest failure at e.** Any permanent loss here gives a smaller one in an extended context. The body need not be closed, normal, guarded by a product, or even typable as written. The claim concerns the whole conversion class of a stage. It does not cut out stages embedded in arbitrary surrounding code.

## First try to force the next proof

In [Θ](route-a-consumer.md#a-nonfunctional-table) use axioms e:e,r:r and rules (e,e,e),(e,e,q),(r,q,e). Split the stage Wᵢ = F C as in [the overlap test](route-a-overlap.md#a-real-overlap-missed-at-every-cut), with F the unreduced function and A the normal form of E(dⁱ Ω). With g:Πf:(A→e). f C, the assignment of g F is Wᵢ. To introduce λd:r.g F, its body assignment must have sort q, so a product **must** be exposed. With template Πj:(e→e). j (b[Y]) the first product suffices in all 12 trials. A cap of three body assignments missed **all 12** proofs.

Try instead h:ΠT:e.T and

    b[Y] = Πk:((r→Y)→e). k (λd:r.h Y).

Unfolding forever seems necessary. But the open normal product cannot even have D sort e, since r→Y demands Y:q and Y:e is neutral. The argument below excludes ordinary e **anywhere in the loop class**. Adding (r,e,e) restores typings and removes the demand. Replacing h by a constant-return g:ΠT:e.J and r→Y by r→J for J = e→e also permits R. Syntactic recursion survives without a recursive typing obligation.

## Statement and forward proof

Take any PTS with e:e and (e,e,e), any R-valid Γ, and any raw b in Γ,Y:e. Use C018 with ★ renamed e and inline the operator.

    h₀ = λx:U.λy:σ x Δ.λc:E x. b[c Δ y (S c)/Y]
    Wᵢ(b) = cᵢ Δ hᵢ cᵢ₊₁  ⇝⁺  b[Wᵢ₊₁(b)/Y].

Write d(M) for existence of a reduct with D sort e and r(M) for every reduct having a further reduct with R sort e. In dⁱ Ω the superscript denotes the C018 shift. Both predicates respect conversion by confluence and [ordinary subject reduction](../research/claims/C004.md#proof). Compare the stage in Γ with the body in Γ,Y:e.

* d(Wᵢ) iff d(b).
* r(b) implies r(Wᵢ). Under d(Wᵢ) the converse also holds in the universal PTS of [C068](../research/claims/C068.md), in Θ and in functional systems.

Thus the conjunction of d and failure of r transfers from stage to body. Join the D witness with the cone missing R to get an actual ordinary judgment with neither [EP ending](../research/problem.md). Conversely a negative answer to historical EP gives such a pair of properties in the universal PTS by [C068 test 2](../research/claims/C068.md#the-two-restricted-tests), at J. Minimizing **raw presentation size over all R-valid contexts** therefore excludes these stages. Historical EP for arbitrary terms remains open.

**Forward.** Use the [normalized operands](2026-12-14-persistent-sorting.md#normalizing-the-operands) and [one-sort construction](2026-12-14-loop-body.md#proof). Form Nᵢ(a) from the normalized call with handler body frame(t) replaced by a[t/Y]. Here t = c Δ* y (S c)* is normal and neutral. If b ↠ a then Wᵢ(b) ↠ Nᵢ(a). Normalize only the fixed pieces. The three handler annotations do not depend on b. The body ignores the first parameter x, so precomposition preserves it.

If a:e by R or D, so is Nᵢ(a) by the same judgment. Rename the fixed one-sort R proofs and weaken to Γ, using soundness for D. Inverting the three product domains of frame(t) gives t:e. Substitute it exactly in the weakened proof of a:e. Reuse all introductions since the body assignment e did not change. The assigned codomain of cᵢ* Δ* ignores the handler, by the two applications of h in h Ω* h⁺ in the linked proof. This proves the d implication.

For r, choose a reduct a with R:e, still satisfying r. Write δ for complete parallel development. Whenever δa ↠ a′ with R:e,

    δ Nᵢ(a) ↠ a′[Nᵢ₊₁(a′)/Y].

Indeed the only redex outside a is cᵢ* Δ*. Reduce both developed copies to a′ and contract the handler binders. Normalize the next fixed components by the same paths as in the linked construction. The variables from Γ are fixed throughout. By induction on k, δᵏ Nᵢ(a) reaches an R:e term. At zero use its typing. For k+1 choose a′ by r(a). Apply monotonicity of δᵏ to the display. Development commutes with inserting Nᵢ₊₁(a′), since this term has D:e and cannot reduce to a lambda. Use r(a′) on δᵏa′, induction on the developed call and exact substitution. The [triangle bound](../formal/FrontierResearch/Delay.lean#L7-L19) covers every finite reduction. No R subject reduction enters.

## Reflecting ordinary typing through the neutral call

Compare two independently valid D contexts

    Γ,Y:e,L                   Γ,Ξ,L[t/Y].

Here t uses Γ,Ξ only. It is headed by a fresh c from Ξ, applied to three arguments. Every ordinary type of t or any of its reducts is convertible to e, including under further declarations. In our use c has a reduct of E(z) as declaration, the first argument is a reduct of Δ, and the other two can vary. By lookup and product injectivity the result is convertible to e. In R the result is **exactly** e. Indeed the declaration ends in p v, and after the first application the last arrow can appear only by contracting the Δ head, giving literal e as its result.

Write m° for m[t/Y]. If m° has D type V, then m has some D type U with U° ≡ V. The raw inverse sending c to λp:e.λa:e.λw:e.Y and all other extra variables to e reflects conversion, including exposure of a product or sort. It need not preserve typing.

**Mixed comparison.** First suppose both typings m:U and m°:V are given. Either U° ≡ V or there is a telescope Z of binders, valid on the left and with Z° valid on the right, such that for sorts p,q

    U ≡ ΠZ.p,    V ≡ ΠZ°.q,    m ↠ λZ.N,    N:q on the left under Z.

Induct on the **open syntax**, universally over paired contexts and both derivations. Strip final conversions. At **any** subject with distinct literal assignments the agreement alternative is impossible. A nonempty telescope is impossible too, since a product cannot convert to a sort. Thus the second alternative gives a left reduct at the right sort. This conclusion is available on strictly smaller subjects.

1. Variables agree, including Y. Sorts use the second axiom with empty telescope.
2. For Πx:A.B take the two actual formation rules (i,j,p) and (i′,j′,q). Compare A:i against A°:i′ and B:j against B°:j′. The latter induction uses the separately valid extensions x:A and x:A°. For equal input sorts keep the left proof. For unequal ones take the left reduct just proved. This gives A ↠ A₁:i′ and B ↠ B₁:j′ on the left under the **original** binder for B₁. By subject reduction A₁:i too. Convert that left binder to x:A₁ and rebuild Πx:A₁.B₁:q. For a lambda prepend the written binder to the body comparison, retaining validity on each side.
3. For f a take actual typings f:Πx:D.B and f°:Πx:H.C with a:D and a°:H. Apply induction only to f. Agreement implies B° ≡ C by injectivity, hence (B[a/x])° ≡ C[a°/x]. Otherwise the comparison telescope starts with x:A since a product cannot convert to p. Write Z′ for its tail. Injectivity gives

       D ≡ A,     B ≡ ΠZ′.p,      H ≡ A°,     C ≡ Π(Z′°).q.

   Convert a to A on the left and a° to A° on the right using the two first-binder sortings. Substitute into each successive binder sorting of Z′ and Z′° by ordinary typed substitution, lifting over the previous binders. These tails still correspond since (T[a/x])° = T°[a°/x] by capture avoidance (x fresh for t). The same identity on B proves the agreement case above. Substitution in the stored left proof N:q types N[a/x] under Z′[a/x]. The path f a ↠ (λx:A.λZ′.N) a → λ(Z′[a/x]).N[a/x] supplies the required reduction. This uses neither a comparison of the two argument derivations nor an induction on the contractum.

**Reconstruction.** Now induct on m with only the right typing. For any desired literal sort s, U° ≡ s implies U ≡ s. If U is not itself s, correctness and subject reduction sort s, enabling conversion. Variables and sorts are immediate. Products thus reuse both sorts under the paired contexts. At application the recovered function type exposes a product by the inverse and confluence. Correctness sorts this product. Injectivity and the inverse identify the open argument type up to conversion with its sorted domain.

For a lambda recover the same domain sort and a left body assignment C with C° ≡ B, where B:q is the right introduction codomain. If C is a literal, B ↠ C supplies its axiom. Otherwise C:p for some p. Join C° and B. A reduction from C° splits into a reduct C₀ of C with separate reducts of t in the surviving positions. No image can supply a head lambda at a boundary. Reduce the finitely many images to one common t′. Change the right local declarations to t′ in order. At a declaration x:F[t/Y] its old sorting holds in the already changed prefix by the preceding transports. Subject reduction sorts F[t′/Y] there. Context conversion moves the suffix and the final typing across this one change. This operates **on the right only**. Thus C₀:p and C₀[t′/Y]:q by subject reduction. The raw inverse and the neutral type condition still hold for t′. Mixed comparison at these literals gives a reduct C′ of C₀ with left sort q (take C₀ for equal sorts). Convert the left body to C′ and introduce by the right rule. Its type still agrees after substitution. Comparison was proved first, so this uses no recursive reconstruction on a new type.

## Reading a finite reduct

Assume d(Wᵢ). No reduct of Wᵢ can be a lambda, by confluence, D subject reduction and generation at the literal e. Nor can b reduce to a lambda, by unfolding once. In fact **no stage** can expose a lambda. Otherwise take a shortest weak-head path to a lambda among all stages, using head standardization. After unfolding, head computation of b with the next stage inserted must either expose an open lambda or reach Y with zero or more pending arguments. The latter requires a shorter path exposing the next stage as a lambda.

A finite reduct of Wⱼ is either a suspended call f a with

    cⱼ Δ hⱼ ↠ f,     cⱼ₊₁ ↠ a,

or a reduct of b[Wⱼ₊₁/Y]. Indeed just before the root contracts, its function is a lambda. [Head projection](../research/claims/C038.md#1-the-descent-test) works verbatim at a lambda since it has no weak-head step. Thus the canonical lambda

    λc:E(dʲ Ω). b[c Δ hⱼ₊₁ (S c)/Y]

reduces to that very function. Substitute the argument. In the second case split the reduction as before, obtaining b′ filled with separately reduced stages. An outside contraction also acts on the open syntax because no copy can supply the lambda. Substitution copies or erases the corresponding images under fresh binders. If b ↠ Y both desired body properties already hold. Otherwise each surviving copy is a proper subterm.

Given a typed reduct, descend to one such copy, using subterm inversion including annotations. This strictly decreases size **in the same finite reduct**. Extra declarations may accumulate. If all occurrences disappear we have found a typed Y-free reduct b′. For R, remove the unused suffix by [strengthening](../formal/FrontierResearch/Thin.lean#L116-L131) and weaken by Y:e. For D, if b has any Y-free reduct at all, Wᵢ reaches it. Join with the original D:e witness and weaken by Y:e. This already proves d(b) in that case.

**Ordinary necessity.** Otherwise descend from the D:e witness to a suspension with some D typing. Join its f with the canonical lambda above. Subject reduction and inversion type the joined body. It contains at least one surviving c Δ′ h′ w, by the same splitting and the exclusion of erasure. Here h′ is a reduct of hⱼ₊₁. Since c has a reduct of E(dʲ Ω) as declaration, generation at the first two applications forces a type of h′ convertible to

    σ(dʲ Ω) Δ ≡ J(Δ⁺…⁺) ≡ Πx:U.Πy:σ(dʲ⁺¹ x) Δ.Πc:E(dʲ⁺¹ x). e

with j+1 shifts. Join h′ with the three lambdas obtained by precomposition of h₀. Invert at the displayed type up to conversion. The final body has ordinary type e since e:e. It is a reduct of b[c Δ y (S c)/Y]. Coalesce copies to one reduct of this neutral call by confluence and subject reduction. They originated above b's local binders, so weakening commutes with their paths. Reconstruction now gives d(b).

**R necessity.** We need a subterm of f itself. In the original prefix tag the domain A of h₀'s innermost λc as α A and every other lambda domain as β A, using fresh neutral variables. This raw marking lifts every reduction, including under annotations. A contraction ignores its binder domain and substitutes whole tagged subterms. Head computation reaches an α-tagged root lambda. By confluence with the lifted f the tag occurs somewhere in that lift, since a root lambda retains its tag and no reduction can create a missing α. A wrapper can disappear with its binder but cannot detach from it.

Every such surviving lambda still binds c at a product Πp:P U.Π_:B.p v. Its body is a reduct of b filled with independently changed triples c Δ′ u w. Here Δ′ is a reduct of Δ. To check the invariant, an outside substitution changes the surrounding parameters in B,v,u,w but fixes Γ, Δ′ and the fresh bound c. Inside the body, steps within triples preserve the head and first-argument condition. Other steps project to steps of b, possibly copying or erasing triples. A contracted tagged binder itself disappears. Erase the tags and use R subterm inversion on the surviving body.

Project every saturated prefix c Δ′ u w to Y, without inspecting u,w. More precisely, call a term admissible if built from Γ variables, local variables, sorts and the constructors, allowing these triples as opaque leaves. They contain no free locals introduced inside b. Projection preserves reduction paths, possibly deleting steps, and commutes with substitution of admissible terms for locals. An inside step leaves a triple, and no outside step can use a triple as a lambda.

For admissible subjects in Γ,Ξ,L with admissible local declarations L after Ξ, every R assignment is admissible and projects to an R assignment in Γ,Y:e,project(L). Use the equivalent syntax-directed R rules with valid contexts, lookup and explicit assignment reduction. These follow by inversion of weakening, carrying each formation premise forward by weakening. Induct on that proof assuming the projected context valid. Replay final reductions by projection. A triple has exactly assignment e as shown above. Lookup uses a projected declaration or one from Γ. Products project both premises. At a lambda project the written domain to extend the context, then the body proof. Project the codomain sorting too, using the formation premises from introduction. At application the projected product and argument match literally, and substitution gives the projected result. This proves the claim with no requirement on projections of Ξ. Applying it with L empty recovers an R-typable open reduct of b.

Apply this last extraction to Wᵢ(b′) for **each** reduct b′ of b if r(Wᵢ) holds. We obtain cofinal R typability of b at arbitrary assignments. Whenever an R-typable term of ordinary sort e has R sort e, joining with d(b)'s witness before extraction gives r(b). This condition holds in [the universal specification](../research/claims/C068.md#which-product-is-relevant), in functional systems by uniqueness and in [Θ](route-a-consumer.md#a-nonfunctional-table) by the e/q product rule.

## Checks and limit

Run `python3.12 -B experiments/route-a-closure/returns.py` (3.12.5, deterministic). Six bodies including erasure, copying and divergence, with and without the guard, at stages 0 and 1, gave 24,576 successful stage/unfolding pairs over 1,024 two-sort tables. In Θ all 12 guarded returns went from UNKNOWN at cap 3 to an exact R assignment at cap 10. The forced example checks the exact next call under two binders at stages 0–2. Two erased bad arguments show why d uses a reduct. A literal e used as a function prevents initial typing.

For each of those six unguarded bodies at both stages the script marks the innermost handler domain with one fresh raw constant. At each head prefix of F through the first lambda it checks **every single compatible step**. Across 1,500 steps all 2,568 surviving marked bodies projected to the open body or a one-step reduct. Each step erased to the independent evaluator's result.

The separate neutral test uses a shorter three-argument variable with the same literal result. For terms of size ≤5 over e and the available variables it checked 4,098 inputs over six tables, 1,566 R assignments, 5,460 projected steps and 524 ordinary inputs in Θ. Changing the result to a redex reducing to e breaks exact R projection. Supplying two unrelated images back can break dependent typing. These tests do not establish the general proof. Bounded misses are UNKNOWN.

**Next test.** Can a recursive value of product type that supplies an actual lambda across the substitution boundary force a loss? The splitting argument above would then fail.
