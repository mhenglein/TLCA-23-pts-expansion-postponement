# When do identical infinite products really agree?

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Search](../experiments/route-a-closure/overlap.py) · Informal. Historical EP open.

Even the loops that output one e→ each time and two e→ each time **never** agree, at any pair of stages. A finite test below decides conversion on a class of non-normalizing terms. It rules out [C023's recursive type equation](../research/claims/C023.md) throughout that class. Unlike [the earlier cuts](route-a-consumer.md), it needs no labels in the stream.

**First falsification.** Cutting the visible calls in a normal schematic judgment can still destroy its ordinary typing at **every** depth. The counterexample below to that shortcut has a direct R proof. The test must cover the assignments compared at application too.

## Test

Use [C018](../research/claims/C018.md#a-loop-with-a-visible-identity) with ★ written e. For each **normal** product template L[Y] with no other free variable and at least one occurrence of Y, take

    h₀ = λx:U.λy:σ x Δ.λc:E x. L[c Δ y (S c)]
    Wᵢᴸ = cᵢ Δ hᵢ cᵢ₊₁   ⇝   L[Wᵢ₊₁ᴸ].

The original wrapped operator (λY:e.L[Y]) can be contracted inside the stored handler. Use the inlined version in the proof. All conversion arguments are raw, including under binders. The hole must survive. For e→((λ_:e.e) Y), every stage reduces to e→e, as for the constant template.

Write two finite expressions using names for any of these calls. **With the names treated as free variables**, suppose each expression has a β-normal form. Normalize both that way. Choose n at least the largest index used. Replace each name by n−i nested copies of its L around a fresh Xᴸ, shared exactly by template. Compare the results up to bound names. This decides β-conversion of the actual expressions. Two consequences guide the search.

* Wᵢᴸ ≡ Wⱼᴷ exactly for i = j and L = K.
* No such expression H solves H ≡ ΠA:e.Πa:A.(A→H)→e, even if its instances have no normal form. The finite normal result would contain itself properly. Thus this entire source of candidates for the [feedback construction](../research/claims/C023.md#inverting-a-typing) fails already in ordinary typing.

## What remains at the end of a finite reduction?

Fix **one finite reduct** R of an inlined Wᵢᴸ. Parse it by induction on the size of R. Either R is L filled by independently reduced Wᵢ₊₁ᴸ copies, where we parse those proper subterms, or R is a **suspended call** f a with

    cᵢ Δ hᵢ ↠ f,      cᵢ₊₁ ↠ a.

For products use [first-product factorization](../research/claims/C038.md#1-the-descent-test). No reduction can cross the holes of normal L since an inserted call has a product reduct and can never become a lambda. Thus the finite template persists. No stage has a normal form. Otherwise repeatedly take a surviving child in a finite normal form.

For the second case the last argument stays separate until the root contracts. Why does consuming it always produce a product? In cᵢ Δ hᵢ wrap the domain D of the displayed λc in a fresh neutral α D, and that of **every other** lambda in β D with a different fresh variable β. This is a raw auxiliary term. Every original reduction lifts, including inside domains, since substitution copies or erases whole wrappers and contraction ignores the domain. Every surviving lambda comes from an original one. This holds by induction on steps, including after arbitrary duplication. A lambda with α still has a product body by substitution and product persistence. The explicit head computation reaches such a lambda. By confluence on the wrapped term, any lambda at the root has the same wrapper since the neutral heads cannot join. Erase wrappers. Thus a nonproduct reduct cannot have consumed the last argument. Without inlining, the root can instead be the operator applied to the next call.

**Both operands of a suspended call normalize. Their normal forms determine (L,i).** For the argument take the [normalized components](2026-12-14-persistent-sorting.md#normalizing-the-operands). Write ᶰ for β-normal form. In cᵢ₊₁ᶰ the second binder has domain Aᵢ₊₁(p)ᶰ whose last result is p (dⁱ⁺¹ x)ᶰ. The nested expressions Lⱼ of that reference grow strictly with j.

The function reduces to

    λc:E(dⁱ Ω). L[c Δ hᵢ₊₁ (S c)].

For hᵢ₊₁ᶰ replace the frame in the same component formulas by L on the neutral call. For the outer annotation use σ(dⁱ Ω) ↠ λp:P U.J(qᵢ₊₁(p)), with qⱼ denoting j precompositions. Hence dⁱ⁺¹ Ω normalizes too. Opening τ gives a body J(qᵢ₊₁(λu:U.p (f (u X f)))). The shifted application (dⁱ⁺¹ u) X f normalizes by the same Lⱼ formula. This covers both parts of E(dⁱ Ω). In the normalized body replace each three-argument call headed by the outer c with Y to recover L. The c inside S c has just one argument. There are no other sources of this bound variable. This recovers L even if the recursive result itself has further arguments in the template.

## Why the test is exact

Filling Xᴸ by Wₙᴸ proves sufficiency. Conversely take a finite common reduct of the filled normal expressions. Outside the copies all constructors persist. At the first mismatch a hole on one side must match some subtree on the other.

**Read that same finite term throughout.** Its suspensions can be located without knowing either parse. Start at the mismatch. Follow every immediate child lacking a normal form until no such child remains. A rigid node above any copy has at least one such child. A suspension has none, although it lacks a normal form itself. Hence the stopping positions are exactly the same in both parses. The test itself does not need to decide normalization. For example, with L[Y] = e→Y, if the common reduct of two calls has j initial arrows followed by an application, that very application is a suspension on both sides at stages i+j and i′+j. We never need a new join after exposing another layer.

Starting at that hole, follow a **shortest** path to Y in L, of length ℓ, again at every exposed layer. After j layers this reaches a suspended call at distance jℓ, since the common reduct is finite. Read its two operand normal forms at that position. Any reduction consuming this application would change the chosen common reduct and is irrelevant.

Its operands identify the same template L and index n+j. Thus the second side passed through j layers after entering a hole for L. Those layers alone require at least jℓ edges. The hole must have been at distance zero. This contradicts a mismatch. Under binders compare the closed suspended calls up to weakening.

**Arbitrary surrounding computations.** Even without normalization, if a true conversion fails at a cut n, a reduct of one original expression **with all names still variables** contains an entire application

    (cₖ Δ hₖ)ᶰ cₖ₊₁ᶰ     for some template and k ≥ n.

To see this, start the join with each name expanded to the cut and the last calls filled. Track outside reductions on the original open expressions. Steps inside an image only update that copy. Outside steps may copy or erase images, never apply an image as a lambda. Compare the resulting open terms after expanding their remaining names to n. If equal, the open comparison succeeded. Otherwise repeat the shortest-path argument at a mismatch. If the path enters another filled hole, the same argument applies from there, since all nodes along the first path lack normal forms. The only new possibility is a suspension matching an application of the outside syntax. A node inside an expanded template is still rigid and cannot do this. At that application normalize the two filled children separately. All copies must disappear since none has a normal form, and the same outside steps with names free reach those same two normal forms. This proves the assertion. One may first take any open reduct on each side, in particular a normal form when available.

For [the Θ test](route-a-consumer.md#why-a-ground-typing-suffices), use this on the finite comparisons of the synthesized assignments. Assume R:e for the names at every stage and Y:e ⊢D L:e in the fixed context. Cut with Xᴸ:e. No name itself has ordinary q since it is an application. Head exposure needs only a finite prefix. At each application compare the synthesized argument assignment with the exposed domain. At e and r requests compare the synthesized assignment with that literal. At q use product formation directly as in the linked argument. If all those comparisons normalize with the names free, ordinary literal typing transfers at all sufficiently deep cuts. Exact substitution and [folding](route-a-consumer.md#restoring-the-exact-subject) then carry any R success back. Thus a concrete failure either survives on open terms or some required comparison can reconstruct the loop independently at unbounded indices. No conclusion here that all such open terms admit EP.

## A cycle that fails in every PTS

Take a nonempty cycle of ordinary [calls](../research/claims/C021.md#general-statement) in one context

    uᵢ aᵢ₁ … aᵢₖ vᵢ     with vᵢ ≡ uᵢ₊₁  (cyclic indices).

The number k can vary, including zero. Suppose the earlier arguments a are variables or sorts. **No type of any uᵢ can be convertible to an expression passing the open normalization hypothesis above.** In particular this excludes self-application u u at all those types, including mixtures of streams, in nonfunctional specifications. Infinite visible product paths alone would not exclude it.

1. If a term has a product assignment, every ordinary assignment of that term exposes a product with convertible domain. For detail, relate two assignments if convertible or convertible to product chains of equal length with matching domains up to conversion at each binder, ending in sorts. Induct on the subject as in [C099, step 1](../research/claims/C099.md#proof). Variables have fixed assignments. Sorts and products get sorts up to conversion. Lambdas prepend the same domain. At application remove the first product and instantiate both tails with the same argument. Inversion and product injectivity justify these operations. For convertible subjects compare assignments on a common reduct by ordinary subject reduction.
2. Start at one head with the proposed type. Follow k codomains, substituting the earlier arguments, then one domain. This gives, up to conversion, the domain at which vᵢ is used. Indeed step 1 compares the initial assignments. To continue down the spine, convertible products have convertible instantiated tails. For matching chains the remaining domains still match after substitution. Thus each required product exists and its domain agrees. At the next head start from that type of vᵢ, using step 1 across the join. After one tour and after two the endpoints are convertible, both being the domain of the same last call.
3. Start with the open normal form. Expand to a common cut beyond the largest stage index plus the total number of projections in two tours. Each needed product is visible since every layer costs at least one projection. A rigid nonproduct cannot acquire a product head, and a lone name has already been expanded. Substitution of a variable or sort preserves normality. At each step the finite expression shrinks strictly, while filling its remaining names gives the required type up to conversion. The two endpoints cannot be convertible by the test at that same cut. This is the contradiction.

Both exceptions are real. In the one-sort system let H = ΠA:e.A→e and K = Πf:(e→e).(f e)→e. With u:H the term u H u has type e. With u:K the term u (λ_:e.K) u has type e, by reducing the assigned domain. Both work in R. The restriction on earlier arguments is vacuous for u u.

## A real overlap missed at every cut

Assume e:e and (e,e,e). Let L[Y] = e→Y and i = 0. Split the suspended call into F = (cᵢ Δ hᵢ)ᶰ and C = cᵢ₊₁ᶰ. Put A = E(dⁱ Ω)ᶰ. Use

    g : Πf:(A→e). f C
    M = Πj:(Wᵢᴸ→e). j (g F).

In R the operands have typings F:A→e and C:A. For C use the normalized c₁ typing with σ Ω p ↠ J(p⁺). For F the normalized body is e→(c Δᶰ h₁ᶰ (S c)ᶰ) under c:A. In the [component typings](2026-12-14-persistent-sorting.md#normalizing-the-operands) the last handler body is frame(t). Inverting three product domains gives t:e. Replacing frame(t) with e→t therefore preserves the assignment, both in h₀ and in h₁ᶰ. This gives W₀ᴸ:e as in C018 and lets h₁ᶰ meet the required domain by the same σ equation with p = Δᶰ. The result of c Δᶰ h₁ᶰ accepts (S c)ᶰ by σ(d Ω) p ↠ σ Ω (p⁺) and returns e. Join domains by R reductions. The script checks the closed operands independently of any comparison hint.

Now g F has assignment F C, a reduct of Wᵢᴸ. Reduce j's assigned domain and apply. Thus M has R sort e. Yet the declared type of g and the subject with W named are normal. At every cut j needs a **normal** finite arrow type ending in X. Every ordinary assignment of g F is convertible to F C by variable generation and product injectivity. This non-normalizing type cannot agree. The cut loses D itself.

**Replay.** Run `python3.12 -B experiments/route-a-closure/overlap.py` (Python 3.12.5). Eight templates, stages 0–2, 4,240 individual compatible steps off head prefixes. Two reduction orders agree on the 24 operand pairs. On 332 open e-sorted terms of size ≤5 over the first two stages of each arrow stream, cuts 1 and 3 agree on 130 equal pairs. Collapsing all endless arrows adds 6,237 false matches. Reversing the arrows gives 290 type classes and 287 domain edges with no cycle. Collapsing tails suggests nine false self-applications.

The split test at stages 0 and 1 succeeds in all 1,024 two-sort tables containing e:e and (e,e,e), plus Θ, for all eight templates. For the single-arrow template the seven cuts at depths 0–6 fail in all tested tables. The checker permits three body assignments per lambda. Its positive results use verified reductions. No bounded miss excludes a typing.

**Next search.** Force a reconstructed call through a dependent assignment whose two normalized operands cannot simply be joined at application. The full historical question remains open.
