# Before the next identity

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7738411433) · [Problem](../research/problem.md)

**Result.** For a sequence of typed substitutions computing through applications, [the first product bounds every later demand](#third-test-a-bound-from-just-the-first-exposure). The [bound on fields](#fifth-test-which-fields-can-still-be-inspected) must take their dependencies into account. [Any finite dependent self-substitution](#fourth-test-any-finite-list-of-dependent-fields-can-run) can drive this computation in ★. Historical expansion postponement (EP) and existence of an ordinary infinite two-branch tree remain open.

## Route before investigation

Use [the interpretation carrying two pieces of data](2026-12-15-carrying-a-value-at-product-formation.md). The infinite ordinary g calls there did not force a single choice of assignment at the projection. Try instead to generate exactly the [two-branch observations](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation) at the **first** product. Check the delayed type and the identity independently. Try to force an identity through a continuation or equality. Test if all such proposals admit a finite unfolding which already has to satisfy the full test. This would move the issue back to the finite templates and their actual typing through dependent applications, with the [unbounded suffix](../research/claims/C089.md) intact. Compare [C038](../research/claims/C038.md), [C039](../research/claims/C039.md), [C040](../research/claims/C040.md), the [equality experiments](2026-12-15-equality-at-a-head-display.md), the [reflection proof](2026-12-15-use-both-annotations.md#fourth-test-pull-a-whole-infinite-tree-back-through-a-substitution) and [paired binders](2026-12-14-head-test-limit.md). Pivot within eight unsuccessful tests.

Write P(M) for success at all finite addresses. At the current term compute by weak-head reduction ⇝ to the first product, requiring the literal shape

    Πr:A.Πk:Z.k (λh:X.h a)
    Πr:A.Πk:Z.k (λh:X.(I(Y) h) a)          I(Y) = λz:Y.z .

Continue at X and also at Y when present, in their actual scopes. No reductions are made in a product before reading this syntax. Even a single failed observation, including divergence at the requested head, disproves P for that term. A positive ordinarily sorted term would refute historical EP by the linked test.

## First test. What can be read without supplying an argument?

Treat a component tree as recording the three outcomes direct, wrapped and mismatch, with the corresponding one, two or zero children. Record failure to reach a product separately. Equality of trees means equality at every finite address, including whether the address exists. The labels do not include the actual uninspected fields, the argument a, or the names of fresh binders.

Use the [earlier reflection](2026-12-15-use-both-annotations.md#fourth-test-pull-a-whole-infinite-tree-back-through-a-substitution). There is a useful exact version for calls. Let M be ordinarily sorted in any specification and ready, that is, reaching a first product. Replace any list of free variables by **applications** in an arbitrary common target. They need not be typable. In particular all images are independent of every newly inspected binder.

**The two trees agree, including failures, and every head path has the same length.** No one of the supplied applications is ever evaluated as a head on a visited path. Head evaluation of M maps step by step to the instance, ending at a product in both cases. A literal display remains such. Conversely an image cannot supply the whole codomain product or a whole lambda. The head k and a direct h reflect by freshness, and a supplied term cannot contain the new h needed at an inner identity call. In a wrapper the identity lambda must already have been present. Its body can only be the old variable since an image cannot supply that variable. Thus the same displays, and also any mismatch, reflect. At a display every selected open annotation is ordinarily sorted and ready. Use generation at the direct call, or reduce the wrapper in ordinary typing for X and also use ordinary generation at the identity for Y. Convertibility to a product suffices by confluence and head standardization. Apply the same proof to each annotation with the lifted substitution. This proves all assertions by induction to arbitrary finite depth. In particular failure by divergence cannot first occur below a successful displayed observation of an ordinarily sorted term.

The same conclusion holds if each occurrence of one variable receives a different application. Mark the open occurrences individually before the first step. At a contraction copy the marks along with the substituted argument, discarding marks in erased subterms. On the open side no marked variable comes to the head on a visited path since that path ends in a product. Hence each step replays even with different fillings, and the freshness argument applies at each occurrence separately. The open term before filling is the one used for ordinary typing throughout. No simultaneous typing assumption is imposed on the different fillings.

The statement still works whenever replacements are neither products, lambdas nor variables and are independent of the new binders. We will keep a syntactic application at all recursive interfaces below. A literal identity image is deliberately excluded. For example take X = e → e and v:X → e → e in ★, and form Πr:e.Πk:((X → e) → e).k (λh:X.(v h) e). With v open this has a mismatch. Supplying I(X) gives a wrapped node. Supplying the convertible (λz:(X → X).z) I(X) does not.

## Second test. Keep each computation behind an application

A **call** here is a designated piece of raw syntax over a fixed ambient context Γ. It may be weakened past new binders, never supplied those binders as free arguments in its definition. For parameters use ordinary applications to the call, outside the designation. Allow a list of calls cᵢ at each level i, with possibly different finite lengths. Every call is syntactically an application. We use a template over Γ with a distinct placeholder for each call at the next level. It can use those names as many times as desired and under arbitrary binders.

Suppose each concrete call at level i has a nonempty head computation to the corresponding template filled by calls at i+1. The path can stop before the next head step. It need not be an evaluation to a head form. For now these are equalities of raw syntax at the endpoint. In particular there is no conversion rule permitting a change of the head path.

Here is a way to open a finite number of levels **without changing either outcome at a displayed lambda**. At each expanded call replace its code by an identity application

    I(D) (the corresponding filled template).

D may initially be arbitrary. Expand down to the chosen cut, keeping the calls there as they stand. Do not expand across a boundary by reducing ordinary constructors. These replacement calls are still applications. Their own head forces the filled templates in one step. Keeping the outer application is important. Direct replacement by a lambda can produce the changed observation in test one.

### Comparison before any typing

For every finite cut, the original term and the resulting partly evaluated term have equal component trees. This assertion concerns the outcomes, not head lengths. Keep a special application position at each call, with the specified positive head computation when it comes into focus. On one side it takes the concrete steps, on the other the single identity contraction. All trailing arguments are kept unchanged, and beta steps outside the calls correspond one for one. In more detail, in a term built from the common ordinary constructors and these special positions, the next head action is determined by its left spine. A special operator expands on both sides. A literal lambda with pending operands consumes the first argument on both sides. Substitution for its binder carries the paired calls along unchanged up to weakening. Other ordinary heads stop on both sides. Infinite head paths agree because a single simulated action is nonempty and finite on each side. At a product the same literal inspection works on both sides. No replaced application can supply a product, a lambda, a fresh variable, or a whole application using that variable. Thus the labels agree and the same comparison continues at each selected annotation. This proves the assertion, including divergence at the first node.

This also permits variants of a call in different copies. They need only start at applications and run in positive finite head steps to the same **operational** template, with variants of the next calls in the same places. In an ignored annotation of a contracted lambda any expression may be used. More generally an ignored position must be justified for the stated comparison. A plain beta equality of the concrete codes does not suffice.

## Third test. A bound from just the first exposure

The [earlier finite unfolding theorem](2026-12-15-opening-a-head-proof.md#fourth-test-open-recursive-computations-below-binders) excludes success when some suitable finite trial has a finite escape. Here we ask how far the actual computation can consult the calls, even for the parts of a tree which eventually fail. We supply ordinary typing by **dependent substitutions at each level**, and keep applications at the unforced positions for the exact comparison. This also gives a converse choice of the finite test.

Let Γ,Zᵢ be ordinary contexts. The declarations in Zᵢ may depend on all earlier ones. Use an ordinarily sorted input template in Γ,Z₀. At level i give a typed substitution from the variables of Zᵢ into Γ,Zᵢ₊₁, fixing Γ, whose components are the head templates of test two. The kth entry of such a list must be typed only at its declaration **after** the preceding entries have been supplied. This use of substitution is different from forcing a variable at its original declaration. The concrete calls themselves need no independent typing for the comparison.

Use ★ first. Insert the identity applications of test two around each substitution entry, using its ordinary specialized declaration as D. The resulting list is again a typed substitution. Indeed each earlier wrapped component converts to its unwrapped form, so each later specialized declaration is ordinarily formed and converts to the previous one. Induct along the list using the ordinary conversion rule. Now compose these substitutions down to any finite level n. This gives an ordinarily sorted open trial Vₙ in Γ,Zₙ. The same assertion holds in any specification where the indicated identity wrappers can be typed. Alternatively collapse all sorts to ★ throughout the input proof and substitution proofs for this test on raw trees. This changes no constructor, reduction, or display label used in the argument.

Suppose the initial concrete input reaches a product. Count the greatest number h of **nested levels of designated calls** used along this first head path. That is, level zero counts as one, level i counts as i+1, take the maximum over the forced calls, and take zero for an empty set. This is bounded by the number of beta steps on that path. For any n ≥ h the following hold.

1. The open Vₙ is ready. Replay just the initial path as in test two. No action requires opening a variable at the cut, since no call at that level was forced. Thus the ordinary open trial reaches its first product.
2. Its component tree and that of the original concrete input are equal. By test one, filling the cut with the concrete applications changes nothing. By test two, the resulting tree agrees exactly with the original.
3. **No head path at any later observation can force a call at level h or deeper.** Use n = h. Test one leaves every copy of an input at the cut uninspected during head evaluation. The correspondence of actions above the cut in test two gives the same statement for the original term. More explicitly, if a first action at level h occurred on a path, all preceding actions would have matched open actions, putting a variable at the head in the open term when it must still reach a product. A deeper level can only be obtained by opening this one.

The bound is on the levels reached, not the number of uses or copies. It is independent of the size and the length of the later computations, and of any normal form assumption on the trials. In particular an infinite path of calls **using unboundedly many levels** cannot supply the persistent two-branch observation. If Vₕ normalizes there is a finite escape, since P persists under reduction as in the linked theorem and a normal form admits only strict subterm moves. Even if Vₕ does not normalize, the identical tree is already present there. Conversely a P tree of a ready trial is a P tree of the input by the same two comparisons. A finite trial here is a finite term, not necessarily a terminating decision procedure.

## Fourth test. Any finite list of dependent fields can run

The hypotheses of the previous test really do cover the new [translated product calculation](2026-12-15-carrying-a-value-at-product-formation.md#third-test-infinite-ordinary-calls-with-dependent-returns). In ★ there is a converse construction for a repeating substitution. It shows precisely how much freedom the choice of fields allows.

Take **any** ordinary telescope over an ordinary Γ

    Z = z₁:D₁, …, zₗ:Dₗ

and an ordinary substitution θ from Z to itself over Γ. Its l components may depend on **all** the input fields and must have the successive output types under θ. Let c be a tuple inhabiting Z in Γ. Such a tuple is always available by successively applying the ordinary inhabitant of ΠX:e.X to the current type. No operational property of that inhabitant is used. Include l = 0 with the empty tuple. We construct, simultaneously, computations for every component of θ with components of the **next** stage as their inputs. The syntax of a projection can vary from one occurrence to another, as in test two. The ordinary typing will be for the actual initial projections.

### Formation and operation

Use the three-entry construction with l+1 entries instead of three. Within the translated calculation a type A has A₀:e. Write zᵢ(A) for snd Aᵢ for i ≥ 1. Use x[<i] to denote the list x₀,…,xᵢ₋₁, supplied as separate successive arguments. For i = 1,…,l take

    C₀(A) = A₀
    Rᵢ(A) = Πx₀:A₀. Πx₁:C₁(A,x₀). … Πxᵢ₋₁:Cᵢ₋₁(A,x[<i−1]). e
    Aᵢ : Rᵢ(A) × Dᵢ[z₁(A),…,zᵢ₋₁(A)]
    Cᵢ(A,x[<i]) = ((fst Aᵢ) x₀ … xᵢ₋₁) × Dᵢ[snd x₁,…,snd xᵢ₋₁] .

In particular R₁(A) = A₀ → e. The subscripts on D refer to the original telescope. The different substitutions in the two lines are essential. All these expressions use just the entries already available at their respective steps. A translated term m at A has successive types Cᵢ(A,m[<i]) including C₀(A). Thus the last l second projections at m also inhabit Z.

For the sort put s₀ = e. For each i ≥ 1 take

    sᵢ = ⟨λX₀:e.λX₁:C₁(s,X₀). … λXᵢ₋₁:Cᵢ₋₁(s,X[<i−1]).Rᵢ(X), cᵢ⟩ .

Induct on i. Using just the earlier fields, Cᵢ(s,X[<i]) reduces in the first component to Rᵢ(X), leaving the second Dᵢ at the earlier second projections. Hence a term at s is exactly a type, up to conversion, and s is one. In the typing of sᵢ itself the earlier second projections of s reduce to the indicated c's. This verifies the self-typed sort without assuming any self-typed product code other than the original e:e.

At H = Πx:A.B use the earlier invariant on zeroth entries. Take H₀ to be the ordinary zeroth product. At index i ≥ 1 use the pair

* first field λf₀:H₀. … λfᵢ₋₁:Cᵢ₋₁(H,f[<i−1]).Π[x:A].Cᵢ(B[x], y[<i]),
* second field θᵢ[z₁(A),…,zₗ(A)].

Here [x:A] binds all l+1 inputs. In the first field y₀ = f₀ x₀ and yⱼ = (fst fⱼ) x₀ … xₗ at j > 0. Each required type of yⱼ is obtained using the earlier first fields in order. Thus the new first field has type Rᵢ(H). The earlier second fields of H reduce to the corresponding θ components, so the second field has the required specialized type by the hypothesis on θ. No computation is required inside any of those earlier components.

Application uses the y formulas at every index. Abstraction pairs λ[x:A].mᵢ with cᵢ at each positive index, and uses the ordinary zeroth abstraction at index 0. At each new first field the projections of earlier abstraction entries applied to x reduce to the earlier body entries, in order. Thus the codomain is correct by ordinary conversion, and the second fields have the required types by the choice of c. This verifies the three operations by the same substitutions and beta laws as in the original calculation. All extra declaration types Dᵢ are **ordinary output-language expressions** over Γ and their earlier fields. They are not translated recursively. Weaken over Γ when extending the translated scope.

### Running the new entries

Use the very same [typed calculation of M](2026-12-15-carrying-a-value-at-product-formation.md#a-typed-input-calculation), with these operations. Its argument uses only the translation equations just verified. The initial tuple of second projections of M inhabits Z by construction. At any positive entry the corresponding raw calculation now uses l+1 lambdas in the first field of a translated lambda and l+1 supplied entries in an application. At a product the second field is the fixed syntax θᵢ, with the projected entries of the domain substituted into its free field names.

For clarity, take simultaneous realizations by the following rules. At each translated application one may use separate realizations of the operands. At a translated product use realizations of the domain entries inside the second field, retaining θᵢ literally and substituting the corresponding second projections. Other data ignored by the projection can be arbitrary as in the earlier calculation. Simultaneous substitution into the source preserves these forms because θᵢ has no free names from the translated binders. In particular its internal binders receive **weakened** projections. A head contraction of the source is simulated by a first projection and l+1 contractions under any trailing application projections, with no reduction under binders. Thus at Mₙ each second projection takes a positive finite number of head steps to θᵢ with variants of the projected calls at Mₙ₊₁. Every such projected call starts with an application, and its code is over Γ alone before weakening. This establishes exactly the operational hypothesis of test two. No comparison of the arbitrary discarded annotations as types is needed in this argument. The [kernel calculation](2026-12-15-carrying-a-value-at-product-formation.md#kernel-check-of-the-value-observations) only treats the earlier specific value entry with l = 2.

### Consequence for the original test

Apply any ordinarily sorted expression in Γ,Z to this simultaneous list, in the sense of substitution into its free names. The instance is ordinarily sorted by construction. If it reaches a first product, **the entire tree is that of a ready finite open iterate** of the wrapped substitution of test three. Moreover every head action using the translated recursion is confined to the levels already covered before the first product. No rule on the syntax of θ or the number of fields beyond ordinary typing was required. The result applies even if a declaration or an entry of θ already has no normal form.

In particular, adding values, proof arguments and dependent continuations at each product in this scheme cannot sustain a tree which must keep inspecting successively later calls. If a P computation exists here, the same P is obtainable from just finitely many applications of the templates, without the recursive computation at the cut. This last possibility is real as an unresolved condition, since the templates themselves were arbitrary. There is no conclusion that they always have normal forms.

## Fifth test. Which fields can still be inspected?

At each level i < h mark the field indices used as heads at that level in the first exposure, ignoring repetitions. Close this set under the following operation within the same level. If k belongs, include each earlier j whose name occurs free in the declaration type of k. Take the least such closed set Sᵢ.

**Every subsequent observation uses only indices in Sᵢ at level i.** There is no closure under occurrences in the *terms* of the substitution, nor under later declarations. For independent fields the indices actually used at first exposure are enough.

To prove this, replace Vₕ by a different open trial. Begin with Γ,Zₕ. In order i = h−1,…,0, construct a typed list for Zᵢ, possibly extending the ambient context as we go. At each field proceed as follows.

* For k in Sᵢ use the wrapped entry from test three, instantiated by the list for Zᵢ₊₁. Its type is the same specialized declaration as required, since every earlier field occurring there was retained with the original wrapped value.
* Otherwise declare a fresh variable at the declaration specialized by the list so far, and use that variable. The preceding entries already have the required types by induction. Hence the new type is ordinarily formed.

Use weakening on extending the ambient context. Every component retained in this construction, before filling, is literally the one from the full list at that level instantiated by the chosen list at the next level. In particular no computation rewrites the templates to account for the omitted fields. Use the input template on the resulting list at zero. This open term is ordinarily sorted. The first head computation replays because none of the omitted components had to be evaluated. With the individual marks of test one, now fill the new variables and Zₕ by their respective concrete applications. This changes no label and puts none of them at the head. Comparison with the original by test two, stopping at every omitted component, proves the claim. In these comparisons marks inside the type of the artificial identity disappear when that identity is used. This yields a bound even when a later observation fails, and even when every possible call at a fixed level shares a common computation as a raw subterm. Count just designated occurrences.

### Dependence is necessary

Consider the repeating substitution in ★ on

    X:e,   v:ΠR:e.((X → e → e) → R) → R .

Put L = e → e. Use constant entries L and λR:e.λq:((L → e → e) → R).q I(L). As input take

    v e (λu:(X → e → e).Πr:e.Πk:((X → e) → e).k (λh:X.(u h) e)) .

This expression has sort e, by the declarations even before substitution. The constant entries have the specialized types since L → L is literally L → e → e. Test four supplies actual calls. Write x for the initial X call. The root evaluates only the v call, and gives exactly

    Πr:e.Πk:((x → e) → e).k (λh:x.(I(L) h) e) .

The X child forces the untouched x call, while the Y child is already L. Both give a product with codomain e and hence mismatch. The root used only the later field and a child used the earlier field. Omitting the dependence closure would give a false assertion already on this finite tree. A continuation can indeed insert a literal identity before the product while leaving the matching domain calculation to a later observation.

## Sixth test. Can an observation repeat at the next stage?

For a fixed telescope and substitution as in test four take several ordinarily sorted input expressions Wₚ in Γ,Z, used at arbitrary stages, with any of the operational variants there. Write hₚ for the first-exposure bound for Wₚ when ready. Using the marks of test two, the head path expressed as ordinary steps and template openings is independent of the starting stage and the variants. This follows by the very same left spine comparison, now replacing **every** designated call by the instruction to expand the associated template. Every finite prefix ending in a product corresponds both ways, with the same relative levels. Thus readiness and hₚ are well defined in this sense. Raw step counts need not agree.

Suppose at some observed child of Wₚ the computation reaches W_q at a relative level d ≥ 0, with no pending arguments, respecting the actual marks. Allow weakening of this expression and a prefix of head steps at the child before reaching it. If needed take the closed-under-weakening copies of the same Γ expressions. The child is ready by test three and the open comparison, so W_q is ready. If h_q > 0 then

    hₚ ≥ d + h_q .

Indeed the latter computation has to force a call at relative level d + h_q − 1. That action is part of the observed computation from Wₚ. In particular, **even one** return to the same template at a strictly later stage is impossible if the template first needed any call. A cycle through several templates, at least one with positive demand, cannot have a positive total shift either. Propagate positive demand backwards around the cycle, then sum. There is no restriction here on the size of the finite set of phases. More precisely S_q(i) is contained in Sₚ(d+i) for every i < h_q, writing the phase as a subscript and the level in parentheses. All the consulted fields are there by test five, and the latter set is closed under the same declaration dependencies. Thus even a cycle of zero shifts must preserve these sets. This is a statement about actual designated occurrences, not accidental equality to a piece of code occurring without the same marks.

For example one might use X:e, B:e, u:X → e → B and set

    K = Πk:((X → B) → e).k (λh:X.(u h) e)
    X′ = e → K,     B′ = K,     u′ = I(e → K) .

This is a typed self-substitution. Calling the X field reaches a product after opening just that field. The pending u at the next stage is an application. Although its reduct is the intended identity, the first product has a mismatch. Trying to fix u by arranging a continuation, as in test five, cannot give even one successful display with a selected child running the very same X call at the next level. The inequality forbids it regardless of the number of auxiliary fields. In particular equality evidence used as an auxiliary field has no exemption. This extends beyond the specific head behavior of the [equality control](2026-12-15-equality-at-a-head-display.md#second-test-forcing-just-the-applied-result-in-c039). Changing **to a different expression** for the selected child can work, as the x in test five shows. Its first use is at the same level as v.

This does not forbid an ordinary productive sequence of g calls. In the [dependent return example](2026-12-15-carrying-a-value-at-product-formation.md#third-test-infinite-ordinary-calls-with-dependent-returns) a variable g stops head evaluation, and ordinary typing does not force readiness of its later argument. The distinction here is readiness of the selected annotations at a successful product.

## Evidence and limit

These are informal proofs. Independent read-only review checked the comparisons and the dependent construction, then the omission, example and phase inequality. The per-occurrence marking detail in test one and the last inclusion in test six incorporate the review. The finite example in test five is a direct calculation with both observed branches. There was no new formalization. The result adds the exact tree with mismatches, the actual levels and field dependencies to the earlier finite-trial test. It supplies the ordinary typing at every finite cut for a specified class, without a normalizability premise.

A finite trial can still have an infinite computation in the retained expressions. The proof does not handle an arbitrary dependent conversion relying on the concrete code at the cut, nor a recursive interface delivered as a literal lambda. Exclusion of P alone would still leave the [paired-binder countertest](2026-12-14-head-test-limit.md). In particular this proof does not transport a reduction-only (R) assignment for an actual operand through a dependent codomain with compatible choices for later applications. The [previous projection](2026-12-15-carrying-a-value-at-product-formation.md) can use an assignment made before the dependent value is exposed. Its positive R control prevents using the productive computation by itself as a counterexample. The refuted literal display of the historical problem remains separate.

**Next question.** Can an ordinary conversion at a dependent application be opened at a finite cut that retains exactly the computations that conversion needs? The bound here comes from a product already reached in an ordinarily typed open trial. Producing that trial at a general application is the missing premise.
