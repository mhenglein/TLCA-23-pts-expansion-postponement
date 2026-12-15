# Conversions needed by the probes

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7741488364) · [Historical problem](../research/problem.md)

**Result, informal.** Each infinite X branch would force [specific steps in every proof's assignment comparisons](#eighth-test-match-the-whole-receiver). For each selected lambda whose original annotation could not expose a product, a substitution at such a step must recover the receiver and change its body from demanding the parameter to calling its own bound variable. The substitution can be ordinarily typed, including the intervening declarations at their specialized types. A uniform open comparison can meet the local test. Historical EP and the existence of such a branch remain open.

## Plan before investigation

The [separated shifts](2026-12-15-reading-a-shift-at-a-head-step.md) require arbitrarily many particular computations even in distinct parts of a single operand. Can a **finite ordinary typing derivation** of that operand force them in its assignment comparisons? First keep only the beta steps of those comparisons as templates. Test head reduction with the resulting restricted conversion, including the dependence of later domains on arguments already supplied. Use the actual Fᵢ from the [two fresh probes](2026-12-15-a-certificate-for-the-shifted-arguments.md#eighth-test-a-check-on-the-operand-alone) and a finite proof whose existence is known for the [first probes alone](2026-12-15-finding-the-operand.md#second-test-keep-passing-the-first-probe). Then address the further comparison forced by returning the fresh predicate input. Test the weakest hypotheses against the full historical [dependent transport](../research/claims/C089.md) and [paired binders](2026-12-14-head-test-limit.md). Pivot within eight unsuccessful tests.

## First test. Keep a supply of comparison steps

Write D for ordinary typing, ≡ for ordinary annotated beta conversion, ↠ for compatible beta reduction and ⇝ for evaluation on the left spine up to the first head form. The following proof device is used in **any** PTS. Let B be a class of permitted root beta steps invariant under renaming of bound variables. Consider redexes in arbitrary scopes. Require two closure properties.

* A permitted root stays permitted under raw capture-avoiding simultaneous substitution for free variables.
* A permitted root stays permitted if first reducing its annotation, open body or argument by any compatible **permitted** steps.

Write →ᵦ for compatible contraction at permitted roots and ≈ for its equivalence closure. Both rules apply under arbitrary binders. The second condition is a condition to check on a proposed class, not a definition by recursion on permissions.

These reductions are confluent. Use the parallel beta relation with the usual congruences and with a root contraction allowed just at a permitted pair before the parallel steps inside it. Parallel reduction commutes with simultaneous parallel substitution by induction. At a contracted root use the first property and composition of substitutions. Each parallel step is a sequence of permitted steps by reducing inside first and using the second property. The ordinary complete development proof of the triangle now uses the development taking all **initially permitted** redexes. At a retained pair with permitted root, the root is still permitted on the parallel reduct by the second property. At a contracted pair use parallel substitution. At an application without initial permission use congruence, even if it becomes a permitted redex. This proves the triangle and confluence. Consequently products are injective for ≈, as are variable spines with the same head and arity.

### What subject reduction remains?

Use ordinary rules with ≈ in the conversion rule, keeping the ordinary target sorting premise in this restricted system too. Use no R rule. These judgments imply D judgments. The usual weakening, substitution, generation up to final conversion, and context conversion proofs apply. Substitution of the actual argument in a conversion uses the first property. Context changes convert the variable back to its former declaration by the transferred old sorting, proceeding along the declarations in order.

Subject reduction holds for **all weak-head steps**, even at forbidden roots, and for arbitrary compatible permitted steps. For the root redex invert the abstraction, use product injectivity to change the actual's assignment to the annotated domain, and substitute in the body. Convert its assignment back using the instantiated product comparison. The requested type at the application before any final conversions has its sorting by product generation and substitution. For clarity, the ordinary correctness proof in this system gives either a sort assignment or a sorted assignment. At application, correctness for the function gives the sorting of its product, whose literal formation premises are recovered by generation, so the codomain sorting substitutes. At abstraction the formation premise is present. Thus these conversions do not require a sort above an unassigned top sort. A head step in function position leaves the stack unchanged and keeps the exact assignment by replaying application. For the other compatibility cases the changed subject component converts by ≈ to its former value. In particular, when changing an argument use this comparison in the return, and when changing a binder declaration use context conversion in its body. This is why unrestricted reduction inside operands was not asserted.

### Factorization with a different choice of steps

If m has a permitted reduction to a product then m has an ordinary head path to a product and **that first product reduces by permitted steps to the very same endpoint**. To see this, project a single ordinary head step across a permitted path. Either its contractum reaches the endpoint by permitted steps, or one ordinary head step at the endpoint gives a permitted reduct of the contractum. At a later contraction of the same head pair, parallel substitution on the parts gives the first case. With the pair retained, substitution in its compatible changes gives the second. Trailing arguments only use congruence. Iterate the alternatives along the path, then through the ordinary head steps, as in [C038](../research/claims/C038.md#1-the-descent-test). A product endpoint excludes a remaining head step. Thus m ≈ its first product in this situation. The proof does not assert that the individual head steps were permitted.

## Second test. A necessary use in every finite comparison proof

Fix a finite ordinary proof. For each conversion choose reductions of both compared assignments to a common reduct. Take the finite list of sites (A,b,a) of the steps so chosen, meaning contractions of (λx:A.b) a in their whole local scopes, including steps inside larger terms. Use a permissive first choice of B. Allow (D,v,u) if for some site and one raw simultaneous substitution ρ in its scope,

    D ≡ Aρ             v ≡ bρ↑             u ≡ aρ .

Here ρ↑ fixes the formal x under the binder. These are ordinary conversions. Both closure properties hold, and the original proof works with ≈ since all its selected comparisons do. Any sublist suffices if the comparisons can still be witnessed. This use of the templates only gives necessary conditions.

For this particular B, when an expression has a permitted product reduct, **every** step of its head path to the first product is permitted. Indeed the initial head pair must be contracted somewhere on the way to a product. Until its contraction the only changes are inside its components or trailing arguments. Permission at the contraction implies permission already at the start by the three comparisons. Continue from the ordinary head contractum by the factorization argument above, which works also at an intermediate nonproduct.

### The first probes

Use the [fixed type and function](2026-12-15-a-certificate-for-the-shifted-arguments.md#generating-the-codes) in ★, with the exact substitutions of the triples into the two fields. Write Fᵢ for the type projections along c d d, and use fᵢ for the corresponding function projection where it occurs. At a literal occurrence of the output the next type is written using the actual projection in that field. Suppose an ordinary proof at r:F₀ with r closed passes the fresh continuation probes alone, leaving all earlier names free. This means

    rᵢ L g ⇝ g wᵢ Bᵢ pᵢ           r₀ = r          rᵢ₊₁ = wᵢ .

Then every Fᵢ has a permitted product reduct. In fact the following reasoning applies to **any** class in test one supporting this proof. Inductively rᵢ has restricted assignment Fᵢ. The fresh probe requires the first argument to be consumed, so rᵢ reaches a lambda by head steps. By unrestricted head subject reduction and generation, Fᵢ compares by ≈ with a product. Hence it reduces by permitted steps to a product, and it compares with its actual first product by factorization. The latter product has the literal form

    ΠL:e.(Πw:Fᵢ₊₁.ΠB:e.Eq(e → B,fᵢ₊₁ w) → L) → L
    Eq(V,X) = ΠH:(e → e).H V → H X .

Correctness gives a restricted sorting of Fᵢ, since its actual evaluation precludes a literal sort. Unrestricted head subject reduction gives the sorting of the first product itself. Thus one can convert rᵢ to this product. Apply it to fresh L and g at the written domains, use head subject reduction and invert at g. Product injectivity identifies the assignment of wᵢ up to ≈ with the closed next domain, which has its formation by product generation. Conversion gives the inductive assertion. The same calculation gives restricted Bᵢ:e and

    pᵢ : Eq(e → Bᵢ,fᵢ₊₁ wᵢ)

in the extended scope. There is no bound on its length.

For the template choice of B this already requires at count ten every [shifted selector step](2026-12-15-reading-a-shift-at-a-head-step.md#fourth-test-the-first-type-field-of-the-triples) consuming the zeroth handler. In particular one single site in the original comparisons must have argument instances convertible to Hᵢ for unboundedly many i. The same site must also have the indicated function and binder annotation instances at those steps. The [real first-probe example](2026-12-15-finding-the-operand.md#second-test-keep-passing-the-first-probe) shows that a finite proof can do this. It is insufficient to count its written beta steps.

### The second probes

Now also require pᵢ H t ⇝ t at the fresh H:e → e and t:H (e → Bᵢ). These declarations are available by the preceding sortings. Head subject reduction gives the fresh t assignment H (fᵢ₊₁ wᵢ) in the same restricted system. By variable generation and injectivity at H,

    e → Bᵢ ≈ fᵢ₊₁ wᵢ .

The comparison initially lives under H,t. Drop the two unused declarations by substitution for the raw permissions or by the unused-binder argument of test seven for typed permissions. Thus the latter application has a permitted product reduct, for every i. For the template class all the steps of its head computation are permitted. This time it is the **entry 2** selector and at count eleven, with wᵢ waiting. There is also the final redex Q I(X) displayed in [the application computation](2026-12-15-reading-a-shift-at-a-head-step.md#seventh-test-actual-applications-cannot-repeat-either), with

    Q = λu:(X → e → B*).e → Πk:((X → B*) → e).k (λh:X.(u h) e) .

The term X here is the next actual call after supplying the current continuation. It has the form fᵢ₊₂ w′, with w′ still passing both probes by substitution. These X are pairwise inconvertible, even after separate closings by the same argument. Consequently at some **one** site in the proof comparisons each of the following four expressions must have infinitely many pairwise inconvertible instances using the same substitutions, one for each index in an infinite subsequence.

* The annotation specializes up to conversion to X → e → B*.
* The open body specializes to the body of Q with its own formal u retained.
* The argument specializes to I(X).
* The contractum specializes to Q I(X) up to conversion.

For the body and contractum project along c d d d after exposing the outer product. For the annotation and identity project the domain. Thus none of these four original expressions can be convertible to a term independent of all the image variables, even for the body when x is left free.

**Overestimate.** In the open scope T:e, k:T → e, z:T the single step (λx:T.k x) z → k z would already license this last class of contractions. Supply the domain of Q, Q and I(X). The body comparison reduces Q x, which is legitimate for the *ordinary* comparisons defining this first permission. So this test alone does not require a product in the open body of any of the original sites.

## Third test. Protect the body of a lambda

Consider any set S of possible target annotations, in arbitrary scopes. Say T is **eligible** if there is a raw substitution for its free variables making it convertible to a member of S. Bound names stay distinct. Work in named syntax up to alpha, allowing arbitrary target scopes and their weakenings. Extra names in a source scope can map to any fixed raw expression when they are unused. Eligibility thus pulls back through any substitution by composition and through compatible beta reduction by congruence. No typing is needed.

Use the following different choice of permissions. Allow a contraction (λx:A.b) a unless b contains a lambda

    λh:T.c             T eligible,   x free in c .

Here x denotes precisely the binder being contracted, including through any further binding in b. Occurrence in T **alone** is allowed. The only syntactic test for crossing into the body is free occurrence. In particular there is no demand to recognize a potential identity by normalizing the argument.

These permissions satisfy both closure conditions of test one.

* Under substitution an eligible binder with x in its body cannot lie inside an inserted term. Such images are independent of x. At an old binder eligibility pulls back and any such use of x must be old too.
* Consider one permitted step inside b, contracting (λy:D.l) a′. A binder in a copied a′ already had its eligibility and occurrence in a′. At a binder retained in l, eligibility pulls back from the substituted domain. If the free x in its body was introduced by the substitution, the body contained y. But then this inner contraction was forbidden at y. At a surrounding binder either its domain reduces, in which case eligibility pulls back, or its body reduces, which cannot create a previously absent free x there. Disjoint cases are unchanged. The annotation and argument of the outer contraction are irrelevant to permission. Iterate to get closure.

This rule can forbid a change even at a variable argument. Allowing arbitrary variable arguments regardless would lose substitution stability. Restricting only insertion at an immediate lambda body would miss movements underneath intervening binders.

### Use on the last computation

Take S to consist of the above actual X for all stages from a chosen threshold on. This time we need only test one to see that the final Q I(X) must have **some** permitted product reduct. Indeed project along the ordinary head computation up to that application, starting with the permitted product reduct of fᵢ₊₁ wᵢ. But the application cannot have such a reduct. Until Q takes its argument the body of Q must retain λh:X′.(u h) e for X ↠ X′. The two variable heads k,u cannot disappear. X′ is eligible by conversion to X, so the root contraction remains forbidden under every preliminary reduction.

Thus in **every** finite proof of such an operand, for **every** choice of common reduct paths in its ordinary assignment comparisons, there is an actual contracted site

    (λx:A.b) a          with λh:T.c inside b and x free in c

such that T has instances convertible to the indicated X at arbitrarily late stages. Otherwise take the maximum over the finite list of sites and lambda positions in their bodies, then choose the threshold beyond it. All chosen comparisons would still work, contradicting the preceding paragraph. In particular T cannot convert to a closed term. Its instances must cover infinitely many different annotated conversion classes. This conclusion is about a **written lambda inside a contraction** in the comparison paths, even when other steps are the overestimate at the end of test two.

## Fourth test. The actual origins in the general head question

Return to **any** ordinary PTS. Suppose W is ordinarily sorted and has the full [two-branch property](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation). In particular follow just the X branch of the successive first products

    Wᵢ ⇝ Πr:A.Πk:Z.k (λh:X.h a)
         or
    Wᵢ ⇝ Πr:A.Πk:Z.k (λh:X.(I(Y) h) a)

starting at W₀ = W and taking Wᵢ₊₁ = X in the actual scope under r,k. I(Y) is λz:Y.z. The newest variables stay free in the next expression. We need only this infinite branch in tests four and five.

Give each original lambda of W a distinct label retained on copying, including in annotations. Call a label ready if its **original** annotation reaches a product by weak-head evaluation with its then free variables still free.

**Infinitely many selected receivers have labels that were not ready.** This is a version of [the finite record argument of C040](../research/claims/C040.md#1-a-finite-record). Here the extra request uses a fixed set of labels instead of inspecting the current body. A record of a term consists of records of its immediate subterms and, for every lambda at its root carrying a ready label, a record of the first product of its annotation, with the path to it. This is an inductive finite object. Records persist under renaming and substitution of recorded terms. Induct on the record, transferring the extra path by substitution and using the induction hypothesis on the extra record. A substituted variable carries the record of its image. Thus head contraction preserves existence of records by substitution in the body and replay of trailing applications.

The original W has a record by structural induction. At a lambda the annotation already has a record by the induction hypothesis. If the label is ready, transfer this record through the finite head path to get the extra one. Now consider a chain which after some point selected only ready labels. At the first product on this tail there is a finite record by the closure just proved and restriction to subterms. Each further first product has its record strictly inside the preceding one, by the extra field at the selected receiver. This contradicts finiteness. The argument is about labels in the head computation. It makes no assertion that arbitrary compatible steps preserve records.

### Preserving a selected label in a product reduct

The two shapes have the same retained lambda position. Every compatible reduct at such a product keeps both products, the head k, the receiver lambda and its label. The only change of call pattern possible there is a contraction of the identity to give the direct call. The next X is replaced by a reduct in its actual scope.

Consequently for a compatible reduct of a starting term, its head evaluation to the product at each depth retains the corresponding receiver label and has a reduct of the same X. Project the ordinary head steps through the reduction as in test one. A retained product is already terminal for that evaluation. Apply the preceding observation and continue at the selected annotation. For this use the reductions include all steps, with labels inert. Equivalently one can use [the encoding of marked domains](2026-12-15-reading-a-shift-at-a-head-step.md#sixth-test-preserve-an-origin-through-an-arbitrary-argument) with a separate fresh constant for each label. All typing claims concern the unlabelled terms.

## Fifth test. A restriction on every proof of an infinite branch

Fix an arbitrary finite proof of the given ordinary sorting and arbitrary common reduct paths for all assignment comparisons. Then there must be a contracted beta site on these paths whose open body contains

    λh:T.c       with the contracted parameter free in c

such that **T has raw instances convertible to Wᵢ for unboundedly many indices i**. Here the terms Wᵢ are the actual selected annotations, with their local variables free. This does not assert their pairwise inconvertibility in a general branch.

Suppose otherwise. In test three take S to consist of the Wᵢ from sufficiently late on. Again there are only finitely many sites and candidate positions, so the given proof works with the resulting permissions. We can start at a late first product with a restricted sorting. To justify this, use unrestricted **head** subject reduction to each product, then generation to obtain a restricted sorting of the next X. Each receiver's introduction product has a sorting, and generation in that product gives the domain sorting. Iterate finitely. Use this late first product as a new original expression for the labels of test four.

We now construct the same infinite succession of receiver labels using **only compatible permitted reductions and field selections** from this product. At a selected receiver in a product with a restricted sorting, the chosen X compares by ≈ with a product. For h a this is variable generation at the function. For (I(Y) h) a invert the identity, obtaining a product whose domain is Y and whose codomain compares with the weakening of Y by generation at its bound variable. Applying it to h gives X ≈ Y after weakening, and the result has a product assignment for the next application. Thus the weakened X compares with a product in either case. Confluence gives an actual permitted product reduct. Drop the last weakening on X by substitution, allowed by the first closure property. This argument uses no typing of the dropping substitution.

Take this permitted path to the next product in the selected annotation. Its restricted sorting there follows by generation and compatible permitted subject reduction. Its receiver label is the prescribed one, and the new annotation is a reduct of the corresponding Wᵢ, by test four. More explicitly at each step the current annotation reduces from the prescribed one, so its chosen product also reduces from the prescribed first product by head factorization. This gives the induction including all previously selected fields. In particular all the receiver domains selected by this procedure are eligible.

### What could have changed the receiver body?

Trace any one of these selected copies back to a source lambda λh:T.c of the newly labelled original expression. Its final body can only be an **ordinary reduct of c with the old free variables unchanged**, up to identification of surviving names by renaming. Here is the detailed support argument.

* Backwards along this ancestry the domain of the retained binder stays eligible. A local step in the domain gives a predecessor by conversion. An enclosing contraction which substitutes into the domain gives one by composition of substitutions. A copy from the argument or an entry into a field only changes ambient binders.
* No external substitution on this ancestry changes the body. If an ancestor lambda lies in the body of the contracting abstraction and uses its formal in the receiver body, eligibility forbids that contraction. If the ancestor is copied from the argument, the contraction does not substitute into that argument. Other changes to the body are just its internal compatible reductions.
* In particular if a surrounding name is dropped during this process it no longer occurs in the body at that point. Use globally fresh names, replay internal reductions in the original open body, and retain the earlier names there even when no longer used. A field selection keeps its surrounding binders free, and new enclosing binders cannot capture an older occurrence. This proves the assertion with no need to type a removed declaration in the later context.

The resulting open reduct of c uses h directly or through a literal identity as in the display. In the **original** ordinary typing of that source lambda, use ordinary subject reduction in the body alone. By the same application inversion in ordinary conversion, T must have a product reduct, hence the source label was ready. Thus every selected label from the new start was ready, contradicting test four.

This proof needs neither a bound on context lengths nor the hypothesis that assignments have unique sorts. It also allows more than one choice of common reduction path in a given proof. The necessary site can change with that choice.

## Sixth test. Require a change at the head of the actual receiver

An independent reading noted a pointwise version of test five. Label the first exposed product, reached by unrestricted head subject reduction, once and for all. At **every** later receiver whose label was unready, its selected domain is covered by some comparison site. Otherwise repeat the proof with S consisting of that single domain, needing only the finite descent up to the selected receiver. The earlier descent must be allowed to use the new choice of permissions too. Since we are supposing no site of the *whole* proof violates the rule, it is. This works also after restarting the labelling at a later product.

There is a sharper permission than that of test three. In particular merely copying x into an annotation in c should not matter if the body computes at h without consulting x. Fix any S as there. Say a body c **calls h** when it reaches h with at least one operand by head steps. This is a property of an open term with h fresh. It is invariant under ordinary conversion by confluence, standardization for a neutral head and preservation of that head, including its arity. It persists under arbitrary substitutions of variables other than h, keeping h fresh in the images.

Forbid a site (λx:A.b) a if b contains λh:T.c for which the following is possible. Use a simultaneous substitution ρ for all variables in scope at the lambda except x, with both x,h absent in its images. This includes any binders intervening between x and h. Compare cρ with its instance at x = aρ. Require

    (Tρ)[aρ/x] ≡ some member of S
    (cρ)[aρ/x] calls h
    cρ does not call h .

The variable x is in the scope of T,c, not a. With names fresh, the notation supplies a at the larger scope by weakening. Equivalently in the last line **cρ reaches x at the head**. Indeed if filling x leads to h with at least one operand, a divergence is impossible before filling. Any other terminal head, including h without operands, would be retained. A head x is the only one whose outcome can change. In particular the supplied aρ must reach a lambda. It contains no h, so the path must use an argument to recover h. This is a test of the **specific** supplied a and of a computation in the specific body.

### Why it is stable

We verify the two closures of test one, first with raw images. A violation after substituting outside variables comes from an old lambda. There can be no x in an inserted image, and the other images in the violation also avoid x. Compose substitutions to recover the violation. Ordinary reductions in A or a cannot create a violation, by conversion invariance. For one permitted contraction (λy:D.l) d within b, the cases of a copied lambda from d, a disjoint lambda or a surrounding lambda follow by retaining the same occurrence and using conversion invariance. At intervening binders in a copy choose arbitrary images for any newly restored unused names. What needs checking is a lambda in l through whose parts we now substitute d for y.

Leave x,y free for the moment. Apply the other images from the supposed violation after this inner step, avoiding both names. Write T(x,y), c(x,y), d(x), a for the resulting expressions. We know

    T(a,d(a)) ≡ a member of S
    c(a,d(a)) calls h
    c(x,d(x)) does not call h .

Since the y step was permitted, c(a,y) calls h with y free. Here one tests that step with x supplied by a, extending the images through any further binders. Since the original outer step was permitted, c(x,d(a)) calls h with x free. Here one supplies y by d(a) as a fixed image independent of x. Now c(x,y) must itself call h. Its head evaluation terminates because it terminates after a substitution. Head x is impossible by the test with x free, and head y by the one with y free. All other heads and numbers of operands persist. This gives the call even at c(x,d(x)), a contradiction. This two-variable argument is important, since merely replacing d(x) by d(a) need not preserve a failed head computation. The second closure follows by iteration.

### Pointwise conclusion

If the proof comparisons permit all their steps by this new rule, repeat test five to the selected lambda with unready source label, taking S to be its actual selected domain. At the end the body calls h. Traverse the ancestry backwards, keeping images on the older variables which make the domain convertible to that fixed domain. These images start as the identity and are pulled back through each change. At an external substitution they give x the actual supplying argument with the later images applied. At an internal reduction use conversion and at a copy discard the unused names. Keep h fresh.

The body **with the older names still free** calls h at every predecessor. Internal steps preserve the assertion. If the body first acquired the call by substitution for x, it previously reached x at its head. That head would persist after supplying all the other images, keeping x fresh. The call after supplying x would persist too. Together with the domain comparison these are precisely the conditions forbidding this external step. Thus the open source body calls h. Ordinary typing and head subject reduction give readiness of its original domain as before. This contradicts the label choice.

Consequently for every one of these unready labels as it occurs in the infinite computation, some original comparison step meets **all three** conditions, including the change of head. In particular there is a single site and lambda occurrence doing so for infinitely many indices. The positions refer to steps of the chosen common reductions of the finite proof. They need not have appeared literally in the starting subject.

## Seventh test. The substitutions can be ordinary

For a particular selected occurrence take the target to be its actual domain Wⱼ in its ordinary scope Δ. In test six require the images at the occurrence of λh:T.c to be an **ordinary typed substitution into Δ or an arbitrary ordinary extension of Δ**, supplying x by a at the indicated actuals. This includes the intervening declarations, specialized in order. Equivalently, type the images from the scope of the receiver after the step, using the actual argument at x in all later declarations. Require the comparison to the weakened Wⱼ. No typing is asserted for cρ with the name x still free. In particular the later images need not have their assigned types before x is supplied.

The pointwise conclusion still holds with this **stronger witness requirement**. Here are details of the changes needed in the proof.

### Scopes of the comparisons

Index permissions by the local ordinary context and use them only for ordinarily typable terms. For comparison use existence of a common permitted reduct of ordinarily typable terms in that scope. In proofs one can simply require the ordinary judgments alongside the restricted ones. Equivalently in an induction on ordinary rules with restricted comparisons all ordinary typings are available by forgetting the restriction.

Pointwise ordinary conversion of declarations in valid contexts preserves permissions. The same images remain ordinary substitutions in order by conversion. Permissions persist when substituting by an ordinary substitution. A violation inside an image of an older variable cannot have the fresh parameter x at its head in the counterfactual test. A violation at a retained lambda gives one at its source by composition, lifting through the intervening variables and supplying x by the actual argument.

For closure under reducing the parts of a permitted redex, replay the proof in test six using ordinary subject reduction and context conversion. In particular the cases with changes to an intervening declaration have convertible old and new declarations. When a lambda came from a copied argument, restrict the images to the old scope in the argument. When it came from l, restore y by d(a) in the notation there. This is an ordinary substitution by typing of the inner redex and ordinary substitution at x. Each later image has precisely the specialized declaration, up to ordinary conversion. This provides both witnesses needed for the two tests, the actual substitution for the inner step and the restored substitution for the outer step. The raw tests leaving just x or just y free are legitimate without any assertion about their typings.

Consequently the parallel argument in test one works in each ordinary context. For detail, use parallel reductions on terms with ordinary typings. Simultaneous parallel substitution uses source and target images which are ordinary substitutions, with the target images parallel reducts of the source images. Under a changed binder the specialized declarations are convertible. Transfer the judgments between them by ordinary context conversion. At the contraction case, preservation under the initial ordinary substitution justifies the root permission. At a retained root in the triangle proof, ordinary subject reduction and the verified closure give the residual permission. All expressions used have ordinary typings by these same rules. Thus the common reduct comparison is transitive, projects through products in their ordinary contexts, and persists under ordinary substitution. Product codomains are compared after changing to a common ordinary context by conversion of the domain. Congruence on ordinarily typable applications or binders follows by compatibility and ordinary subject reduction. These facts give the same restricted substitution and subject reduction as in test one. No assertion about untyped expansions entering this comparison is needed.

To drop an unused last binder from a permitted reduction, ordinary strengthening first applies to the expression and all its reducts. A violation of any step after dropping the binder would give one before dropping it. Extend its target by a fresh variable at the specialized type of the dropped binder, weaken the other images and supply this variable. It cannot be demanded in the head test since the terms are independent of it. This also works when local binders intervene below the dropped one, since the restored declaration uses only the older prefix. This is the reason for permitting target extensions. No inhabitant of the removed declaration is assumed.

### Returning to the origin

The finite permitted descent of test five takes place in ordinarily valid contexts. The accumulated declarations at the selected receiver agree up to ordinary conversion with those in Δ. Indeed along the chosen product positions each new product reduces from the actual first product by ordinary head factorization, also on the domain sides. Use the identity on names there as the initial ordinary substitution into Δ.

Pull this substitution back along the chosen ancestry. At an enclosing contraction restore the removed parameter by the actual argument with the later images supplied. Its ordinary typing follows by application generation and ordinary substitution. Later declarations have exactly the required specialization. On a copy from an argument, drop the extra intervening declarations from the source of the substitution. On an internal step use ordinary context conversion. A selected field keeps the intervening ordinary declarations. All these substitutions are thus ordinary. If some external contraction first changed failure into a call at h, one of these very substitutions would violate its permission by the argument of test six. This proves the typed pointwise assertion. The later declarations in such a witness can still depend on x. Requiring them to type at the old declarations would change the conclusion.

## Eighth test. Match the whole receiver

One can ask for the instance of **λh:T.c itself** to convert to the selected receiver, with its actual operand of h. Thus in addition to the typed comparison of the domains require that the body after filling x converts to h applied to the selected argument, under the fresh h. An original wrapper already has this conversion. Still forbid only when leaving x free prevents **any** call of h.

This works in the closure proof of test six. Both inner and outer witness attempts use exactly the fully supplied c(a,d(a)), which has the required conversion. Internal reductions preserve the extra comparison. The two-variable argument still tests just the call when a name is withheld. The ancestry proof starts at a reduct of the actual receiver and pulls back both comparisons along the very same images, lifting through h. Thus the strengthened test applies pointwise in an arbitrary PTS.

For the concrete closed r:F₀ the same condition is necessary at **every** Q I(X) of test two with receiver λh:X.h e. Take the target scope of this receiver under the output binders. If no comparison site meets the condition, repeat the probe argument with these permissions. At the Q application itself any preliminary permitted steps retain an identity argument and a receiver with body (u h) e. Use the identity on the surviving local names and map u to the actual supplied identity argument. Ordinary conversion takes care of changed declarations, and the counterfactual has head u. Hence the application still cannot reach a product. This forces one site of the finite proof, including a fixed lambda inside it, to meet the typed condition for infinitely many distinct X. In particular this is a **single** assignment comparison in the given proof. The distinct instances cannot come from just changing the ignored names of a closed domain.

For a control in ★ take the open scope

    T:e, B:e, u:T → e → B

and the comparison step inside the sorted product

    Πk:((T → B) → e). k ((λx:(T → e → B).λh:T.(x h) e) u)
        ↠ Πk:((T → B) → e). k (λh:T.(u h) e) .

Both sides have ordinary sort e. At any of the above X, use T = X, B = B* and u = I(X), since X converts to e → B*. This last comparison follows by ordinary typing of the actual Q I(X). The declaration of k can use the corresponding actual variable weakened into the target scope. Thus one open comparison has all the demanded instances, conditionally on having the X. It uses the **very conversion** being tested to type its images. The proof of necessity does not produce that comparison as part of a proof of the closed operand, nor does this example build such a proof.

These tests exclude, for example, proofs whose chosen comparisons never substitute into a lambda body, even if they substitute freely into annotations. They allow further cases. A site cannot serve if the supplied argument cannot reach a lambda under any ordinary images, or if the counterfactual body cannot reach the parameter at the head under any such images. For the fixed operand, comparisons all of whose crossed domains are convertible to closed expressions are also insufficient, irrespective of changes to the arguments. In the general branch a single such domain can only cover one conversion class, and we have no general separation of the Wᵢ.

## Check of the two substitutions

Run in formal with Lean 4.33.1 on stdin via lake env lean --stdin. The report for either listed propext, Classical.choice and Quot.sound. The theorem says that if two substitutions between them leave every name unchanged at least once, and both substituted bodies compute a call at i, then the open body computes that call. In test six take one substitution acting on x alone, the other on y alone. No condition on the images is needed. The auxiliary function lead follows the left spine to a variable, and hit requires at least one argument. This kernel check does not cover the permission system or the typing proofs.

```lean
import FrontierResearch.WeakHead
namespace FrontierResearch.TwoImages
open Tm WeakHead
universe u
variable {S : Type u} {m n t : Tm S} {i : Nat} {σ τ : Nat → Tm S}
def lead : Tm S → Option Nat
  | var j => some j
  | app f _ => lead f
  | _ => none
def hit (i : Nat) : Tm S → Prop
  | app f _ => lead f = some i
  | _ => False
inductive Call (i : Nat) : Tm S → Prop where
  | now {m : Tm S} : hit i m → Call i m
  | later {m n : Tm S} : Step m n → Call i n → Call i m
def Keeps (m : Tm S) (σ : Nat → Tm S) :=
  ∀ j, lead m = some j → σ j = var j
theorem same (b : Keeps m σ) : lead (m.sub σ) = lead m := by
  induction m with
  | var j => exact congrArg lead (b j rfl)
  | app _ _ i _ => exact i b
  | _ => rfl
theorem pull (b : Keeps m σ) (h : Step (m.sub σ) n) : ∃ v, Step m v := by
  induction m generalizing n with
  | var j => rw [sub, b j rfl] at h; cases h
  | app f a l _ =>
    rw [sub] at h
    generalize e : f.sub σ = g at h
    cases h with
    | root =>
      cases f with
      | lam => exact ⟨_, .root⟩
      | var j => rw [sub, b j rfl] at e; cases e
      | _ => cases e
    | left t =>
      subst g
      obtain ⟨_, d⟩ := l b t
      exact ⟨_, .left d⟩
  | _ => rw [sub] at h; cases h
theorem back (b : Keeps m σ) (h : Call i (m.sub σ))
    (s : ¬ ∃ n, Step m n) : Call i m := by
  generalize e : m.sub σ = p at h
  cases h with
  | now g =>
    subst p
    cases m with
    | app f a => exact .now ((same (m := f) b).symm.trans g)
    | var j => rw [sub, b j rfl] at g; exact .now g
    | _ => cases g
  | later d _ => subst p; exact (s (pull b d)).elim
theorem move (d : Step m n) (σ : Nat → Tm S) :
    Step (m.sub σ) (n.sub σ) := by
  induction d with
  | root => rw [sub_inst]; exact .root
  | left _ l => exact .left l
theorem det (d : Step m n) (e : Step m t) : n = t := by
  induction d generalizing t with
  | root => cases e with
    | root => rfl
    | left l => cases l
  | left d j => cases e with
    | root => cases d
    | left l => rw [j l]
theorem miss (d : Step m n) : lead m = none := by
  induction d with
  | root => rfl
  | left _ l => exact l
theorem skip (d : Step m n) (h : Call i m) : Call i n := by
  cases h with
  | now g =>
    have e := miss d
    cases d <;> cases (e.symm.trans g)
  | later a l => rw [det d a]; exact l
theorem either (z : ∀ j, σ j = var j ∨ τ j = var j)
    (a : Call i (m.sub σ)) (b : Call i (m.sub τ)) : Call i m := by
  generalize e : m.sub σ = p at a
  induction a generalizing m with
  | now g =>
    rw [← e] at g
    have h : ¬ ∃ n, Step m n := by
      rintro ⟨_, d⟩
      have l := miss (move d σ)
      cases d <;> cases (l.symm.trans g)
    have k : Keeps m σ ∨ Keeps m τ := by
      cases q : lead m with
      | none => exact .inl (by intro j t; rw [q] at t; contradiction)
      | some j =>
        rcases z j with u | u
        · exact .inl (by intro v t; rw [q] at t; cases t; exact u)
        · exact .inr (by intro v t; rw [q] at t; cases t; exact u)
    exact k.elim (fun v => back v (.now g) h) (fun v => back v b h)
  | later d _ r =>
    subst_vars
    by_cases h : ∃ n, Step m n
    · obtain ⟨_, t⟩ := h
      exact .later t (r (skip (move t τ) b) (det (move t σ) d))
    · have l : Keeps m τ := by
        intro j u
        rcases z j with v | v
        · apply False.elim
          refine h (pull ?_ d)
          intro k t
          rw [u] at t
          cases t
          exact v
        · exact v
      exact back l b h
#print axioms either
end FrontierResearch.TwoImages
```

## Status and next question

The tests are ordinary arguments with the one kernel check above. Independent readings checked the closure conditions, the two uses of subject reduction, the receiver ancestry, the two-variable case, typed images including restoration of the dropped name, and both probe comparisons. The pointwise form and the clarification about the predicate scope came from review. The [paired-binder limit](2026-12-14-head-test-limit.md) remains. Neither a positive result on all head trees nor a witness has been established. [Historical EP](../research/problem.md) remains open, separately from the [refuted display](../research/claims/C001.md).

**Next question.** Does restricting the movement of arguments inside lambda expressions during assignment comparison suffice for the original R inference, including [C089](../research/claims/C089.md)? In particular even when a body stays literally fixed, a change in its lambda domain can alter the declarations used in a dependent return. Conversely, the open test in this note can use a conversion already hidden in the typing of the images. Can one use just the applications from the actual proof to provide those images?
