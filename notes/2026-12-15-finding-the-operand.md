# Finding the operand of the fixed function

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7740170821) · [Problem](../research/problem.md)

**Result, informal.** There is a closed operand at the specified type passing every first probe. Its equality evidence diverges. No typed choice of the extra open output used to generate it can pass both probes. Any successful operand would have nonnormalizing equality annotations even though the proofs return their inputs. Existence of such an operand and historical EP remain open.

## Plan before investigation

Start with [the fixed F₀,f₀ and two fresh probes](2026-12-15-a-certificate-for-the-shifted-arguments.md#seventh-test-one-fixed-function-for-which-a-first-product-would-suffice). Can a closed ordinary r:F₀ pass both? First construct a stream passing the continuation probe at every stage, at that very type. Keep the first three components of the interpretation unchanged. Then look at the equality, the unbounded contexts of the probes and whether the actual code can justify a generic future observation. Check [C038](../research/claims/C038.md), [C039](../research/claims/C039.md), the [finite cut](2026-12-15-before-the-next-identity.md), [marked handler](2026-12-15-a-certificate-for-the-shifted-arguments.md#fifth-test-make-the-return-depend-on-the-handler-itself), [paired binders](2026-12-14-head-test-limit.md) and the unbounded [dependent supply](../research/claims/C089.md). Pivot within eight unsuccessful tests.

## First test. An extra entry without changing the given function

Ordinary typing in ★ is used throughout, with e its sort. Write Eq(V,X) = ΠH:(e → e).H V → H X. Recall the two fields F:e, f:F → e and their [output substitution](2026-12-15-a-certificate-for-the-shifted-arguments.md#generating-the-codes)

    F′ = ΠL:e.(Πw:F.ΠB:e.Eq(e → B,f w) → L) → L
    f′ = λr:F′.r e G .

The continuation G is the specified equality calculation there. Its precise code is kept throughout. At the initial pair F₀,f₀ the problem is to find an ordinary closed r:F₀ with f₀ r ready, meaning that it reaches a product by weak-head evaluation. This would suffice for a counterexample to historical expansion postponement.

A first idea is to put r:F in the telescope and apply the [arbitrary list construction](2026-12-15-before-the-next-identity.md#fourth-test-any-finite-list-of-dependent-fields-can-run). That would also change the first fields. A translated application at each positive index would supply **four** inputs, including the new r entry. There is no justification for identifying that F₀ with the one in the question. Here is an extension preserving the old expressions literally.

Use the [old triples](2026-12-15-carrying-a-value-at-product-formation.md#first-test-a-telescope-with-two-ordinary-pairs) with the F′,f′ outputs above. Write [x:A] for their three declarations, including the predicate and data pairs. For a type A use F(A) = snd A₁ and f(A) = snd A₂. Likewise F(x) = snd x₁, f(x) = snd x₂ for a term x. The latter projections use the field types at that occurrence, as in the old construction. For either kind of input the projections have the two indicated successive types. Use ordinary nondependent Church pairs. Add one further entry with the following types.

    R(A) = Π[x:A].e
    A₃ : R(A) × F(A)
    C₃(A,x) = ((fst A₃) x₀ x₁ x₂) × F(x)
    x₃ : C₃(A,x) .

Write r(A) = snd A₃ and r(x) = snd x₃. These are different substitutions in the last field. For the sort s take

    s₃ = ⟨λ[X:s].R(X), e⟩ .

The previous calculation says that [X:s] has the types of the three entries of a type up to conversion, and F(s) reduces to e. Thus C₃(s,X) converts to R(X) × F(X), precisely the required type of X₃. This also types the sort itself. The first three entries of every expression are the old ones weakened over the extra free variables, with the same applications and the same closed terms for closed inputs. In particular they ignore every new input.

For a product H = Πx:A.B use any ordinary output ρ(F,f,r) at F′ in the open scope F:e, f:F → e, r:F. Put

    H₃ = ⟨λ[g:H].Π[x:A].Πx₃:C₃(A,x).C₃(B,y),
           ρ(F(A),f(A),r(A))⟩ .

Here [g:H] is only the old triple and y is the old triple for g applied to x. In particular y does not need g₃. B uses the new x₃ only in its fourth entry. The first field therefore has type R(H). The second field has type F(H) up to the projection of the original product entry. At application use (fst g₃) x₀ x₁ x₂ x₃. Its type is exactly the required C₃ for the result up to the same ordinary conversions. At abstraction pair λ[x:A].λx₃:C₃(A,x).m₃ with a term at F(λx:A.m), which reduces to the old constant metadata e. Use e there. The first field types by the original three beta laws on the body inputs. The fourth beta law follows by one projection and the four applications. These formulas commute with simultaneous substitution of the four entries by the same composition of substitutions as for triples. A translated variable takes the four variables. The old typing, including at uses of the sort, has not been reinterpreted to take an additional argument.

Consequently the [specific calculation of M](2026-12-15-carrying-a-value-at-product-formation.md#a-typed-input-calculation) goes through with these additional entries. For each closed type expression in that calculation the new second projection has ordinary assignment F(A). In particular we get a closed r₀ at **the original F₀**. Nothing requires ρ to compute a correct equality yet.

## Second test. Keep passing the first probe

Use the [closed polymorphic inhabitant](../formal/FrontierResearch/BlockedCalls/LossChain/Closed.lean#L12-L23) O:ΠT:e.T. Its head evaluation diverges even with arbitrary trailing operands. Indeed at stage i the selector takes it to the shifted handler on Ω, its next shift and the next selector. That handler immediately calls the next stage, with no operator in front of it. These are the two head calculations of [C018](../research/claims/C018.md#a-loop-with-a-visible-identity) after dropping F. There are positively many steps at every stage, independent of the pending operands.

Take ρ at the open fields of test one to be

    λL:e.λg:(Πw:F.ΠB:e.Eq(e → B,f w) → L).
        g r e (λH:(e → e).λt:H (e → e).O (H (f r))) .

Indeed the third argument has precisely the equality type with w = r and B = e, and the return is L. Both leading lambdas of the equality evidence are real. When probed at H,t the evidence diverges before returning t.

The fourth component simulates the original head calculation just like the second value component of the [earlier calculation](2026-12-15-carrying-a-value-at-product-formation.md#third-test-infinite-ordinary-calls-with-dependent-returns). At a translated application its first projection consumes four inputs, while each of the old projections still uses its original number. Substituting the fourth operand in the fourth body supplies the fourth input for each occurrence of that formal. The original three inputs are unaffected. Thus a source head contraction is simulated by finitely many head steps in the fourth component. The second projection at a product gives exactly ρ with the domain projections substituted, before inspecting any of them. Apply this argument repeatedly to the actual projections in the calculation at Mᵢ, retaining the original typing by ordinary subject reduction and generation. In particular

    rᵢ L g ⇝ g rᵢ₊₁ e pᵢ

for arbitrary L,g, including fresh ones. Here rᵢ₊₁ is the actual fourth projection at the next domain in this occurrence, and pᵢ is the indicated two-lambda proof after substitution. Independently, in the actual first probe at the fresh variables, ordinary generation at g gives the first operand the type required by the next field. To restart without a successful equality probe, specialize the sorted Y[w] in this continuation type at the delivered first operand. Generation at that next actual function application after exposing the function lambda gives the required domain for the new probe. This does not require identifying projection variants. The term substituted for r is independent of those variables and weakens under all of them. Iterating this observation gives **every** first probe through the growing suffix. In particular this r₀ has no normal form even after erasure by the [same strict subterm argument](2026-12-15-a-certificate-for-the-shifted-arguments.md#an-erased-normal-form-is-impossible). The second probe fails at every stage, even if one elects to continue with the next first probe. Neither infinitely many first probes nor two further lambdas in the evidence force readiness.

## Third test. Change the entire fourth output

The failure is independent of the choice of ρ in test one. Allow **any** ordinarily typed ρ, including choices that themselves do not normalize. The generated r₀ cannot make f₀ r₀ ready.

Indeed the simultaneous calls on the three data fields meet exactly the operational hypotheses of [the first-product bound](2026-12-15-before-the-next-identity.md#third-test-a-bound-from-just-the-first-exposure). Their open input over F:e, f:F → e, r:F is f r. The templates F′, f′, ρ are typed there, with output types e, F′ → e, F′. The old function projection exposes its specified template using only the old calls and the new projection exposes the fourth one using possibly all of them. Each takes a positive finite number of head steps, each pending call is an application over the ambient scope, and each of the actual variants at the next level repeats the calculation. Computations in the translation's discarded fields make no difference.

If this application is ready, [the fixed-function implication](2026-12-15-a-certificate-for-the-shifted-arguments.md#the-implication) gives the full observation tree. In this tree we can track the specific marked function occurrence too. After exposing the code of f the first probe reaches its fresh g with operands. On replacing g by the actual continuation G, **that very G** receives the three operands. The equality probe then returns the very Q supplied with the actual identity still waiting. Each child starts with a next function occurrence from the template, applied to the delivered operand. A fresh repetition in the now closed child forces this next occurrence. Thus the absolute levels of the marked functions forced along a path are unbounded, even if the operand makes other uses at earlier stages. The first-product bound gives a contradiction.

The proof still applies if the initial expression for r is any ordinarily typed expression in the open fields at F, applied by substitution, and with further typed fields of the same active kind. Even arbitrarily many extra dependent fields can be added successively as in test one. Requiring the open computation at the outset is important. The term in question might have an ordinary typing only **after** specializing its arguments.

### Why the initial continuation can be replaced literally

In using the fresh probes in this argument one may give each G occurrence a mark that is copied under substitution. Take the path with fresh L,g before replacing those variables. The terminal head g cannot come from any free occurrence in the original operand, by freshness. Replaying this path with e,G therefore reaches that originally supplied G at the head. The same argument for the fresh variable t gives the specified Q. Raw equality of unmarked terms would not suffice to conclude this ancestry.

## Fourth test. Separate the three operands

Assume a successful closed r at the initial type. Follow the [fresh probes](2026-12-15-a-certificate-for-the-shifted-arguments.md#eighth-test-a-check-on-the-operand-alone) with all previous continuation variables retained. At each stage we have the following two **compatible** reductions, up to renaming. The newest pair is L,g. Use D and Y[w] for the actual next type and next application in the current continuation type.

    rᵢ ↠ λL:A.λg:J.g w B p
    p  ↠ λH:C.λt:T.t

The first expression rᵢ at stage zero is r. Thereafter it is the first argument w in the preceding display. To recover these reductions, trace the two fresh arguments in each of the tests. Both must be consumed. A remaining operand on the left spine could not introduce the second fresh variable as its head. Before the first argument is consumed the head path therefore exposes a lambda, and then, with the first variable supplied, a second lambda. Renaming that first variable back to the binder gives the steps under the first lambda. Do the same with the second. No step in the residual path reduces the arguments of the terminal variable. This recovers the **actual** w,B,p, without a conversion in their place.

Ordinary generation and projection give A ≡ e, J ≡ Πw:D.ΠB:e.Eq(e → B,Y[w]) → L, C ≡ e → e and T ≡ H (e → B), with the appropriate weakenings. Also

    w : D               B : e               e → B ≡ Y[w] .

The last comparison is from the equality probe. In particular T reduces to H (e → B′) for some reduct B′ of B, by confluence with the literal variable head and product. The same B′ can be taken in the second operand of g by independent reduction there. This requires no literal agreement of independently chosen lambda annotations before reduction.

These observations can be made at every finite prefix of the **same** r by compatible reduction. Indeed the next operand occurs on the first branch under the two binders and the other two arguments are separate terms. Even if the syntax of the first operand was copied into one of the others, contraction at one copy does not force contraction at the other. All these statements are made with the old variables still in scope.

## Fifth test. The equality annotation cannot normalize

In fact the second operand B in every such display has no beta normal form. This remains true if we erase lambda annotations but **keep product fields**. Use the raw untyped lambda calculus with two fresh inert constants, taking e to the first and Πx:A.U to the second applied to the image of A and the abstraction on x of the image of U. Erase just the annotations at abstractions, mapping variables and applications homomorphically. This map commutes with substitution, hence preserves conversion. It sends each product to a rigid head with two fields, the second one still under its binder.

To see the obstruction, start with Y[w]. This ordinarily sorted next application is ready by its conversion to e → B. Its evaluation in the enlarged context has the same consequence as in [test seven for the closed application](2026-12-15-a-certificate-for-the-shifted-arguments.md#the-implication). For clarity, a fresh L′ and g′ must still yield head g′. Every older L or g applied to any allowable number of arguments has type convertible to e, a product or its own old variable L. None gives L′. The same alternatives exclude these heads at a fresh predicate application in the equality probe. The concrete continuation and identity can now be supplied, leaving **all old names** free. The two child applications use only those old names, with the new pair replaced by that continuation and its result type. They are sorted and ready by ordinary generation, contracting the wrapper for the operator type and inspecting the identity for its annotation. Remove unused display binders by substituting O at their successive domains. Thus this argument repeats on either child without changing the old scope.

In particular there is an infinite path beginning at Y[w] through the products

    e → Πk:((X → B*) → e).k (λh:X.(I(Y*) h) e) .

From each root first enter the codomain, then the domain three times, to reach the next application X up to weakening. The first codomain is convertible to B weakened by the first binder. These comparisons persist under the indicated erasure. If the image of B had a normal form, every successive field taken from that normal form would again be normal, and would agree by conversion with the indicated next field. This follows from confluence and the rigid product head, removing the lambda on a codomain when entering it. Each move would give a proper subterm of the previous finite normal form. That is impossible.

In particular B itself cannot normalize, since its annotated normal form would also map to a normal form. Neither can **p** normalize in the annotated calculus. Its reduct in test four retains T, which converts to the variable applied to e → B. Confluence would give a normal form of B if that application had one. By contrast, p with its lambda annotations erased reduces to λH.λt.t. This is a second source of nonnormalization in the very same computation, separate from [the chain of first operands even after full erasure](2026-12-15-a-certificate-for-the-shifted-arguments.md#an-erased-normal-form-is-impossible). The argument uses no implication from convertibility to preservation of reduction-only typing.

## Sixth test. What can repeat?

Each finite probe in test four persists under **any ordinary closing** of the older L,g pairs, independently from the choices at another depth. Substitute in each head path, keeping its newest names fresh. The neutral endpoints still have exactly the designated fresh heads. Old pairs have closings, for instance L = e and g the three-argument constant returning e at the indicated domains. The assigned type of each first argument can be taken along the closed type fields starting at F₀, up to conversion. At a Church product take the codomain and then the domain twice. This gives the next field independently of the argument. Ordinary generation at the fresh g and uniqueness in ★ identify the actual first argument type with this field. All binders entered along this path are unused by the next field.

By the [product cycle result](2026-12-15-reading-a-product-cycle.md#sixth-test-use-on-an-actual-return-and-on-a-false-one), even **one** conversion between probe operands at different stages after such independent closings would give the uniform ordinary fixed point of [C023](../research/claims/C023.md). The same is true for a repetition of the assigned closed types alone. For example if all the separately closed first arguments have reducts among a single finite set of annotated terms, the conclusion follows by repetition. Erased repetition alone does not give the required type comparison. The conclusion is conditional. No nonexistence of a fixed point has been assumed or proved.

## Status and next question

Independent review of the extra translation and its use in tests two and three suggested spelling out the restart in test two. A separate reading checked the recovery of the operands, the erasure and the use of different closings in tests four to six. The proofs here are informal. [The paired binders](2026-12-14-head-test-limit.md) still restrict the scope of the negative test. [Historical EP](../research/problem.md), including transport of the actual supply through dependent codomains in [C089](../research/claims/C089.md), is open. [The printed rule](../research/claims/C001.md) remains refuted.

**Next question.** Can a finite ordinary derivation at the concrete F₀ be opened in the function field far enough to expose the two fresh heads while keeping their ordinary types? A positive answer would exclude these witnesses. An opening only at the root assignment, with arbitrary conversions inside the derivation left unchecked, would be insufficient.
