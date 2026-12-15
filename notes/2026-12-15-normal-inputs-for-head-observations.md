# Normal inputs for observations after application

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7724754932) · [Problem](../research/problem.md)

## Plan before investigation

The [closed R input theorem](2026-12-15-sorting-the-actual-head-run.md) keeps observations at the first product, with no normality of the term. Try to obtain them from normal syntax with normal actuals. [C088](../research/claims/C088.md) needs a sorted reduct at the return of a projection. This was a genuine hypothesis in the [earlier fixed-argument calculation](2026-12-15-first-bad-subterm.md#fourth-test-how-much-safety-can-the-two-operands-have). First try to remove that hypothesis. Then check whether the normal representation can avoid inserting redexes at positions inspected literally, including in dependent returns and under any number of local binders. Test both the [two-branch question](2026-12-14-head-provenance.md) and the strength of the representation for the [original transport test](../research/claims/C089.md). Compare [the identity graph](2026-12-15-identity-self-loop.md), [C104](../research/claims/C104.md) and [C116](../research/claims/C116.md). Pivot within eight unsuccessful tests.

## First test. An exact supply inside a normal projection

Work in any specification with e:e and (s,e,e), (e,s,e) for every s. Write H = ΠA:e.A → A and i = λA:e.λx:A.x. Both terms are closed and normal, H:e and i:H in R. All the parameters added to the *older* telescope Z by the [cast in C088](../research/claims/C088.md#2-a-change-of-type-in-normal-syntax) have declarations of sort e. The younger local suffix need have no such property.

Start the older telescope with p:H, supplied by i. Suppose we have

    Z = p:H, z₁:D₁, …, zₙ:Dₙ
    q = i, q₁, …, qₙ .

Assume the telescope normal, each Dⱼ of R sort e in its prefix. Each qⱼ is closed normal with a closed R assignment convertible to Dⱼ specialized by its predecessors. We do **not** assume an R sorting of the specialization of an arbitrary open type.

Make a new telescope W with p:H still first and one variable wⱼ for each zⱼ. Construct a substitution ρ from Z into W in order:

    ρp = p
    Lⱼ = Dⱼ[ρ]        using just the preceding images
    wⱼ:Lⱼ
    ρzⱼ = p Lⱼ wⱼ .

All these judgments are exact in R. Indeed the earlier images have the precise required assignments, so Lⱼ:e by exact substitution. Application gives p Lⱼ wⱼ : Lⱼ. All terms in this substitution are normal neutral terms. Substitution of them into any normal term leaves it normal, by induction on normal and neutral syntax.

Now supply W with the **same list q**. Simultaneously in declaration order the following hold.

1. Lⱼ(q) has closed R sort e, and Lⱼ(q) ↠ Dⱼ(q).
2. The composite image (ρzⱼ)(q) has closed R assignment **Lⱼ(q) itself**, and reduces to qⱼ.

For p use i:H. For part 1 substitute the already exact composite images into the original Dⱼ:e. For the reduction use their reductions to the corresponding earlier q's, simultaneously. In part 2 the image is i Lⱼ(q) qⱼ. The first application gives Lⱼ(q) → Lⱼ(q) exactly. Join its domain to the actual assignment of qⱼ using the assumed comparison and part 1. Keep the codomain unchanged. This proves the exact assignment and the two head steps give qⱼ. No reduction-only subject reduction was used. In particular the unmodified q's are admissible for W at convertible assignments.

**Consequence.** For every normal Z ⊢R X:e there is a closed normal product

    C = ΠW.X[ρ]

of R sort e. We have a closed normal projection

    r = λF:C.F q

with R assignment C → (X[ρ])(q). That assignment has R sort e, and (X[ρ])(q) ↠ X(q).

Indeed normality and generic formation follow by the neutral substitution. The return (X[ρ])(q) is R-sorted by exact substitution with the composite images. In the context F:C give F q the **same** return by joining domains at each supplied argument separately. We do not sort the intermediate products. The resulting introduction is now legal. In particular the proof has no sorted-reduct premise for X(q). The sorted expression we obtained is an **ancestor** of X(q), which does not give the premise of the original C089 test.

## Second test. Use this projection at the change of type

Recall the generic data before a cast, in Z followed by a normal ordinary local suffix Δ′ with R-sorted declarations. We have

    m′:X′        X′:s         Y′:t         X′(q) ≡ Y′(q)

with R typings in the source and normal subjects and assignments. As in C088 set

    X = ΠΔ′.Π_:e.X′        Y = ΠΔ′.Π_:e.Y′ .

Both have R sort e in Z by the mixed rules. Apply the first test to X. Add just one declaration c:C → Y at the end of Z and supply it by r. This has the required comparison since (X[ρ])(q) ↠ X(q) ≡ Y(q). The new declaration is normal of sort e. The closed normal actual uses **all preceding actuals in order**, starting with i.

In the extended generic context use

    c (λW.λΔ′[ρ].λ_:e.m′[ρ]) Δ′ e .

The binders inside parentheses are fresh copies, and Δ′ after the parentheses stands for the original local variables in order. The parenthesized term is closed, normal and has type C by exact substitution and introduction. After the first application the type is Y, so using the local variables and e gives exactly Y′. The term is neutral normal. After specialization, head steps give (m′[ρ])(q) in the original local variables. Compatible reductions take it to m′(q) by the first test. There is no assertion that those last reductions are head steps.

This replaces the conditional closed projection of C088 by a different closed projection. It would be unjustified simply to take the old C and deduce a sorting of X(q) from the first test. The difference lies in the **new normal product given to F before any supply**. In contrast to an insertion at one chosen argument, all the dependent earlier declarations of its copied telescope are changed at once. The younger suffix is copied at the transported declarations, without any length restriction.

## Third test. An unconditional representation

Consequently the representation in [C088 §3](../research/claims/C088.md#3-normal-representatives-of-ordinary-judgments) needs **no assumption on closed specialization** if one uses this new family of projections. More precisely work with any ordinary derivation Δ ⊢D m:T in the specification of the first test. Given an earlier telescope as in that test and a normal R-valid local suffix Δ′ with Δ′(q) reducing pointwise to Δ, one can extend the earlier telescope and obtain normal m′ and T′ with

    Z,Δ′ ⊢R m′:T′       m′(q) ↠ m        T′(q) ↠ T .

The new Z and q include the extension. T′ is R-sorted unless the original type is a literal sort without an axiom. At a literal sort T one has T′ = T. The older telescope starts with p:H supplied by i. Every later actual in the constructed part is the projection on **all its predecessors**, with the closed domain C of the first test.

Use the enriched ordinary induction of C088 with both formation inputs explicit at each application and introduction. Each new parameter can be inserted just before the local suffix by weakening. At variables and weakening use the given telescope comparison. At product and abstraction assemble the represented fields under their represented declarations, using the second test at the body before introduction. At application take the independently represented domain and codomain and use the second test at the function and argument to make both neutral at exactly the indicated product and domain. Their application is normal, with normal assigned codomain by substitution of the neutral argument. Its specialized reduction follows by compatibility under substitution. The codomain sorting transports by exact substitution. At conversion represent the new sorting separately and use the same change of type, since the assignments compare after supplying q. At literal assignments convert at the end to that very sort using the second test whenever needed. An unsorted literal cannot convert to a sorted type, by ordinary subject reduction to that literal and generation, so needs no cast. Axioms already give exact literals. These are the same inductions and the empty starting telescope is replaced by the single declaration p:H, even if unused.

Starting from scratch for a closed judgment, the generic derivations can be required **exact and normal throughout**, in the sense of the [normal derivation lemma](2026-12-15-identity-self-loop.md#exact-normal-derivations). Indeed the older and local declaration sortings are then constructed by the same exact rules. The neutral substitutions ρ in the new step transport those derivations by the ordinary exact substitution induction. All subjects and assignments in the substituted proof stay normal, since the images are neutral normal and the binder cases use their weakenings. The previous projection proof after specialization is **not** claimed to have this property.

### A check against the previous conditional claims

In ★ the [fourth test on fixed arguments](2026-12-15-first-bad-subterm.md#fourth-test-how-much-safety-can-the-two-operands-have) now holds unconditionally. If some ordinary term has the infinite head tree P, take a closed such term W in ★ by erasure and ordinary substitution using the closed inhabitant, or by the [closed R input theorem](2026-12-15-sorting-the-actual-head-run.md#seventh-test-a-closed-loss-at-one-actual-identity). Apply the representation at W:★, obtaining E:★ normal in Z. Write B = λZ.E and L = ΠZ.★. Take either

    f = λv:H.v L B q            d = i
    f = λv:H → H.v i L B q      d = λx:H.x .

Here e is ★. Both f and d are closed normal, with R typings at the indicated arrow to ★ and its domain respectively. The variable call before q has exactly the product L. Each application joins domains only. The result is ★. Therefore f d has R sort ★ and

    f d ⇝ B q ⇝ E(q) ↠ W .

Both fixed call tests thus have a reduct with P. Conversely such a reduct is an ordinary example by ordinary subject reduction. This removes the closed specialization hypothesis without claiming it for the older projection itself. It does **not** yet put P at the observed first product of f d.

Starting from scratch, or with upper previous actuals, the general construction also applies to the identity graph. The initial i is upper by its exact normal proof. A projection r at the new C has the same [upper argument proof](2026-12-15-identity-self-loop.md#a-closed-test-with-three-arguments) as a variable-head lambda supplied the previous upper list. The q's are upper at their new requested types in W by induction and ordinary conversion, then at the assigned domains of Z as needed. At the empty list use normality and the R proof. After the first lower argument use the upper list q. This gives upper membership at a product ending in (X[ρ])(q), convertible to Y(q). If C has the form ΠW.X[ρ], one must use W here, **not** the original Z with unchanged declaration types. This calculation is compatible with the earlier existence argument. It gives no lower membership of the projections.

For the global issue, represent any closed ordinary product of sort e without an R-typable reduct. In the mixed tables such a product exists on failure by [C109 and context closure](2026-12-15-identity-self-loop.md#fourth-test-a-permanent-loss-with-finitely-described-upper-witnesses). The instance E(q) of the normal expression then has a reduct with no R-typable reduct. This is not a proof that E(q) itself has no R-sorted reduct. The latter assertion is the one relevant to the first test of C089.

## Fourth test. A function that computes to an identity

The previous change of type places the **whole term** inside a copied abstraction. Even reaching its body at the head may require unpacking all the earlier values. Keep the payload outside instead. In this and the remaining tests use ★, writing e = ★. Forming a function directly between two types of arbitrary sorts in the second test's table would require more rules.

In Z,Δ′ take normal X,Y,U with exact normal sortings at ★, with X(q) ≡ Y(q) ≡ U(q). They may depend on all the local variables. Apply the neutral substitution from the first test to the **whole** telescope Z,Δ′. Write its new telescope W,Λ, with W corresponding to Z, and ρ for the entire substitution, p still fixed and every other name wrapped. Form

    C = ΠW.ΠΛ.Π_:★.(U[ρ] → U[ρ])
    F = λW.λΛ.λ_:★.I(U[ρ])                 I(D) = λv:D.v .

Both are closed normal with exact normal proofs of C:★, F:C. Add one parameter

    c : C → ΠΔ′.Π_:★.(X → Y)             actual r = λf:C.f q .

The actual is closed and normal. We shall obtain both its required R typing and the following **neutral operator** of exact normal type X → Y in the new generic context:

    J = c F Δ′ ★ .

Here and below applying to Δ′ means applying to the local variables, with no change to their generic declarations. The same applies to q, which omits the new parameter. The change of type at m:X will be J m, with no insertion **inside** m.

### Prefix calculation

In any R-valid target, supply the combined new telescope in order. Require the first parameter p:H to receive a term with exact assignment H, normally i. Every other image need have only an R assignment convertible to its specialized new declaration. Then the composite images through ρ have exact assignments at the original specialized declarations, by the first test. Here for composite exactness we only use p's exact typing. The exact assignment for a composite image uses the original declaration at the **composite** earlier images, with wrappers still in place. The head reduction back to the unwrapped images uses p = i. The calculation can stop after any prefix, then continue with the remaining variables at lookup in successive extensions. Indeed each next declaration Lⱼ has R sort ★ by exact substitution of the preceding composite images into the original sorting. This justifies extension, including when the prefix is empty. For the empty prefix use H:★. At the end U[ρ] at these images has R sort ★ by exact substitution as well.

Consequently **any initial segment** of the specialized binders of F can be contracted at the head while retaining the literal remaining telescope type at the supplied images. Rebuild the remaining introductions. Use the same calculation continuing with the remaining variables to justify their domains and the identity annotation, then sort the dummy and the final arrow and form the introductions outwards. When the dummy is supplied the identity itself has the displayed type. This is a proof about this particular F, not a subject reduction principle in R.

Apply the calculation first to W with images q. The remaining product has R sort ★, so form r at C → (ΠΛ.Π_:★.(U[ρ] → U[ρ]))(q), using the exact return of f q. This is convertible to the required declaration of c after supply. Indeed on specializing p to i the wrappers in Λ and U[ρ] can be erased under their binders, resulting in the old local declarations and U(q). Thus r has the required R assignment. The generic proof of J:X → Y is now immediate and uses no conversion.

### Exact behavior in the target

Use any R-valid realization of the local scope by the same variables at declarations convertible to Δ′(q). More generally use any images having R assignments convertible to their specialized original declarations. Supply q, then these images to W,Λ. Each meets the new declaration up to conversion by erasing earlier wrappers. Put V equal to U[ρ] after this full supply.

The specialized J and **every intermediate term in its indicated head sequence** have R assignment V → V, with V R-sorted. At r F first use the proved assignment of r, then join domains in the remaining applications. After the first head contraction reach F q applied to the local images and ★. Use the prefix calculation at every subsequent contraction and apply the remaining inputs by domain joins. The sequence ends at I(V). The head sequence itself works with raw images and never needs a step in one of them. It has exactly one projection step, one per parameter of W, one per parameter of Λ and one for the dummy. Application to a payload needs one more step to give the **original payload**. Nothing in the payload is copied or edited.

In particular at U = Y this makes the *target* type available as an actual assigned type up to the displayed wrappers. At U = X it keeps a version of the *source* type. Neither endpoint need be chosen for the ordinary comparison alone. The ordering matters when looking for an R sorting of a dependent return.

## Fifth test. Move the change of type to the function alone

We now specify a **single normal representation** of any ordinary term in ★, simultaneously giving a typing at the generic normal term and at its raw specialization. The important restriction on reductions is that every inserted operation on the subject will be one of the unary operators above. The operator can be reduced separately while leaving its argument intact.

Use Z,Δ′ as before, with exact normal declaration proofs, p:H first and q as constructed in the first two tests. Allow the comparison Δ′(q) ≡ Δ pointwise rather than requiring reduction. Use ordinary context change. The third test is available for auxiliary sorts at this comparison with the conclusion weakened to **conversion** at the assigned type and reduction still at the subject. Indeed lookup needs only that comparison. At the other steps of the enriched induction all the casts needed only conversion after supply, so the subject reductions, normality and exact literal sorts are unchanged. Alternatively start that induction with the ordinary context Δ′(q), changing the original ordinary derivation into it first.

For an ordinary t:T construct a normal representative t′:T′ with an exact normal proof, extending Z by the indicated projections as needed. Require T′(q) ≡ T. Optional **sorting mode** at T = ★ requires T′ literally ★. The specialized subject t′(q) will agree with t up to inserted unary operators only. Call each inserted operator a mark and include its whole application to a payload when erasing it. The payload is part of the old syntax recursively, the internal code of the operator is not.

* Variables, sorts and products use their written constructors, going to sorting mode at product fields. At a lambda represent the domain in sorting mode and take the ordinary mode of the body in the new local context. Its assigned type need not be the generic version of a prescribed codomain. Use that actual normal assignment in the introduction. Its sorting is kept by induction. All these normal proofs have normal assignment sortings, including ★:★.
* At an application f a choose its original ordinary product Πx:A.B by generation. Represent f and a in ordinary mode at normal assignments S and D. In particular D(q) ≡ A, even if the original argument was a lambda and required a conversion. Use the auxiliary third-test representation of B:★ under the additional local declaration x:D. Write R₀ for the resulting normal type, so R₀(q) ↠ B in this scope. Take

      H₁ = Πx:D. R₀[p D x/x] .

  This is a normal product with a normal sorting because p D x is neutral of exact type D. It specializes to a type convertible to the original product. Use the fourth test at X = S, Y = U = H₁. Represent the application by

      (J f′) a′ : R₀[p D a′/x] .

  The head J is neutral. The return is normal even when a′ is a lambda, since the substitution uses the neutral term p D a′. Its sorting follows by exact substitution. Its specialization compares with B[a/x] by reducing p and the inserted subject marks. There is **no change of type on the argument**.
* For sorting mode when the ordinary construction gives T′ other than the literal ★, put one further operator at the root at X = T′, Y = U = ★. This yields the required literal result with a normal proof. No ordinary mode is forced to use this rule at its root. Ordinary assignment conversions alone leave the representation unchanged.

All auxiliary choices are made in the current telescope, weakening earlier results through a new insertion just before Δ′. The construction recurses on the original subject using the established auxiliary theorem on ordinary sortings. It does not recursively apply this new statement to assigned types. The weakening argument gives the same old specialized programs, as their parameters were fixed when constructed.

## Sixth test. Type every stage of the inserted programs

**Theorem in ★.** Use any map of the ordinary local context into an R-valid target, giving each variable a pair at its specialized declaration. In t′(q) apply this map. At **each marked operator independently** choose any stage of its head calculation to the identity, including the start or end. Do not perform the final identity application to its payload. Then the term has a pair at the specialized ordinary assignment. At a subject ordinarily sorted at ★ this gives that literal R sort. The same choices can be made in the open scope first and then mapped.

In fact the outer mark inserted by sorting mode, if any, may be removed completely. A mark on the function of an application may also be omitted when the ordinary return at that application is convertible to ★. These allowances concern the indicated subject occurrences only. Only subject marks vary. Internal copies of code in the other operators stay fixed.

**Proof.** Every operator type computation in the fourth test may be used in the mapped context, since the comparisons of local declarations hold up to ordinary conversion. The unaltered normal generic declarations and the payload-independent programs of other operators are retained for those comparisons. Use induction on the subject.

A variable uses its pair. A sort has the literal result. A product or lambda first uses the R sorting of its actual domain, including any changes made in processing marks there. Extend the map by lookup at that very domain, a pair. It is convertible to the specialized ordinary declaration by erasing all marks, using the operator equations. Recurse in the second field. At product use the literal result. At introduction take the sorted R assignment of the body furnished by induction. At a root sorting mark the operator has exact type ★ → ★ at any indicated stage. The payload already has assignment convertible to ★. One may also omit that operator entirely.

At (J f′) a′ let V be H₁ transported by the composite images through ρ as in the fourth test. Every stage of J has R assignment V → V. The actual f′ has an R assignment convertible to V. Join only domains to give J f′ exactly V. Its domain is the transport D₁ of D. Its codomain is the transport of R₀ with the additional parameter x sent to

    i D₁ x .

On applying to the actual a′ the result therefore uses i D₁ a′ in place of x. This has exact R type D₁ by joining just the domain at the last argument. Indeed D₁ is R-sorted by the exact composite substitution and the argument's assignment converts to it. Substitute that image together with the earlier exact images in the original normal sorting of R₀. This gives the **R sorting of the actual emitted codomain**. It converts to the original return by erasure of the wrappers and the changes in a′. Thus both parts of the pair hold. When the original return converts to ★, one can instead expose an arbitrary first product from the assignment of f′, join domains with the actual argument and reduce the result to ★ by ordinary comparison. This proves the optional omission.

The theorem includes the raw normal instance before taking any of the administrative steps. Its R proof is usually **not** exact substitution from the generic proof. The key was to arrange an actual sorted assignment for each operator on the function side of the application, including a protected occurrence of the formal parameter in the return. The proof does not give such an assignment for an arbitrary unmarked application.

### A consequence for the original subject

At the last stages, omit the sorting marks. The subject in the original syntax has one insert

    f a    becomes    (I(V) f′) a′

at each application, with no other changes except those made recursively. In particular no term was replaced by a neutral argument just to keep an assigned type normal. Every V is a literal product. Each remaining insert reduces by a single identity contraction. The entire unmarked term is reached in **one parallel step**, using the parallel rules on the old function and argument subterms as well. Thus in ★ failure of historical EP is equivalent to loss of every R typing of some subject after deleting these inserts from a paired term, even when just the insertions built above are used. To see this, if EP fails then some ordinary judgment in an R-valid context lacks an R assignment in its ordinary conversion class. Otherwise obtain R validity from ordinary validity one declaration at a time, then join assignments and apply the result also at the ordinary sortings, as in the [problem statement](../research/problem.md). By uniqueness any R typing in ★ would be in the required class. Apply the construction with the identity map. Conversely the unmarked term is ordinarily typed, so its lack of any R typing refutes EP.

This last observation by itself does not decide the question. It is the simultaneous access to the normal representation, its actual R proof **before** running the operators and the fixed locations of the inserts that we use next.

### Two optional strengthenings

Independent review suggested the following, which are not needed to keep application arguments unchanged in the next tests.

* Allowing one extra mark on each variable, take J x in place of x using its normal declaration for X = Y = U. Then even an image having merely an R assignment convertible to the declaration gives a pair by joining the domain of J, whose own calculation needs no pairs on the local images. This removes the pair hypothesis on the initial map. The additional marks remain normal neutral uses in the generic syntax.
* To obtain the **actual prescribed R assignment**, use the auxiliary representation of the ordinary sorting of T to obtain a normal Y with Y(q) ↠ T. At the root add the operator with X = T′ and Y = U this chosen Y. Its application at any retained stage has exact R assignment V given by the fourth test. Erasing the wrappers gives V ↠ Y(q) ↠ T, with the given local images throughout. V is R-sorted. Reduce the assignment to the prescribed T. The same operator need not be removable. Do not confuse it with an optional sorting mark.

Both statements concern the modified subject. Expansion postponement asks for the **unchanged** subject.

## Seventh test. Follow arbitrary reductions with the same marks

Take the specialization of the fifth test after computing every operator to its identity, omitting the outer sorting marks. Use the old variables for the local names. We can also omit any chosen function marks for applications with ordinary return convertible to ★. We get a representation of each ordinary typing in ★ by putting at most one I(V) on the **function** of each application. For every compatible beta reduction of the old subject one can reduce this new subject to a representation of the reduct, with pairs throughout at the corresponding endpoints. More precisely, all the surviving function marks are residuals of the original ones. A contraction can copy them, erase them or substitute into their annotations. No new choice of a product for a mark is required, even when operating under binders.

Here is a direct invariant. Call the syntax with inserts the decorated term and the result of deleting them the plain term. Work in an ordinary plain context, allowing all its names to be mapped. The following data suffice:

* The plain term has the indicated ordinary typing. All its occurrences are considered at their ordinary types, up to conversion.
* Each application is either unmarked with ordinary result convertible to ★, or has the form (I(V) f) a on its decorated children. Here V is a literal product convertible to the ordinary function assignment. For **every** map by pairs into an R-valid context, the mapped V has an R-sorted domain. Its codomain has R sort ★ after any further pair for the parameter, also allowing weakening by any R-valid extension.
* These conditions are hereditary on the children of the **plain** syntax, including both children at either binder. Thus one checks the product condition at a mark under all its enclosing plain declarations. The internal syntax of a mark's V is not itself traversed.

The fifth test supplies such data. In the stored V use precisely the transported H₁, computed with the earlier composite images and the local names as images. It compares with the plain assignment by erasure on the terms and declarations. For every map by pairs the fourth test sorts its domain. The i D₁ x calculation in the sixth test applies to **any** further image at its domain, giving the required second assertion. Operators prescribed earlier in the construction are expressions with these same names, so substituting the map into V gives the product of that calculation.

Conversely the invariant gives a pair for the decorated term under every such map. The sixth test's proof applies literally at a marked application, using formation from the two stated properties, lookup of the fresh parameter being itself a pair. At unmarked applications use the sort. For binders the new actual domain is the mapped decorated domain. It has the required R sorting by induction, and converts to the plain mapped declaration. This justifies the lifted map. The induction does not use R validity of the *plain* context.

**Substitution and context change.** The invariant is preserved under ordinary substitution of plain terms with these data, substituting the decorated terms in the decoration, including in every V. At each old mark compose a later map with those decorated terms. They have pairs by the preceding paragraph at assignments convertible to the required specialized declarations. A lifted variable receives its later pair at the same declaration up to conversion. The new product conditions follow by composition and ordinary comparison. At an inserted mark within an image use the image data with the extra variables ignored. No check at an old mark is required inside a stored V. Ordinary context change to convertible declarations preserves the invariant as well. Indeed the comparisons stay the same up to conversion and the maps by pairs are the same in either context, by induction on the list of declarations. The same argument covers weakening.

**One step.** A beta contraction in the plain term has the corresponding decorated redex, possibly with an identity on its function. Remove that identity if present and contract the redex. This gives the decorated substitution just proved. A step in a child retains the enclosing marks, since the relevant ordinary assignments still convert by subject reduction, generation and uniqueness. At a step in a domain transport the other field's data by context change. This proves the simulation by induction on the position, and iteration gives the assertion. The intermediate term immediately after removing a mark on a redex need not be assigned a pair by the argument. The result concerns endpoints of simulated steps.

In particular a decorated **head** computation gives an actual decorated first product with an R sorting whenever the plain input is ordinarily sorted and ready, in an R-valid unchanged context. Its two fields have the same invariant in their open scopes. This is stronger than just R typing the input. It is weaker than R sorting the first product without the inserts.

## Eighth test. A closed head computation with two extra identities

There is an exact test **with changed displays**. It is helpful to separate the source restriction, which is finite, from the observation, which is not. Work in ★. Permit only the following syntax in the initial closed term, with arbitrary finite raw annotations V on inserted identities.

* Variables, ★, lambdas and products use the grammar recursively in their fields.
* A product may have body k d with k its own bound variable and d in the grammar. This one application needs no insert.
* Every other application has form (I(V) f) a, with f and a in the grammar.

The product exception can be used instead of the ordinary inserted application. Erase in this grammar by keeping the exception and changing (I(V) f) a to the application of the two erasures. Ignore V entirely. All the clauses are visible from the syntax. In particular I(V) f **on its own** is not the last grammar clause, since its function is a lambda, not an application. No certificate over all future substitutions is required to identify the grammar.

For the observation use ordinary weak-head evaluation to a first product. Require exactly the following codomain with arbitrary A, B at the indicated inserts.

    Πk:Z.k (λh:X.(I(A) h) a)
    Πk:Z.k (λh:X.(I(B) ((I(A) I(Y)) h)) a) .

Continue at X in the first case and at **both X and Y** in the second. Do not continue at A or B. These are literal tests on the raw syntax without further evaluation. The last argument and all scopes have their former freedom. Require success at every finite depth.

**Equivalence.** An ordinary input with P in some specification exists if and only if a closed R-sorted term in this grammar passes this observation in ★. In the forward direction the latter term can be a reduct of either fixed call on closed normal operands of the third test. Every first product observed at every finite address can be required to be R-sorted in its actual scope. There is no claim of an input passing either test.

### From the original question to the grammar

Take a closed ordinary input with P in ★ as in the third test. Use the normal representation of the fifth test, with the generic root in sorting mode. The two fixed calls reach its specialization at the head. Now compute the operators up to the identities, dropping sorting marks and dropping the function insert just at the indicated product exception. These are compatible reductions, not all head reductions. Such an application returns a sort in ordinary typing since it is the entire body of a product. The sixth test gives an R sorting at the result, which has the required grammar. Its erasure is the original input exactly.

Follow the original head steps using the seventh test. A displayed product body k d in the plain term necessarily retains the special exception in the decorated one. Indeed the application of this k survived from within its product, by freshness. Substitution into the product from an outer redex cannot create a new application with that k as head and the entire k d as body. If the inner product itself was supplied as an argument, take its original product occurrence instead. No internal step in that body took place during head computation.

At a direct body h a the inserted function is I(A) h. At the other body the two applications have their two inserts as displayed. An original literal identity remains an identity, including when supplied for a variable, since the body is the variable itself. This proves the correspondence. The selected annotations have the same grammar and erase to the original children. When moving to an annotation, the retained binders can be added to the context at their **decorated** declarations. They are R-valid in order by the hereditary data and the pair property. More explicitly the domains along the way are subject subterms with ordinary sort ★, including the receiver annotation on the way to the second identity. At each extension give the new variable its lookup pair. The data remain relative to the original, convertible declarations. Thus the seventh test supplies the promised R sort at every visited first product. Induction on finite observations proves this direction.

### From the grammar back to the original question

Any term in the grammar reduces to its erasure. For head computation with an external stack, each inserted application pushes its operand and removes an identity before evaluating its function. The product exception is never operated as a head redex of this computation. Entering the body of a lambda on the stack uses substitution of two terms of the grammar. Substitution preserves the grammar and commutes with erasure by induction, including at a product exception with the binder kept fresh. A head computation to a product therefore gives the corresponding head computation of the erasure, with the product and its erasure as results. This argument omits the temporary state where a function insert has just been removed but its application has yet to run.

At each of the two displayed bodies the grammar forces the indicated parse, since the function of each inserted application is a literal identity applied to a payload. The outer k application is the product exception, and I(Y) as payload is a literal identity whose own variable is unaltered. Hence erasure gives precisely the old displays, with the same selected children up to erasure. Iterate to every finite depth. Ordinary subject reduction from the R-sorted input sorts the erasure in ordinary typing. This gives P as required. Without the grammar the apparent extra identities might themselves have been supplied dynamically, and this reverse argument would not follow.

### What the test does and does not settle

Both forms have a single application to the last argument a. For the constructed witness its function obtains the product A or B at the last insert. The reverse grammar alone does not assert this. A proof excluding the original display by the [old trace](2026-12-14-head-provenance.md#reversing-the-narrow-test) follows the receiver or the supplied identity annotation. It cannot now jump from the R sorting of one of these inserted products to an R sorting of the unmarked return. The decorated product need not suffer a loss on its own. In fact the construction arranges R sortings at **all** the observed products. The unmarked test would force loss after erasure.

In particular this is not P at the first product of the raw fixed normal call. The head prefix of that call reaches the specialized subject. The internal programs still have to be shortened, and the two extra identities remain in the observation. Stopping at the conditional cast of C088 would have hidden both distinctions.

## Outcome

**Historical EP is open. The original two-branch existence question is open.** The sorted projection needed in the previous conditional representation can be produced without assuming the target, by changing all the earlier declarations in the copied telescope. In ★ one can retain R typings under the stated simulations and localize the final difference on applications. This is not closure of R under erasing their inserted identities. The next question is whether the function in each exposed application can itself be assigned the product needed at that call, or a product with a similarly sorted return, after removing inserts on the function side. The [paired-binder control](2026-12-14-head-test-limit.md) still separates the display from the general question. The reversed printed formulation remains refuted.

Informal proof. Independent review checked the new normal projection, the uniform operator typings and the simulation, including parsing the second display and following its child in the extended context. The remarks on weak input images and the optional exact final assignment came from review. The earlier conditional result retains its stated hypothesis for its original choice of copied telescope. No new kernel verification is claimed.
