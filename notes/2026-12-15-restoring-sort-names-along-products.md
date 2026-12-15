# Restoring sort names along product fields

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7723600334) · [Problem](../research/problem.md)

## Plan before investigation

[C015](../research/claims/C015.md) restores an erased R derivation assuming a formation property. [C016](../research/claims/C016.md) precludes its exact assignment conclusion in general. Try restoring only up to the [product paths](2026-12-15-computing-products-with-closed-heads.md#fourth-test-recover-the-prescribed-ordinary-sort-on-a-product-path) now known to recover any prescribed ordinary sort. First check stability under arbitrary assignment reduction and dependent returns. Try a criterion involving only proofs in ★, including the potential for a new sorting request at a lambda. Can ordinary EP in ★ supply such proofs? If this fails, isolate the precise infinite descent and compare the head test, paired binders and original transport problem. Stop within eight unsuccessful tests.

## First test. A projection square

Use ↠ for compatible beta reduction and X ↝ Y for a product path. Such a path stops at X itself, follows weak-head steps to a sort, or follows weak-head steps to the first product and takes paths recursively in its two fields. Only finite paths are used. These reductions compose. They are preserved by simultaneous substitution, variable maps and sort erasure. For substitution pass the same images into both sides, lifting under a binder. Every existing head step is preserved, and so are exposed products and sorts. The new opportunities to compute elsewhere need not be taken.

**Projection.** If X ↝ Y and X ↠ Z, then some W satisfies

    Y ↠ W         and        Z ↝ W .

Induct on the path. Stopping permits W = Z. At a head sort use confluence and head standardization at that sort. At a product let P and Q be the first products of X and Z. Q exists by confluence and head standardization. Since X ↠ Q, [head factorization](../research/claims/C038.md#1-the-descent-test) gives P ↠ Q. Thus the two field inductions apply and their results assemble at Q. No reduction of an argument of a variable head was needed to get from Z to W.

Measure the depth of a path by zero for stopping, one for a sort step and one plus the maximum of the child depths at a product. The projected path can be taken of no greater depth. In particular when X is a product itself the trivial path can also be read as two trivial field paths after exposing X. That change of description need not be made when charging depth.

Write |t| for replacement of all sorts by ★, where ★:★ and (★,★,★). Any given reduction from |t| lifts to a reduction from t with the given erasure, by reproducing the same contractions. This is true also for product paths by the same argument for weak-head steps. No lifting of a **typing** follows from this observation alone.

## Second test. Erased proofs with extra sorting premises

Use the ordinary R presentation on valid contexts with lookup, axiom, application, product, introduction with explicit formation components and assignment reduction, as in [the minimality proof](2026-12-15-bounds-under-substitution.md#statement). In ★ require at introduction of λx:A.b at Πx:A.Y the usual proofs of A:★ and b:Y and, instead of just Y:★, a proof in the extension of

    Z:★       for every Y ↝ Z .

Apply the same requirement recursively to all the premises. Use **well-founded** proof trees, not necessarily finitely branching. Forgetting all additional premises except the trivial path gives an ordinary finite R proof by induction. Call these enlarged proofs here. They do not change the input context when following a path from Y.

**Sufficient criterion.** Assume the original Γ is R-valid and Γ ⊢D m:T. If there is an enlarged proof of |m|:X in |Γ|, there is an original R assignment E ≡ T with X ↝ |E|. Thus availability of such an erased proof for the subject of every ordinary judgment in ★ suffices for universal historical EP.

Induct on the enlarged proof allowing all original data as above. Use generation of the actual ordinary typing throughout. A variable has a declaration convertible to the ordinary assignment and with the specified image. At an axiom or product put back the original rule. At product use the domain induction at its prescribed sort, then extend and do the codomain. An assignment convertible to a sort reduces to that sort, and one whose erasure is already ★ must be that sort.

At an application restore the two premises. The function assignment erases to a product with both fields obtained by paths from the corresponding erased fields. It converts to the required original product. Join just its domain and the argument assignment. The emitted codomain at the original argument has the required path by substitution, and converts to the ordinary result by product injectivity. At an assignment reduction from X to X′ project the path from X onto X′ by the first test. Lift the remaining ordinary reduction from the restored erasure to the actual assignment and reduce that assignment.

At λx:A.b let the original formation use A:p, B:q and rule (p,q,s), with b:B. First restore the domain and under it the body. This yields b:E in R with E ≡ B and Y ↝ |E| for the selected erased introduction codomain Y. In ordinary typing E has a sort by correctness, unless it is a literal sort, when B ↠ E suffices. By [the prescribed-sort theorem](2026-12-15-computing-products-with-closed-heads.md#fourth-test-recover-the-prescribed-ordinary-sort-on-a-product-path) choose E ↝ E′ with E′:q in D. Now Y ↝ |E′|. Use exactly that extra premise at this introduction and apply its induction hypothesis at E′:q. The original R sort q is recovered. Reduce the body assignment to E′ and introduce. This proves the criterion. It is important that |E| need not be the original Y and that the final sorting of E′ is ordinary **before** the extra induction.

For the universal inference first obtain R validity by induction on the original context using the assumed erased proofs at each declaration. Join the restored E with T. Restore the optional expansion sort by another use at the ordinary sorting of T, when T is not a literal sort. This is the [historical direction](../research/problem.md). There is no requirement of exact equality |E| = X.

In [C016](../research/claims/C016.md) put Y = (λw:0.0) 0, take y:Y and restore λx:1.y. The erased introduction can use |Y| exactly. Its only other product-path request is ★. Both requests have enlarged proofs in the erased context, since the only additional introduction used in sorting |Y| has codomain ★. In the original derivation the second rule needs an expression sorted at 1. Reducing Y to 0 supplies that expression. The assignment's erasure changes, as it must.

## Third test. Even a depth-one demand at every lambda is too strong

Allow only the trivial path and exposure of the first product, stopping immediately at its fields, in the enlarged proofs. This weaker requirement already fails on the [C018 identity](../research/claims/C018.md) itself. The distinction from C018 is that even the assignment used in an R proof can be changed in advance, and the new requirement asks for no arbitrary reduct under the product.

Use C018 at F = λX:★.Πh:((X → X) → ★).h (λx:X.x). Its unnormalized applications Tᵢ have

    Tᵢ ⇝ Πh:((Tᵢ₊₁ → Tᵢ₊₁) → ★).h (λx:Tᵢ₊₁.x) .

The two head calculations in C018 take steps only at the head, including the last application of F. Start with an R typing of λx:T₀.x, which exists already with assignment T₀ → T₀. Suppose the weakened enlarged proof exists at **any** assignment. More generally consider such a proof at λx:L.x with L a reduct of Tᵢ, weakened into any context. Passing any trailing assignment reductions, the introduction uses a body assignment Y. By lookup inversion L ↠ Y under weakening. Thus Y reaches a first product and that product reduces from the displayed first product of Tᵢ by head factorization. The new mandatory premise types this very product at ★. Its codomain retains the rigid h applied to an identity with annotation a reduct of Tᵢ₊₁. Enter the codomain and the argument proof, ignoring trailing assignment reductions. This yields a strictly smaller enlarged proof of the same kind. This contradicts well-foundedness.

Hence one cannot establish the premise of the second test from ordinary provability, even on terms with direct proofs in R. Failure of this method does not show that EP in ★ fails. In particular the head exposure that broke the induction was unnecessary for the one-sort introduction. The [C081 control](../research/claims/C081.md#negative-control-and-limit) makes a related distinction for plans. We must use more than a uniform allowance for one extra product at every lambda.

## Fourth test. Keep only demands made by the original choices

A different use of product paths avoids the last control. Instead of requiring all exposures at the chosen λ, take a path **when constructing the proof of that λ**, with the sort of its original formation already specified. The issue is then how to type the newly requested endpoint without an induction on larger subjects.

Work in the original specification and ordinary contexts. Here is a finite proof system with two modes. Both include ordinary typing at their stated assignment. In an R-valid context, the **exact** mode will give that assignment in R, and the **loose** mode will give an R assignment convertible to it. An ordinary assigned type has a sort or is a literal sort, as usual. Some variables in the context are designated as fixed. We use only variable names, fixing them also through weakenings. The following are rules for a certificate.

1. Any variable is loose at its declaration. A fixed variable is also exact there. An exact proof gives a loose one. Ordinary conversion is allowed on loose proofs, retaining its ordinary sorting premise. An exact assignment can be reduced, keeping exactness. Any loose proof with an assignment convertible to a literal sort gives exactness at that sort, by reducing to it.
2. An axiom is exact. A product formation is exact when its two premises have loose certificates at the indicated sorts. Its new variable is **not** fixed in the second premise.
3. At f:Πx:A.B and a:A with loose certificates, give f a a loose certificate at B[a/x]. If the function certificate is exact, the result certificate can be exact as well. A loose argument is still enough.
4. Allow an entire consecutive nonempty block λx₁:A₁. … λxₖ:Aₖ.b. For b choose an assignment E = Eₖ₊₁ and require **both** a loose certificate at E without fixing any xᵢ and an exact certificate at E with all xᵢ temporarily fixed. Going from i = k to 1, supply loose certificates for Aᵢ:pᵢ and Eᵢ₊₁:qᵢ with **no new fixed names**, and a rule (pᵢ,qᵢ,sᵢ). Put Fᵢ = Πxᵢ:Aᵢ.Eᵢ₊₁. For i > 1 allow any reduction Fᵢ ↠ Eᵢ before the next outer formation. Give the block F₁ exactly.

All proofs are finite. At rule 4 the certificates can be different but the assignment E is shared. Any ordinary context outside the indicated binders is retained. Certificates and individual ordinary premises transport along a change of declarations to ordinarily sorted convertible declarations for the loose variables. For an exact lookup one needs its original assignment or one reducing from the new declaration. In uses of this transport below we change only nonfixed declarations. At a loose lookup ordinary conversion back to the old declaration is available by ordinary context change.

**Soundness.** Induct in an R-valid context. Formation premises at literal sorts have the exact result. At application with a loose function, expose its product and join its domain to the argument assignment as usual, keeping the exposed codomain. With an exact function one can join only the domain of its exact product and keep B itself. Thus even the dependent return B[a/x] is exact. At a block use the exact proof of b. Extend by the sorted domains and form the products starting from the exact sorting of E. All introductions are justified. This proves the promised two conclusions. In particular the extra loose certificate of b was not needed for this inference.

**Substitution.** Replace nonfixed variables by terms with loose certificates at the substituted declarations, using ordinary typed substitution. Keep the fixed names by weakening or renaming with their exact substituted declarations. The two kinds of proofs transport by induction on the rules. At a block use weakened proofs of the images, and in the exact body premise fix the new binders as well. Old images need not become exact there. A larger fixed set preserves any certificate, by induction. No R-validity of the intermediate contexts is needed for this substitution statement.

## Fifth test. Which head computations keep the certificates?

Given any certificate, use its loose body premise, ignoring the exact copy there, to put [axiom and product labels](2026-12-15-computing-products-with-closed-heads.md#second-test-record-the-two-choices-at-a-product) on the ordinary typing. Axioms and formations supply their actual labels. Variable and conversion rules leave them unchanged. Products and applications simply retain the labels from their subproofs. At a block take the labels from the domain proofs and the loose body. These are labels on the **subject**, so the separate assignment sortings are not inserted into the term. If an exact certificate has been used as a loose one, use these same conventions on it.

**Exposure.** If the subject of a certificate reaches a first product or a sort by weak-head steps, that endpoint has a loose certificate at the original assignment with exactly the labels transported by those steps.

Indeed, a product or sort at the outset is immediate. Otherwise the left spine of the application has a literal lambda as head. Strip final rules on assignments and mode changes by generation. Read the argument certificates along this spine and the block introduction at its head, of some length k ≥ 1. There are at least k arguments, since otherwise a lambda would be left at the head. Convert each of the first k argument certificates in order to its specialized written annotation. These annotations are ordinarily sorted by substitution. The conversions hold by product injectivity from the ordinary typing of the applied prefix and the head certificate. In particular F₁ converts to the full product of the written domains ending in E, even with all the intermediate reductions allowed in rule 4. More explicitly the product used for the first application converts to the literal introduction product. Their codomains agree up to conversion after supplying that argument. At the next application repeat using the remaining specialized suffix product. At every step all stripped assignment changes preserve conversion.

Substitute the converted arguments into the **loose** body certificate together. This is legal since the block parameters were not fixed there. Its assignment is the instantiated E. Restore any trailing applications by loose conversion to their former products. The original final assignment can likewise be restored by loose conversion when sorted and by the literal-sort rule otherwise. This produces a loose certificate after k head steps. Conversions did not change labels, and the substitution proof copies the labels on the actual arguments exactly where head contraction does. Induction on the length remaining proves exposure. We never tried to type every partially instantiated block using the same certificate.

**Recovery.** Suppose X:p has a loose certificate, Y:q has an ordinary typing and X ≡ Y. Then X ↝ Z for some Z having a loose certificate at q. This assertion uses an existential path, not all paths out of X.

Repeat [the comparison proof](2026-12-15-computing-products-with-closed-heads.md#fourth-test-recover-the-prescribed-ordinary-sort-on-a-product-path) using on the left the decoration just specified. When the two sorts agree retain the given certificate. At a sort leaf use the second axiom. In the product clause use exposure to obtain a certificate at the first product of X with the transported labels. Stripping the final assignment and mode rules leaves formation certificates with the required **first** pair of input sorts, since this formation has the very same label. Use the smaller comparison trees on those two certificates. After the domain has changed, transport the new codomain certificate along the ordinary context change, which affects only the nonfixed product binder. Form at the second rule. This proves recovery by the same finite induction. If X is a literal sort convertible to an ordinarily sorted Y, ordinary subject reduction to X gives its required axiom directly.

In particular recovery can supply the desired codomain formation of a block as soon as an appropriate exact result of its body has a sorting certificate at **some** sort. The exposed products used by that calculation can contain further blocks. Their certificates were supplied by the substitution proof, without a recursive call on a new arbitrary ordinary derivation.

## Sixth test. A condition on the head alone

Here is a sufficient syntax check in any specification. Use maximal consecutive blocks of lambdas, continuing through an immediate lambda body. For **each** such block, take the expression remaining after its last binder. Remove trailing arguments to inspect just its leftmost head. Require one of the following.

* The head is a sort, product or literal lambda.
* It is a variable bound in this same block.

Test also the blocks nested in annotations, products and arguments. Free names of the whole term are for now ordinary nonfixed variables. No constraint is imposed on the other occurrences of variables in the block, even those in annotations, or on the arguments of its head. For example, unlike the [earlier block criterion](2026-12-15-computing-products-with-closed-heads.md#fifth-test-nested-blocks-open-declarations-and-assigned-types), a nested block may use an outer binder in its own domain. The unbounded local context need only be R-valid.

**Theorem.** In any ordinary context, if m passes the check and has ordinary type T then it has a loose certificate at T with no fixed variables. In an R-valid context m therefore has an R assignment convertible to T. At a top-level lambda, an exact certificate at some sorted convertible product can be used before converting to T.

We prove the statements together by induction on the checked syntax, using ordinary generation through conversions. A variable, axiom, product or application uses just the listed rules after induction. A product uses the original input sorts, an application the product from generation. Use loose conversion for any assigned type change, or the literal-sort rule at an unsorted literal target.

Consider a consecutive block with body b. Invert all its introductions. At the innermost level obtain the ordinary body assignment B and formation input q at B. At more outward levels an ordinary assignment to a suffix need only **convert** to the literal product introduced at that suffix. We handle this point separately below. The written domains Aᵢ have their loose certificates at the ordinary formation inputs pᵢ by induction. We can work under all these domains. Unless explicitly stated, certificates here have no fixed names.

Write b as h a₁ … aₗ. If h is a product or sort there can be no arguments. Take its ordinary formation or axiom, obtainable exactly by induction on any fields. The resulting literal sort converts to B and so has the required sorting by ordinary subject reduction of B to it. If h is a variable it is one of the block parameters. Its declaration supplies an exact lookup with the parameters fixed, a loose lookup with none fixed, and a certified sorting of the assignment with none fixed, by weakening the corresponding domain certificate. If h is a literal lambda, it heads a nonempty application since the outer block was maximal. Apply the stronger induction to that smaller block. We have an exact head certificate and a sorting certificate for its literal assigned product, even with none fixed. In all cases the chosen head assignment converts to the one in the generation of b.

Carry the following information after each argument.

* The prefix has a loose certificate at U without fixed names, and an exact one at U with just the enclosing block parameters fixed.
* U converts to the ordinary assignment at this prefix. Its sorting at some sort has a certificate with no fixed variables.

For the literal sort case use the sorting at q above. To consume an argument expose the first product of U. It exists by comparison with the ordinary product at this application. The fifth test on the sorting certificate supplies a product formation with certified fields. Reduce the exact prefix assignment to that product. In the loose proof convert to it. By induction the argument has a loose certificate at the ordinary domain, hence also at the exposed domain by product injectivity and ordinary conversion. Apply rule 3 in each mode. The new assignment is the exposed codomain with that actual argument, and converts to the ordinary return. Its sorting certificate is obtained by substituting the **loose** argument into the certified codomain sorting with no fixed names. This maintains both invariants at arbitrary length.

At the end U ≡ B. The fifth test gives U ↝ E with a sorting certificate at q without fixed names. Reduce the exact body assignment to E and convert the loose one to E. Thus the last introduction is ready with its original rule. We must still check every intervening conversion between introductions.

Proceed from the last binder outward. At i we have the certified formation of Fᵢ using its original rule, with no new names fixed. Its two fields convert to the two fields of the product originally introduced there. If i > 1, the original proof may have converted that product to a different assignment Bᵢ to use as the next outer codomain, sorted at some prescribed qᵢ₋₁. Apply recovery at Fᵢ ≡ Bᵢ. This gives Fᵢ ↝ Eᵢ and the required sorting certificate at qᵢ₋₁. Use **that reduction** before the next outer formation. This is why rule 4 allows a reduction after each introduction. A literal product of the written domains need not itself have the requested sort. At the last step F₁ has its certified sorting and the whole block has exact certificate at F₁. Convert the loose result to T. This completes the induction.

## Seventh test. Protect the result alone

### Extra exact assignments

One may add this rule suggested in review. Given a loose typing at a product spine and loose arguments at the successive instantiated domains, write

    f : Πx₁:A₁. … Πxₙ:Aₙ.B .

If B is beta normal and its only free names are fixed names and the xᵢ, give f a₁ … aₙ the **exact** assignment B[a₁,…,aₙ]. Include n = 0. This does not require normal domains. It does not require the specialized return to be normal either.

First expose n products in the convertible R assignment for f **before** instantiating the fields, reducing under the earlier products. Confluence with the displayed product gives such an exposure. Since B is normal, the final field can be reduced to B itself. At each argument join the actual domain and the argument assignment, reducing just that domain on the function side. The instantiated return is exactly as stated. Under the substitutions of the fourth test B changes only by renaming. The loose proof obtained by repeated application gives the same labels and all the inversion information needed in the fifth test.

In particular in the sixth test allow a block to finish on a nonlocal variable head when its whole application has an exact certificate by this rule and an independent certified sorting of the resulting assignment at the prescribed sort or at another sort. The exact proof can use the temporary fixed block parameters. The loose application proof and sorting need no such designation. In ★ with u:ΠX:★.X → X and g:(★ → ★) → ★, the terminal application in g (λz:★.u ★ z) uses the result X while it is still a variable. One may also supply a nonnormal A:★ instead, using inner annotation A, the corresponding g and a certificate of A:★. The exact instantiated result is then A.

### Already available declarations

Designate ambient variables fixed whenever their declaration sortings have loose certificates in their preceding contexts using earlier fixed names. This allows those variables at the terminal head of any block in the sixth test, by the same two lookups and certified declaration sorting. In particular declarations passing the sixth test individually, with previous names treated this way, suffice for all ambient variables. A locally bound name does not become fixed in the loose premise of a surrounding block.

Separately, **without** the extra rule above, fixed names in the substitution assertion can receive arbitrary exact-certified images at the substituted declarations. Lookup is the only new case. This allows a partial exposure of a lambda block with fewer arguments than binders, if each supplied input has an exact certificate at its successive written domain. Substitute into the remaining loose formation and body certificates by the loose version, and into the hidden exact body by the exact version. Use weakening through the remaining binders. Both body proofs still end at the same instantiated E. Introduce the remaining block at the corresponding Fᵢ after substitution and recover the ordinary convertible assignment in loose mode. With the new rule this reasoning works when names used by the normality tests are still only renamed.

### An outer inference without the restriction on body heads

In an R-valid context with certified declaration sortings, seek two items for m:T.

* An R typing m:U with U ≡ T.
* A loose certificate at some sort of U, unless U is a literal sort.

Designate any fixed ambient names once, and keep the same fixed set when entering binders. If T has a prescribed ordinary sort q we can require the second item at q. Use recovery or the literal-sort argument and reduce the R assignment. This supplies an actual R sorting by soundness. We do not require a certificate on the **subject** m.

A certificate for m:T suffices for both items. Induct on certificates, in either mode. Lookup uses the declaration sorting. Sort and product return literal assignments. The block rule returns its exact product with certified formation. Assignment conversions and reductions preserve the comparison. At application, take the pair for the function. Its R assignment converts to a product, so it has a sorting certificate. Expose the first product with that certificate to get certified sortings of the fields. Convert the **loose certificate** for the argument to the exposed domain. The product variable is nonfixed, so substitute in the certified codomain sorting. Join only domains in R to apply with that very return. For the extra spine rule use its loose premises and repeat this calculation.

More generally obtain the two items by generation on an ordinary **subject**, requiring only the following certificates.

* At each written domain of an introduction or product take a loose certificate at the assigned domain sort.
* At each application take a loose certificate for the argument at its ordinary domain. One can drop this condition if the chosen exposed codomain ignores the argument and the argument can independently be given an R type convertible to the domain.

In the second field of either binder use the original declaration and leave its variable nonfixed in certificates. Ordinary R lookup is still exact at this name, and the domain certificate supplies the second item. At a product the ordinary sort is recovered from the two literal results. At introduction use the two items for the body with the second item at the prescribed codomain sort. Introduce with the resulting R assignment. Its product formation has a certificate, since the codomain proof already works with that binder nonfixed. At application repeat the calculation of the preceding paragraph. If the exposed codomain omits its argument we still need to drop the nonfixed parameter from the codomain certificate. We justify this option next.

### Removing an unused variable

The omitted-argument option follows by strengthening certificates, as suggested in a second review. Delete a name absent from the subject and the other retained declarations, with an ordinarily valid shorter context. Restrict the fixed set accordingly. The following hold by mutual induction on the two modes.

* An exact assignment is independent of that name and is recovered **unchanged**.
* A loose assignment is recovered up to conversion. Literal sorts known before thinning are therefore recovered exactly by rule 1.

A comparison with an old expression involving the deleted name is made in the old scope. When both expressions omit the name the comparison holds also in the reduced scope, by taking a common reduct. Lookup, axiom and product formation follow from the hypotheses and the literal-sort observation. A loose conversion can be dropped. An exact reduction of an independent assignment retains independence and can be repeated. A promotion at a sort again uses rule 1.

At a loose application expose a product from the transported loose function assignment, which has an ordinary sort by correctness and is convertible to the original product. Use ordinary subject reduction and inversion to convert the function and argument to that product and its domain. The results compare by product injectivity. At exact application the function's original product survives literally and the argument can be converted to its sorted domain.

At a block first transport all the domain certificates at their designated sorts. Transport the exact body proof with its extra fixed names. Thus E is independent of the deleted name. This implies independence of every Fᵢ and Eᵢ in outward order by compatibility and reduction. Transport each codomain sorting at its literal sort and convert the loose body proof back to E using its transported sorting. This restores the block.

At the extra spine rule join the new loose function assignment and the originally prescribed product spine. The common product retains the final B by normality, and B cannot mention the removed name because the product reduces from a term omitting it. The fixed-name condition therefore still holds. For n > 0 the transported function assignment is sorted by ordinary correctness, and so is this product by subject reduction. Convert the function, convert the arguments in order and apply the same spine rule. The final substituted assignment is unchanged. At n = 0 that loose assignment reduces to B. If it was an unsorted literal it was B already. Otherwise use the induced ordinary sorting of B for conversion and reapply the rule.

Thus when the product variable is absent from the exposed codomain we can remove it from the certificate of the sorting, although it may have occurred in intermediate assignments. No inhabitant is needed. Even a product path to a codomain omitting the parameter suffices. Transport the sorting certificate along that path as in the next test, strengthen, and reduce the R application assignment to the new codomain.

## Eighth test. Necessary positions in the original head problem

The previous tests imply the following restriction on a successful [two-branch input](2026-12-14-head-provenance.md). Work directly in the **original ordinarily sorted input**, before any head steps. Consider the following positions.

1. Choose any maximal consecutive lambda block. Inspect its final body after the last binder, peeling its list of arguments of length l.
2. Require that its terminal head be a variable u bound **inside the input but outside that block**. That binder may be a product or lambda. Use the declaration actually written there, in its original scope.
3. Try any prefix length i from zero through l. In the declaration expose i successive products, going through their codomains with the parameters **still variables**. Each exposure uses weak-head steps. In the remaining expression try a product path to a beta-normal term N whose free names are among the original input's free names and those i product parameters. Call this a success at the position. At zero use the declaration itself for the path. Failure is the mathematical absence of any such choice, with no time bound.

**Necessary condition.** If an ordinary input sustains the entire head tree, at least one such position exists with no success. In particular it is insufficient for the declaration merely to have a domain mentioning a parameter supplied by a previous computation. No uniform bound on l or on the context is assumed. The argument tests all positions, including in binder annotations and both product fields.

### Proof of the condition

First work with the original free names fixed and their declarations certified at sorts in their prefixes. Suppose every indicated position has a success. Repeat the sixth test, carrying certified declaration sortings for all the earlier names. At products certify the domain first. At blocks process their annotations in order, adding each certified sorting to the available ones. In the loose proofs keep the internal binders nonfixed. For an ambient terminal head use its fixed lookup. The remaining new case is a variable from step 2.

Expose the i products at its chosen success. The fifth test supplies certified formation, including the codomain certificate under the parameter, each time. We also need the fact that any specified path from a certified expression of sort p leaves a certificate at p. For a head sort or product use exposure, at a product recurse in the two fields, then transport the new codomain certificate across the changed domain and form with the old rule. Inversion through conversions at a literal sort preserves that sort. This proves the fact by induction on the path. It gives the sorting of N at the end, in the extended prefix. The product with i binders and final N reduces from the declaration and is ordinarily sorted by subject reduction.

Give u that product in loose mode by conversion. The first i arguments admit loose certificates by induction, converted to the successive domains by product injectivity. The added spine rule of the seventh test gives the **exact** assignment N at these actuals, with a loose proof as well. Its sort has a certificate by substitution of the same loose arguments into the certificate for N. The i product binders were nonfixed. Continue the remaining applications as in the sixth test. This proves existence of a loose certificate for the original subject at its original sort.

For arbitrary ordinary contexts erase the sorts to ★. This preserves head steps, both displays, their binder references, all the successful tests on declarations and normality. No reflection of erasure is needed. In this system one can change the declarations to R-valid ones with certified sortings, retaining the **same** ordinarily typed subject and all the internal annotations. Indeed process declarations in order. Use ordinary context change on the next declaration A:★, then the [applicative representation](2026-12-15-applicative-generators.md#sixth-test-translate-every-ordinary-term) in the new prefix to get a representative A′:★ reducing to A. Its required earlier context data exist by that theorem. Each closed stock atom has a loose certificate at its indicated type. To see this, its literal blocks have only variable heads from the same block or product or sort heads, with bare annotations and final bodies. Type leaves have bare syntax. Use the sixth test. Whole applications of atoms and previously declared variables have loose certificates at their ordinary assignments by following the applicative data, using ordinary conversions. Thus A′ has a certified sorting and hence an R sorting. Add the same variable name at A′ and continue. The completed context gives all the needed declaration certificates, and its variables may be fixed. Ordinary context conversion preserves the ordinary sorting of the unchanged erased input.

By exposure its first product has a loose certificate at ★, so has an R sorting there. But success of both branches would give a product with no R sorting in **any** context by the head obstruction. This is the contradiction. The proof does not try to transfer an arbitrary R judgment back across erasure.

### Controls and limit

In the C018 loop of the third test the visible identities introduce no demand for a further product by themselves. Their own body variables are in their own blocks. An ordinary typing of this identity uses the same sort for both formation inputs and can take the annotation itself for its body assignment. No well-foundedness of all further exposures was used.

An unsuccessful position is easy to realize without any infinite path. In ★ take

    λX:★.λu:X.Πf:((★ → X) → ★).f (λd:★.u) .

Its inner lambda is the argument of f, with older head u at declaration X. There are zero arguments and X is an internal name. No allowed path removes that name. Yet the whole expression is normal and R-typable by lookup, application and formation. Even the inner lambda can use exact lookup when the earlier parameters are fixed. The problem occurs when preserving this kind of occurrence through **other** substitutions.

The [paired-binder example](2026-12-14-head-test-limit.md) still precludes inferring a display from every lost product just by searching its subterms. The general inference rules in tests four through seven did not require any display.

## Outcome

**Historical EP is open.** There is no implication proved from EP in ★ to the enlarged proofs of the second test. Those proofs fail even at a directly typable identity. The selective argument uses the original rule choices and can keep a dependent codomain exactly while changing the supplied argument's assignment. It does not in general give an exact result for a nonfixed head at a flexible return, nor a certificate for every argument inserted in a dependent return. Thus the original transport question remains. Nothing here changes the refutation of the printed rule.

The proofs are informal. One independent reading checked the two modes, head exposure and sixth test and suggested both extensions at the start of the seventh. A second reading checked the projection, erased proofs, loop control and seventh test, and contributed certificate strengthening. The eighth test is an informal deduction from those results. No kernel verification is claimed.
