# Supplying an argument only when demanded

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7723917367) · [Problem](../research/problem.md)

## Plan before investigation

The [two modes](2026-12-15-restoring-sort-names-along-products.md#fourth-test-keep-only-demands-made-by-the-original-choices) allow loose input at an application but still require a certificate for an actual entering a dependent return. Try keeping that argument as a value with its direct R typing. If the continuation needs a product, open a lambda only after it has received its whole list. First test the resulting statement at a fixed input. Then try admitting values with free parameters and using the value itself as a later argument. Track the original [two-branch problem](2026-12-14-head-provenance.md) and the difference from an ordinary β conversion. Compare [C043](../research/claims/C043.md), [C088](../research/claims/C088.md), [C109](../research/claims/C109.md), [C117](../research/claims/C117.md) and the [paired-binder control](2026-12-14-head-test-limit.md). The target is a global proof for arbitrary contexts and tables. Stop within eight unsuccessful tests.

## First test. A loose proof accepts more images than it can type again

Recall that a certificate in the two modes includes an ordinary typing in its given context. Exact proofs imply the displayed R assignment in an R-valid context. Loose proofs give an R assignment convertible to the displayed one. Equipping a term with a certificate is an additional requirement. An ordinary conversion changes the assignment on a loose proof. At application only the head needs an exact proof for an exact result. Product variables are nonfixed. At a consecutive lambda block the final body has two proofs, one loose with no new fixed names and one exact with its block parameters fixed. Use also the [normal return rule](2026-12-15-restoring-sort-names-along-products.md#extra-exact-assignments) when stated.

**Realization.** Let σ map the variables of an ordinary context Γ to terms in an R-valid context Δ. Require of each image just an R assignment convertible to its specialized declaration. On the fixed variables require a renaming with the exact specialized declaration as its lookup type. Then a loose certificate for m:T gives Δ ⊢R mσ:U with U ≡ Tσ. An exact certificate gives the exact Tσ. **No certificate on any of these images is required.**

Indeed σ is an ordinary typed substitution by ordinary conversion in declaration order. Repeat the soundness induction on certificates. At loose lookup use the given R assignment. At fixed lookup use the exact one. At a product or block extend by the actual specialized written domain after recovering its R sorting at the original literal sort. For later fixed parameters use the actual variables at these declarations. The exact body proof in the block thus suffices. At the additional spine rule the final open codomain still is normal because the fixed variables change only by renaming. No application requires more than the available R assignments. This proves the statement, including for an arbitrary suffix of local variables whenever the image conditions there hold as well.

In particular let a function's R assignment be Πx:A.B with a certificate at a sort. Let a have any R assignment convertible to A. Then B[a/x] is R-sorted at its original formation input, even if a has no certificate. Moreover the application can be assigned B[a/x] **itself** by joining just the domains. The same works over a whole open product telescope, keeping the selected codomains unchanged. A question arises when the next product is exposed only after supplying a.

## Second test. Keep the actual value at its R typing

Use a fixed prefix Θ already R-valid. Keep its names fixed. Work in ordinary extensions of Θ. Add the following certificate rule for an actual **literal** lambda block v over Θ, with no free names in the extension.

    v = λx₁:A₁. … λxₖ:Aₖ.b        k ≥ 1 .

Supply an R typing of v in Θ. Retain, through stripping reductions at the introductions, its ordinary typing data including the type B of the final body. Require a loose certificate of b:B in the extension of Θ by this telescope, keeping **none** of the new names fixed. Use the existing rules on that premise. The rule gives an exact proof for v at the supplied R assignment. It requires no certificate for a domain or the result type of v, nor an exact body certificate. The source of the rule is the whole value v, not an application expanding it.

All closure assertions here keep Θ literally and transport the suffix. In fact we may add a list of such rules successively, using any earlier ones in the loose body proof. Proofs are finite. The following details check the parts on which later use depends.

* Realization fixing Θ uses the given R proof by weakening, with unchanged terms. Substitution by certified arguments into the suffix, and ordinary changes of the nonfixed declarations there, preserve the new rule since its data are in the prefix.
* Choose the ordinary decoration of the block using the supplied introduction data for annotations and the loose proof for the body. Changes between nested introductions do not enter that decoration. To expose the head at a sort or product one must consume all k inputs. Convert their loose certificates to the successive written domains by ordinary product comparison, using the ordinary sortings transported by substitution. Substitute them together into the **one** loose proof of b:B. Its result has the right assignment up to ordinary conversion and carries exactly the copied labels. The head argument of the [fifth test](2026-12-15-restoring-sort-names-along-products.md#fifth-test-which-head-computations-keep-the-certificates) thus works for the additional rule.
* The new rule is never the direct formation of a product. At the end of exposure or at a product in a sorting proof the certified formation is still recovered by inversion. Hence recovery of any prescribed ordinary sort along product paths remains available. No reduction-only subject reduction under a partial application is assumed.

One may also admit a value with variable head and its R typing as an exact leaf over Θ. Its head cannot expose a product or sort even after application to more terms since the prefix is fixed. The same argument uses no body premise there.

## Third test. Which values can stay closed forever?

For an additional leaf v:V over Θ with its given R proof consider all ordinary extensions of Θ and all **finite** lists d₁ … dₘ there. Include the empty list. Start with the ordinary typing from the given proof and allow ordinary assignment changes up to conversion and ordinary application with the indicated dᵢ, using ordinary typings in that extension. For the following condition use only lists legal in this sense.

**Condition.** No v d₁ … dₘ so obtained evaluates at the head to a product or sort.

If this holds the additional leaf needs no further premise. The assignment may be nonnormal and its sorting need not be certified. This includes the variable-headed case. Another sufficient test is that no assignment reached in the list procedure is convertible to a sort. Indeed by ordinary subject reduction and generation the final assignment would have to be convertible to a sort if the value evaluated to a product or sort. One can also check impossibility on the raw values with no typing restriction on arguments.

Realization uses the R proof as before. This rule is stable under the indicated substitutions because all extensions and ordinary lists were tested. When proving exposure, if a spine starts at this leaf, the loose spine premises above it, with their assignment changes, give one of the legal lists, contradicting the condition. A literal product or sort cannot be such a leaf, by taking the empty list. Hence inversion for the other rules works as before. The condition admits e.g. any v:R₀ → C in ★ for a rigid C:★, including v = λx:R₀.f (λy:B.x) at f:(B → R₀) → C with R₀,B:★. Here the inner block indeed has a head external to that block.

## Fourth test. A particular run can use less

Now allow **any** leaf v:V with its R proof over Θ, even one which does not meet the third test. Fix the occurrences used as such, possibly only some occurrences of the same raw term. To follow a product path treat these leaves as distinct inert symbols, copied by substitution. A path in this syntax is allowed to stop anywhere, including at a symbol. It may only *expose* a product or sort if the indicated head computation can do so with these symbols inert. Expand symbols when checking ordinary premises and conversion and when stating the resulting typings. No congruence principle for changing terms of an ordinary typing to inert symbols is asserted.

Use these marks on the **subject**. At a block follow the loose body and the written domains for marking. Give no marks to the block's other premises for purposes of the test. At a second-test leaf one may choose to present its lambda block visibly, with marks in the loose body and no marks in its written domains. At a third-test leaf one may leave that entire occurrence inert. A new occurrence used as the arbitrary leaf in this test is always inert.

**Claim.** For X:p certified with such leaves, every allowed path X ↝ W gives W:p certified with the corresponding marks, hence in R in an R-valid context. This includes the zero-step result even if every leaf is arbitrary.

Indeed realization still holds by weakening. For substitution the resulting subject marks are those of the syntactic substitution, by induction on certificates. The ordinary proof in an assignment-change premise need carry no marks. For the two body proofs at a block, substitution is performed into both. Only the loose proof is used for the markings. For the extra spine rule use exactly the marks in its loose expansion. For head exposure follow the spine of the certificate as far as the first inert leaf or genuine head. In the former case exposure is impossible. In the latter case contraction of a whole block as in the second test preserves the marks on the residual subject, using the marked loose body. Literal product inversion on this path is legitimate since the occurrence is visible. Recurse in the marked fields with ordinary transport of the second field across the changed domain, keeping the binder nonfixed. This proves the claim. It would be invalid to deduce inversion for *every* raw product with a certificate using the arbitrary leaf rule.

In particular let a dependent telescope end at B:p certified with all formal parameters nonfixed, and take **any** simultaneous R-typed actuals over Θ at assignments convertible to their specialized declarations. Mark each actual as a separate inert leaf. After substitution, as long as a requested path through B does not inspect the supplied values, the **actual** expression at the end has an R sort at p. This holds also in an R-valid extension by local variables if the open certificate is given with that ordinary suffix and the specialized context is used. The parameters and suffix may have arbitrary length. No comparison between the formal parameters in a symbolic type theory is needed. One can expose a chosen subset of actuals by supplying certificates for just those, including the certificates in tests two and three. Others can depend in type on all earlier actuals. In particular there is no requirement that a later value was typable when an earlier actual was still a variable.

This controls a given path at p. Recovering a *different* sort q can require an exposure blocked by a mark. The comparison argument works if all its required exposures are allowed. One way to ensure this is to use only the first three tests. Neither realization nor allowed exposure asserts a certificate on the type V of an arbitrary additional leaf.

## Fifth test. Ask for a sorted assignment before a supply

The previous tests allow an argument with just an R assignment. If the argument is to act as a function the very next question may concern a product in that assignment. Try **also** requiring that assignment to be sorted. We can do this without choosing an upper bound on the number of subsequent uses. The following tests work in ★, the one-sort system with ★:★ and (★,★,★). Use ordinary uniqueness up to conversion there. We will apply the result to the two-branch test in arbitrary specifications by erasure. This restriction would be a gap in a general proof of historical EP.

Work over a fixed R-valid prefix Θ, in ordinary extensions Θ,Γ. Say a term has a **pair** at T in an R-valid context if it has an R assignment U convertible to T and U itself has R sort ★. A map from Γ into any R-valid extension of Θ is allowed if it fixes Θ and supplies a pair for each variable at its specialized declaration, in order. As usual target names can be fresh. By ordinary conversion this gives an ordinary substitution. No pair is required at the exact specialized declaration.

Use the [paths in the subject](2026-12-15-actual-applications.md#first-test-can-neighboring-choices-be-separated). Start at the root. Go inward through the function of an application and the body of a lambda, stopping at a variable, product or sort. Repeat on each side child, including both fields of any product. Read each resulting path **outward** from its variable, product or sort. The end is the root, an argument, a written domain or a product body. These paths partition the occurrences.

For an ordinary term t in Θ,Γ impose the following condition J.

* At the end of every path, after **every allowed map at that end**, require a pair for that subterm at its specialized ordinary assignment.

The scope of such a map includes all binders enclosing the end. Only Θ is fixed. Ordinary assignments convertible to one another give the same condition. There is no test on syntax in a proof of a side conversion. Use J⁻ for the condition omitting just the test at the whole term. For purposes of a marked proof we may again keep a term over Θ with a pair opaque, omitting its proper subterms. The root pair of such an occurrence when required is available by weakening. No marks are used in the statement for the original input.

An earlier attempt tested all intermediate occurrences and treated variables bound anywhere on a path as local. This was invalid. At a lambda *inside* the path an allowed map could replace a parameter of a still outer lambda on that same path. The end test fixes the scope of the replacement once. We must prove exposure without assuming an intermediate typing request.

**Substitution.** Both J and J⁻ are preserved under ordinary substitution by J terms for the extension variables. At any old end compose a later test map with the lifted substitution. Each substituted image has a pair for the composite by its root test. Additional variables passed under binders receive the pairs of the later map at just the specialized declarations needed. At ends internal to the replacing terms use their own tests. Weakening within the extension preserves the tests by ignoring extra images. Inserting a term at a variable on a path can merge two paths, which drops a root test and creates no new test. At an argument the root test of the replacing term is available. A variable always has J, by the map condition in the extension and by lookup and validity in Θ.

**Exposure.** If t has J⁻ and evaluates to a first product or sort by weak-head steps, the endpoint has J. With marks require that the computation never inspect one. Indeed in one step the argument at the contracted redex has J. The lambda body needs only J⁻. Substitute as just proved, using ordinary product comparison at the written domain. Restore the remaining applications in the spine. Their argument tests are untouched. The path altered by this step ends at the root where no test is needed. At the final product both fields have J, so the whole product acquires its root test as well. Under any allowed map use the domain test to sort the actual domain at ★ by reduction. Extend by that domain with the variable at lookup, a pair. Now use the codomain test at ★ and form the product. The product has a pair by ★:★. A head sort is immediate.

In particular J⁻ over Θ at an ordinarily sorted input suffices to give its first product R sort ★, with no assertion of R typing for t itself. It remains to test J on the side paths. The following calculation gains information over merely asking whether R typings exist there.

## Sixth test. Where can a request first fail?

Take an ordinary term in Θ. Suppose each declaration in Θ has J at its sort with just its own preceding prefix fixed. Such a J proof still works with the rest of Θ added to the fixed prefix, since a later map and its target are then among the original tests. Work without any opaque occurrences in the original term.

Check the paths in the following order. For a given path check its lambda domains first, from the outermost binder inward, calling this procedure recursively for each. At a product at the start check its domain before its body. Check all remaining argument side paths recursively. Only then check the path's end. Thus at the first failing end all side paths have passed, including the ones needed for the declarations in scope. We may omit the last check, at the whole input, if testing only J⁻.

Read operations outward. A lambda puts a binder on a stack. An application removes the last such binder if present. An application when the stack is empty is **unmatched**.

**Necessary conditions.** The path to the first failing end

1. starts at a variable u bound inside the subject but **outside this path**, in scope at its end,
2. contains an unmatched application, and
3. has a demand for a sorted assignment *after* an unmatched application, either at the body of a lambda on the path or at its end as an argument. At such an obstructed demand the ordinary assignment is not convertible to ★.

There is no bound on arities or on the declarations in scope. The first assertion refers to an actual binder in the original syntax. The third localizes where the pair, as opposed to a convertible R typing, is needed.

### Local and fixed heads

Fix any allowed map at the end, with R-valid target Δ. Keep the path's own lambda binders as variables. Their specialized declarations acquire R sortings in order. Use the root tests in the domain proofs, lifting by each new variable at its own declaration, which supplies a pair. Likewise every argument along the path has a pair under this map lifted to its site.

For a start at a local variable, one bound by a lambda on this very path, we have a stronger fact. Its declaration has J **before** the map, by the earlier tests. This also holds for a fixed name in Θ. Work with a current assignment U in the **original** scope, maintaining

* ordinary typing at U up to conversion and J for U at ★,
* R typing of the mapped current subject at the **exact** mapped U, in the mapped scope.

At lookup use the indicated declaration, weakened to the site. At a sort or product start take U = ★, using the field tests and formation for the latter. At a lambda introduce with the current assignment itself for the body. Indeed its J proof gives the required R sorting at the lifted map. The resulting product has J from its two fields, by the product argument in exposure. At an application U converts to an ordinary product. Expose the first product **before** applying the map, using head standardization. The exposure result gives J for both fields. The argument has J, so substitution supplies J at the resulting codomain. Ordinary typing and conversion comparisons are preserved. In R, reduce the mapped assignment to the mapped product. Join just its domain to the mapped argument assignment and apply. This gives exactly the mapped new assignment. At the end the root test on U supplies the second part of the pair.

In particular a local head does not require a certificate for the syntax inside the actual images. Trying to compute the declaration after inserting opaque images could have required just that.

### An outside binder

The remaining start u is supplied from outside the path. Choose a pair for its image in Δ, with R assignment V sorted there. This need not be the specialized written declaration. Keep V opaque. It has a pair **as a term of type ★** by its given sorting.

In the local suffix with Δ now fixed, each mapped domain and argument has marked J. Treat all inserted images as opaque. For every original end test compose the new map with the chosen map into Δ weakened to that test's target. All inserted images have pairs there by weakening. This also covers a variable end replaced by a whole opaque term.

Begin the R calculation at V. As long as no unmatched application occurs the current assignment is a stack of literal products ending in V. It has marked J at ★. At a lambda prepend the mapped domain, using J for the two fields and their actual R sortings as above. At a matched application the outer product is visible. Join domains in R, keeping its codomain, and substitute the argument with marked J into the marked codomain. This retains the claim about the stack since V is over Δ alone. Thus without an unmatched application we obtain the required pair. In particular any number of earlier matched operations return to **the very same V** when the stack becomes empty.

At an unmatched application ordinary comparison still gives a product from V. Even if this requires looking inside the mark we can continue with R assignments up to conversion at applications, by ordinary comparison and joining domains. A lambda needs a sorted body assignment. At the end the test needs a pair. Thus a failure requires a missing sorted assignment after an unmatched application. More explicitly, continue with actual R assignments, choosing any sorted one in the conversion class when required, and introducing at it. If none exists at the first stop, an assignment up to conversion has nevertheless been obtained there. If the ordinary assignment is convertible to ★, reduce to ★ and use ★:★. Hence a stop is at a lambda body or at an argument end as stated. This proves all three conditions.

### A further check at the open return

Suppose there are n unmatched applications. In Δ take any R assignment V of the image of u convertible to the required type. If V reduces to

    Πz₁:B₁. … Πzₙ:Bₙ.C

with the whole product having marked J over Δ and its **n product nodes visible**, the path passes at this map. Choose this reduced assignment initially. Its marked J supplies the needed R sorting. Now take the previous stack calculation with these n products already on the stack. Each unmatched operation consumes one of them. Substitution into the fields preserves the remaining visible product nodes. This proves the check, which extends a suggestion in review for n = 1. Visibility of the domains themselves is unnecessary. Without the condition on the spine a later application might have to inspect a mark.

## Seventh test. Keep only receivers actually used by the head tree

Use the [two-branch test](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation) on an ordinarily sorted input W reaching a product. At each first product require the literal codomain

    Πk:Z.k (λh:X.h a)       or       Πk:Z.k (λh:X.(I(Y) h) a) ,

where I(Y) = λz:Y.z. Continue at X or, in the second case, at both X and Y in their actual scopes. Write P for success to every finite depth. No head evaluation inside the codomain is allowed before the inspection. By the [trace obstruction](2026-12-14-head-provenance.md#reversing-the-narrow-test), P precludes R typing of the first product in any context.

First work in ★. Here every ordinary term can be expanded to one passing J, with its declarations expanded as necessary. We can do it by inserting identities at **variable uses alone**, including in binder annotations. This matters because we want to know which inserted redex can change a display.

### Preparing the declarations and the term

Process the ambient declarations in order, then W, using the following construction. For a binder with declaration A keep a version A° obtained by expanding every variable use in it. At each variable use u in the full expansion insert

    (λv:A°.v) u

using this already prepared version of its declaration in scope, weakened as needed. Do not recursively reprocess the copy. This gives a finite expansion by recursion over the syntax with the earlier versions available, processing any domain before the binder's scope. Replacing an occurrence is legal by ordinary conversion, since A° is ordinarily sorted, reduces to A and the extra product forms in ★. Induction at the other nodes uses ordinary context change along the new domains and conversion at application and lambda, by compatibility and ordinary correctness. More explicitly, in the changed context an expanded subterm has the old assignment up to conversion. At application convert to the former sorted product and domain in that context. The instantiated return converts to the old one. At lambda the introduced product has a convertible domain and codomain. At a product use the literal sorts. Thus all full expansions are ordinarily typed and contract back to their sources.

In the fully expanded syntax every path starting at an inserted v binds it on that path, and the side argument u is bare. This includes all copied domains by construction. The sixth test therefore gives J in any ordinary extension of an R-valid prefix with the stated declaration property. Starting with the empty prefix, use this to expand each ambient declaration and obtain R validity of the new prefix in order. Ordinary context change gives the **unchanged** W its old sorting in the new prefix. Hence even for W itself the necessary conditions in the sixth test apply if P holds. They no longer require a restriction on the original ambient context.

For the next step expand the ambient prefix fully but expand W **selectively**. For each internal binder retain the fully expanded copy of its declaration for use in inserted identities even when the actual written declaration in W is expanded only selectively. Both versions contract to the old domain, so ordinary typing follows as before. A variable on a path need be wrapped only if it starts outside that path and the path has an unmatched application followed by a lambda or ends as an argument after an unmatched application. In particular do not wrap any bare argument, the k in a product body k d with that single application, or a direct local head. Wrap all positions meeting the stated syntactic test apart from the following exceptions.

Label heads by original occurrence, transporting labels through the computations of P and through the choices of both children. Leave unwrapped a use

    λh:X₀.(u h) a₀

at an **argument position** when u is a variable bound by an outer lambda and this occurrence actually supplies the receiving lambda in a wrapped display somewhere in the tree, with u supplying the written identity there. The set of such occurrences in W is finite even though its definition uses the whole tree.

### Why the selective expansion still has P

Mark the inserted identity applications as single units, carrying the original use as their payload. On substitution the payload becomes the corresponding image. Erasing each unit to its payload commutes with substitution. Weak-head evaluation of the expanded input simulates each finite original head computation, discarding a unit by one contraction whenever encountered at the head. For each original head contraction there are only finitely many units to strip on the finite spine first. Additional steps do not evaluate the payload internally. The first product is obtained with the marked residuals.

We must justify the *uncomputed* codomain shape. A retained part of an original term after head evaluation is a subexpression with substitutions into it. A surviving argument at an application came from an argument position, possibly through a chain of variables supplied by other arguments. Indeed head evaluation pushes only application arguments and consumes lambdas by substituting those very expressions. It never puts a computed function back into an argument. On descending into a selected annotation one starts with a subexpression and the substitutions already made, so the same statement holds by induction on the chosen depth.

* A whole codomain or a whole argument coming from a variable use alone has no inserted unit there. A supplied image in such a position comes in turn from a whole argument. Hence tracing these positions to a literal product or lambda encounters no outer unit. In particular the displayed λh was originally an argument. The rigid k in its receiving application cannot have been supplied from outside the retained product. Its single application in the product body was left alone.
* A direct h cannot have been supplied from outside its own lambda. In a wrapped use, the two applications containing h survive from inside that lambda by freshness. The argument h is bare. The identity head was either a literal identity there or came from a variable u, since substitution cannot turn an application into a literal lambda. A surviving identity was already an identity at its lambda occurrence by freshness of its own bound name. Its body variable is local. In the supplied case the first use of u is one of the exceptions, and subsequent whole argument sources again have no outer unit. Product-bound or ambient variables are never supplied in this computation.
* The last argument a and the unselected domains have no shape constraint. Marks inside X and Y are allowed. Start the same simulation again at the selected annotation.

Induction on every finite observation now gives P on the expanded input. This argument would fail if an identity application were inserted at a use u that later supplied a wrapper. Its erasure there would require contraction **inside** the exposed product.

### Which unsorted type is forced?

By the fifth test the selective expansion fails J⁻. Its first failing path must be at one of the excepted arguments. All other possibilities in the sixth test were protected, including new paths in the copies of domains. Consequently there is an actual receiver label visited in the original tree with the following further property, in the selectively expanded syntax. Write its argument as λh:X.(u h) a. The domain X, the argument a in its scope, and the outside declaration of u have J. Yet there exists an allowed map of the outside context into an R-valid Δ at which this lambda has **no R typing**. Indeed any R typing of a lambda yields a pair by taking the introduction product before assignment reductions, and ordinary uniqueness gives the required conversion.

Denote the image of u by d and the mapped domain and last argument by L and b. Now

* d has a pair in Δ, and Δ ⊢R L:★.
* In Δ,h:L the term b has a pair. The term (d h) b has an R typing up to conversion by two applications.
* For **every** R assignment V of d in Δ, expose the first two products in V, descending through the first codomain with its parameter still a variable. Write the result as Πz:D.Πy:E.F. The return F[h/z,b/y] has **no reduct R-sorted in Δ,h:L**.

For the last assertion, V converts to the ordinary assignment of d. The first exposure is forced by application. The second exists by the next application, since replacing z by fresh h is only a renaming. Join just the domains with the R assignments of h and b in turn. The displayed return itself is now an R assignment to the body. Any sorted reduct would allow introduction. This proves the assertion also when V is chosen R-sorted from the pair. In particular none of those assignments meets the open return check for these two unmatched applications.

This conclusion concerns a label of an actual supply. The failing map is obtained by quantifying over pairs. **It has not been shown to be that supply**, or even to send u to a literal identity. The use of arbitrary maps here is essential to the substitution induction. All statements about P in arbitrary specifications follow as necessary tests after erasing every sort to ★. Erasure preserves the ordinary typing, the literal shapes, the evaluated paths and the binding references. We claim the transport failure in ★ at the erased and selectively expanded data. No R typing has been reflected back across erasure.

## Eighth test. Remove a function already typed at X → X

We can require one more fact about the label from the seventh test. In the original erased scope, **u cannot already be assigned X₀ → X₀ in D** at that occurrence. It receives an identity in the actual run, but that ordinary type is only available after some earlier supply. Here u itself is a variable, so the test is just conversion at its declaration. This strengthening was suggested in independent review.

Redo the selective expansion. At every exception where this additional ordinary typing does hold, use

    (I(X → X) u)

at the function occurrence. Here X is a literal copy of the selectively transformed receiver domain, weakened under h. The copying is well founded because the domain has been transformed before the body. Leave the remaining exceptions alone. This step preserves ordinary typing by conversion. The sixth test still forces the first failure at an unprotected exception provided the expanded first product has no R typing. Indeed this new head starts at a variable bound on its path. Its new argument u is bare. A copy of X in the added domain cannot contain the first failure. The original transformed X at this binder passed earlier in the ordering, with exactly the same syntax up to weakening. J persists under that weakening. The arrow in the new domain has J from its fields.

### The slightly larger display

For this proof only, allow also a third body in the display at λh:X, with the same final argument a,

    ((I(X → X) I(Y)) h) a .

Require both children X,Y. In the comparison with the original tree use the literal X of the receiver, up to weakening. The two copies of X in the added annotation are outside the scope of any new dependency on h. The same head simulation as in the seventh test works. The sole change at an inspected occurrence is the extra identity on the supplied I(Y), exactly in the displayed position. Copies in the inserted annotation have had the same outer substitutions as X and no internal steps since the receiver itself is retained. No claim that the unchanged two-branch test passes on this expanded term is needed.

Here is why even the larger display precludes an R typing of the first product. Use the [finite trace proof](2026-12-14-head-provenance.md#reversing-the-narrow-test). A trace follows product codomains and application arguments. At a lambda it records an R body assignment and follows the product formed with that assignment, paying one unit. Every R proof gives such a finite trace by following its corresponding premises, allowing weakening. For any node of the larger tree, consider any product reduct of any substitution instance and any reduct of its codomain after instantiation at an arbitrary argument. Show by induction on n that any trace there costs at least n. For the successor step, the product is below the instantiated first product by head factorization. Thus the trace enters the indicated lambda at the argument of k. We must identify the assignment of the body by R inversion.

In the added case, if the extra identity redex is gone, the old wrapped or direct case applies. With it still present, the annotation of its function is a reduct of an instance of X → X. Its two fields may have reduced independently. Inverting the identity introduction, its application to the remaining identity can receive only assignments reducing from that annotation. Applying to h thus gives only assignments reducing from the **second** copy of X. The last application to the remaining argument consequently uses a product reduct of an instance of X. In the ordinary wrapped case the corresponding source is Y. In the direct case it is X by lookup. In all cases the body assignment to which the trace proceeds is a reduct of the instantiated codomain of a product reduct of the designated child, in the scope including h. The arbitrary substitutions in the induction include these additional weakenings and arguments. This gives the remaining n units. A trace of the first product would give one of its codomain by keeping its bound variable fresh, which violates some such bound. This proves the required obstruction.

The first failing end in this revised construction therefore gives the claims of the seventh test at a receiver not typed endomorphically in the open scope. The last statement does not follow just by noticing the type of the *supplied* identity. It is also distinct from the [two unready annotations](2026-12-15-use-both-annotations.md#third-test-find-the-two-failures-at-one-actual-call) needed infinitely often. We have not synchronized that stronger requirement with failure of the pair test.

### The actual earlier substitution loses an equality test

As observed in review, the actual run and the failing map give complementary conclusions **at the same label**. Let T be the original declaration of u in the erased input. In its own prefix expose T ⇝ Πz:D.B. This is possible by ordinary typing of the open application. Indeed comparison at u h gives D ≡ X₀ in the larger context of the occurrence. The eighth test now implies

    B ≢ D            with D weakened under z .

Otherwise ordinary conversion would give u the forbidden type there. Let σ be the earlier substitution at the concrete head step supplying the identity to u, with untouched names retained. Since the exposure in the declaration persists under this substitution and the ordinary input is a literal identity, projection of its ordinary typing gives

    Bσ ≡ Dσ          under z .

In detail, the argument supplying u at that earlier step might still be an alias if we describe an unevaluated environment. Use the **actual** substitution in the beta computation. No later head computation evaluates a surviving use of u inside the receiving lambda. At the concrete step the previously supplied names have already been replaced. The remaining free names of the actual argument are ambient or retained on entering a selected annotation. They cannot subsequently be supplied. Thus the argument is already the identity in question, by freshness and the unchanged lambda body. Its annotation types both fields up to conversion. The comparison in the original prefix cannot rely on weakening, since raw conversions reflect out of an extension by confluence.

There is consequently no raw substitution τ taking each σx back up to conversion to x, even if required only for free names of T. Otherwise apply τ, lifted under z, to the second comparison. In particular T must refer to an earlier lambda parameter actually supplied. This is a statement about the original run, independent of the choice of map witnessing failure of J.

This change alone does not imply P. In ★ consider

    (λX:★.λu:X → (★ → ★).
       Πr:★.Πk:((X → ★) → ★).k (λh:X.(u h) ★))
      (★ → ★) I(★ → ★) .

The open body call has literal type ★. The domains and result products form, and both actual arguments have the exact types needed, giving R sort ★. Before supplying X the fields X and ★ → ★ are not convertible. Afterwards they agree. The two head steps give the wrapped display. Both children are ★ → ★ with a mismatch at the next inspection.

## Outcome

**Historical EP and existence of an ordinarily sorted input with P remain open.** The first four tests separate R realization from the need to open an argument in a dependent type in any table. The remaining tests locate a failed transport with two applications at a receiver actually used by P, after erasure and selective expansion. The gap is that a failed universal pair test gives an arbitrary supply. Can the failure be forced with the identity of the run itself while retaining enough R typings of the surrounding expressions? An absence of such displays would still leave the [paired-binder example](2026-12-14-head-test-limit.md) and the original unbounded dependent-domain transport problem. None of these arguments changes the refutation of the printed rule.

These are informal arguments. Independent review checked the first four tests, the path and exposure arguments and the selective simulation. The last strengthening and the observation on reversing σ arose in review. No kernel verification is claimed.
