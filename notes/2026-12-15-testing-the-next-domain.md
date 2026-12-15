# Testing the next domain

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7751389904) · [Historical EP](../research/problem.md)

**Results.** [Test eight](#eighth-test-remove-all-graph-conditions) permits arbitrary lists of functions over earlier type parameters, including repeated dependencies and arrows from a parameter to itself. Each input type and function need only handle for the H conclusion, with a bound on leading lambdas when a result can itself be an input. [One more lambda](#sharpness-a-second-leading-lambda-already-gives-the-whole-problem) already carries historical EP, even with one repeated function. The latter closed equivalences are kernel checked. Historical EP remains open.

## Plan

After [the single domain test](2026-12-15-before-the-last-projection.md#eighth-test-one-negative-equation-forces-an-ordinary-cycle-if-it-fails), try to keep a single negative dependency even while a second argument has to be taken. Check the application at a specialized dependent codomain, then vary the order of the tests and which domain is responsible for recursion. Test proposed extensions on [the directed walks](../research/claims/C035.md), an open variable used as a type, [the C018 computations](../research/claims/C018.md), the head-display question and [the paired binders](2026-12-14-head-test-limit.md). The target is still recovery under all ordinary substitutions, with unbounded local declarations. Pivot within eight unsuccessful tests.

## First test. What happens to the edge?

Use marked ordinary subjects, Q, S and candidates as in [the projection argument](2026-12-15-before-the-last-projection.md#first-test-a-candidate-has-to-cover-the-saved-fields). In particular H means a further R reply below the assigned type after every reduction request on a plain subject. Q requires H at all positions of all marked reducts, including saved returns, in every convertible R-valid realization of the local binders. S means reaching Q. Use name-preserving further worlds. Product tests always respect the marks on the actual terms.

For **any fixed** family of candidates Dᵥ, failure to solve

    C = Prod(C,(Dᵥ)ᵥ)

still forces an odd cycle through ordinary product domains. Use exactly the [colour proof](2026-12-15-before-the-last-projection.md#the-proof). The failed application now has a v with f a outside Dᵥ. Membership of f in F(L) still excludes a from L. At colour zero all operands are tested in L and at colour one the very same failure is available. The Dᵥ can themselves test further arguments at their proper ordinary domains.

This also handles a system with many unknowns Cᵢ satisfying

    Cᵢ = Prod(C_{d(i)},(Dᵢᵥ)ᵥ)

where d is any total function on the indices and the Dᵢᵥ are already fixed. Take the bounds componentwise for the simultaneous operator. Colour gaps by the actual assigned type alone, ignoring the index. The domain of every application at that type is fixed up to conversion, and a failed operand gives a gap at index d(i). Even if the required index of a gap operand is allowed to vary among several indices tested separately at the **first** argument, this same colour proof works. Such tests are intersections of product candidates. Failure selects one conjunct.

By contrast, for

    C = Prod(top,Prod(C,top))

the failed operand can be at a second domain A[u/x] after choosing u at a first domain. The abstract possible assignments alone give no such colour argument. At ΠX:e.X → e the next domain can be any type of sort e, even that entire product. This particular observation does not give a gap. In fact in that example the first two applications to S arguments are safe, as proved below. The question is how much freedom remains at an intervening binder **in an actual failure**.

## Second test. Keep the earlier type open

Work in any specification with e:e and (e,e,e), including the systems of [C089](../research/claims/C089.md). Take an R-valid ambient Γ. Use distinct variables X₁,…,Xₙ:e. Write a row as

    T = D₁ → … → Dₖ → e                   Dᵢ ∈ {e,X₁,…,Xₙ} .

The arrows bind unused names. Allow k = 0. After these variables use declarations y₁:T₁,…,yₗ:Tₗ with such rows. No bound on n, l, the row lengths or an additional local suffix is intended. Use actuals Aⱼ:e and dᵢ:Tᵢ(A) ordinarily typed in Γ, each with Q for marks supporting the indicated ordinary assignments. Use the same marked actual at every occurrence. Aⱼ can be an arbitrary type, including a product without normal form.

### No supplied function can be passed a lambda

Consider any ordinarily typed generic application of a yᵢ to its jth argument u. This can be anywhere, also in a saved field, and can use the full local suffix. The term u has ordinary type Dⱼ by inversion at the row. **After the full supply, u has no lambda reduct.** This holds at every such application in any ordinarily typed generic expression, with its own suffix.

For Dⱼ = e use ordinary typing. For Dⱼ = Xᵣ follow open weak-head evaluation of u. It cannot end at a lambda since its open type is a variable. It cannot stop with Xₛ as head, since Xₛ:e, or with yₕ as head, since the return after any legal prefix is either a product or e. None of these assignments converts to Xᵣ. An infinite weak-head computation stays infinite after substitution. Any other stopped head is unchanged. Use weak-head standardization at a lambda. This also proves the assertion for arbitrary reductions of the different installed copies, by confluence. At an open application yᵢ u₁ … uₘ there can be at most k arguments, since the final result has sort e as assignment. These arguments apply to plain erasures under the supplied, possibly changed, local declarations.

It is essential that each yᵢ returns e. If y:X → X then y z at z:X can give a lambda after supplying X with e → e and y with the function ignoring z and returning the identity on e. The syntactic fact that the type of y z was the variable X alone would not have been enough.

## Third test. Exact replies on each supplied row

For an ordinary dᵢ at its specialized row, let mᵢ be the largest number of successive leading lambdas in any reduct. Count under the successive lambdas without supplying their arguments. This number exists and is at most the length kᵢ, by ordinary subject reduction and inversion at a product, since a lambda cannot have type e. Every reduct can be continued to mᵢ such lambdas by confluence, also with marks by lifting. The remainder then has no lambda reduct even in that open context.

Split the list of domains of each row after mᵢ positions. Draw an arrow on the **indices of X** from each variable in its first part to each variable in its remaining part. Ignore e. Use the union for all the rows. For now assume this finite graph has no directed cycle. In particular no row uses one variable on both sides of this split.

**Exact replies.** After arbitrary independent reductions of the actuals there are further replies Kⱼ for Aⱼ and cᵢ for dᵢ with

    Γ ⊢R Kⱼ : e           Γ ⊢R cᵢ : Tᵢ(K).

In addition each cᵢ literally begins with mᵢ lambdas, with the domains in the first part of Tᵢ(K) as their **written annotations**. No choice of functional product rules is needed.

First expose all these lambdas, writing bᵢ for the remaining open body. The annotation at each position is convertible to the appropriate D(A) by product projection, under the preceding binders. When this is e the annotation reduces to e. When this is Aⱼ, secure for Aⱼ one common reduct below all its annotation occurrences, including occurrences in different rows. For clarity, join each annotation separately to Aⱼ first. Its join is a weakening of a reduct of Aⱼ since the latter contains no new variables. Join the resulting finite set of reducts in Γ with the request at Aⱼ. These are comparisons of plain expressions only.

Process the type variables in a topological order. When treating Xⱼ, reduce its latest request by H at e, giving Kⱼ of exact R sort e. There is also an operation on a row, performed once as soon as every variable in its first part has been treated, including at the start for an empty first part. In the context of the chosen first domains, use H on bᵢ for an R reply. This H is available by Q at the exposed body in the chosen convertible R-valid declarations. Its assignment can be taken below the remaining specialized row, since H is invariant in the assigned type up to conversion. Each remaining domain therefore reduces from the indicated Aⱼ or e. Add all these reducts to the corresponding requests on the Aⱼ by finite joins. Variables in the remaining part are still untreated, by the graph condition. When the remaining part is empty the body response already has exact assignment e.

At the end every body response has an R assignment reducing to the exact remaining row at K. Reduce to it and introduce with the chosen first domains and (e,e,e). Their formation and the remaining formation use Kⱼ:e and e:e. This constructs the cᵢ below the given requests since every written annotation reduces to the corresponding chosen one. In particular changes of the declared type of a parameter in bᵢ were made **before** taking the body reply. A direct transfer of a particular R proof through such a change at a product would not follow from [C031](../research/claims/C031.md).

The conclusion allows arbitrary repetition of a variable within either part, subject to the global graph condition. It also applies to all rows when every dᵢ can reach the full number of lambdas. In that case the graph is empty.

## Fourth test. The dependent supply

**Theorem.** In the situation of tests two and three suppose that in

    Γ,X₁:e,…,Xₙ:e,y₁:T₁,…,yₗ:Tₗ

a local telescope Δ and a subject w:W recover together. Then after installing the A's and d's the specialized Δ and w:W recover together in Γ. The result applies in particular when the data are all the enclosing binders and a position of a term with Q. In this theorem the arities kᵢ are arbitrary finite numbers.

Here **recover together** means that the declarations have their specified ordinary sorts and the given ordinary typing holds. After every reduction of these declarations and the subject, taken independently, require further reductions of those fields giving exact R sortings in order at the specified sorts, and an R typing at some reduct of the original assignment. For Q, see [the argument keeping all the declarations](2026-12-15-recovery-at-every-supplied-argument.md#weakening-p-requires-a-check). In the generic state the displayed context is R-valid. Its row declarations and the declarations of the X variables are normal.

### Comparing any reduction request

Use the [C087 translation](../formal/FrontierResearch/NormalReturn.lean), on plain syntax. Mark just the y variables for the special application clause. Under this marking E replaces X by A and y by d simultaneously. On an application with an original y-headed function, contract if its translated function is a literal lambda. Build all other constructors, including original beta redexes. Extend by fixing local names. Use E also with any further reductions of these inputs. We use no Ready assumption here.

For any ordinarily typed generic term v in any such suffix,

    δ(E(v)) ↠ E′(δv)

where δ is complete parallel development and E′ uses the developed inputs. The ordinary translation facts in [the moving argument calculation](2026-12-15-reducing-the-argument-of-a-marked-call.md#second-test-compare-one-development) apply. Here is the check. Translation is monotone in both syntax and inputs. Substitution of a translated term for an unmarked local variable reduces to the translation after that substitution. At an original redex use this substitution law after the inductions on both children. A non-lambda function not headed by y remains a non-lambda at translation, since the only other replaced variable is an X and it has an ordinarily sorted image. At any application retained by E, develop its two components and use the possible further contraction in E′. At a y-headed application **contracted** by E, the translated argument is a reduct of the supplied argument of test two and hence is not a lambda. Thus developing the contractum gives the same result as developing the body and the operand separately and substituting. This last equality is by structural induction, since substitution of a non-lambda does not create a new redex at a variable head. Use the induction at the translated function, which keeps its lambda, and at the operand. This proves the comparison, also below binders.

A request at all the specialized declarations and subject is bounded by one finite number r of developments. The requested fields reduce to δʳ of the specialized fields, by the [development bound](../formal/FrontierResearch/Delay.lean#L6-L21). They thus reduce to δʳ of their translations by monotonicity. By the comparison these reduce further to the translations of δʳ of the generic fields at the developed inputs. For each iteration use ordinary subject reduction on the inputs and in the generic telescope, transporting to the reduced declarations by ordinary conversion. In particular the fact about X-typed arguments in test two survives. No simultaneous R subject reduction has been assumed.

### Giving the answer

Ask for joint recovery after those generic developments. Take also the exact replies K,c from test three after the corresponding input developments. Translate the generic R replies by E at K,c. By monotonicity their subjects and declarations are below the given requests. We show the translation carries every R typing to one at its **exact translated assignment**, including in all the later declarations.

Use induction on the proof, with the indicated images of the generic declarations in the actual context. At lookup use the exact replies or the new declaration. The old context is unchanged. At weakening restrict the environment to the premise. Under further binders lift the environment, weakening the old images. Equivalently use simultaneous substitution hypotheses for all variables as in [the original R proof](../formal/FrontierResearch/NormalReturnTyping.lean), using the replacements and their weakened copies for X and y and variables for the rest. At formation and introduction the translated premises are precisely the required ones. A reduction of the assignment translates by monotonicity. At an application rebuilt without contraction, apply the two induction results and reduce the assignment by the forward substitution law for the codomain.

At a contracted application the generic function is a prefix yᵢ u₁ … uⱼ₋₁. Its R assignment is exactly the suffix beginning at Dⱼ, since lookup starts at a normal row and each application drops one unused binder. In particular the translated argument has R assignment Dⱼ(K). For j ≤ mᵢ the translated operator is a lambda with written domain **exactly** Dⱼ(K), by test three and the independence of all the domains from earlier row inputs. By inversion the operator's body can be typed at the required remaining translated suffix under that written binder. Indeed the assignment at introduction reduces in its codomain to that suffix. Apply exact R substitution. This types the contractum, with no reduction at a domain inside a lambda. For j > mᵢ no contraction occurs. The remaining body before receiving the inputs was a non-lambda. Substitution of the first mᵢ translated inputs keeps it a non-lambda, by test two, and further calls just build applications. This covers also mᵢ = 0.

For this R induction the ordinary argument of test two is available afresh by soundness of **the generic replies**, irrespective of how they were derived. Its uses in lifted contexts refer to weakenings of the same K,c. All assigned sorts remain exact. The final translated assignment is below W specialized at the original inputs, by the generic answer, monotonicity in the inputs and the fact that translation reduces ordinary substitution. This proves the theorem.

## Fifth test. Protection inside later reducts

In fact this supply preserves Q. We give the bounded argument needed for overlapping occurrences of the y variables. Merely proving H for a generic instance does not inspect the positions created by later beta steps.

Use Qₙ in a fixed R-valid context for the following property on a marked ordinarily typed term. Starting at this term, take any path formed of

* a selection of any child, including a saved field, with the corresponding extension of the formal telescope at a binder,
* one weak-head contraction, including in function position.

Use at most n contractions and **any finite number** of selections. At every endpoint require H in every R-valid realization of the accumulated local declarations up to conversion. The ordinary assignment comes from the marked derivation, with ordinary subject reduction on steps. Write P for Q₀.

Q implies each Qₙ, by performing the path reductions in place. Conversely all Qₙ imply Q by [head factorization with the saved fields](2026-12-15-recurrent-arguments-in-a-failed-typing.md#second-test-read-the-whole-path-on-finite-code). To test a position of an arbitrary reduct, follow its successive selections, using the factorization before each one. The endpoint reduces to the desired subterm, the declarations are convertible, and the assignments agree up to conversion by marked subject reduction and uniqueness. Transfer H.

Two useful conventions follow.

* These path conditions persist by weakening. In any path, each new declaration is itself available for an H test by selecting the annotation instead of passing under the binder. Thus the declarations and the endpoint recover together by taking responses in order. Conversely joint recovery permits all the changes of declarations, by joining before making the requests and using R substitution by the same variables. Weaken these joint answers. A path on the weakened subject is a weakened path.
* One can stop after any number of selections and use Qₙ there in any chosen valid realization of the local declarations, since all subsequent choices are included. Similarly after a head step use the condition with one less contraction. These principles also suffice to prove Qₙ, by considering the first move and the possibly empty path.

### Two closure facts

First, if f,a have Qₙ, the application is ordinarily typed and f has no lambda reduct, then f a has Qₙ. For the root use neutral application on H. Selections go to the given children. A head step takes place in f, so apply the result at n−1 to the new f and the same argument. This proves the fact by induction.

Second, a **neutral** a with Qₙ can be supplied for a variable x:L under the following conditions. Assume H at the ordinary sort of L, a:L ordinarily, and a formal suffix Δ and a term b after x:L. Require H for every declaration of Δ at its indicated sort and Qₙ for b in all R-valid convertible realizations of the list starting with x:L, testing declarations in their prefixes. Then b[a/x] has Qₙ in all such realizations of the specialized suffix.

Here are the details of this second assertion. At every original position the list beginning at x and the judgment there recover together. Since H for a neutral term gives J, the [joint supply lemma](2026-12-15-recurrent-arguments-in-a-failed-typing.md#seventh-test-can-a-cut-lose-its-sort-if-all-the-images-pass-the-argument-tests) and reopening give H at every specialized position of this kind. In particular each specialized declaration passes in its prefix. Inside copies of a use Qₙ of a and weakening. This proves P, including n = 0.

Induct on n. After arbitrary selections consider a first head step. Inside a copy use the corresponding assertion at a. At an original position a head step already present in the generic syntax is performed by substitution of the same a in the new generic state. Apply induction at n−1 in the suffix including the declarations on this path. The other possibility is an open head x with some pending arguments, and a step in the image of x. There can be no contraction across the boundary since a has no lambda reduct. The head reduct of a still has no lambda reduct and has Qₙ₋₁. Each specialized pending argument has Qₙ₋₁ by induction at its original position. Repeatedly use the first closure fact to rebuild the application at this bound. These cases prove the assertion.

It follows that if f,a have Qₙ and **a** has no lambda reduct, an ordinarily typed f a has Qₙ too. At the root H follows by [application with a J operand](2026-12-15-reducing-the-argument-of-a-marked-call.md#first-test-ask-both-sides-again). The two selections are given. Induct on n for a first head step. A step inside f gives the application conclusion at n−1. For a root beta use the second closure fact on the body at n−1, taking the annotation and body hypotheses from Qₙ of the lambda. Ordinary product projection gives the required ordinary typing of a at the written domain.

### The full supply

Consider any generic marked t with Q in the displayed generic context of test four. More generally allow the local suffix there, requiring H at the specified sorts in every allowed realization at the declarations, and Q for t in every such realization at the end. We claim that the supplied term has Q in every allowed realization of the supplied suffix.

Prove Qₙ of the instance simultaneously for all such data by induction on (n, size of t) in lexicographic order. At every root the H conclusion is test four and reopening. In particular specialized declarations pass under the required changes. At a variable replaced by A or d use the given Q by weakening. If t is a nonempty y-headed application, all of its arguments after supply have Qₙ by the smaller size. They have no lambda reduct by test two. Start with Qₙ for the indicated d and apply the last closure fact successively. All the ordinary applications hold by ordinary substitution and transport.

In other cases every single selection follows by smaller size, adding a declaration with its H property when passing a binder. A first head step follows the generic head step and reduces the budget, even if it increases size. A new step at the head of an application would need a supplied head. X cannot have arguments and the y-headed case has been treated. This proves the claim for all n and hence proves Q.

The same result holds with S in place of Q for the supplied actuals. Choose their Q reducts before the proof. Ordinary assignments are retained up to conversion, and the maximum leading lambda counts are unchanged by confluence. Transfer the resulting **S** conclusion back by marked conversion, including under the convertible choices of the specialized declarations. One can likewise start with an S witness for the generic term in a fixed generic context. For varying local choices it suffices to have one such Q reduct working in every choice, as in [the definition of S](2026-12-15-recovery-under-further-contractions.md#second-test-which-contexts-must-be-fixed).

## Sixth test. Consequences for an ordinary function and a weaker hypothesis in ★

For an ordinarily typed marked f with S in Γ take the ordinary assignment

    ΠX₁:e.…ΠXₙ:e.Πy₁:T₁.…Πyₗ:Tₗ.B .

Use any ordinarily admitted S arguments as above whose graph from test three is acyclic. Then

    f A₁ … Aₙ d₁ … dₗ   has S at the instantiated B.

Choose Q reducts. Weaken the operator to the displayed generic context, and apply to the fresh variables there. Each application has Q by test five with a neutral operand. Now supply all the chosen arguments by that test. Transfer S along reduction. This gives H at the actual dependent return as well. Here B is arbitrary. Further applications to it would in general need new hypotheses.

For example with one X and one y this includes the domain X → e, whether or not the actual X reduces to a product, and more generally e → X → e and X → e → e. The graph is empty. In particular the potentially arbitrary choice of the next domain at

    ΠX:e.(X → e) → e

does not give a gap for the second-argument operator of test one. Both the first and the second argument are tested in subsets of S. Every member of S at this type gives S at the return for all such operands, also under weakening. This assertion at an actual assigned type uses ordinary assignments respecting the marks. The same applies to ΠX:e.X → e by the next argument for S and by the [open nonproduct argument](2026-12-15-testing-the-first-supply.md#fourth-test-all-open-domains-with-no-product-reduct) for H. For the S version of the latter assertion one still needs the S hypothesis on the second operand at A. Here is the direct Q argument.

### The row consisting of a variable alone

With one y:X take any d:A with Q. For the exact replies reduce the assignment of a reply for d to a common reduct with the requested A. Ask H of A for a further K at e, then reduce the assignment to K. In generic syntax y can never be applied. The development comparison and R proof of test four use no special contractions. In test five every variable image has Q and every new head step would have to use y as an operator, impossible. Thus the assertion for this row holds. The same argument covers several such bare images in the absence of function rows. We give the more general interaction condition below.

### H without Q in one sort

In ★ take rows ending in e as in test two, with each variable X used at most once **in total** as a row domain. In the application assertion of this test we can weaken all S hypotheses to ordinary typing and H, obtaining H as conclusion.

For the generic judgment of f applied to all the fresh variables use neutral operands and H, weakening from Γ. For the proof of test four, now with no local suffix, the only issue is obtaining test three. Expose the maximal leading lambdas in every d after any input requests. Reduce each exposed e annotation to e. For each exposed variable domain reduce its annotation to a common reduct with the request on its A, independent of all the preceding row arguments. Use H on the resulting whole d. Its R reply retains all of these lambdas. The new written annotations at the variable domains are still independent of the preceding arguments, being further reducts. Each has an R sorting by inversion of these introductions. In ★ its sort is e. Drop the unused preceding binders by [R strengthening](../formal/FrontierResearch/Thin.lean#L116-L131). Use that actual annotation as K for this variable.

Inverting into the body also gives an R assignment below the remaining row at the original A. Indeed successive introduction products reduce to the assigned products, so the instantiated body assignments can be reduced under the written binders to the corresponding codomains. The remaining occurrences of X are all separate from the chosen K's. As in test three choose the remaining K's by H at the required further reducts and reintroduce. This proves the assertion. For multiple sorts the same proof would need e on the indicated annotation replies.

In particular for H this gives actual nonnormalizing inputs. Take A the [cofinally sorted C018 seed](2026-12-14-product-depth.md#the-same-seed-really-does-pass-h), and take

    d = λh:A.e         d : A → e .

This handles by using H of A to type the written annotation again after any reduction. For an example in which the parameter is applied, put A = M → e with M the C018 seed, and work in the R-valid context z:M. Then d = λh:A.h z handles the stated assignment, by retaining a common R-sorted reduct M′ of M in A and using z:M′ by reduction. This d genuinely applies its parameter. Neither A nor d has a normal form. In either example any ordinarily typed f handling ΠX:e.(X → e) → B gives the handling conclusion for f A d. No claim of Q for the seed is used.

## Seventh test. Return a variable and let the next supplied function use it

Now allow each row to return e **or one Xⱼ**. At a return Xⱼ put this **output occurrence** in the remaining part of the list in test three. Use mᵢ equal to the maximum of the leading lambda counts **each first capped at kᵢ**. Keep the acyclicity condition. For every output Xⱼ that occurs also as an input domain anywhere, impose one more restriction.

    No dᵢ returning that Xⱼ has a reduct beginning with kᵢ+1 lambdas.

Here “returning” refers to the generic assignment. A supply to an output never used as a domain has no such restriction. In particular **an actual result can have arbitrary product type** and can itself be a lambda in that case.

Theorems four through six with Q and S still hold, using this graph and this restriction.

### The argument check

Prove simultaneously for all generic terms u of type Xⱼ used as an input domain that their instances cannot evaluate at the head to a lambda. Suppose there is such a computation, with the fewest head steps, taking all generic local suffixes into account. By standardization this suffices. Evaluate u in the open syntax. Its head steps copy to the instance. By ordinary subject reduction it cannot stop at a lambda. An unchanged head cannot work and an X variable has type e. Thus it must stop with head yᵢ returning this Xⱼ, with exactly kᵢ arguments v₁,…,vₖ. Indeed all proper prefixes have product type, and the open return can never take a further argument.

Apply dᵢ to kᵢ fresh variables. This computation cannot reach a lambda. Otherwise dᵢ would reach kᵢ+1 leading lambdas, since each fresh-variable contraction only renames the corresponding parameter. Substitute the actual instances of the v's for the fresh variables. To reach a lambda, the open computation must have stopped at one of those fresh variables with a possibly empty stack. Stopping at an unchanged head or continuing infinitely cannot work. This takes at least one contraction to expose a fresh variable, since dᵢ itself does not use those names. The corresponding supplied v must itself reach a lambda in strictly fewer steps than the whole computation, also if further arguments await it. This is impossible at e by typing and at any input X by minimality. A zero-length row has no fresh variable and gives an immediate contradiction. This proves the assertion. Arbitrary further reducts of inputs cannot undo it.

Test three now uses H of the body to obtain a request on the output just as on any remaining domain. Every such X is treated after the exposed variable annotations for this row. The body reply is available with its assignment reduced to that chosen output. If all kᵢ arguments have been consumed, there is no need for the remaining body to be a non-lambda. A further application at this generic head would require an open product at the output e or X. If fewer were consumed the earlier maximality suffices. The argument check just given supplies precisely the non-lambda fact needed in tests four and five. All negative occurrences use ordinary typing at the generic variables, prior to the specialized argument test.

### One exception to the graph test

At any row with output X, if dᵢ can reduce to a **literal selector** of an input of that same generic X, one can ignore this entire row when forming the graph. All kᵢ binders must occur in the reached term and the final body must literally be that variable. By confluence reach the same shape after any request. Its domains still convert to the required ones and reduce to the indicated K's by including them at the first join of test three. The R assignment at those K's is exact by lookup and formation, independent of the order in which the variables were treated. The extra lambda restriction holds by confluence. All uses of the arguments therefore go through exactly as before.

For example at ΠX:e.(X → X) → B this permits the monomorphic identity on A for every A with S in the scope, using the ordinary marking with A:e. In this example one can alternatively supply I(X) generically before supplying A. The row theorem admits more, including several operations returning a type variable and other operations consuming it. For instance use distinct X,Y and rows X → Y and Y → e. If the supplied first operation has no reduct with two leading lambdas, the edge X to Y is the only possible edge. The instance of any ordinarily typed S operator on these four arguments has S when its arguments do. In contrast an unrestricted X → X with one exposed lambda gives a loop at X. The obstruction to this proof is that the body assignment can demand a further reduction of the very domain already used for that lambda.

## Eighth test. Remove all graph conditions

The exact replies of test three are **unnecessary**. We now prove the results of tests four and five, and consequently the S application assertion, for **every** list of the rows of test seven, with its extra lambda restriction for outputs used as inputs. No acyclicity or selector assumption. In particular for rows ending in e there are no restrictions at all on the Q or S arguments beyond their stated ordinary typings. For joint recovery and the H application result we will now need just H at the given ordinary assignments of all inputs, also in multiple sorts. The Q and S conclusions keep their respective assumptions.

### The change in the R induction

Use plain terms in this argument. A state ρ is a list of reducts of the given A,d. Call ρ′ later than ρ if it further reduces every entry, allowing equality. Finitely many states have common later states by confluence. Let Eρ be the translation from test four with these inputs. It is monotone in the state and in the generic syntax. In particular if a term reduces to Eρ(v) then it can also reduce to Eρ′(v) for every later ρ′.

Work over the generic context of test four with any local suffix Δ. At ρ suppose that an R-valid actual suffix Δ′ over Γ uses the same local names and each declaration of Δ′ reduces to Eρ of the corresponding one of Δ. Thus Δ′ will still work at any later state.

**Claim.** Given a generic R proof w:W in this context, there is an actual R proof v:V in Γ,Δ′ and a later θ satisfying

    Eρ(w) ↠ v ↠ Eθ(w)               V ↠ Eθ(W).                 (2)

One can therefore reduce the assignment to Eθ(W), though the subject of the R proof may have to stay at v. We never require that Eθ(w) itself have the stated typing. A changed annotation can remain in v when the common state for the assignment has already gone further.

Use R generation through weakening and final assignment reductions, composing assignment reductions at the end by monotonicity of E. At a lambda a saved return can be larger than the subject. Induct on the generic derivation in a **fixed context presentation**. Variables have lookup leaves, sorts have axiom leaves, and weakening is admissible by insertion of declarations, renaming all judgments. Ordinary R proofs give these derivations by induction, interpreting a weakening by this insertion. Conversely each use of the leaves is justified by R validity of the context, and the other constructors are the R rules. One can keep validity as a side condition, including at extended contexts by product formation. Equivalently use just the syntax-directed tree with final assignment reductions and separately keep the original validity. At introduction the domain and codomain sortings are strict subproofs obtained by stripping final reductions on the literal product sorting. At a generic spine obtain the argument proofs by stripping final reductions and following the function. All needed proofs have smaller trees, regardless of the height of any weakening's validity evidence.

* For a local variable use its actual declaration as V. Old variables of Γ and sorts are unchanged. For X use H of the type input at e after its indicated request, then move that input to the reply. The case y is the empty spine below.
* At formation take the domain reply, exact at the assigned sort by reducing V there. Use its subject as the new actual declaration. By (2) the extended context is available at the new state. Take the codomain reply in that extension and form the product. The two inequalities on the subjects compose by compatibility and monotonicity in the state.
* At a lambda do the same with the domain, then take the body reply. Say the generic assigned return is B. The returned assignment at the body reduces to Eτ(B) in the new state τ. **Start the formation proof of B at τ in the same actual extension.** It supplies a sorted B′ below Eτ(B), by the first half of (2) for the subject. Reduce the body assignment to B′ and introduce. By the second half of (2) the two fields of the introduced product still reduce to the fields wanted at the final common state. This uses formation on a strictly smaller proof. No comparison between the proof sizes of a reply and the generic proof is needed.
* At an application not headed by y take the two replies, at a common later state τ. If the generic product is Πx:D.B and the operand is a, reduce the two assignments to Πx:Eτ(D).Eτ(B) and Eτ(D). Apply with the actual operand vₐ. Since vₐ ↠ Eτ(a), the instantiated assignment reduces to Eτ(B)[Eτ(a)/x] and thence to Eτ(B[a/x]) by the forward substitution law. The subject inequalities follow by compatibility, including when there is now a redex. Translation retains this application.

### A whole y spine at a time

Write y for the chosen yᵢ, d for its actual and k for its row length. Let p ≤ k arguments u₁,…,uₚ be present. Each has a generic R typing at the corresponding Dⱼ by inversion down the spine, all on smaller proofs. The generic assignment at the end is exactly the remaining row since the row is normal with unused binders.

Take the argument replies vⱼ in (2), moving to a common later state τ. Thus

    Eρ(uⱼ) ↠ vⱼ ↠ Eτ(uⱼ),       vⱼ has R assignment Eτ(Dⱼ).

Each vⱼ is a non-lambda since Eρ(uⱼ) is below ordinary substitution and the test-seven argument check applies. No hypothesis of Q on these replies is needed.

In d expose the maximum m of the counts of leading lambdas **capped at k**, after the request in τ. Each written domain is convertible to the corresponding Dⱼ at τ under the preceding binders, by ordinary typing and product projection. Reduce each annotation to a common reduct with this domain. These are comparisons of plain syntax. As in test three each common reduct is independent of the earlier binders.

Now ask H on the **whole d** after these changes, at the row specialized by τ. This is legal since the assigned type is convertible to the original specialization. Obtain c with an R assignment reducing from that row. It has at least m leading lambdas, exactly m if m < k. Each of the first m written domains is below the corresponding Eτ(Dⱼ). They need not agree at different occurrences of the same variable. No new introduction is required, and no particular sort is required for the annotations of this R reply.

Apply c to the vⱼ using the special call of test four. Before the jth application there is an R assignment below the appropriate row suffix at τ, with no dependence on consumed parameters since the suffix has none. Up to m the written lambda domain is below Eτ(Dⱼ). Give vⱼ exactly this domain by reduction. Invert the actual R introduction, type its body at the remaining assigned codomain by reduction and substitute exactly. The resulting assignment is still below the next row suffix at τ. If p < m, retain the unconsumed annotations. If p > m, the body after m cannot be a lambda by maximality and substitution of the non-lambdas. The extra applications are rebuilt. Reduce the operand assignment to the current assigned domain and apply. This works also for m or p zero.

Thus the result has an R assignment reducing **from** the remaining specialized row. For each repeated variable join its finitely many reducts in this assignment to update the corresponding type entry of τ. This gives a later state in which the translated row reduces **from that R assignment**, the direction required by (2). To see the join in the original Γ, each field is a reduct of a weakening of the same type entry, hence itself a weakening of a reduct. Literal e fields have not moved.

For the subject inequalities, iterated special call is monotone independently in its head and in each input. For one call, a contracted lambda retains its lambda shape under reduction and the body and operand reductions transport by substitution. A rebuilt call can reduce its components first and then contract if needed. Thus the original Eρ spine reduces to this particular result. Conversely choose θ with those updated type entries and with function entries further reducing both the entries at τ and the chosen c at this head. Reduce the vⱼ to Eθ(uⱼ) and c to the indicated entry. The same monotonicity gives the other subject inequality of (2). The R proof stays at the intermediate subject. This completes the induction.

### Returning to arbitrary requests

Use the same comparison of developments as in test four. After the generic replies, start (2) at the state of developed inputs. Process the generic reply declarations from oldest to newest with (2) at their respective sortings, extending by each exact answer and moving to its new state. Finally process the subject reply. The declarations and subject are below the specialized requests by the first subject inequality and monotonicity. Reduce the final assignment to the common translation of the generic returned assignment. This is below the original specialized assignment. Thus joint recovery follows using just H on the actuals. As in test six, take f handling its ordinary product assignment and use the generic application with all its inputs fresh. This gives H after the whole supply in every specification under consideration. The argument of test five needs only this conclusion, the argument check and Q of the supplies. It therefore gives Q and the S version without using the graph.

In particular this settles the X → X test of test seven whenever d has no reduct beginning with two lambdas. It allows occurrences of y inside the arguments of other y calls. A later call can use a stricter annotation than an earlier one. The key fact is that either actual subject can still be reduced to the common later translation for purposes of comparing assignments.

## Sharpness. A second leading lambda already gives the whole problem

There is a boundary to the last relaxation, independently of the possible number of occurrences of X in the type. In Ω⁺ use e as before. Equivalently work in ★ for EP in that system. Put

    H₀ = ΠX:e.X → X          I = λX:e.λx:X.x
    K = H₀ → e               U = K → e
    s = λk:K.e .

**Equivalent test.** For every closed normal d of exact R type U → U, does every reduct of

    d (d s)

have a further reduct with **any** R assignment in the empty context? There is no restriction on reductions under binders. This is equivalent to universal historical EP when tested in Ω⁺, and to historical EP in ★ when tested in ★. The input type and the seed are fixed, with two applications of the very same function. We can restrict d further to

    d = λx:U.λk:K.Π_:k I.x g

where g = λp:H₀.m is closed and normal with R typing m:e under p:H₀. Here the maximum number of leading lambdas is exactly two. Both x and k occur just once in the body.

Indeed EP gives the answer by ordinary subject reduction. For the converse, evaluate only as far as

    d (d s) ↠ λk:K.Π_:k I.Π_:g I.s g .

Make an arbitrary reduction request on g I **in that domain**. Every further R reply requires an R sorting of the corresponding further domain by inversion. Remove the two unused declarations by [strengthening](../formal/FrontierResearch/Thin.lean#L116-L131). Thus g I is cofinally sorted. This suffices by [C092](../research/claims/C092.md). Its more restrictive m with the unbounded local suffix can be used directly. This calculation does not turn an isolated missing reply into a permanent loss on the same term.

To see the role of the extra lambda **with just one row**, take the fixed generic operator

    j = λX:e.λy:(X → X).λz:X.y (y z) .

It has Q by its exact normal proof. The eighth test gives H for j A d at X → X instantiated by A whenever A and d handle and d cannot expose two lambdas. With the second lambda permitted, requiring that conclusion for all A,d is already equivalent to the same EP problem. In fact use A = U and the special d above. The reduct λz:U.d (d z) is available. Reduce **under the z binder** to

    λz:U.λk:K.Π_:k I.Π_:g I.z g .

The same inversion now drops three unused declarations at the requested position. Conversely EP gives H for all ordinary terms in R-valid contexts by ordinary subject reduction. This argument uses no earlier or later function row and does not supply z. It gives the boundary at the extra lambda independently of the separate closed test with s.

## Focused verification

Both inputs below ran separately with Lean 4.33.1 through stdin in `formal/` at bfcdf07 using the existing imports. The first checks the simultaneous R and development step used in test eight. Fits inspects at most n remaining row arguments. It stops on a non-lambda, and each exposed annotation must be a reduct of the corresponding requested domain. The assigned product is also allowed to have been reduced independently of those written annotations. The operand is a non-lambda with the **requested** domain. The result type reduces from the requested instance, with the remaining fit. The development comparison takes arbitrary further reducts of both developments. The axioms reported for rowStep are propext and Quot.sound.

```lean
import FrontierResearch.LastCallDevelopment
import FrontierResearch.NormalReturnTyping
namespace FrontierResearch.RowInput
open Tm Regular NormalReturn
open ExtraArgument.Fixed (NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {A B f g a c : Tm S} {n : Nat}

inductive Fits : Nat → Tm S → Tm S → Prop
  | done {m T : Tm S} : Fits 0 m T
  | stop {m T : Tm S} {k : Nat} : NonLam m → Fits k m T
  | more {D L b T : Tm S} {k : Nat} :
      Red D L → Fits k b T → Fits (k+1) (lam L b) (pi D T)

theorem Fits.map (v : Fits n f B) {σ : Nat → Tm S}
    (p : ∀ i, NonLam (σ i)) : Fits n (f.sub σ) (B.sub σ) := by
  induction v generalizing σ with
  | done => exact .done
  | @stop m _ _ h =>
    apply Fits.stop
    cases m with
    | var i => exact p i
    | lam => exact (h rfl).elim
    | _ => intro _ _ h; cases h
  | more e _ ih =>
    apply Fits.more (e.sub σ)
    apply ih
    rintro (_|i)
    · intro _ _ h; cases h
    · exact NonLam.ren (p i) _

theorem rowStep {V : Tm S} (v : Fits (n+1) f (pi A B))
    (q : Red (pi A B) V) (r : R P Γ f V) (s : R P Γ a A) (h : NonLam a) :
    (∃ U, Red (B.inst a) U ∧ R P Γ (call true f a) U) ∧
    Fits n (call true f a) (B.inst a) ∧
    (∀ {g c}, Red (dev f) g → Red (dev a) c →
       Red (dev (call true f a)) (call true g c)) := by
  obtain ⟨K, C, rfl, l, k⟩ := q.pi_inv
  refine ⟨?_,?_,fun x y => smartDev (fun {_ b} _ =>
    Functions.commutesAt b (fun _ _ => h)) x y⟩
  · cases v with
    | stop u =>
      cases f with
      | lam => exact (u rfl).elim
      | _ => exact ⟨_, k.sub (single a), .app r (.reduce rfl s l)⟩
    | more p w =>
      obtain ⟨_, _, z, d, _⟩ := Repair.generation r
      obtain ⟨_, _, e, _, t⟩ := z.pi_inv
      cases e
      exact ⟨_, k.sub (single a), .reduce rfl (instantiate d (.reduce rfl s p)) (t.sub (single a))⟩
  · cases v with
    | stop u =>
      apply Fits.stop
      cases f with
      | lam => exact (u rfl).elim
      | _ => intro _ _ z; cases z
    | more _ w =>
      apply Fits.map w (σ := single a)
      rintro (_|i)
      · exact h
      · intro _ _ z; cases z
#print axioms rowStep
end FrontierResearch.RowInput
```

The second checks the closed test including the typing and normality of the constructed d, the exact reduction, the inference of cofinal sorting by strengthening twice, and both EP equivalences. In `Check` any d at the prescribed type is allowed. The direction from that test to `One` uses only the special d. The reports for both equivalences are propext, Classical.choice and Quot.sound. The calculation under the extra binder in j is an ordinary argument.

```lean
import FrontierResearch.ClosedReturnFixed
import FrontierResearch.Thin
namespace FrontierResearch.DoubleCall
open Tm Regular ClosedReturn
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules closed closedRen)
open NormalReturn (arr)
universe u
variable {S : Type u} {P : Spec S} {e : S}
  {g d m v b A T : Tm S} {Γ : List (Tm S)}
def K (e : S) := pi (H e) (sort e)
def U (e : S) := pi (K e) (sort e)
def seed (e : S) := lam (K e) (sort e)
def W (e : S) (g v : Tm S) :=
  lam (K e) (pi (app (var 0) (identity e)) (app v g))
def delta (e : S) (g : Tm S) := lam (U e) (W e g (var 2))
def twice (e : S) (d : Tm S) := app d (app d (seed e))

def AnyReply (P : Spec S) (m : Tm S) :=
  ∀ ⦃v⦄, Red m v → ∃ w T, Red v w ∧ R P [] w T
def Check (P : Spec S) (e : S) :=
  ∀ ⦃d⦄, NF d → R P [] d (arr (U e) (U e)) → AnyReply P (twice e d)

theorem types (r : Rules P e) :
    R P [] (K e) (sort e) ∧ R P [] (U e) (sort e) ∧ R P [] (seed e) (U e) := by
  have y := (fixed r).2.2.1
  have w : R P [] (K e) (sort e) := .prod y (.wk (.ax r.ax) y) (r.rule _)
  have v : R P [] (U e) (sort e) := .prod w (.wk (.ax r.ax) w) (r.rule _)
  exact ⟨w, v, .abs (.wk (.ax r.ax) w) v⟩

theorem feed (a : R P [] d (arr (U e) (U e))) (x : R P [] v (U e)) :
    R P [] (app d v) (U e) := .app (B := U e) a x

theorem deltaOK (r : Rules P e) (h : R P [] g (K e)) (n : NF g) :
    NF (delta e g) ∧ R P [] (delta e g) (arr (U e) (U e)) := by
  obtain ⟨hn, it, _, iy⟩ := fixed r
  obtain ⟨k,u,_⟩ := types r
  have kn : NF (K e) := .pi hn .sort
  have un : NF (U e) := .pi kn .sort
  have ku : R P [U e] (K e) (sort e) := .wk k u
  have ii : R P [K e, U e] (identity e) (H e) := .wk (.wk iy u) ku
  have ki : R P [K e, U e] (app (var 0) (identity e)) (sort e) :=
    .app (B := sort e) (.start ku) ii
  have xg : R P [U e] (app (var 0) g) (sort e) := by
    have j := Has.wk h u
    rw [closedRen h] at j
    exact .app (B := sort e) (.start u) j
  have z := Has.wk (Has.wk xg ku) ki
  change R P _ (app (var 2) ((g.ren Nat.succ).ren Nat.succ)) (sort e) at z
  rw [closedRen h, closedRen h] at z
  exact ⟨.lam un (.lam kn (.pi (.app .var it (by intro _ _ eq; cases eq))
     (.app .var n (by intro _ _ eq; cases eq)))),
    .abs (.abs (.prod ki z (r.rule _)) (.wk u u))
      (.prod u (.wk u u) (r.rule _))⟩

theorem enter (h : R P [] g (K e)) (v : Tm S) :
    Red (app (delta e g) v) (W e g ((v.ren Nat.succ).ren Nat.succ)) := by
  refine Red.beta.trans ?_
  change Red (W e (g.sub _) _) _
  rw [closed h]
  exact .refl

theorem enterClosed (h : R P [] g (K e)) (x : R P [] v (U e)) :
    Red (app (delta e g) v) (W e g v) := by
  have t := enter h v
  rwa [closedRen x, closedRen x] at t

theorem expose (r : Rules P e) (h : R P [] g (K e)) (n : NF g) :
    Red (twice e (delta e g))
      (lam (K e) (pi (app (var 0) (identity e))
        (pi (app g (identity e)) (app (seed e) g)))) := by
  have s := (types r).2.2
  refine (enterClosed h (feed (deltaOK r h n).2 s)).trans ?_
  apply Red.lam .refl
  apply Red.pi .refl
  refine (Red.app (enterClosed h s) .refl).trans (Red.beta.trans ?_)
  change Red (pi (app g (identity e)) (app (seed e) (g.sub _))) _
  rw [closed h]
  exact .refl

theorem takeOff (a : Valid P .only Γ) (h : R P (A :: Γ) v (sort e)) (q : Red (m.ren Nat.succ) v) :
    ∃ w, Red m w ∧ R P Γ w (sort e) := by
  have j := q.ren Nat.pred
  rw [Thin.lower] at j
  exact ⟨_, j, Thin.drop a h q⟩

theorem fromTwice (r : Rules P e) (p : Check P e) : One P e := by
  intro m n h
  obtain ⟨hn, _, ht, iy⟩ := fixed r
  let g := lam (H e) m
  have gk : R P [] g (K e) := .abs h (types r).1
  have gn : NF g := .lam hn n
  have gi : R P [] (app g (identity e)) (sort e) := .app (B := sort e) gk iy
  obtain ⟨nf, ty⟩ := deltaOK r gk gn
  intro v x
  have q := (x.ren Nat.succ).ren Nat.succ
  change Red (ren Nat.succ (ren Nat.succ (app g (identity e)))) _ at q
  rw [closedRen gi, closedRen gi] at q
  obtain ⟨_, _, l, b⟩ := p nf ty ((expose r gk gn).trans
    (.lam .refl (.pi .refl (.pi q .refl))))
  obtain ⟨_,_,rfl,_,l⟩ := Root.fromLam l
  obtain ⟨_,_,rfl,_,l⟩ := l.pi_inv
  obtain ⟨_,_,rfl,l,_⟩ := l.pi_inv
  obtain ⟨_,_,_,b,_⟩ := Repair.generation b
  have big := valid b
  obtain ⟨_,b⟩ := codomain b
  obtain ⟨s,b⟩ := domain b
  obtain ⟨_,l,b⟩ := takeOff big b l
  obtain ⟨_,l,b⟩ := takeOff (valid gk) b l
  exact ⟨_,s,l,b⟩

theorem forward (r : Rules P e) (p : EP P) : Check P e := by
  intro d _ h v l
  have j := feed h (feed h (types r).2.2)
  obtain ⟨_,_,t⟩ := Repair.drop (p _ _ _ (Subject.reduction (Subject.sound j) l))
  exact ⟨_,_,.refl,t⟩

theorem allSystems : (∀ (I : Type u) (Q : Spec I), EP Q) ↔
    Check NormalTelescope.system none :=
  ⟨fun p => forward NormalTelescope.rules (NormalTelescope.systemEP p),
   fun t => universalOne.mpr (fromTwice NormalTelescope.rules t)⟩
theorem star : EP Delay.P ↔ Check Delay.P () :=
  ⟨forward NormalTelescope.starRules,
   fun t => singleOne.mpr (fromTwice NormalTelescope.starRules t)⟩
#print axioms allSystems
#print axioms star
end FrontierResearch.DoubleCall
```

## Status

**Historical EP remains open.** The results through test eight are ordinary proofs with the indicated local check. Independent reviews covered the generic head argument, the first exact replies, the bounded paths and arbitrary declarations, variable returns, the use of (2) at formation and application, and the closed equivalences. Review prompted the fixed-context induction, the use of H on the whole function in test eight, and the explicit cap on the number of lambdas. The final H version supersedes the graph and single-sort restrictions for the indicated rows. We have not generalized the development comparison to arbitrary lambda inputs. In the special d above, a function returning another lambda meets a call on that second lambda, the very situation where test two cannot be used.

The same positive result excludes a permanent loss at an assigned sort from these supplies. For the [two-branch test](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation), a given product reached at the head might still fail at that exact product even though there is an answer further down. Thus H alone does not decide that test. The [paired-binder warning](2026-12-14-head-test-limit.md) applies independently. The [printed direction](../research/claims/C001.md) stays refuted.

**Next question.** Can the two inequalities of (2) be maintained at a function whose generic assigned domain actually depends on a preceding row argument? After supplying that argument, a later annotation must agree with a reduct of the supplied domain. At present the independence of the row domains from those arguments gives that comparison before a head step has to be taken.
