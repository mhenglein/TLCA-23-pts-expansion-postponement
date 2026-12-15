# Opening subterms inside the typing of a head witness

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7719773271) · [Two-branch test](2026-12-15-use-both-annotations.md) · [Problem](../research/problem.md)

**Open.** If the infinite tree exists, a [minimum product](#fifth-test-open-different-copies-after-a-contraction) must preserve at least two copies of certain arguments at dependent uses. A [different minimum](#sixth-test-a-minimum-among-all-ready-terms) needs at least three head steps to reach its first product. A [typed finite unfolding](#fourth-test-open-recursive-computations-below-binders) having a normal form can exclude the entire tree. These are ordinary proofs.

## Plan before investigation

In an arbitrary pure type system start from a D-sorted term W exposing a product by weak-head steps. Write P(W) when every finite address in the two-branch test succeeds, requiring finite head paths throughout. Can a witness always be opened to an ordinarily typable term that reaches a product but is weakly normalizing? This would exclude P by preservation and the need for infinitely many strictly nested annotations in a normal form.

Allow a hole under binders to use those binders without actually reducing inside the hole. First check reflection of the test, especially at the inner application of the identity. Then look for simultaneous openings of an ordinary proof, retaining the conversions used there even when a delayed computation is replaced. Test a typed recursive operator, dependence on local binders and whether conversion can force cycles among the holes. A positive proof must handle arbitrary ordinary derivations. [C052](../research/claims/C052.md) already treats finite trial unfoldings and earlier transport under substitution. The point here is to open occurrences **inside** a finite proof. Stop after at most eight unsuccessful tests without a decisive narrowing. The [paired-binder countertest](2026-12-14-head-test-limit.md) still limits the scope of a proof of finite escape.

## First test. Local holes with parameters

Work up to renaming. Reserve a set of extra free variables, called constants here, in an open term V. They will not be supplied values during the computation. Relate W to V by identical constructors, with an extra option at any position including below binders. A whole **nonidentity redex**

    (λx:L.b) a      with b not the variable x

may correspond to a constant applied to any arguments at that position. There is no comparison of the argument list with the inside of the redex. In particular the arguments may include every intervening binder, in any order with repetitions. The open term need not reduce to W after a substitution.

**Reflection.** If V has an ordinary typing and is ready, then P(W) implies P(V). Readiness means that left-spine weak-head evaluation reaches a first product. At that product the required literal codomain is

    Πk:Z. k (λh:X. h a)       or       Πk:Z. k (λh:X. (I(Y) h) a)
    I(Y) = λz:Y.z .

P requires readiness and the display at each finite address continuing at X and, in the second case, also at Y. Keep the selected scope.

The comparison respects substitution at ordinary variables by compared images. The exceptional root stays a redex. A lambda body different from its newest variable cannot become that variable by substitution for other variables, since those images are weakened under the lambda. The new constant head stays fixed. Now match each head step of V by one of W. A constant spine cannot make the contracted step or supply the lambda used at that step. At the first product the two terms are still related and the product itself is outside holes.

A hole cannot cover a product, a lambda or a variable on the displayed path. It cannot cover the application headed by k or h. It cannot cover the whole wrapped body since the function there is an application, and the inner call is **an identity redex**. Thus the display carries over. Each new open annotation has an ordinary typing and is ready by generation at the call of h, using ordinary subject reduction at the wrapper. Repeat to any finite depth. The argument shows equality of head lengths and choices as well.

This uses a one-sided simulation. An actual infinite computation in a hole is harmless. The typing and readiness premises on the open side are essential to the proof. The same argument allows marking an application with three or more left-spine arguments. Substitution cannot shorten its syntactic spine and no tested position has one of that length.

### A finite minimization

For a literal product count all lambdas, including those in annotations. Write l(t) for this count. If any ordinarily typed P term exists, take its first product, then minimize this count and next the syntax size among ordinarily typed P **products**, allowing any context. We may work in ★ throughout by collapsing sorts as in the [fourth test](2026-12-15-use-both-annotations.md#fourth-test-pull-a-whole-infinite-tree-back-through-a-substitution).

P persists under ordinary reduction. Each reduct of a ready term is ready by confluence and head standardization. Its first product reduces from the previous first product by head factorization. The display persists with reduced annotations, except that the identity can contract to give a direct use. That child is still among the old choices. Iterate at any finite address.

The minimum has a direct call, since contracting the displayed identity alone would retain P and decrease the count. It contains a redex, since in a normal form continuing would select a proper subterm forever. At **every** redex (λx:L.b) a, with d occurrences of x in b, compatible contraction preserves the root product, ordinary typing and P. Hence

    (d − 1) l(a) ≥ 1 + l(L).

In particular d ≥ 2 and l(a) ≥ 1. The entire redex could be opened by the first test if the resulting term were ordinarily typed. Replacing even one such redex by a fresh variable applied to any list of the surrounding variables would strictly decrease l. Thus no simultaneous nonempty set of disjoint such openings preserves ordinary typability, even allowing a new ambient context. There is no bound on the number of variables in an opening.

## Second test. Where can an opening change a typing?

Use ★, with an arbitrary ambient context Γ. At a site below a local telescope Δ choose a D judgment t:T by generation from the subject being checked. We can give the fresh replacement c Δ **exactly this type**. Declare c at ΠΔ.T just after Γ. This is legitimate since every ordinary type has sort ★ in this system, including ★ itself. Use the original domain sortings and weaken through Δ. The construction also works at Δ empty. One need not assume t is closed or inhabit its type in Γ.

For the minimum product above, every path to a redex passes at least one of the following positions, for **every** coherent ordinary generation of the product.

1. A lambda domain.
2. A product domain with the binder used in the codomain.
3. An argument of an application whose chosen product return is not convertible to an expression independent of the formal argument.

To prove this, suppose all positions on the path are outside the list. Rebuild upwards with the same D assignments. At a lambda body retain the formation premise. At a product codomain use the original domain. In function position use the same product type. At an argument, the old and new result types are convertible since the open return converts to an expression not using that variable. The original result has a sort by product generation and ordinary substitution, so we can assign it to the new application. A final conversion at any of these nodes reuses the old target sorting.

For a product domain with unused binder, the changed domain has the same sort. The codomain still has its old sort under the new declaration. For instance, add also a fresh p:ΠX:★.X just after Γ. In the former codomain derivation replace the former binder by p applied to the **old** domain under weakening. This is a typed ordinary substitution and does not affect the written codomain or its assigned sort. One such p suffices along the path. These arguments take place in the original contexts with fresh parameters inserted until a binder is changed. At that change the site being opened lies in the domain, not inside the codomain. Thus there is no assumption that arbitrary changes of declaration preserve typing.

This constructs an ordinarily typed product with strictly fewer lambdas, impossible by reflection. The same argument applies to any subterm of positive lambda count with at least three left-spine arguments. This restriction concerns the route to the position. It does not control the amount of work hidden in an argument below a dependent use.

## Third test. A simultaneous constraint from the conversion proofs

There is a more sensitive test than merely forbidding the three positions. In particular one can follow an occurrence through dependent substitutions and through the conversion proofs themselves. Here is one finite version, using a chosen ordinary derivation **with concrete joins**. No decision about conversion is needed in the test.

Write the derivation in valid contexts with variable and axiom leaves, explicit formation rules and conversions. Expand each conversion witness into two compatible reduction paths meeting at a common term. This is possible by confluence. Use one-step contractions with their positions specified. Read every application assignment with the actual capture-free substitution performed. Unroll sharing so the data are finite trees.

For clarity first fix one candidate β redex r with a local judgment Δ ⊢ r:T relative to the ambient Γ. Its operator is not an identity. Keep Γ fixed except for new parameters. A replacement leaf stands for c Δ, with c as above. At other sites one can use the same declaration if there is a specified ordinary substitution from Δ to that site with images variables and result type the required instance of T. At those leaves require the surrounding declarations and the requested assignment unchanged up to weakening or this specified renaming. This restriction is sufficient, and deliberately leaves out more general changes at a replacement site. One can also start with finitely many different fresh parameters, with their types all formed over the original Γ.

Use the following tests on the proof tree, with a finite list of permitted leaf replacements and an instruction to make at least one change in the final subject.

* In any judgment either end at a permitted replacement leaf, retaining its context and assignment as specified, or keep the last inference. For a retained inference check the constructor equalities for the new premises and conclusion, including all shared contexts, declared types, unchanged rule sorts and the actual substitution at application. This applies also to inferred types in a lambda rule. It suffices to check the ordinary typing equalities, not the old sharing of copies outside them.
* At a conversion, start the two recorded paths on the new assignments. Demand each contraction at its recorded position, propagating the new arguments by substitution, including copies and deletions. Require identical endpoints up to bound names. Retain the sorting premise for the new target.
* In the final subject allow only disjoint replacements from the first test, with surrounding variables as arguments. The final subject is a product and the changes remove at least one lambda.

One precise finite implementation is to choose the replacement leaves or retained inferences by structural recursion on the proof. For the new local declarations at each retained binder use the domain computed by its formation proof. Compute lookup types from these declarations. Read a changed assignment off the rule, using the separately computed target of a conversion. For introduction check that the product supplied by its formation proof agrees with the computed domain and body type. All new judgments are thereby determined up to bound names. In a presentation where a lambda has a body and a product proof, visit the product first. At an application its function must have a literal product assignment and the argument its literal domain. Thus no search for arbitrary new conversion proofs or arbitrary argument expressions is implicit. The finitely many supplied local typings for replacement leaves are input certificates.

Success gives ordinary typing by induction on the retained proof. A replaced leaf has its claimed typing by application to the supplied variables. At a conversion the replay gives a genuine join. All other rules follow from their checked equalities. Therefore **no** such success is possible at a minimum product. In contrast to replacing a parameter uniformly by substitution, this permits openings in disjoint scopes without any global term whose substitution would restore all the opened redexes at once.

Two boundaries matter. Failure of a replay at one chosen join says nothing about other joins. Also independent replacements of literally equal occurrences can fail where replacing them by the same fresh parameter succeeds. These are one-way tests.

## Fourth test. Open recursive computations below binders

Here is a use with no proof search at the application boundary. Unlike the [earlier finite trials](blocked-calls.md#which-recursive-programs-can-fail), it addresses the two-branch test itself. No accessibility record is required on the concrete program, including its recursive engine. The price is a condition on the **roots** of the computations left unfinished. A weakly normalizing trial suffices, even if it contains arbitrarily complicated computations in parts later discarded.

Use templates with holes in arbitrary local scopes, including annotations. At a hole let the concrete expression t be either a nonidentity redex or an application with at least three arguments on its left spine. One may equally use any application such that, after all raw substitutions for ordinary variables, it can never equal k d, h a, I(Y) h or (I(Y) h) a with variable heads k,h as displayed. In particular a closed application works if closedness is preserved and the freshly displayed binders cannot occur free in it. This last condition is read with fresh k,h. A hole entered under them is allowed to use them only in the earlier syntactically protected cases, or after separately checking the nonmatching condition. The condition is hereditary under substitution in the surrounding scope.

At each node in a possibly infinite tree of instructions give a **nonempty finite head path** from t to another finite template with its child holes filled concretely, in their actual scopes. No bound or uniform operator on these instructions is required. Different children may have different parameters. Truncate at depth n by putting rigid variable spines at all unfinished holes. Use the original outer template and call the resulting open expression Vₙ, with W for its fully concrete start. There is no typing hypothesis on the instructions. In the following statement only the specified trials have to be typed.

1. If P(W), then **every ordinarily typed ready trial satisfies P**, regardless of depth. In particular one such trial having a normal form excludes P(W).
2. If W reaches its product in h head steps, then all Vₙ with n ≥ h are ready. Thus arbitrarily deep ordinarily typed trials with normal forms suffice, with no need to check readiness separately. One may replace normalizability by any valid escape proof for those trials.

For 1, unfold the finitely many instructions above the cut by compatible reductions, without reducing across the template boundaries. This is an ordinary reduct of W. It differs from Vₙ just at the remaining protected positions. Apply persistence and the first test. A normal reduct of a successful trial would have P. In a normal form every head path to a product has zero steps and each choice is a strict syntax descent.

For 2, use the step budget argument of the [finite trial proof](blocked-calls.md#which-recursive-programs-can-fail). At every budget relate by identical constructors with related children at the same budget. At zero additionally allow any left application to face any term. At a positive budget additionally allow a nonempty head path on the left with the result related to the right at the preceding budget. This is an inductive definition. The relation is preserved on decreasing the budget, since a nonempty head path starts at an application. It respects simultaneous substitution by related images at the same budget. For the path clause substitute along the head path and use the lower budget for the images. The truncations at n are related at n by induction over the finite construction, weakening in each child scope. Syntactic parameters in the concrete clauses do not have to be closed.

More explicitly, when related at budget k+1 and the left takes one head step, the successor on the left and the right can advance by zero or more head steps to a pair related at k. In a path clause the first left step is forced by determinism. In a structural application with a head step of its function use the result inside that function, keeping the argument at k. At a root contraction a literal left lambda has to face a lambda at positive budget. Contract both and use simultaneous substitution. Starting with n ≥ h the extra left steps can only shorten the remaining path. At a literal product the right must already be a product even at budget zero, since the extra rule there applies only to applications. Every unfinished hole on the left is an application. This sharpening to n = h was suggested in independent review.

### A nonnormalizing control

Let ★ be the sole sort. The [C018 calculation](../research/claims/C018.md#a-loop-with-a-visible-identity) gives Wᵢ ⇝⁺ F Wᵢ₊₁ with a closed W₀ of R sort ★ for any closed R-typed step F:★ → ★. Each Wᵢ starts with at least three arguments. Take F = λX:★.Πv:X.X. Then W₀ has no normal form. Each unfolding forces another product on the domain path, and a normal form would bound the path length by its own size. Put copies of W₀ under different binders, for instance

    Πr:W₀. Πk:(((★ → W₀) → W₀) → ★). k (λh:★ → W₀. h ★) .

Here there are four occurrences in total, including two within the type of k. The whole product has an R sort by direct formation. Unfold each call to Πv:W₁.W₁ and replace every call at the cut by one common rigid variable z:★. The result is a normal ordinarily sorted trial. The control is simple enough to inspect directly too. Its first selected annotation has W₀ as codomain, which is not a literal product. The general argument allows nonuniform unfoldings and does not depend on this direct mismatch.

The common choice of z matters. At the unexpanded cut use variables z₁ and z₂ distinct in place of the W₀ in the formal domain for h expected by k and in the actual annotation of h. The application of k then cannot type, since the domains ★ → z₁ and ★ → z₂ are not convertible. The local hole terms are individually well typed either way.

## Fifth test. Open different copies after a contraction

Return to a minimum product, a redex (λx:L.b) a anywhere in it and its d occurrences of x. Do not mark these alike. Work in the contractum, keeping track of the copies of a at the d positions.

**Copies used as identities.** Suppose a = I(Y). Write t for the number of occurrences of x that are **not** the immediate function child of an application. Then

    (t − 1) l(a) ≥ 1 + l(L).

In particular x must be used unapplied at least twice. In the contractum every use as the immediate function of an application gives an identity redex. Contract just these redexes starting with innermost ones. Each contracts away its whole function with l(a) lambdas and retains its argument once. The indicated function copies are disjoint even when the applications are nested. This gives the count by minimality, without making any choice about further new applications. Arbitrarily many direct uses as a wrapper cannot pay for the original contraction.

**Opening a selection of copies.** More generally suppose a cannot equal any tested piece after substitution, as in the first test. This includes any nonidentity redex and any application with at least three arguments. It also includes a lambda that cannot be either an identity or the called lambda in a display. In the latter case inspect the body with the parameter held fresh. A direct use must already be direct. An indirect use requires the original body to be (v h) u with v an identity or a variable different from h.

If all but t copies can be simultaneously replaced by fresh heads with variable arguments, preserving ordinary typing of the whole contractum in an enlarged context, the same inequality holds. Indeed the first test applies to these holes just as it did to redexes. For a lambda hole the extra root is disjoint from every inspected lambda and remains so under substitution. Each removed copy loses l(a) lambdas. Hence **no opening leaving just one copy works**. In particular the obstruction concerns the compatibility of the copies in typing, not only whether each is individually typable.

There is also a useful mixed case when a is a nonidentity lambda. At each immediate function use x u the contractum has a nonidentity redex a u′. One can hide this entire redex irrespective of whether a would be a potential displayed lambda in another position. If a family of disjoint such openings preserves ordinary typing, charge all the copies below the opened positions as removed. Again the same lower bound applies to the number of remaining copies. The argument requires no assertion that applying a would decrease the lambda count.

**Proof-level consequence.** For either type of opening, consider a coherent ordinary generation of the contracted product. Call a position protected if the route to it crosses one of the three positions of the second test. Every disjoint set of candidate holes at unprotected positions admits simultaneous replacement by fresh heads applied to their local variables. Use separate declarations at the root and the same auxiliary p. The proof of the second test works by joint induction: at applications both children can change if the result comparison is independent of the argument, at a product both can change if the binder is unused. In that case choose the fresh variables for the codomain holes applied only to the **used** surrounding declarations and their dependencies, as detailed below.

For a hole under such an unused binder, first substitute p applied to the old domain for the binder in the whole old codomain typing. The codomain subject is unchanged. This removes the binder from the local telescope for that branch. Do this for each skipped unused binder, respecting the order from outside in. Tests of independence for returns persist by ordinary substitution of older variables. Quantify the replacement declaration over the remaining local telescope in the context with p. The applied arguments are still variables. After opening, weaken under the changed domain. Alternatively the auxiliary typing under the old binder can be instantiated by that same p term when rebuilding the new codomain. In the latter method it is important not to use p applied to a lambda-containing domain as a hole argument when counting lambdas.

Thus for a uniformly hideable a, **at least two of its copies lie at protected positions** in every such generation. More generally the displayed inequality holds with t the number of protected copies. The identity case has its own lower bound without reference to the conversion proofs.

## Sixth test. A minimum among all ready terms

Now minimize l over ordinarily typed terms satisfying P, **without** requiring a literal product. Count in the term, never in its context or assigned type. Among ties minimize h, the number of head steps to its first product. These choices are conditional on existence of any witness. The minimum cannot be a product because one of its continuing annotations would have strictly fewer lambdas. Thus it starts

    W = ((λx:L.b) a) d₁ … dₙ .

Every subterm of b, a or a trailing argument has strictly fewer lambdas than W. They are all ordinarily typed in their own scopes by generation. None can have P.

### Cost after the first step

Let d count the occurrences of x in b. The first head step preserves P and shortens the head path by one. Thus

    (d − 1) l(a) ≥ 2 + l(L).

One may again open copies in the contractum, but must keep the remaining head path. For example let a be a nonidentity redex. Label each copy and mark that original position as demanded if a descendant of the copy has its root contracted during the remaining head path. There are at most h − 1 such labels. An uncontracted copy is opaque to that computation. It is either discarded, retained with substitutions, or eventually used at its root. Since head evaluation never enters the body of an unapplied lambda or an argument, there is no other way to reduce in a copy whose root is a beta redex. Thus the unprotected copies outside the demanded set can be opened simultaneously by the fifth test with no change in head length. Use the same labels under copying, also for the new variable spines. Reflection now gives P on the resulting term. The displayed inequality holds with d replaced by the number of copies either protected or demanded. The same proof works for a hideable lambda, charging a head contraction when that lambda is used as the operator. Independent review suggested this way of charging for readiness.

### At least three head steps

In fact **h ≥ 3**, even without the tie break. We use two facts from [the previous proof](2026-12-15-use-both-annotations.md#fourth-test-pull-a-whole-infinite-tree-back-through-a-substitution).

* If a ready ordinarily typed term becomes successful under substitution, it was already successful unless a single image supplies a literal part of the display with successful children. The only exceptions are an entire codomain Πk:Z.k D with D the displayed lambda, that lambda itself, or an identity I(U) with P(U). All exceptions have a proper subterm with P.
* If the open term is ordinarily typed and converts to an expression independent of x, substituting for x cannot create P. This is the [erasure lemma](2026-12-15-use-both-annotations.md#fifth-test-variables-that-can-be-erased).

If h = 1, there are no trailing arguments. The product b[a/x] must have come from x itself or a literal product b. The former contradicts minimality at a, and the latter contradicts reflection at b.

Suppose h = 2. After step one there must be exactly one application with a literal lambda on the left, since the next step gives a product. Thus n ≤ 1. If n = 1, then b is x or λv:S.c. A body x is impossible since the first step would give a smaller successful term. In the other case c with x,v simultaneously replaced by a,d₁ is a product. A supplied whole product would give a smaller witness. Otherwise c is a literal product and reflection applies with both images.

Let n = 0. The open b cannot be ready by reflection. It is not x by the size inequality or direct descent. Thus b must be an application f r. If f is a lambda λv:S.c, the product c[r/v][a/x] comes from a literal product c[r/v] or the variable x. The first makes b ready. The second makes a itself a successful product. The remaining possibility is f = x and a = λv:S.c.

Write u = r[a/x]. The second step gives the successful product c[u/v]. If c = v, then u itself is that product. Since a is a lambda this requires a literal product r, contradicting reflection at r. Otherwise c is a literal product. By reflection at c, u must be one of the three exceptional images. In particular a has a product body and cannot be either of the lambdas tested in a display.

1. If u is the exceptional codomain or displayed lambda, r already has the same form. Indeed substituting a can supply neither the product nor a displayed lambda nor the identity. Freshness fixes the other constructors on the paths to the annotations. The original X in r is ready by ordinary typing of the direct or literal wrapped use, and X[a/x] has P. Reflection gives P(X), impossible by its lambda count.
2. If u is an exceptional identity, then r = I(U) already, with P(U[a/x]). In the open call x r, the domain exposed by the declared type of x is independent of x. More explicitly, join the product assigned to the occurrence of x with the weakened declaration L. The join is a product avoiding x. Its domain is convertible to the type assigned to I(U), hence to Πw:U.U. Join once more and project the domain. Thus U converts to an expression not using x. Erasure gives P(U), again impossible.

The argument uses ordinary typing of the **open** application x r, not an assumption that the declared type of x can be recovered exactly by R. It gives a lower bound for a minimum, not for every witness. In particular a product reduct would itself be a witness with zero head steps.

## Outcome

Independent review checked the local simulation and the use of the actual contexts at replacement leaves, the binder removals, the finite trial budget and the two-step exclusion. No new result here is kernel checked. The checks exclude candidate mechanisms only. In particular, the different minima need not coincide. There is no proposed enumeration bound. The five- and seven-node tests of [C089](../research/claims/C089.md) still allow an unbounded local suffix.

I stop the argument by opening a single finite proof here. In a longer computation, x can receive several arguments and an identity supplied later can have a domain depending on an earlier actual. The last erasure step then need not remove x. Also a subterm generated by head evaluation of the open b need not be small in the original count. Can one follow that dependency through a whole interaction of two typed terms, without using size descent on terms just produced by substitution?

Even an affirmative finite escape result would not recover the missing [transport through dependent codomains](2026-12-15-actual-applications.md#outcome-and-next-question). Historical expansion postponement remains open. The refuted printed rule has the other direction.
