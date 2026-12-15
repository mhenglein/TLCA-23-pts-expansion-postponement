# Can the assignment comparison follow just the actual applications?

15 December 2026 · [Issue 137](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7719171961) · [Rules](../research/problem.md) · [Earlier finite demands](finite-demands-ep.md) · [Raw comparison](../research/claims/C117.md)

**Status.** Historical EP remains open. [Paths](#first-test-can-neighboring-choices-be-separated) separate the simultaneous choices in a proof. A [balanced sequence](#third-test-can-a-balanced-sequence-use-just-its-first-check) does require an additional test unless EP holds. The [main obstruction](#seventh-test-give-the-actual-path-the-c117-comparison-as-well) traces a failure through the actual assignments even when contraction retains reduction-only typability in the requested conversion class. All new results here are ordinary proofs.

## Plan before investigation

In an arbitrary PTS take a reduction-only proof and supply all variables with terms that are themselves typed by reduction alone at convertible assignments. Try to replay the proof. The actual subsequent applications of each assigned type are known. A lambda introduces a demand that the body assignment have a sort. Where the earlier comparison asks for all future raw substitutions, try instead to meet just the demands in this proof, allowing decisions at earlier demands to look ahead.

The intended endpoint is an unconditional replay theorem, which would imply historical EP by the substitution criterion. In particular replay must cover normal telescope substitutions with unbounded local suffixes. Test whether a failed replay necessarily gives one finite path passing through the actual applied arguments, what a successful earlier sort contributes at the next demand, and whether a path can be shortened. Check delayed applications, different sorts at a product, a binder whose assigned codomain depends on a later variable, and a route back to an earlier comparison. Try to turn a path into a decreasing obligation or an actual negative judgment. Compare [C002](../research/claims/C002.md), [C081](../research/claims/C081.md), [C089](../research/claims/C089.md) and [C117](../research/claims/C117.md). Stop this route after at most eight unsuccessful tests.

## First test. Can neighboring choices be separated?

**Yes for a fixed ordinary derivation.** Use literal syntax in its written contexts. Work in any PTS with an R-valid root context. Annotate each node by one ordinary assignment and its generation data, consistently from the root. At application this includes a product assigned to the function and the corresponding assignment of the argument. At a product retain the two premise sorts and the rule. At a lambda retain a sorted domain and the ordinary body judgment furnishing the introduction. At a sort or product retain the literal result sort before conversion. Generation is through any final conversion and weakening. At a new node use the specified premise judgment to continue. There is no recursion into inferred types here.

Partition the syntax as follows. Go from the root down the function child of an application or the body of a lambda, stopping at a variable, sort or product. Read this path **back up**. Do the same independently from every side child, including both parts of a product. Call the upper end in the reading direction the top, so that the entire subject heads the list of tops.

On each path start with the variable declaration weakened to its site, or the literal result sort at the starting sort or product. Call the current expression T. The only operations are these.

* At application to a, expose T by deterministic weak-head evaluation to its **first** product Πx:X.B. Continue with B[a/x], using the actual written argument unchanged.
* At λx:A in Γ choose any T ↠ F for which Γ ⊢R Πx:A.F : u for some sort u. Continue with Πx:A.F in Γ.

Failure to complete a required operation stops this run. There is no further test at the top. These are finite lists of operations. The head searches, reduction choices and R proofs need not be bounded.

**Path criterion.** The following are equivalent.

1. At each top there is an R typing at an assignment convertible to its indicated D assignment.
2. Every path has some complete run.
3. At every node there is such an R typing.

In particular there is no need to win against future arguments chosen without looking at this derivation. The test still uses genuine R judgments at lambda operations. For one D conclusion, a negative answer somewhere in its supporting tree may concern another judgment in that tree. In ★ the criterion is exact also for R typability of just the root, by taking R generation on all its subterms and using ordinary uniqueness. This last simplification is unnecessary for universal EP.

**Proof.** For 1 ⇒ 2 fix a top and invert the R typing down its path. Keep all intermediate assignments, including introduction types before trailing reductions. At a variable the initial type used comes from its declaration. If the starting node was a sort or product, its literal sort must equal the indicated sort. Indeed if two different sorts started the path, the two assignments at each point would convert to towers of the same number of products ending in the respective literal sorts. A lambda adds one product and an application must remove one. At height zero no removal is possible. Substitution into the remaining tower does not change its final literal sort. At the top conversion would identify the two terminal sorts by confluence and product injectivity, impossible. This argument needs no functionality.

Now reproduce the inverted path, keeping the current expression able to reduce to the assignment used in the R proof. When this assignment reduces to a product, the first product of the current expression reduces to that product by head factorization. Substituting the same written argument in both codomains preserves the direction of reduction. At a lambda choose the actual body assignment used by introduction, whose product has the required R sorting. Trailing reductions only extend the paths. This gives 2.

For 2 ⇒ 3 use the chosen runs in the syntax, keeping the assignment on each path convertible to its D label. In a given R-valid context type a variable by lookup, a sort by the specified axiom and a product by the specified rule. For the product use the two child runs, first the domain to extend the context. An assignment convertible to a literal sort reduces to that sort. Likewise obtain the domain sorting before entering a lambda body. At the lambda reduce the body assignment to the chosen F and introduce using the tested product. Its type converts to the indicated one. At an application the reached domain and the argument's R assignment are both convertible to the domain from ordinary generation. Join them, changing **only** the domain on the function side. The application obtains precisely the current expression of the run. Its comparison to the D label follows by product injectivity and substitution. This is a syntax induction in the written contexts, using a prefix of a run at each internal node of its path. Finally 3 implies 1.

The same calculation tests supply into an open proof. Take an ordinary typed substitution into an R-valid context, including the substitution obtained from the convertible R assignments of [C089](../research/claims/C089.md) by ordinary conversion in order. Along the original syntax allow a lookup to start instead at **any** R assignment of the supplied term in the indicated conversion class at that site. Use the specialized annotations and arguments everywhere, lifting under binders. The criterion still works for the substituted nodes of the original tree. In the reverse reading the chosen type of the supplied term must be in the indicated class. If it were not, the [ordinary comparison theorem](../research/claims/C026.md#why-the-test-works) would give two towers differing at their final literal sorts, as in the proof above. In particular even a supplied term whose annotation is nonnormal can be used without first finding a sorted reduct of the declaration. No check at a new internal node of a supplied term is required separately from its R typing.

**Scope.** Universal completion of the paths would prove historical EP. In a D-valid context first use it on the declaration sortings in order. At an arbitrary judgment join the R assignment with the requested type and reduce the assignment to the join. Use the same result on ordinary correctness of types for the optional last expansion. Conversely EP gives 1 directly. Unlike [C081](../research/claims/C081.md) there is no recursive test against a family of forbidden requests in the criterion. The exact R sorting at a lambda remains the essential expense.

## Second test. When can a previous sort be reused?

Count a lambda operation as a push, an application as a pop if there is a pending push, an ordinary application otherwise. Pending pushes are taken in reverse order. A pop uses a literal product and substitutes in its body, including any domains still inside it.

In ★ one may always take the unchanged assignment on **consecutive pushes** after the first. Indeed the previous assignment is a product with an R sort in the present context. The next domain already has its R sort from the side condition, so one can abstract using that same assignment. The unchanged expression reduces to every alternative. Using a larger expression cannot spoil future choices, by first-product factorization at applications and by composing the path to a chosen F at lambdas. This is a statement about successful simultaneous runs with the side typings available. Thus one test suffices for a nonempty consecutive block. The same argument works where the available sorts fit the next product rule.

Without that qualification it fails. Adapt [C027](../research/claims/C027.md#an-example-where-the-reduction-is-necessary). Use exactly

    0:0, 1:3, 6:7,
    (0,0,1), (0,0,2), (0,3,4), (1,0,4), (2,0,5), (7,5,8).

Let N = Πv:0.0, L = (λv:0.N) 0. Then N has sorts 1 and 2, L has sort 1 and reduces to N. L cannot have sort 2 even ordinarily. An application at sort 2 would give, by type correctness, product generation and ordinary substitution, a sorting of the instantiated codomain converting to 2, hence an axiom out of 2.

In w:0 the term λx:6.λy:L.w has an R typing. At the first push form Πy:L.0 of sort 4. The unchanged assignment at the next push cannot work. The rule out of 7 requires second input 5 and sorting Πy:L.0 at 5 would require L:2. But reducing the inner domain to N gives Πy:N.0 of sort 5 and the outer product now has sort 8. Even the rank criterion [C014](../research/claims/C014.md) holds with the displayed numbers. This is a failure of a particular reuse policy.

## Third test. Can a balanced sequence use just its first check?

Even in ★ a pop followed by a new push changes the answer. The following conditional obstruction was found in independent review. Use ★ for its own EP, or Ω⁺ for universal EP. In both cases use the sort e of [C106](../research/claims/C106.md) and its **fixed** D and i, so i is a closed normal identity with an R assignment obtained by reducing the closed type D.

For any h:D ⊢R C:e put

    A(h) = C → e
    d    = (λh:D.λu:C.e) i
    b    = (λh:D.λy:A(h).e) i
    M    = (λz:e.b) e d .

Here C may use h. In d and b the functions have R assignments Πh:D.A(h) and Πh:D.Πy:A(h).e. Reduce only their outer domains to the actual assignment of i. Thus d : A(i) and b : Πy:A(i).e by R. By ordinary substitution A(i) has sort e in D. Hence M has ordinary sort e, and it reaches e in three head contractions without forcing d.

The main path starts at e and pushes y and h, pops h with i, pushes z, then pops z and y. All side paths have successful runs using the indicated typings. After the first pop the assignment still has a product at its root. Yet **some R typing of M exists exactly when C[i/h] has a reduct with some R sort**.

* Invert any R typing of M at the z introduction. The R assignment of b there must be a product whose domain reduces from A(i), since the written y annotation is A(h). Formation at z sorts this product. Domain inversion twice sorts a reduct of C[i/h] under z, which can be discharged by the exact argument e.
* Given C[i/h] ↠ G with any R sort p, form G → e at e using (p,e,e). Reduce the R assignment of b to Πy:(G → e).e, which has sort e. Weaken by z and abstract. Apply to e and use d at G → e by reduction. This actually gives M:e in R.

By C106 a failure of the relevant EP supplies such a C with no sorted reduct after supplying i. In that event the second check cannot possibly be met, despite the final constant result and the product still pending. Thus discarding the check on the strength of the nonempty stack alone would already have to resolve EP.

## Fourth test. Follow the identity through the entire proof

There is a positive finite proof test in **any** PTS. It admits arbitrary arguments. Instead of bounding the number of applications, track the loss of an identity redex through the given R derivation including its type reductions and product premises. The check is sensitive to the use of a supplied argument inside a type. There is no requirement that the annotations of the identities be flat, that any type have a normal form or that an extra context be short.

Write I(X) for λv:X.v. On the input mark any set of application occurrences I(X) a, even nested ones. Delete the marked applications by replacing each with the recursively changed a. Marking an application is different from marking its function lambda. Write t ▹ u for deletion in t with result u. Equivalently take the compatible reflexive structural rules, including recursive changes of both children at each constructor, together with

    a ▹ a′   implies   I(X) a ▹ a′ .

This is a single parallel operation. Do not mark newly formed redexes. It is a subrelation of ordinary reduction. It respects simultaneous substitution of related images, by induction including the extra rule. In the substitution lemma copies receive the corresponding copied marks. Subsequent tests can choose marks independently.

There is a projection

    T ▹ U,   T ↠ B    imply    B ▹ V,   U ↠ V   for some V.

For one ordinary step above inner marks use substitution at the redex. At a marked root the old lambda body is its parameter, so the ordinary step either removes that same identity, acts in its discarded annotation, or acts in its argument. For an argument step use projection there. Elsewhere recurse into the changed child. Iterate along the given finite ordinary path. In particular one may carry a finite list of addresses along the actual steps of a proof.

Change any context declarations by ▹, requiring that the new context already be R-valid. Also change the subject of a given R proof by ▹. Seek

* a **weak** answer, an R typing in the changed context of the changed subject at an assignment convertible to its old T,
* or a **strong** answer, with actual assignment U satisfying T ▹ U.

The strong answer implies the weak one. Keep the following proof procedure. Rebuild validity and lookups in the new context. All context changes retain variables in their places. All applications mentioned below are on subjects of the original proof.

1. Axioms and lookups are strong. Weaken a previous answer under the new declaration. At an assignment reduction retain weakness by conversion of the comparison, or propagate strength by projection, reducing the actual assignment to V.
2. At a product get the two sortings in order, extending by the changed domain. Weak answers at literal sorts can be made exact by confluence since sorts have no proper reduct. Thus formation gives a strong answer.
3. At an unmarked application use a weak argument answer. If the function is strong, its actual assignment is a product obtained by ▹ from the old product. Join the changed domain with the argument assignment. Reduce only the domain in the assigned product, and apply. The resulting type is related by ▹ to the original result by substitution into the two codomains. This includes the **actual changes of the argument subject**. With just a weak function answer first expose its product, then join the domains. The result is weak by product injectivity and conversion.
4. At a marked root I(X) a use the changed argument with its weak answer. This gives a weak answer for the whole change. Indeed inversion at the identity gives a domain and a codomain reducing from X and its weakening, respectively. Consequently the assigned result after application is convertible to the old type of a.
5. At λx:A.b let Πx:A.B be the introduction product. First run the smaller product premise changing just A to the specified A′. This sorts A′ by inversion and permits the body test under x:A′. If the answer for the body is strong, say B ▹ F, run that **same smaller premise again**, this time changing the product to Πx:A′.F. The two structural changes combine by the product clause. Since the assigned type of the product is a sort, a weak answer suffices. The changed lambda now has a strong answer at that product. A merely weak body answer is the only place the procedure may stop without a typing.

All recursive calls are on strict subderivations. If a call fails, keep its failure. One can always promote a weak assignment V to strong at T if

    T ▹ U   and   V ↠ U .

Use a specified witness, or just make this promotion at irreducible T by confluence. One can also promote whenever T reaches a beta normal form by ▹. This sufficient syntactic test is finite since the original set of addresses is finite. A finite reduction to the chosen normal form on the other side exists by confluence. Asking for all possible promotions need not be decidable.

**Consequence.** Suppose the answer at the root is impossible even weakly. This would already refute EP by ordinary transport, subject reduction and conversion of the comparison. In the original R proof there must be a lambda with a body literally

    (I(X) a) d₁ … dₖ       k ≥ 0

where the displayed identity application is **marked during replay**. The changed argument a′ has a weak answer. From the assignment of that identity application through all k actual applications, every intervening assignment on the function path up to the body test fails the chosen promotion check. Indeed follow a stopped lambda test back through its weak body answer. Weakness can pass through weakening, assignment reduction and the function of an application, but neither a lambda nor a product returns a merely weak answer. Its origin must be rule 4. This proves the assertion even for an identity in a product premise inferred far from the original subject.

In particular all these intervening assignments have a distinct reduct, and none reaches a beta normal form by a single ▹ if that promotion is used. The written X admits a distinct reduct, since the assigned result of I(X) a reduces from X. To see the latter, the codomain used for application reduces from X weakened by the identity's binder and cannot contain that binder. The weaker version with just irreducible promotion is due to independent review. For a sufficient exclusion one may ignore the marks and test every such literal lambda body anywhere in the finite proof.

This gives a test of **the fixed C106 declaration change** with the subject left unchanged. Mark the one identity application in J′. The changed J is R-sorted. If even one old R proof passes, it gives an R typing of the unchanged subject under J. Otherwise a genuine C106 loss requires an active identity as above in **every** old proof. The original identity has variable annotation X and cannot itself be the obstruction. A specialized copy must make its way to the head of a body requiring a sort. The argument differs from [C076](../research/claims/C076.md) in sending calculated changes back into the old product premise instead of requiring all tracked applications to use variables.

## Fifth test. Require a real failure at the stopping lambda

A stopped replay alone is inconclusive. We can instead quantify over **all** answers in the comparison and all assignments convertible to the old assignment. The result also works for a larger comparison than ▹.

### Substitution in a class of bodies

In an R-valid context protect a prefix and write S for the suffix variables, possibly none. Use the following grammar.

* Q includes every expression avoiding S. It includes products with both parts in P, lambdas with domain in P and body in Q, and identities λz:L.z with L in P. In a second component extend S by the new binder.
* P includes Q and any variable from S applied to any list of members of P, including an empty list.

Both classes are stable under ordinary reduction. A spine headed by a suffix variable keeps its head. Terms avoiding S cannot acquire a free occurrence from S. Both are also stable under arbitrary substitutions of the prefix by terms independent of the suffix. These statements concern raw syntax.

Supply each suffix variable in an R-valid target extending the same prefix, at an R assignment convertible to its substituted declaration. Keep the protected prefix fixed up to weakening. For Γ ⊢R t:T and this supply σ,

* if t belongs to P, then tσ has an R assignment below Tσ,
* if t belongs to Q, then T belongs to P and tσ has R type **exactly** Tσ.

First check the assertion about T by generation on t. A term avoiding S has an assignment avoiding S and drops to the prefix by [R strengthening](../research/claims/C027.md#moving-a-binder-without-an-inhabitant). A product has a literal sort. At a lambda the body assignment belongs to P in the extended suffix by induction. At the extra identity the assignment of z reduces from its weakened domain, hence belongs to P too. Thus the introduction product belongs to P, and so do all its reducts.

For retyping induct on the R derivation. Terms avoiding S use strengthening and weakening. A suffix lookup uses confluence. Weakening restricts the supply and a final type reduction uses confluence for P, direct reduction for Q. At a product, retype the domain at its sort, then extend by the new variable at its exact declaration to get the second sort. At a lambda the Q body gives its exact substituted assignment. For an identity the new variable gives this by reducing its declared type. The whole introduction product belongs to P as just proved. Use its smaller proof at the product sort, also obtaining the domain sorting before entering the body. At a suffix-headed application the function and argument belong to P. Join domain and argument assignments and apply. The resulting codomain instance reduces from the old instance after σ.

### A finite relation on assignments

Use the inductively generated structural relation J with reflexivity on variables and sorts and componentwise rules for all other constructors. Also allow

    f J λx:L.b      a J c      b in P for S = {x}
    ------------------------------------------------
                     f a J b[c/x] .

For a fixed left side there are only finitely many outputs, obtained recursively from the immediate children up to bound names. Every output is a reduct. There is no recursion on b[c/x], even for (λx:L.x x) a. J includes ▹. In fact it allows any sequence of compatible contractions of identities and constant functions. If an application contracts at its root for the first time to its argument, follow the argument to the end. If it returns a body independent of the binder, carry all further contractions back inside that lambda. Either case uses only induction on the original function and argument.

The two facts used in the fourth test still hold.

1. If t J u and each image on the left is related by J to its matching image on the right, then t with the first images is related to u with the second. At the extra rule, substitutions for outside variables do not involve the new parameter x. Thus the condition on the output body persists.
2. If t J u and t ↠ v, there is w with v J w and u ↠ w. Against one competing step, a structural application facing an ordinary root contraction uses part 1, since a syntactic lambda can have only a structural J output. For the extra rule against a root contraction use part 1 again on the original body and argument. Against a step in the function, the function output from induction reduces from λx:L.b. It is still a lambda with body in P by reduction stability. Against an argument step reduce the corresponding copies. These cases and structural congruence give projection along the entire path.

Weakening reflects J too. For the extra rule on a weakened source, the function and argument outputs avoid the unused variable by reduction. Lower the two subderivations by induction. The condition on the body is unchanged since it tests just the newest parameter. This allows tracing backwards through weakening.

### Where an actual failure leads

Take either ▹ or J throughout. Change the subject and declarations of a finite R proof by that comparison, with R-valid new context. Again strong means an R assignment related **from** the written assignment, and weak means an R assignment in its conversion class. These now name existence, without restricting the choices to a particular procedure.

**Path of a failure.** Suppose there is no weak answer. In that original proof there is an introduction λx:A.b with product Πx:A.B and a change to λx:A′.b′ in a changed context Δ such that

* A′ is R-sorted there and under x:A′ the body b′ has a weak answer,
* **no** F convertible to B with b′:F by R there permits any R sorting of Πx:A′.F in Δ.

Moreover, follow the original body proof downwards, keeping the induced changes. There is one path of judgments, beginning at the body, **all having weak but no strong answers**. It may pass through assignment reductions and weakening, the function of applications and bodies of earlier lambda introductions. It ends at a removed application. For ▹ this is I(X) a. For J its function changes to λy:L.c with **c headed by y**, possibly with further arguments in P. At each point with old assignment T and every weak assignment V, **no** comparison output of T is a reduct of V.

**Proof.** Descend to a strictly smaller proof whenever a needed weak answer is unavailable. Use this convention also during the backwards path itself. Each restart is inside the current proof. One may equivalently take a smallest failing subproof with induced challenges, including all product requests with a possible strong body assignment.

A weak failure at a variable, sort, product, weakening or assignment reduction either passes to a smaller one or is impossible. An uncontracted application only needs two weak answers. In the extra rule for J, suppose the changed function and argument have weak answers. Invert the R typing of the resulting lambda. The actual argument has an assignment convertible to L by product injectivity. Use the P substitution theorem on its body. This gives a weak answer since the introduction product converts to the old function assignment and the changed argument converts to the original one. At a removed ▹ application use rule 4 of the preceding test.

Thus we reach a failed lambda. Sorting the domain works by testing the smaller formation proof, or else we descend. Its body has a weak answer or we descend there. A sortable product for any F as in the assertion would give a weak answer to the lambda, impossible. In particular the body cannot have a strong answer, since the changed product with that exact assignment can be requested of the smaller formation proof. Failure of that request would itself allow descent.

Trace absence of a strong answer backwards. A strong answer at a premise propagates through weakening and assignment reduction by projection. It propagates from the function at an uncontracted application with any weak argument by simultaneous substitution. It propagates from a body at an introduction by the changed product request just used. Products and axioms return their literal sorts and lookups are strong. Consequently, subject to the smaller-failure descents, all indicated points have weak but no strong answers.

In the J case, at a removed application where c belongs to Q, a strong function suffices too. Write the old function assignment as Πv:D.E. The strong answer for λy:L.c has an assignment Πv:D′.E′ related componentwise from it. Inversion gives an introduction body assignment H reducing to E′. By Q the changed argument can be substituted at exactly H instantiated at that argument. Reduce to the corresponding instance of E′, a J output of the original result. Thus in case Q one can continue into the function. The only remaining case has c in P outside Q, necessarily headed by y. At ▹ stop at the removed identity. This proves the path claim. Its final nonintersection follows by assignment reduction in R.

For each comparison output U on this path and any weak answer V, join U with V at W. Then W cannot reduce back to U. In particular **none of the finitely many outputs** can be normal, or even a term whose every reduct returns to itself. These conclusions are simultaneous along one path. Its weak typings need not themselves be obtained from one coherent R proof.

## Sixth test. Do the finitely many choices have to be searched?

For the comparison of the last test **one output suffices**. This does not make R typing decidable.

For J compute j(t) recursively. At a variable or sort keep it. At a binder recurse on the two parts. At f a first compute both j(f) and j(a). If j(f) = λx:L.b and b belongs to P for S = {x}, return b[j(a)/x]. Otherwise return j(f) j(a). Then

    t J j(t),       t J u   implies   u ↠ j(t).

The first assertion is structural. For the second induct on the original syntax. At a structural application use the component reductions, then contract if directed. At an extra-rule application the output function λx:L.b reduces to j(f). The body of that lambda stays in P by reduction stability. So j does contract. The changed body and argument reduce to the two new ones, giving the required reduction of the old instance. No second evaluation of the substituted instance is used. For ▹ the same result holds by deleting all initially indicated kinds of redex, here all literal identity applications, recursively. Deleting an inside mark from a literal identity cannot destroy the identity shape.

Thus a strong answer in the preceding test is equivalent to typing the changed subject at **j(T) itself**, using the appropriate computation. Projection also gives j(t) ↠ j(v) whenever t ↠ v, by projecting onto v and continuing to its distinguished output. The analogous statement for substitution is that j(t) with the j outputs of the images reduces to j of the ordinary instance. The proofs need neither transitivity of J nor a common sort on the different outputs.

In particular, at the body of the stopped lambda we have both

    Δ ⊢R Πx:A′.j(B) : s       for the old formation sort s,
    Δ,x:A′ ⊬R b′ : j(B).

Indeed include this specific request of the smaller product premise in the descent of the last proof, restarting there if it fails. The product has irreducible assignment. The second line follows from absence of strength. The body has an assignment convertible to B, but **any** reduct of it which is a reduct of j(B) fails to form an R-sortable product with A′. This last assertion uses the real lambda failure. In particular, the canonical comparison cannot be repaired simply by reducing both sides to an arbitrary join.

### Two controls

In ★ take any closed W with W:★ by R. No normalization will be used. Put

    P(X) = Πz:(X → ★).Πu:X.z u
    T    = (λX:★.P(X)) W
    N    = P(W).

Here P(X) denotes the displayed term only. T and N have R sort ★, and T J N. Indeed the two binders add z and u to the suffix, so z u is permitted. Declare y:N. In the term λd:★.I(T) y one may type the body at T by reducing the identity's input to N. Mark this identity application. The new body y has a strong answer for J at T. The single parallel identity comparison cannot give one. Every assignment of y is a product, and deletion in T leaves the application root. This works with [the closed looping type of C018](../research/claims/C018.md) as W. It has no normal form since its arbitrarily long product-domain paths persist by confluence, whereas a normal form would bound such paths by its size.

For a limit even on normalizing terms take f:★ → ★, and instead put

    T = (λX:★.Πz:f X.★) ★,        N = Πz:f ★.★ .

With y:N the same old typing and marked change work. Here j(T) = T, because f is from outside the suffix and its argument X prevents f X from being independent. No R assignment of y reaches T. But the new lambda λd:★.y has the R type Πd:★.N, and N is R-sorted. This is a weak answer and no strong answer at the body, **without** a real failure at the lambda. Even iterating j does not reach N. Hence iteration cannot be assumed cofinal in ordinary reduction.

## Seventh test. Give the actual path the C117 comparison as well

The following strengthening keeps the actual applications along a path. The path can change when the test is strengthened. Use either ▹ or J with j its corresponding computation.

Write T ≤ₖ V for [C117 Fits](../research/claims/C117.md). At level k the newest k variables are open to arbitrary replacement. The others stay fixed up to shifts. The relation implies conversion. Say that a term **answers T** at level k if it has an R assignment V with T ≤ₖ V. This test can use arbitrary raw continuations and is not a finite algorithm. We use the [comparison rules](../formal/FrontierResearch/RigidPrefix.lean), [laws](../formal/FrontierResearch/RigidPrefixLaws.lean) and [supply theorem](../formal/FrontierResearch/RigidPrefixSupply.lean).

**Stronger path theorem.** In the fifth test start with a proof admitting no weak answer under the chosen change. Use the ordinary presentation of R with lookup and axiom leaves in valid contexts, moving weakening into the premises. This follows by weakening induction, inserting the unused declaration before a binder when entering it. Use this presentation throughout, including the product-premise subtrees.

One can choose the failed lambda so that every weak but nonstrong point of the path also has **no answer to j(T)** at its level, where T is the old assignment. Start at level zero at the failed lambda's body, fixing its whole context. Going backwards increase the level only on entering a further lambda body. In particular every output of the finite comparison from T fails to receive an answer there, since Fits persists on reducing its left side.

Call an answer to j(T) a success for this test. It suffices to recheck the backwards propagation of success and the initial need for failure at level zero. Whenever a smaller product request or other premise has no weak answer, restart inside that proof as before.

* At an assignment reduction use monotonicity of j and left reduction in Fits. At a changed lookup reduce the new declaration to the distinguished output and use reflexivity.
* Suppose the old function assignment is Πx:D.E. Feed the new actual c to the successful function comparison from Πx:j(D).j(E). Reduce the actual function assignment to the returned product. Its domain converts to D, so a weak typing of c suffices to apply by a join on the domain. Its codomain instance receives the comparison from j(E)[c/x]. This reduces to j(E[a/x]) by maximality and simultaneous substitution, since the old argument a changes to c. Use left reduction again.
* At an intermediate introduction with old product Πx:A.B, new domain A′, request the smaller product proof at Πx:A′.j(B). Its weak answer gives exactly the original formation sort. A successful body has R type V with j(B) ≤ₖ₊₁ V. The sort test returns V ↠ F with F sorted at the same codomain sort and j(B) ≤ₖ₊₁ F. Form the lambda with assignment Πx:A′.F. The codomain law gives the comparison from Πx:A′.j(B) at k. Reduce the left domain to j(A).
* At the failed lambda itself only the sort test is needed. Use it at **zero** on the body, with the same smaller product request. It would give a sortable product for a compatible body assignment, contrary to actual failure. No comparison needs to pass out of this final introduction.

### At the removed application

For ▹ stop at I(X) a changing to c. Its old assignment T reduces from X. Thus j(X) ↠ j(T), so c cannot answer even j(X). The smaller introduction product of the identity can be requested with just its domain changed to j(X), giving an R sorting of j(X) by inversion or another descent. The weak assignment of c converts to j(X). Join them and reduce that assignment. This gives a [C117 refusal](../research/claims/C117.md#why-arguments-must-enter-along-the-same-sequence) at the current level. The original identity on a bare type variable cannot be this refusal.

For J continue into the function if it has no success. Otherwise the changed function is a literal lambda λy:L.b and answers Πx:j(D).j(E) in the notation of the application case. Feed c as there. The assignment then available reduces from the introduction product for that lambda. Write H for its introduction codomain. On the body b under y:L we have the exact R typing at H.

If b belongs to Q, use exact substitution at H[c/y] by the fifth test. Reduce the assignment to the instance of the fed codomain. It answers j(E[a/x]) by the application comparison above. Even for b in P outside Q, if c answers L, use the C117 supply theorem, identity on the context and c at y. This gives an answer at H[c/y]. Cut on the left down to the instance of the fed codomain, then use transitivity with the application comparison. This too would give success.

Consequently the removed application at the end has **all** the following data in its changed context.

* The changed function λy:L.b is R-typed, L is R-sorted and b is headed by y with zero or more P arguments. The changed argument c has an R assignment convertible to L but no answer to L.
* The uncontracted application (λy:L.b) c answers j(E[a/x]). The contractum b[c/y] **has an R typing in the same conversion class** by P substitution, but has no answer to j(E[a/x]). Thus discarding every assignment after contraction would miss this obstruction.

If desired, at a removed rule in J one can also continue into the argument when that argument has no success at j(D). This allows an argument edge at that rule. With this path convention both operands at the end are successful at the distinguished outputs of their original assignments, although c cannot answer the actual lambda's written domain L. All continuations pass to strict subproofs.

In the second control of the sixth test the original T is flat at every level k since its only lambda annotation is ★. Thus [Flat.covered and Covered.compare](../formal/FrontierResearch/RigidPrefixRigid.lean) give T ≤ₖ N even though j(T) = T. The present test succeeds where exact matching with j alone did not.

### A finite sufficient check in all specifications

Here is one use that avoids asking for Fits. Work with the proof presentation above and a change by ▹. Inspect every branch starting at a literal I(X) a and going up as an assigned type through the function sides of applications and type reductions to the body premise of the **first** abstraction above it. Discard a branch if a different operation intervenes or there is no such abstraction. Include all inferred product proofs. If on each retained branch some assignment T has its full parallel identity deletion flat in the sense of C117 with all free variables treated as local, the changed judgment has a weak answer. Indeed the beginning of the backwards path ending at the removed identity, read forward up to the first lambda, would violate that check by Covered.compare. The terminal application has to be on a body branch since the path starts at such a premise. Normality of the indicated deletion is another sufficient check, by the sixth test.

This is a check on a supplied finite derivation, with validity of the new context assumed. It has no bound on the size of that context or the arguments. One may use J instead by testing the **whole** backwards paths of the fifth test for all possible extra-rule removals, using the function-only convention. Require a flat or normal j(T) on every such path. This can examine finitely many choices at each old application by enumeration of J outputs of its function. The direct test of the earlier paragraph uses only the syntax of literal identity applications.

## Outcome and next question

Independent review checked separation at the ordinary labels, the nested-push limit, the identity procedure, the substitution grammar and projection, and the use of Fits through the actual applications. It suggested the balanced obstruction, the identity clause of Q and the strengthening from normalization to return paths. No new result in this note has been kernel checked. The prior Lean results remain dependencies with their original hypotheses.

There is still no verified EP failure. The existence of a weak answer without any exact match to the finite comparison is insufficient, as the second control shows. Even a C117 refusal at the final domain alone would not prove the failure of the outer lambda. Conversely the C106 change forces the path obstruction for **every proof** of a genuinely lost input, including the steps in inferred products. This applies equally to the universal system Ω⁺ and the separate question for ★. It does not assert that EP failures in an arbitrary fixed system must use that particular declaration in that system.

The unresolved comparison at the end of the J path can be stated without the search over T. Both actuals answer their developed application types. The newly exposed lambda has a domain L convertible to the developed input type, but the argument does not answer L. Can ordinary generation of the changed lambda and its actual R assignment bridge this particular pair of domains, **while keeping the subsequent codomain comparisons**? Flatness would suffice. Neither the head tests nor an arbitrary reduction to a common type supplies this bridge. The [printed rule](../research/claims/C001.md) remains separately refuted.
