# Computing products with closed heads

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7723195527) · [Problem](../research/problem.md)

## Plan before investigation

The [finite stock](2026-12-15-applicative-generators.md) uses lambda chains whose bodies after all their binders have no further lambda. Before unfolding a chain, can we compute the assigned product through a genuinely dependent result and always recover a sorted assignment? Start with the first product only. Then try to recover **any prescribed sort** of a convertible type by developing only along product fields. Compare [C026](../research/claims/C026.md), [C045](../research/claims/C045.md), [C028](../research/claims/C028.md), [C043](../research/claims/C043.md) and the failure of exact restoration in [C016](../research/claims/C016.md). Test whether this suffices after partial unfolding under binders, including the two branches and paired binders. The goal is global historical EP. Pivot within eight unsuccessful tests.

## First test. Stop at a product

Use raw expressions with bound names, ↠ for compatible beta reduction and ≡ for conversion. Write ⇝ for a finite sequence of weak-head contractions, including zero. These are root contractions with possible trailing arguments, with no reduction in arguments or under binders. Thus a product, a sort, a lambda or a variable head stops this process.

Use only the following **product paths of reduction**, writing M ↝ W.

* Stop immediately at M.
* Follow weak-head steps to a sort and stop there.
* Follow weak-head steps to a product Πx:A.B and continue independently by this relation in A and B. The output is the rebuilt product, keeping x bound in its body.

Use finite derivations of these clauses. Every such path is an ordinary reduction. Paths compose by induction on the first path. A variable applied to arguments is never changed, nor is any lambda. When only agreement up to conversion is needed we may stop without looking at a divergent computation at all.

Call a term bare if it has no lambda. Start with expressions formed by application and product from variables, sorts and closed blocks

    λx₁:A₁. … λxₙ:Aₙ.b       n ≥ 1

where all annotations and the body are bare. Call this collection G. It contains all the finite stock and is closed under substitution of G terms for variables. Any path from G stays in G. Indeed a head block needs at least n arguments to give a product or a sort. Contracting those n leaves a G expression by substitution, with the remaining arguments still in G. Repeat along the finite computation. At a literal product both fields are in G. The proof is syntactic and uses no termination of other head runs.

Suppose a G term U has an ordinary sort p and is convertible to a product. Weak-head standardization gives a first product in G, with ordinary sort p by subject reduction. This suffices to use *some* formation rule. At a lambda an earlier proof may need a **different** second input q, available only on another expression convertible to U. A common reduct of these two expressions may already have unfolded partial applications under lambdas. The following tests address this issue.

## Second test. Record the two choices at a product

In ordinary typing decorate each occurrence in the **subject** of a sort by its axiom and of a product by its rule, recursively including both sides of applications and both fields of binders. The syntax of assignments and contexts remains undecorated. At introduction use an explicit decorated domain sorting, the decorated body typing and an ordinary sorting of its assigned codomain with the required product rule. Conversion compares just ordinary assignments. Thus every ordinary derivation can be decorated by generation and inversion, and decorations can be forgotten. Unlike [C017](../research/claims/C017.md) no codomain term is stored at a lambda.

A chosen subject reduction lifts to the decorated term, retaining all surviving labels and copying those on substituted arguments, and the resulting decoration derives the **same** assignment. Here are the proof details needed for nonfunctional rules.

* Weakening and simultaneous substitution work by induction on the decorated typing, supplying decorations at the image terms and using ordinary substitution on the undecorated premises. A product uses its original rule on the substituted fields. Introduction retains the original rule on the substituted domain and the ordinary substituted codomain. At a variable use the supplied decorated typing. At application and conversion use substitution composition and stability of conversion. In particular a valid change of context to convertible declarations transports the **same** decoration by using the same variables, with ordinary conversion at their typings.
* For a root redex at application invert the decorated function through assignment conversions. At the underlying introduction the two fields of the assigned product convert to the fields of the product used in application. Convert the decorated argument at the sorted written annotation, substitute into the decorated body, and convert to the original return. That return has a sort by product inversion and ordinary substitution. This step does not compare the labels of two convertible terms.
* For internal steps induct on typing. A change of argument in an application can change the assignment, restored by the same conversion to the old sorted return. A change of domain at either binder preserves its assigned sort and permits the context change above on the second field. At introduction transport the codomain sorting too, then convert to the original sorted product. At a product the old label is still justified. All other cases use the corresponding premise directly, transporting through any final conversion.

Head paths and [head factorization](../research/claims/C038.md#1-the-descent-test) work with these labels treated as part of the inert constructors. Explicitly, if a decorated term reduces to a labeled product then its first head product has the same root label and reduces to that labeled product. Likewise a head sort has the specified label. The commutation proof in C038 is unchanged because the projection of an internal step in a head contraction only uses substitution and compatible reduction, neither of which changes constructor labels. Ordinary weak-head paths also lift one step at a time.

## Third test. A finite comparison recording just the disagreements

Compare two decorated terms M,N of the **same undecorated shape and syntax**, with ordinary assigned expressions T,U respectively. Here even the undecorated sort names must agree in the subjects. Use the following inductive relation, without typing premises.

1. T ≡ U always suffices.
2. T ≡ p, U ≡ q for sorts p,q, and the two terms reach the same head sort by weak-head evaluation with axiom labels giving p and q respectively.
3. T ≡ p, U ≡ q, and the terms reach products with labels (p₁,p₂,p), (q₁,q₂,q) respectively. Require the relation for their domains at p₁,q₁ and for their bodies at p₂,q₂.
4. The terms reach lambdas with the same undecorated domain A. Require T ≡ Πx:A.B and U ≡ Πx:A.E, with the relation for their decorated bodies at B,E.

The relation is stable under changing either assignment by conversion, under prefixing matching weak-head steps to the subjects and under simultaneous substitution into both sides. The two substitutions can use different decorations of the same raw images, and act on the assigned expressions by the shared raw substitution. For substitution induct on the relation. Conversion persists, existing head paths still work and retain their root labels, and smaller witnesses transport directly, lifting under binders. Prefixing steps uses the concatenated head paths and leaves the smaller witnesses alone. No new test is required at a substituted argument.

**Lemma.** Two decorated ordinary typings of the same subject in the same context satisfy the relation at their assignments.

Use induction on the raw subject and generation. Variables have convertible assignments. Sorts have their axiom labels. Products supply the two rules and the inductions on their two fields. At lambdas use the body induction and the two introduction assignments. In each case absorb any conversions. At an application take the compared assignments of the function to be the two products used by the typings. Case 1 gives convertible instantiated returns by product injectivity. Cases 2 and 3 are impossible since no product converts to a sort. In case 4 project both product comparisons. Substitute the two decorations of the actual argument into the comparison of the lambda bodies. Prefix the head paths of the functions extended over this argument and the two contractions. Convert the resulting assignments to the two application returns by the projected comparisons. This completes the induction. In particular the witness is finite even when the two computations after supplying the argument can diverge elsewhere.

This is a refinement of the assignment comparisons of C026 and C045. A mere predicate on pairs of sorts would forget which input rules were used by a **particular transported typing** at product fields where the two outputs agree.

## Fourth test. Recover the prescribed ordinary sort on a product path

**Theorem.** In any pure type system and ordinary context Γ, if

    Γ ⊢D X:p         Γ ⊢D Y:q          X ≡ Y

then some W satisfies X ↝ W and Γ ⊢D W:q. Also Γ ⊢D W:p by subject reduction. There is no restriction to G here.

Choose a common reduct R. Decorate the typing of X and lift the reduction to a decorated R₁. This transports its typing at p. Use the ordinary typing from Y to get any decoration R₂ at q of the same term. The comparison lemma gives a finite tree for R₁,R₂ at p,q.

Prove the claim by induction on that tree, allowing any decorated predecessor X of its first term typed at the indicated first sort. In the first case the literal sorts coincide, so stop at X. The lambda clause cannot apply at literal sorts. In the sort clause X reaches that very head sort by factorization. Use the second label to type the sort at q.

In the product clause X reaches a first product Πx:A.B. Its label in the transported first decoration is (p₁,p₂,p). Indeed concatenate the path to R₁ with the head path in the comparison and apply **labeled** factorization. Its two fields therefore reduce with their decorations to exactly the first terms of the smaller comparisons. By decorated subject reduction along the head path of X itself, the two fields have the required decorated typings at p₁ and p₂. These are the same input sorts as in the comparison, even if another rule with output p exists.

Apply induction separately to A and B, the latter still under x:A. Obtain A ↝ A′, B ↝ B′ with ordinary sorts q₁ and q₂ respectively. Transport the latter typing by ordinary context change to x:A′. Now use the second label (q₁,q₂,q) to form Πx:A′.B′. This is the required path. The subarguments did not need to replace A by a shared reduct of the two compared domains before recursing on B.

The theorem extends to any **finite family** of requested sorts witnessed on expressions convertible to X. Apply it successively and compose paths. Previous sorts persist by ordinary subject reduction. It gives neither the second expression Y nor a common reduct as its answer. For [C026's application](../research/claims/C026.md) with p = 0 and q = 1 the path must actually compute to 0. If X is a variable applied to arguments, all requested sorts already agree. No reduction in its arguments is needed.

In particular a G expression with an ordinary sort can acquire every other prescribed ordinary sort in its conversion class while staying in G. We still need to establish R sorting there.

**Why finite?** A review control shows that in an infinite table even one conversion class need not admit all its possible sorts at once. Start in ★ with the [C018 seed](../research/claims/C018.md) at F = λt:★.★ → t. Thus Tᵢ ⇝ ★ → Tᵢ₊₁, each Tᵢ is an application, and T₀ has R sort ★. Add fresh top sorts qᵢ with no outgoing axioms, and just the new rules (★,★,q₀) and (★,qᵢ,qᵢ₊₁). A path from T₀ exposes n arrows with domain ★ ending in Tₙ. That application has ordinary sort ★ by ordinary subject reduction, product inversion and discharge of unused binders by ★ (or use the original table for this argument). It cannot have any qᵢ since an applied term's assigned sort must itself have an axiom by ordinary correctness at application. Thus the whole expression has precisely ★,q₀,…,qₙ₋₁ by formation and inversion. These finite paths realize every displayed sort separately. No one of them realizes all.

## Fifth test. Nested blocks, open declarations and assigned types

For the initial G one can recover R typings more directly. As review pointed out, in a closed block only bare local declarations are used and each inferred local assignment can be kept bare, hence normal. An ordinary choice convertible to it reduces to that assignment, preserving its requested sort. We now allow computations in the types of a block. This is where the fourth test does more.

### Syntax in layers

Give some ambient names natural number levels and call them protected. Rename bound names away from them. Define G₀ to consist of all bare terms. Generate Gₙ₊₁ by the following constructors.

* Allow variables, sorts, products and applications, with their usual scopes.
* Allow any consecutive block λx₁:A₁. … λxₖ:Aₖ.b, k ≥ 1, with each Aᵢ and b in Gₙ. Require the **whole block** to have only protected free names of levels at most n.

The xᵢ may occur as ordinary variables in later fields. An inner block starting in those fields cannot capture them. G₁ with no protected names is G. The classes increase with n by induction. Each Gₙ is closed under substitution of its terms for unprotected variables, since no such variable is free in a block as a whole.

Paths ↝ stay in Gₙ. For a head block of level at most n, the body belongs to Gₙ before substitution and takes the supplied Gₙ arguments for its unprotected parameters. As in the first test one must supply at least that many arguments for a head product or sort. At a product each field belongs to Gₙ. This proves the path assertion without assuming closure under arbitrary one-step reduction.

### Inference

In an R-valid context Γ fix available names containing the free names of the subject and closed under dependencies of their declarations. For a calculation at level n require that each available declaration belongs to Gₙ. In addition, for each available protected name of level j ≤ n require its declaration to belong to Gⱼ, using only protected names of levels at most j. Extra declarations outside the available set are unrestricted.

**Theorem.** If m belongs to Gₙ under these assumptions and Γ ⊢D m:T, then Γ ⊢R m:U for some U ≡ T in Gₙ using only the available names. In particular m has its exact R sort whenever T is a sort. For any prescribed ordinary sorting T:q one can also demand such a U with Γ ⊢R U:q.

For this last clause the returned U has an ordinary sort by correctness unless it is a literal sort. In that case T ↠ U gives U:q by ordinary subject reduction. In the other case apply the fourth test, obtaining U ↝ U′ with U′:q in D. In either case the chosen reduct belongs to Gₙ and adds no free names. The first assertion at level n sorts this reduct at q in R, since any assignment convertible to q reduces to it. Reduce the assignment of m to that same reduct. This proves the last clause at level n **after** establishing the first assertion at that level.

Prove the first assertion by induction on n and at a fixed n by induction on the grammar. A variable uses lookup. At a sort or product use ordinary generation, applying the two inductions at the product fields and extending by the new unprotected name with its original domain. A convertible assignment at a literal sort reduces to that sort. At application expose the first product of the inferred function type, which exists by conversion to the ordinary product. Both fields belong to Gₙ. Join the domain with the argument assignment and apply at the join, keeping the exposed codomain. This returns the latter at the unchanged argument, still in Gₙ by substitution. The join itself need not belong to Gₙ. Product injectivity gives convertibility to the ordinary return. At n = 0 there are no blocks.

For a block at level n+1 restrict the available names to the protected ones of levels at most n in the previous available set. This subset is closed under declaration dependencies. Keep Γ itself unchanged. Each declaration in use belongs to Gₙ. We claim that each remaining suffix of the block, with its preceding unprotected parameters added to Γ and the available names, has an R assignment **in Gₙ** convertible to its ordinary assignment. The suffix need not itself be a block allowed separately at level n.

Use induction through the consecutive introductions. At each one invert the ordinary proof to get the domain A:p, the body at B, codomain B:q and a rule (p,q,s). The domain has its exact R sort by level n, so extend by x:A. For the final body use the level n result. Otherwise use the shorter suffix claim. This gives a body assignment E in Gₙ convertible to B. As in the last-clause argument, use the fourth test for E and B and the first assertion at **level n** to get a reduct E′ in Gₙ with R sort q. Introduce with Πx:A.E′, again in Gₙ. Use conversion only in comparing that assignment to the ordinary one. This proves the suffix claim and the conclusion at level n+1. There was no strengthening of an open ordinary assignment.

### Consequence without numerical levels

Read a single expression with all its free names considered external. Allow variables, sorts, applications, products and consecutive lambda blocks. Require that each block as a whole use only external free names. Inspect its fields with the **same** external set for this test on blocks. Thus λx:A.λy:x.x with external A passes as one block, while in λx:A.f (λy:B.x) the inner block fails even with external A,B,f.

Apply the check separately to each declaration and to the subject. The external set is the whole preceding context at each expression. Choose levels in order, giving each variable a level large enough to contain its declaration and at least the levels of its dependencies. This is possible by finiteness of the parse and availability of every external name at its already assigned level. Choose a level for the subject last. Any ordinary context of this kind is R-valid by applying the theorem successively to its declaration sortings. The ordinary conclusion therefore has an R assignment convertible to the given one, hence by joining also an assignment below it. The prescribed R sorting in the theorem is up to conversion. For the expansion premise at the **literal requested type** one must separately check that type or otherwise obtain its R sorting. Context lengths are unrestricted.

## Sixth test. A dependent return can retain an inner lambda

From now on use G* for the unnumbered check of the fifth test, with free variables regarded as external. G* is closed under substitution of G* terms for free variables. No inserted block can contain a reference to a surrounding binder by capture avoidance. Every block already in the subject may still use only the external names, since it acquires at most the free names of the actuals. This proves the check by retaining the old parses and the separate parses of the images. As above, a head run to a product or sort completes every block it enters before stopping, so product paths preserve G*. These observations are independent of the numerical levels needed for inference.

Let K contain G* and close **on the right** by

    A in G*      B in K with x now external
    ──────────────────────────────────────
              Πx:A.B in K .

K is closed under substitution of G* terms for external names and under ↝. Exposing a first product in K gives a domain in G* and codomain in K. For a product reached from G*, its fields even pass G* with the binder counted as external where appropriate. If Γ has G* declarations and T in K has ordinary sort s there, then T:s in R. At a G* leaf use the fifth test. For the displayed clause invert the ordinary product rule and recurse, extending the G* context by x:A. This is a structural argument on the written product, without choosing the sort of a converted return by functionality.

**Subject theorem.** In such a Γ consider any ordinary derivation of m:T. Require just that

* every domain annotation of a lambda or product in m passes G* **when read separately**, and
* each actual argument of every application in m passes G* **when read separately**.

There is an R assignment U for m in K with U ≡ T. For any requested ordinary T:q the assignment can be chosen with R sort q.

Induct on m by ordinary generation. The variable and sort cases use lookup and axiom, and at products use the exact sort conclusions on both fields. The binder's domain passes G*, so the body context qualifies. At application expose the first product of the inferred function assignment. Join its domain with the inferred argument assignment and retain the codomain. Its substitution at the written argument belongs to K by the second condition. At introduction λx:A.b the ordinary body assignment B has its required sort q. Obtain an inferred E in K with E ≡ B. The fourth test as used in the fifth gives a reduct E′ in K of ordinary sort q, and therefore of R sort q by the preceding paragraph in Γ,x:A. Introduce with Πx:A.E′ in K. The same last argument about prescribed sorts applies separately to the final result.

In fact when the chosen exposed codomain does not mention the parameter, omit the G* requirement at that argument. An R assignment convertible to the required domain suffices there. More generally one can test membership of the instantiated return in K directly. This version is a sufficient calculation with the indicated choices.

For a dependent example work in ★ with

    f : Πw:(★ → ★).w ★
    m = λx:★. f (λy:★.x) .

The whole m fails G*. Its sole argument passes G* with x considered external. Before abstracting x the inferred assignment is (λy:★.x) ★, sorted by the G* theorem. We can keep this expression, giving

    Πx:★.(λy:★.x) ★

in K. It fails G* because the return still mentions x inside the inner block. The context extension preserved the actual argument in the result. No specialization of its parameter to a constant family was assumed. If f were instead declared at (★ → ★) → ★, the same written subject would have an independent return, the simpler possibility suggested in review.

## Seventh test. The contraction leaving this class

Write H for the raw subject class of the sixth test. Equivalently, start from variables and sorts, allow applications with function in H and argument in G*, and allow both binders with domain in G* and second field in H. All free names count as external at **each new G*** test. The equivalence follows since the G* check is inherited by subterms when their outside names are treated as external. In particular all the trees of the [seventh stock test](2026-12-15-applicative-generators.md#seventh-test-directly-use-the-finite-stock) belong even to G*.

H is closed under substitution of G* terms. Therefore a root contraction in H stays in H. So does a contraction reached through only function positions and the second fields of lambdas and products. In particular every finite weak-head run stays in H. From ordinary typing in a G* context each of these reducts has a reduction-only assignment convertible to the original. At a literal sort the original sort is exact.

For a precise test of a G* expression, take the **maximal consecutive lambda chains**, continuing through the immediate body when it is a lambda. No reference inside a chain, including its annotations and all syntax below it, may be bound outside that chain by a binder internal to the expression. This condition is equivalent to the parse check. Joining eligible consecutive lambdas only relaxes the free-name condition and keeps the checks at inner blocks.

Suppose a step from H leaves H. Along its position, enter the first argument or domain field. The expression there passed G* and now fails it. In that expression consider the contracted redex

    (λz:C.b) a .

Then all the following are necessary.

* The redex has an ancestor binder on a variable u **within this argument or domain field**. The argument a uses that u freely.
* The body b starts with another lambda. Somewhere within this second lambda, possibly in its annotation, there is a reference to z.
* After the step this second lambda is separated from the binder of u. Either the latter is a product binder, or the route from that lambda binder to the second lambda is no longer entirely along immediate lambda bodies.

In fact this is an exact test for loss of G* in the chosen field. To prove necessity take a newly offending reference under a lambda, referring to a binder in the field but outside that lambda's chain. If the reference and binder both lie in the old body, or both in the argument, their common path inside that part has not gained an interruption. If they are outside, or the reference remains in the body with an outside binder, the same path was already interrupted whenever it is interrupted afterwards. Deleting a redex on the path does not insert a non-lambda constructor. A reference to an outside binder from a copy of the argument can already have had no offending lambda inside the argument. A lambda above the redex on the path to it was present before. Consequently a lambda **in b** has come to enclose this reference from a. Capture avoidance ensures that the binder of u is outside the redex. The substituted occurrence of z had to lie under that lambda. As the field passed G*, any such lambda had to be part of the original chain starting at λz, so b starts with the second lambda as claimed. Conversely these conditions give a reference to u separated from the second lambda's chain in the output. No typing premise was needed.

For a control in ★ use

    P = Πu:★.Πw:u. ((λz:★.λh:z.★) u) w
    t:★ → ★ .

Then t P passes H. Contract the displayed call at u leaving the call at w in place. The new argument of t fails G*, since u is now used in the domain of λh:u. The result still has R sort ★, as is seen by lookup at w and ordinary product formation with the displayed R introductions. One more step gives t (Πu:★.Πw:u.★), back in H. This illustrates both the exact position of the loss and the insufficiency of one failure of the syntax test.

## Eighth test. Leave no following argument waiting

There is a cofinal reduction calculation in which leaving H requires an **undersupplied** lambda chain. For an expression t define t° using all annotations.

* Recurse in the fields of a product or lambda. Variables and sorts are unchanged.
* For an application flatten its entire left spine, writing h a₁ … aᵣ with h not an application, r ≥ 1. First do the calculation recursively on h and on the individual arguments. In the resulting head count all consecutive lambdas, say k. Contract the first min(k,r) of them with that many arguments, as a **single group**. Keep the trailing arguments if any. Do not repeat on a newly exposed application.

This is finite structural recursion. A group of size zero does nothing. Count k after the recursive work, since that may have extended the lambda chain. At the time of any group in this bottom-up calculation its spine is maximal in the whole current expression. Indeed all recursive calls are at a binder field, an argument, or a nonapplication head. In the last case any subcalculation doing contractions is within a field of that same retained binder. No outer group has yet altered any of these surrounding positions.

We have t ↠ t° and t⁺ ↠ t°, with + ordinary complete development. For the second assertion induct on the same decomposition. In an original spine with lambda head, + contracts just the first call after developing the body and all arguments, retaining any trailing arguments. By induction and substitution proceed to the corresponding first call's result with the ° computations in the subterms. Now contract the rest of the group. A nonlambda head in the decomposition has no root call in + and stays a nonlambda. The binder cases are compatibility. Consequently the iterates of ° are cofinal for **all** reduction requests. Indeed the ith complete development reduces to the ith ° iterate by monotonicity of +, and complete developments are cofinal by [C007](../research/claims/C007.md).

Consider a group entered while the whole term is in H. Outside any checked argument or domain field every individual root step of the group stays in H. Inside the first such field the old field passed G*. If r ≥ k the full group also preserves G* there. The block and all its arguments occur within this same field. No lambda remaining in the block body can contain an occurrence of a removed parameter, since it was not in their maximal consecutive chain. Thus substituting the arguments cannot insert any reference across a surviving lambda in the body. Lambdas inside arguments never capture a binder on insertion, and references to a binder above the group, if already under another lambda in the argument, would already have violated the old check. Equivalently, inspect the reference paths of the seventh test for the simultaneous substitution. This proves preservation after the group, including with trailing arguments.

If the group leaves H it therefore has **0 < r < k**. The expression replacing the entire spine is a lambda with no following argument. A reference from one of the r arguments has been copied below a surviving lambda of this chain, to a variable bound above the group within the checked field. That lambda and the binder supplying the variable are separated in the sense of the seventh test. This follows by the same reference argument applied simultaneously to the first r parameters. No later lambda outside the original chain could have referred to any one of them.

### Consequence for a permanent loss

In the finite tables of the [stock theorem](2026-12-15-applicative-generators.md#seventh-test-directly-use-the-finite-stock), a failure implies a closed tree of R sort e with an iterate of ° having no R-typable reduct. This follows by applying cofinality to the bad product request. The tree begins in H. Its computation to that iterate, observed at group boundaries, must leave H by the preceding undersupplied case. Otherwise the ordinary sort e at the iterate would give its exact R sort by the sixth test. One may choose the **last** exit before the bad iterate. The term immediately before this group still has R sort e. There is no claim that the very next term loses it, or that this particular copied reference survives in every later reduct. The paired-binder control prevents assuming a resulting display.

There can be an irreversible departure from H even in a harmless normalizing example. In ★ with k:(Πx:★.Πy:★.★) → ★ use

    k (λx:★.(λz:★.λy:★.z) x) .

The closed internal block and the outer one satisfy the check. There is just one argument for its two lambdas. In the result k (λx:★.λy:★.x) there is **no separation**, as the outer and new lambdas are consecutive. To force separation, instead insert a neutral call between them. With f:(★ → ★) → ★ and k′:(★ → ★) → ★ take

    k′ (λx:★.f ((λz:★.λy:★.z) x)) .

This starts in H and one group gives k′ (λx:★.f (λy:★.x)), which is normal outside H. Both terms have the same R sort ★ by the written declarations. This last control also explains why one cannot infer closure under substitution of arbitrary H terms from the sixth test. Substituting this entire new argument for a variable in the checked argument position of k′ would require G*, even though the inserted argument on its own passes H.

### Both branches of the head test

Every term of H has a finite escape from the [two-branch test](2026-12-14-head-provenance.md), even without typing. Indeed at a first displayed product in H the displayed λh:X.b is itself an argument, hence in G* with its own external names. Its X and the optional identity annotation Y lie in G* as well. Start from either. Give its external names level zero and choose some finite level n containing it. Its first product when reached belongs to Gₙ. At a display there the lambda at h starts a new block after application of k and its body is an application. Thus X at this new display is in Gₙ₋₁. A displayed identity lies even inside that body and its annotation is also in Gₙ₋₁. With n = 0 neither display can occur. Hence every continuation runs out of displays in bounded depth. This includes a failed head exposure as a mismatch in the mathematical test and gives no algorithm for detecting divergence. In fact for an ordinarily sorted starting term that is ready, the demanded child head products exist by generation.

A successful test in ordinary typing could therefore only occur outside H. In the closed stock representation, a reduct with a successful display tree would require leaving H, since its first product has no R-sorted reduct and that loss persists under surrounding products. This does not exclude success outside the class.

### The exit is forced in the next grouped iteration

Independently suggested in review, a stronger necessity uses [C006 projection](../research/claims/C006.md#parallel-projection). Among H reducts of the bad closed tree choose T minimizing the number j of parallel steps to an expression with no R-typable reduct. At least one finite route exists and j ≥ 1 by the sixth test. Every H reduct V of T has exactly the same minimum. Indeed project the j steps along T ↠ V to obtain j steps from V to a reduct of the bad endpoint. The other inequality is minimality.

From V follow one step of such a shortest route, to P. **No reduct of P belongs to H**. Otherwise project the remaining j−1 steps along the reduction to that H expression to contradict minimality. The triangle law gives P ↠ V⁺ and we proved V⁺ ↠ V°. Thus every such V must have an undersupplied exit in its very first grouped iteration, and neither V⁺ nor V° has any way back to H. This is a conclusion about the syntax class. Only the endpoint after j steps is required to lose every R typing below it. The second normalizing control demonstrates the distinction even for a permanent exit from H.

## Outcome

The prescribed **ordinary** sort can always be recovered by finite product paths. This covers arbitrary specifications. For expressions meeting the subject check, the corresponding R inference keeps dependent returns, with no bound on the context or on the number of head contractions. An unrestricted proof would have to handle the copied binder reference after an undersupplied group, or find a way to bypass an unsafe sorting despite that copy. The head test has a finite escape on H, but the normalizing control rules out a claim that H is closed under all reductions. The first exit is not a witness for the two-branch test.

**Historical EP remains open.** Nothing here changes the separate refutation of the printed rule. These are informal arguments. One independent reading checked label transport and comparison and supplied the infinite-table control. Another checked the block inference, extension to dependent returns and the exit calculation, and proposed the minimal parallel distance argument. No kernel verification of the new results is claimed.
