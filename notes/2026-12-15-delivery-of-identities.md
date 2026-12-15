# Where did the applied identity enter the computation?

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7720516900) · [Problem](../research/problem.md)

**Historical EP is open.** In any infinite successful tree both unready annotations must come through [failed ordinary application tests](#third-test-leave-just-one-parameter-open). On the identity side a later argument fails a second time [as a function](#sixth-test-a-later-argument-must-actually-be-applied). There is a [restriction on the original syntax](#fifth-test-more-than-an-occurrence-in-an-annotation), even with repeated copying. [Finite controls](#seventh-test-how-much-is-forced-by-both-failures) meet the two application failures at every level. These are ordinary arguments.

## Plan before investigation

Assume an ordinarily sorted input has the infinite [two-branch display](2026-12-15-use-both-annotations.md#fourth-test-pull-a-whole-infinite-tree-back-through-a-substitution), abbreviated P below. At a new wrapper application the receiving function has an open product available even though the supplying identity can have an unready written annotation. Track the choice of actual argument at each intervening application, starting at the argument that is a **literal identity in the original syntax**. Include aliases, partial application and dependencies on previous arguments. Can the open typing force a finite escape by erasure or descent in the original proof?

Check the earlier [two-step exclusion](2026-12-15-opening-a-head-proof.md#at-least-three-head-steps), [direct descent](../research/claims/C040.md), [wrapped calls](../research/claims/C046.md), [open receiver](../research/claims/C052.md), and the [dummy binders](2026-12-14-head-test-limit.md). The target beyond the display is still [transport of applications in dependent types](2026-12-15-actual-applications.md#outcome-and-next-question). Stop this approach after at most eight unsuccessful tests.

## First test. Force only the current head

Fix any specification. Write D for ordinary typing, ≡ for β conversion, ⇝ for deterministic weak-head evaluation and I(Y) for λz:Y.z. Ready means reaching a product by ⇝. The property P asks that the first product have codomain

    Πk:Z.k (λh:X.h a)          or          Πk:Z.k (λh:X.(I(Y) h) a)

and that the test continue at X in the first case, both X and Y in the second, to every finite depth. The arguments a are arbitrary. All statements about a smallest witness are conditional on existence. Count constructors in the term with all annotations, imposing no bound on the typing context. A term with P and an ordinary typing has an ordinary sorting by the argument in [the seventh shape test](2026-12-15-sort-occurrences.md#seventh-test-both-head-branches-and-paired-binders).

Here is the observation that makes an arbitrary number of previous arguments possible. If x:A is in scope and a has type A there, replace just the head in

    x r₁ … rₙ     by     a r₁ … rₙ .

This preserves the ordinary assignment of the application even when the rᵢ themselves contain x. Give a each assignment used at x by lookup generation and ordinary conversion. A nonliteral requested assignment has a sorting, and a literal sort convertible to A admits either the same conversion or is already A. For that last case use the sorting of A from validity and subject reduction. Replay the applications, whose result types depend on the unchanged arguments. No substitution in a later argument or in the declarations is needed. This operation by itself has no claim to preserve conversion of subjects.

For example, suppose an open computation with x:A has reached

    x r₁ … rₙ I(Y)

with Y unready. Even after replacing the first x by a, the prefix ending just before I(Y) cannot head-reduce to a lambda λu:L.b whose open body reduces to a term containing (u h) c with h a variable. Such a lambda has L convertible to a product with ready codomain by [the open receiver argument](blocked-calls.md#when-an-open-codomain-is-ready). But typing its application to I(Y) makes L convertible to Πz:Y.Y by lambda generation. Project the codomain conversion and remove the weakening to get readiness of Y, a contradiction. This remains true if the computation returns to x with other arguments and one replaces the head again in that prefix. It is important that the prefix itself is under inspection. One cannot generally perform such a change under an arbitrary dependent argument position.

## Second test. An entire head computation

Take a smallest ordinarily typed W with P. It is not a product, since one of the smaller selected annotations would do. It cannot have another final head shape. In particular it is an application.

Use a current expression and a stack of arguments, next argument first. Start at W with empty stack. Maintain over the original context an ordered list

    x₁:A₁ := d₁, …, xₙ:Aₙ := dₙ .

In this list Aᵢ and dᵢ are written using only earlier variables. A colon-equals is **not** a new conversion rule. All ordinary typing tests forget the definitions. Demand that Aᵢ be sorted and that dᵢ have type Aᵢ in the prefix as written. Expansion means simultaneous realization, replacing the newest variable first and so on down to the oldest.

* At f d push d and continue at f.
* At any defined variable xᵢ currently in focus continue at dᵢ without changing the stack.
* At a lambda λx:A.b with d on top of the stack, test whether the current context gives d type A in D. If so, remove d, add the fresh definition x:A := d and enter b. Rename the new binder and its occurrences freshly even on a repeated visit. If the typing fails, stop with this pair.
* Stop at any other expression.

Every successful instruction leaves a D-typed current expression, each pending argument separately D-typed and all definitions valid. Initially use the given typing. At an application use generation, at a variable use weakening of the defining judgment, and at an abstraction use the written annotation and body judgments from generation. Older expressions on the stack need only weakening. There is **no invariant that the whole unexpanded stack types**. At every step the fully expanded state, with arguments applied in order, is exactly the concrete head state. A push or lookup leaves it unchanged. Entering a lambda implements one head contraction, by composition of substitutions. The expanded state is therefore ordinarily typed by subject reduction. At a stop for failed typing the expanded d has exactly the expanded A as a D type, by inversion of the concrete application and conversion to the sorted annotation.

Only finitely many instructions are needed until the first product or a failed typing. The concrete run has finite length. Between contractions or after the last one, lookups and pushes search a finite syntax with acyclic definitions. For instance order the current focus first by the largest index of a definition occurring free in it, then by its size. Lookup strictly lowers the first coordinate, and a push decreases size without increasing that index. An empty set of indices has value zero.

**At least one typing test fails.** Suppose instead that a product is reached. Its stack must be empty. The focused product and all right sides of definitions are proper subterms of W up to renaming of the free variables and freshening of binders. Indeed all code comes from the syntax by entering children, apart from lookup which reuses an older argument. The initial application forces at least one push. Every such subterm, including any part under additional binders, fails P by minimality and ordinary generation. These renamings do not create P.

On the other hand the product with its definitions expanded satisfies P. Undo the substitutions one at a time, undoing that of x₁ first. At each stage the preceding expression is a literal product, ordinarily typed in the prefix by the ordinary substitution lemma applied to the later definitions. By [reflection at a ready expression](2026-12-15-use-both-annotations.md#fourth-test-pull-a-whole-infinite-tree-back-through-a-substitution), success after substituting dᵢ implies success before or a proper successful subterm in dᵢ. The latter is impossible. Thus the unexpanded product satisfies P, a contradiction. This proves the claim without counting any of the newly instantiated terms.

## Third test. Leave just one parameter open

A more precise test applies without minimality. Follow a finite path doing weak-head evaluation and, on reaching a product, selecting a subterm in its own scope to continue. In particular we can follow either branch of the display. Do not do unrelated reductions inside arguments. At a particular contraction on this path write the concrete state as

    ((λx:A.b) a) d₁ … dₙ .

All the expressions here are at their current values, including all previous substitutions. Write Γ for the current context. In particular Γ ⊢D a:A. The **open test at this contraction** is existence of any ordinary assignment in Γ,x:A to

    b d₁ … dₙ

with each trailing dᵢ weakened from Γ. This condition differs from the separate matches of the second test. All other contractions will be performed as ordinary substitutions.

### Following one occurrence

For the next statement track origins in the original input, with each use of the same binder on the path a separate event. A surviving literal identity I(Y) at an argument or an identity used as a wrapper comes from a literal I(Y₀). A surviving lambda cannot have been reduced inside. A substitution from outside that lambda cannot supply its bound variable as the whole body. Following a copied lambda into its supplying argument, if necessary through several aliases, therefore gives the asserted origin. Its annotation is an instance of Y₀, up to renaming into the current scope. This uses just the [actual origin property](2026-12-15-use-both-annotations.md#the-actual-origins).

Suppose a path from an ordinarily typed input ends at a product containing

    (I(Y) s) t

as a subterm. No special shape is needed of s,t. Suppose at the source of this copy

    Y₀ ⇝ x r₁ … rₘ

with x a lambda parameter of the input. The length m may be zero. If this x is never supplied along the ancestry of the occurrence, the same head would persist, contradicting readiness of Y by ordinary generation at the two applications. Choose the particular contraction supplying x on that ancestry. **The open test at this contraction must fail.**

To prove this, assume the test succeeds. Follow the rest of the actual computation starting at the typed open state of the test. Keep x free. When x itself reaches the head, replace only that head by a, weakening past any new binders. Repeat ordinary head contraction at all other redexes. Expansion of x by a on the entire open state recovers the actual state. A head replacement needs no actual step and preserves the current ordinary assignment by the first test. An ordinary head contraction is matched by one actual step and preserves typing by ordinary subject reduction. Use fresh binders throughout. Between two actual steps one head replacement suffices since a contains no free x.

At a subterm selection trace the same position in the open product. Its typing in its own open context follows by generation. There is one qualification. The selected position could lie in a copy of a substituted for x, or be x itself in the open term. In this case the actual selection would discard the entire surrounding syntax for code from a alone. No descendant in that code could retain the distinguished occurrence from the **body** of this contraction with this binding of x. The remainder of the path uses only the selected expression, without any supply from its ambient context. Thus this case cannot intervene on the chosen ancestry. This argument concerns positions of origin, even when a contains another copy with identical printed syntax.

More explicitly one can put a mark on the ancestral identity in the body at the cut. It may already have been copied by prior steps, in which case keep the mark on the chosen copy. A later substitution can copy or erase marked code. Replacing the distinguished x by a at the head cannot introduce a mark, and a selection going into such an image loses all marks. Expanding x in the open simulation preserves the locations of marks outside the inserted images. The marked identity in the final actual subterm therefore comes from an identity in the open product. Both enclosing application nodes are present there too, since a missing node would place the mark inside an image. In the open copy the annotation still evaluates to x with a stack. Indeed all surrounding substitutions except that for this very x preserve the original head path of Y₀. No internal computation can have changed the annotation with the marked identity surviving. On the other hand, ordinary typing of the two applications in the open product forces the identity annotation convertible to a product. This contradicts a variable head and proves failure of the test.

The proof only tracks one supplied occurrence. It permits arbitrary duplication, applications to further variables and changes of product scope on the way. It imposes no freshness or normality restriction on the rᵢ or dᵢ beyond ordinary binding conventions.

### The precise domain conflict

Already n ≥ 1, since otherwise the body typing gives the open test. Take the least i with no D typing of b d₁ … dᵢ under x:A. For **every** D assignment T in that context to the preceding prefix we have, writing V for some ordinary assignment to dᵢ in Γ where needed, the following description in the original specification.

1. Either T ⇝ x s₁ … sₖ for some k ≥ 0 and T[a/x] is ready,
2. or T ⇝ Πz:E.G with E[a/x] ≡ V but E not convertible to the weakening of V. In this case every reduct of E contains x.

Indeed substituting a gives T[a/x] as an assignment of the concrete preceding prefix. Generate the function product and argument typing dᵢ:V of the concrete application. By [common domain](../formal/FrontierResearch/SortPaths.lean#L90-L92) every other ordinary assignment of that same function, including T[a/x], reduces to a product whose domain reduces from V. This uses no uniqueness of types. If T is unready, only the indicated head can account for the new product. If it is ready, product injectivity gives the stated agreement after substitution. Before substitution, agreement would allow application by ordinary type conversion at the sorted domain. If E had a reduct avoiding x, the same reduct after substitution would give that agreement already. In either case every reduct of T still contains x, by confluence with its head form.

In fact the same conclusion applies by running the path and the open test after **erasing every sort to ★** in any specification. The third test still forces failure there because the marked variable head and the eventual double application survive erasure. The least i might change under erasure. In particular the failure identified here goes beyond a disagreement about which of several sort names to assign. It concerns the actual argument of an ordinary call.

### Consequence for the infinite tree

At a successful input P there is a path with infinitely many wrapped displays for which the **two** written annotations originated unready, by [the joint choice argument](2026-12-15-use-both-annotations.md#the-actual-origins). For the identity annotation Y at each such display, its source head x has to be a supplied lambda variable. Every one of those occurrences therefore requires a failed open test at its own ancestral supply, of the form just proved. A particular contraction may supply more than one occurrence. To get arbitrarily late failures restart the joint choice argument in the current ordinarily sorted expression after a finite prefix. One can take a finite extension reaching such a display, then restart at a successful child, and so on. This gives infinitely many distinct failing contractions along a path. The origin used in the test is relative to the restart, with its ambient variables held fixed. Failure of an open test depends only on the concrete contraction, the argument list there and the current context.

Thus if the open test never fails, or fails only finitely often on every such path, there is a finite escape. This is an exclusion for whole paths, including computations with arbitrarily many intervening head calls.

## Fourth test. The receiver also forces failure

The **same** conclusion holds at the variable heading the source of X in λh:X.(I(Y) h) c. Here mark the lambda binding h on its ancestry. If its original annotation heads to a supplied x, do the open simulation at that supply. The marked lambda in the final open product has annotation X′ heading to x. Read the three alternatives for its body.

* A direct h c would force X′ ready already.
* A literal wrapper in the open body would do the same.
* The only new wrapper possible when supplying a for x is an occurrence (x h) c′ before that substitution. The application nodes and h cannot come from a, which was supplied outside the fresh binder of h. If the identity lambda is present before substitution it is already an identity by freshness of its own parameter.

In the last case, ordinary generation at x h makes X′ convertible to a term avoiding x. Indeed the declaration of x in the open simulation predates x and can be reduced to a product by confluence with the product assigned at this call. Its domain does not contain x and is convertible to X′ by generation at h. The conversion is read under h by weakening. A variable head x cannot convert to such a term. This contradicts the open simulation in every case.

Consequently at each joint choice above there are **two** requirements of failure at trailing arguments, one on each ancestry. No assertion of distinctness of the two supplies within one display is intended. Both requirements concern ordinary applications even in ★.

## Fifth test. More than an occurrence in an annotation

There is a restriction on the original finite syntax, independent of the lengths of the intervening stacks. Work in ★ by erasure. Fix the original binder λx:A.b of one of the two head variables in the preceding tests and the source lambda in b that survived. Call that lambda marked. Its domain evaluates at the head to x with some stack. Add marks on **any** other disjoint lambdas in b with this property. Include their entire bodies and annotations inside the marks.

**Claim.** Some occurrence of x is outside all marks. In fact there is a maximal subtree avoiding the marks altogether which has x free in **every** reduct. Take maximal here among subtrees disjoint from the marked positions and their interiors. In particular any finite number of disjoint such lambdas, even with arbitrarily many occurrences in them, cannot account for the whole dependence on x.

Suppose otherwise. Reduce those finitely many maximal subtrees independently to x-free reducts. Leave the path to each mark and the entire marked code unchanged. This gives an ordinary typing under x:A by subject reduction. We explain why the only possible position of a mark is now on the path to a lambda which must be consumed before the next product. The explanation also applies to the original paths, since they did not change.

First, for x-free code in a context with all declarations avoiding x, any ordinary assignment has a reduct avoiding x. Add a second variable x′:A before the declarations subsequent to x. Compare the two weakenings/renamings of the proof, one with x unchanged, the other with x sent to x′. They type the same code in the same context. Ordinary uniqueness in ★ and confluence give a common reduct. The second assignment used no x. The argument works below further x-free binders.

Induct on the syntax outside marks, requiring all additional declarations in the context to avoid x. Either there is no mark, or the following statements hold.

1. There is just one mark. It lies only through lambda bodies and application function positions. Starting at the mark put a counter at zero. Moving out through a lambda body increases it by one, and moving out through an application function decreases it by one, permitted only at a positive counter.
2. For final counter r the assignment is convertible to a product with r leading binders of x-free domains, followed by a further binder whose domain heads to x. The r domains may depend on the preceding binders. The last assertion uses the head in the scope of those r binders.

At a mark this is just lambda generation. Such a product can neither convert to a variable spine nor have a reduct avoiding x. The product prefix persists and the inner domain's head x persists up to further reduction by confluence. The claim about x-free assignments was proved above. Now check the constructors.

* An annotation required to have a sort cannot contain a mark by induction. The same applies to a product's domain and then to its codomain in the x-free extension. A lambda body with a mark adds the written x-free domain. No induction under the domain of a **marked** lambda is needed.
* At an application, a marked argument has an assignment of the product form in part 2. An unmarked function has an assignment with a reduct avoiding x, so its exposed domain can be taken x-free. A marked function has first domain either x-free or headed by x. None can accept that marked argument, by product injectivity and confluence. Thus the argument is unmarked and x-free.
* A marked function at counter zero cannot accept this argument either. Its first domain heads to x, whereas the argument has an assignment with a reduct avoiding x. At a positive counter instantiate the remaining product prefix with the x-free argument. This keeps the required domains x-free and preserves the final head x. Thus both assertions hold with counter decreased by one.

Return to b as originally written. Only the path to the surviving mark now matters. With r extra distinct fresh variables appended, b reaches that marked lambda by head steps, with substitutions in it. Prove this by following the counter induction. At an enclosing lambda consume the first fresh argument. At an application use the induction for the function with one more fresh variable, replacing that first variable by the written argument throughout its head path. This is a raw statement valid with arbitrary arguments also at the other positions by substitution. A smaller stack cannot reach a product first, since adding arguments to a computation ending in a product never exposes a lambda. With a longer stack the marked lambda itself is consumed before reaching any product. The stack arguments from outside b cannot contain a descendant of the chosen mark. The function path just proved does not duplicate the marked lambda into a side argument, since all prescribed arguments are unmarked. Hence no such copy can survive to the display. This contradiction proves the claim.

For this static test one may take just the surviving lambda, with no extra marks. If in the original input every lambda variable heading the annotation of a literal identity occurs only inside that identity, the whole infinite tree is excluded, without testing any actual computation of a supplied value. The same reasoning works separately for the receiver. The stronger disjoint version permits a variable confined to several such lambdas.

## Sixth test. A later argument must actually be applied

Keep the **identity** mark of the third test at one concrete contraction. Strengthen the failure of the open test. Among the trailing dᵢ there must be one with the following properties in a simulation leaving x open.

* As an external argument it fails the ordinary typing requested when it is consumed by a lambda.
* Later it reaches the head with a nonempty list of arguments from within the computation, carrying a descendant of the mark. The value dᵢ itself must evaluate to a lambda.
* Replacing the open variable for this external argument by dᵢ at that head, with just the internal list, fails **every** ordinary assignment. Before the replacement the variable applied to that same list is ordinarily typed. After realizing the open variables the application of dᵢ has an ordinary typing.

The two requirements of failure concern opposite uses of the same dᵢ. First it is the argument, later the function. The latter is a failure of typability of an application, even allowing arbitrary ordinary conversion. We specify the simulation because the list and open context can depend on earlier arguments.

### Proof

Start with the typed focus b in Γ,x:A and keep the weakened external arguments d₁ … dₙ **separate**. Treat all applications in the focus as internal. Require the whole focus including these internal applications to be ordinarily typed at some assignment. At every stage the current focus fully realized and then applied to any remaining external arguments must be the actual term at this position of the path. Keep x assigned the external value a for realization. Proceed as follows.

1. Perform ordinary head steps in the focus, and replace x in head position by its value as in the first test. This retains both requirements.
2. When the focus is a lambda with external dⱼ next, consume it. If dⱼ has the written domain as an ordinary type in the current context, substitute it. Otherwise keep the parameter as a fresh yⱼ at the written domain and enter the open body. For realization give yⱼ the value dⱼ. Body typing uses generation and needs no typing of dⱼ in the open context. The current context with the new binder is D-valid. On realization this is the actual contraction. The new value has the realized type by generation and conversion in the actual computation.
3. At a head yⱼ with its internal arguments try replacing **just this head** by dⱼ. If the resulting focus admits any ordinary typing in the open context, continue there. The fully realized state is unchanged. The previous assignment need not be recovered, which is why we keep the external stack separate. Stop if the resulting focus has no D typing.
4. At a product the external list must be empty. Follow any prescribed selection as in the third test, with the intervening binders added in the open context and their realizations in the actual one. These new variables remain fixed. Selections entering the image of x or a yⱼ cannot be on the marked ancestry, because **all** those images came from outside b. None carries the mark.

The simulation runs along the finite path. Each replacement at a head has image in the original context Γ, so cannot be followed immediately by another such replacement. A lambda with no arguments, a sort or a rigid head cannot block a path reaching the prescribed product. If there were no stop in step 3, the final open product would retain the marked identity and its two applications. The annotation still heads to x, impossible as in the third test. This is the point that specifically uses the identity mark. With a receiver mark alone a withheld yⱼ could itself become the wrapper.

At the stop, write the open focus yᵢ r₁ … rₗ. It contains a copy of the mark on the chosen ancestry. Indeed the current external list and the images for realization have none. Thus some rⱼ contains this copy, and l ≥ 1. The actual path must consume at least one argument to reach a product, so dᵢ head-evaluates to a lambda. The failed replacement gives exactly the stated failure for dᵢ r₁ … rₗ. The concrete application is typed by generation, even with some external arguments still pending. This proves all three assertions.

In particular an active identity mark cannot come from a head x supplied with only passive trailing arguments, where it suffices here that none reaches a lambda on its own. The same exclusion applies if the later applications admit some open D assignment even though the earlier argument typings fail. No R subject reduction is used.

## Seventh test. How much is forced by both failures?

In ★ there are inputs of arbitrarily large finite depth that meet the two tests together at **every** continuing display. They have R sort ★. Both marked annotations can start with a flexible variable applied to a lambda. The control also distinguishes the roles of a later applied argument and a later argument used just as a wrapper.

Put U = (★ → ★) → ★ and i = λz:★.z. Start with W₀ = ★ → ★ and B₀ = ★. Given Wₙ ↠ ★ → Bₙ, with Wₙ and Bₙ closed of R sort ★, set

    a  = λf:★→★. Wₙ                      T = a i
    X  = x i                              Y = y i
    G  = λx:U. λv:X→T.
           Πq:★. Πk:((X→Bₙ)→★). k (λh:X.(v h) ★)
    F  = λy:U. λw:((Y→Y)→★). w I(Y)
    D  = G a

    Wₙ₊₁ = F a D
    Bₙ₊₁ = Πk:((T→Bₙ)→★). k (λh:T.(I(T) h) ★).

All abbreviations use capture-free insertion, with X and Y written in the indicated scopes. T has R sort ★ since a:U and i:★ → ★. It reduces to Wₙ, hence to ★ → Bₙ. Under x and v the application v h has type T. Reduce that assignment to ★ → Bₙ to obtain the body of the displayed lambda at Bₙ. Thus G has type Πx:U.(X→T)→★ in R. Similarly F has type Πy:U.((Y→Y)→★)→★. The two actual assignments agree literally at (T→T)→★ for the second argument of F. This proves Wₙ₊₁:★ in R. In Bₙ₊₁ the identity applied to h has type T and the same calculation gives Bₙ₊₁:★ in R.

The four head steps of F a D give ★ → Bₙ₊₁. Both children are T, which takes a head step to Wₙ. Thus every path continues for n + 1 displays from Wₙ₊₁ before failing at the codomain ★. Check the actual obstructions at one display.

1. On supplying y, keep y open instead. The pending D has type (T→T)→★, whereas w requires (Y→Y)→★. These differ even up to conversion, since Y is headed by y and T exposes a product. Put w at its requested type and continue. The focus w I(Y) fits. But D I(Y) fails ordinary typing for exactly the same reason, using uniqueness in ★. Thus the two failures in the sixth test use the same external D at this point. The argument of D would carry the mark.
2. On supplying x in G a I(T), leaving x open makes the pending I(T) fail at X→T, since T is ready but X heads to x. Retaining v as a fresh variable reaches the open product in G with no further head demand on v. The value I(T) occupies the wrapper position only. This verifies the reason to restrict the sixth test to the identity mark.

The occurrences of y outside I(Y) and x outside λh:X.(v h) ★ are visible in the two preceding domains. The example uses a new finite term for each depth. It shows no bound on depths for which these two failures can coexist. It supplies neither an infinite tree nor a lost reduct.

## Outcome

Independent review checked the two simulations, occurrence tracking and disjoint mark induction. In particular the failed second application in the sixth test need not fail precisely at the argument carrying the mark. The stronger version for the original specification in the third test uses the common-domain lemma suggested in review. The finite control was checked by the rule calculations above. There is no new kernel check.

This ends the attempt to exclude every path by transporting open head typings. Even in a normalizing example, actual substitution can make the previously unavailable domain match and the later application fit, while its open version is untypable. Does the recovery of the later application necessarily consume information that cannot be regenerated at the next display? The example explicitly supplies a previously built type T with a known product reduct. A general example would have to account for that typing at unbounded depth in one finite term.

All conclusions about a witness are necessary conditions. In particular these open tests ask about ordinary typings before specialization, whereas the [original transport obligation](2026-12-15-actual-applications.md#outcome-and-next-question) needs compatible assignments under reduction alone after specialization. Even the absence of a head witness would not establish that transport. The [paired-binder countertest](2026-12-14-head-test-limit.md) prevents inferring such displays within each possible loss. The reversed printed rule remains refuted.
