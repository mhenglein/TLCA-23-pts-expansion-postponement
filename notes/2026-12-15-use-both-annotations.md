# Can choosing either written annotation force a finite escape?

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7718628527) · [Head test](2026-12-14-head-provenance.md#reversing-the-narrow-test) · [Limit](2026-12-14-head-test-limit.md) · [Problem](../research/problem.md)

**Status.** Open. The [erasure lemma](#fifth-test-variables-that-can-be-erased) and [first-head alternative](#sixth-test-where-the-first-head-computation-is-already-enough) put both continuing trees before an actual supply. The [last test](#seventh-test-which-arguments-can-cause-both-failures) traces both sides through passive arguments. These are ordinary arguments only.

## Route before investigation

In any PTS start with a D-sorted term that reaches a product. Use deterministic weak-head evaluation to the first product. Without further reduction its codomain must have one of the following shapes to continue, for arbitrary arguments a.

    Πk:Z. k (λh:X. h a)
    Πk:Z. k (λh:X. (I(Y) h) a)       I(Y) = λz:Y.z

To escape, choose X in the first case and either X or Y in the second. Keep the selected scope. Generation supplies a sorting and product exposure. A mismatch ends the computation. A term for which no finite choice can escape would refute historical EP by the trace argument of the head test. Excluding all such terms would leave the original problem open. In particular, paired binders can prevent any of these displays even at a hypothetical persistent loss of sorting.

The obstacle is a wrapper newly created by supplying I(Y) for u in (u h) a. Trace the open term and its typing at this use. When neither X nor Y was known to expose a product before substitution, the output demanded of u already has to expose one. Try to carry a finite proof of escape at this third term through the comparison of assignments at the supplying application. Check which direction of the comparison is needed, whether intermediate reductions have to enter codomains and whether later supplies preserve the witness. Test against a delayed product, a neutral identity annotation and dependent types changing under substitutions. Any successful proof needs arbitrary typed terms and unbounded local contexts. After at most eight failed tests without decisive progress, stop this route and return to the underlying transport problem.

## The first test. Project the comparison at k

This attempt fails even on finite normalizing inputs. At a node compare the domain expected by k with a product introduced for the displayed lambda. One might try to project a common reduct to the next comparison inside the child, as in [C038](../research/claims/C038.md). The next common reduct can be much larger than the entire previous one.

Here is an independent falsifier, in ★. Let C be a normal arrow tree over ★ of size Θ(n) and P(y) an arrow tree with n leaves y. Write

    D(y) = Πj:(((★ → P(y)) → P(y)) → ★). j (λg:★ → P(y). g ★)
    X    = (λy:★. ★ → D(y)) C
    Z    = (λy:★. ((★ → D(y)) → D(y)) → ★) C
    B    = Πk:Z. k (λh:X. (I(X) h) ★)
    Q    = I(★) (★ → B)
    W    = ★ → Πk:((Q → B) → ★). k (λh:Q. (I(Q) h) ★).

All displayed sortings work already by R. In D(y) the return is P(y). In B the body has type D(C) by reduction of X. Use X → D(C) as introduction type and reduce its domain to match the exposed domain of Z. In W the analogous return is B and the introduction type Q → B is exactly the expected domain. At either wrapped call the identity takes h at its literal declared type.

In W the two compared terms literally agree and have size O(n). The next first product, that of Q, has codomain B. In B compare the exposed expected domain (★ → D(C)) → D(C) with X → D(C). The first is normal and has size Ω(n²), hence **every** common reduct for this comparison has that size. Thus even minima need not decrease along the chosen typings. Both children at each of the first two levels coincide up to shifting. This computation excludes a measure on those comparisons alone. Other possible introductions or simultaneous changes of Z have not been excluded.

## The second test. Record the receiving annotation

Write "ready" for reaching a product by weak-head evaluation. Work at the exact three inspection states S, C, L in the [previous note](2026-12-14-head-provenance.md#control-and-a-narrower-inspection-for-follows). Use its flagged positions, keeping only S, C and L at every flag, without testing identities or entering their annotations just because of a flag. In L use the following **alternative** rule, which can select the other branch.

* At λh:X.h a select X.
* At λh:X.(v h) a with v either a literal identity or a variable other than h, select X provisionally, even before v is known to become an identity. There is no need to select Y in this test.
* No other case needs an L selection. At each selection inspect X at S, as well as checking the head of X.

Call ambient variables and product-bound variables rigid and lambda-bound variables flexible. Regard h as fresh when inspecting the potential v. The new obstruction is a position of the second kind where **v is flexible and the head of X is a flexible variable**. Here the head of X means the variable beginning the spine reached by weak-head evaluation. A diverging computation does not qualify.

[C052](../research/claims/C052.md) and its [open receiver analysis](blocked-calls.md#3-necessary-occurrences-in-the-original-term) already obtain the source obstruction for a more general position test. Here we restrict the relevant positions using S, C and L. The point of the next test is to synchronize it with the supplier on an evaluated path.

**Receiving side exclusion.** If this obstruction is absent in an ordinarily sorted ready source, its two-child tree has a finite escape. The new test does not constrain the supplied identities at all.

Proof. Store the three finite records of the earlier note, with the changed L rule. At a direct or literal wrapped use require the first product of X and its S record. At a flexible variable use require either the same data or that no replacement of the flexible variables preserving rigid variables can make X ready. At a rigid variable use no further obligation is needed. In each case that selects X store the ordinary S record of X itself.

The records transport under substitutions taking rigid variables to rigid variables and flexible ones to terms with all three records, provided the result has an ordinary typing. The argument for S and C is unchanged. At a nonvariable lambda in L, a direct call reflects through substitution by freshness. A literal identity or flexible variable in front of h in the new call was either already a literal identity or the image of an older flexible variable, except for the unchanged variable case. A nonvariable cannot become a variable by syntactic substitution. An application node containing h cannot come from outside. If there was a product record for X, transport that record by induction, using ordinary generation to type the changed domain and subject reduction for its first product. If X could never become ready then the same remains true after the change. In this last case a new literal wrapper is impossible, since reducing it in the typed body forces readiness of the changed X. No stored data about its identity argument were used. Whole supplied terms at variables have all three records.

Head preservation follows at a beta step by substitution using the flagged argument and at a step in function position by keeping that argument. Construct the records by induction in the inspected syntax. For the flexible case, head evaluation of X either gives a product, stops with a flexible head, or cannot give a product under any permitted substitution. Indeed existing head steps persist, including divergence. A rigid head stays rigid. The excluded source position is exactly the uncovered alternative. As in the earlier argument, only after substitution and head preservation do we build the first product records from the smaller S records of the annotations. Ordinary typing gives readiness at direct and literal uses.

Now follow only X in the head tree, even at wrappers. As long as the required displays continue, the records of the successive first products strictly decrease. This proves finite escape.

**Order of the binders.** At every offending position the open declaration of v reaches a product Πd:D.E with D headed by the **same earlier** flexible variable x as X and with E already ready in the open scope of d. By generation v h is the function of an application. Expose the declaration of v at its first product, weakening to the occurrence. Its domain converts to the type X of h, hence has the same variable head by confluence and head factorization for variable spines. In particular x was bound before v. Its codomain with d sent to h converts to a product. This change and the intervening weakenings are variable renamings. Head steps and the outer constructor reflect through renaming, so E is ready. The argument uses only generation at variables and products. No type uniqueness is assumed.

Thus a successful infinite tree needs both a neutral identity annotation on the supplying side of the earlier test and an earlier flexible variable in the receiving test. They need not be at one application. A literal identity cannot supply v at its open declaration here. Its domain and codomain would be convertible after weakening, contrary to the two different head forms.

## Third test. Find the two failures at one actual call

There is a way to synchronize the two sides. Use the [earlier single-path label argument](blocked-calls.md#a-necessary-event-on-every-infinite-path) with a choice of side at every display. It needs neither a bound on the number of head steps nor a comparison of arbitrary reducts. For this assertion return to **all** syntactic occurrences in the source.

Label every lambda in the initial term W by its occurrence, including lambdas in annotations. Copy labels through substitution. Keep them on entering a selected annotation. An occurrence is green if its own written annotation, in its **original open scope**, was ready. Never recolour during this run. Use the actual two-child head tree, without reducing in a product to decide which child to take.

**Synchronized necessity.** If W is ordinarily sorted, ready and has no finite escape, take any child with a green lambda at a display whenever one exists. For X the relevant lambda is λh:X and for Y it is I(Y). When neither is green take either child. Along this single infinite run, infinitely often one sees a wrapped display **both of whose lambdas had nonready annotations in W**. There are finitely many pairs of labels, hence the same pair can be required infinitely often.

Here is a proof which also explains the difference from two independent tests on a finite term. Use raw inductive records of all immediate subterms. At a green lambda store additionally the path to the first product of its annotation and a record of that product. There is no extra requirement at any other lambda. Records weaken and transport by simultaneous substitution of recorded terms. Indeed pre-existing green paths commute with substitution, and any newly inserted green lambda arrives with its record. Head evaluation therefore preserves records. For the initial term construct the records by structural induction, using head preservation on the smaller annotation record at a green occurrence. A new readiness does **not** require a new recorded child. Neither the substitution argument nor the construction uses normalization or even typing.

At each green choice the next first product has a strict subrecord of the current product record. No infinite consecutive string of such choices is possible. At a non-green choice one can simply use the existing record of the selected subterm and transport it to the first product, which exists by ordinary typing. Thus infinitely many choices are non-green even with priority given to green. A direct call is necessarily green. Its whole λh:X.h a must come from a lambda with the same directly applied binder in W, since no older substitution instance can supply h itself or a subterm containing it. Ordinary typing in that original scope gives readiness. This proves the assertion.

### The actual origins

A surviving lambda along this traversal is always an instance of its source occurrence by substitutions of surrounding variables, with the proper shifts. Indeed there is never a head step inside a lambda while retaining that lambda. On entering an annotation discard all enclosing constructors. The property is immediate at each head contraction by substitution composition, including when a variable is replaced by an entire copied lambda. Variables bound by products in W can be shifted or retained in scope but are never themselves supplied.

At each joint non-green choice write the original occurrence of the outer lambda as λh:X₀.b. The occurrence of the identity was already I(Y₀), by freshness of its parameter. The two applications surrounding h in b and their argument h must be old syntax. A literal identity already there would force X₀ ready by ordinary typing, and a nonvariable which is not an identity cannot turn into a literal identity by substitution. Thus b = (v h) a₀ with v an earlier lambda variable. In the same run v has actually received an instance of I(Y₀), possibly along a sequence of variable arguments. This is an actual use of the supplied value, beyond a potential use in a reduct which might be discarded.

Both X₀ and Y₀ must evaluate at the head to lambda-bound variable spines, since their observed instances expose products. The head of X₀ is bound strictly earlier than v, by the order argument above. Their two specialized annotations are convertible up to the shift over h, by generation at the wrapper. Each is itself a node with **no finite escape**, whichever one was chosen. This last conclusion uses both branches in the definition.

The conclusion can be restarted at any reached node, with labels taken anew in its present finite syntax. No occurrence is claimed to keep one label through a restart. Within a run the repeated labels identify fixed positions in W, not identical substitutions or a bound on the lengths of the intervening computations.

## Fourth test. Pull a whole infinite tree back through a substitution

Write P(T) for the **raw** condition that the two-child display test continues at every finite address of its tree. Require an actual finite head path to the displayed product at every visited node. Divergence does not count as success. This predicate is preserved by arbitrary substitution and reflected by weakening, since the head paths commute and the displayed patterns are unchanged by renaming.

**Reflection at an exposed product.** Let T be ordinarily sorted and ready. If P(Tσ) for an arbitrary substitution σ, then P(T) or some **proper subterm of a single image** of σ already satisfies P. The images need no typing or head evaluation. More precisely, the only interfering images are literal C, L or identity forms. A C form is Πk:Z.k d with d an L form. An L form is λh:X.h a with P(X), or λh:X.(I(Y) h) a with P(X) and P(Y). The interfering identity is I(Y) with P(Y).

Suppose no such proper subterm exists. The first product of Tσ is obtained by applying σ to the first product of T. Read its codomain Πk:Z.k d. If the entire codomain came from a variable image, the selected annotation would be strictly inside that image. Otherwise the binder k is original, so freshness forces the application and its variable head to be old. If the lambda at d came from a variable, the same strict containment applies. Otherwise h is fresh in its original lambda. A direct use reflects to a direct use. In a wrapped use the identity cannot come from a variable either, since its annotation would be a persistent proper subterm of the image. Hence its lambda was old and its body was already the new variable. These arguments apply to the lifted substitution at the site. Old images there are just weakenings, and a fixed new variable cannot supply any of the indicated constructors.

The open display already has the required form. Each selected annotation before substitution is ordinarily sorted and ready by generation and the call. Each instance satisfies P by hypothesis, including both instances in the wrapped case. Repeat the argument to any finite depth to obtain P(T). This proof uses the two branches even when the goal concerns only the receiver.

**Opening a neutral term.** Let T be ordinarily sorted, now without readiness, and again exclude persistent proper subterms in the images. If P(Tσ) but not P(T), the open head computation stops at a free variable x applied to m arguments. Otherwise divergence or a fixed final head would persist or the preceding result would apply. If m = 0 then P(σx). If m > 0 then σx must expose a lambda to consume an argument before the whole instance can expose its first product. In particular, a collection of images each satisfying P, with no persistent proper subterms, can produce a new success only by returning one of them unchanged at the head.

### What a smallest positive input must do

Assume some ordinarily sorted ready term passes the whole tree. One may work just in ★. Replace every sort by ★, including in contexts. This sends ordinary derivations to ordinary derivations and transports all head paths with their displays and both children. No equality check on sorts occurs in the pattern. This use of erasure asks for no reflection of R typings, unlike the general problem in [C015](../research/claims/C015.md).

Consider ordinarily typable t in any context such that P(t z₁ … zₙ) for some n ≥ 0 with fresh variables. There is such a term by hypothesis. The fresh variables may be declared successively in ordinary typing. Indeed a prefix which must consume the next variable to reach a product has a lambda reduct. Generation gives a sorted product convertible to the assigned type of the prefix, allowing the application to a fresh variable. Later declarations may depend on earlier ones. At the final product, ordinary generation gives a sort and conversion assigns that sort at the original applied term.

Choose t of minimum syntactic size, counting every constructor and all annotations. Then t = f a, and for a new x in place of a,

    f x z₁ … zₙ ⇝ x r₁ … rₘ       with m > 0,

where a reaches a lambda. Moreover one of the arguments supplied to a on that very head path must itself reduce to a lambda, unless some rᵢ[a/x] contains a persistent subterm, possibly the entire argument.

To prove the first assertion, variables and sorts are impossible. At a lambda use the first fresh argument and get a smaller example in its body context by renaming. At a product the selected persistent annotation is already a smaller ordinarily typed term. All proper subterms are typable in their own contexts by generation. So there can be no persistent subterm of a, even the whole of a.

Run the open computation. If it reaches a product, f x z₁ … zₙ can be typed by the prefix argument above, and reflection gives P there. This contradicts minimality of t since f is smaller and all its arguments in the open run are fresh. Otherwise the only way to expose a product after replacing x by a is to stop at x. There must be at least one argument since P(a) is impossible. Thus a exposes a lambda. This reasoning did not assume that the declarations chosen for the zᵢ before opening still work after opening.

The original input now reaches a r₁[a/x] … rₘ[a/x] by head steps, hence this application satisfies P. Under the stated exception-free hypothesis, apply the same opening argument at a, replacing **all** these arguments with fresh variables. If a on fresh arguments exposes a product it gives a smaller example. Thus its open head must be one of the fresh variables. With a nonempty stack the corresponding image must expose a lambda. With an empty stack the corresponding image itself satisfies P. When no argument exposes a lambda, the only exceptions needed are P at one entire argument and a literal C form at one entire argument. The two other interfering images in reflection would be lambdas. This sharper exception was suggested by independent review.

## Fifth test. Variables that can be erased

A second reflection principle removes the condition on the images when some reduct of the open term avoids the variables. It is essential here that the open term has an ordinary typing. The two-child conclusion would not follow merely by inspecting the surviving constructors.

**Erasure lemma.** Suppose T has an ordinary typing and some reduct T₀ contains no free occurrence of any variable of a set J. Replace the variables of J by arbitrary raw terms, leaving the others fixed. Then P(Tσ) implies P(T). Equivalently, T may just be convertible to some expression avoiding J, by confluence. The same proof permits shifting all the untouched variables past new declarations.

First T is ready. If its head computation diverged it would still diverge after substitution. A non-product final form turning into a product after substitution would have to be headed by a variable in J. But T reduces to that variable spine and to T₀, which cannot have a common reduct. Reduction cannot introduce a fresh free variable and the head of a variable spine persists.

Take the first product of T. It has a reduct avoiding J by confluence with T₀. Read the display of its instance. A whole codomain supplied by a variable in J is impossible, since that variable itself would persist in every reduct of the open product. The application k d and its head k reflect by freshness. Likewise d cannot have been a variable in J, since k would retain it as an argument. In the open lambda the call of h reflects as before, except possibly for a variable v in J supplied with an identity. But in that case the open body is (v h) a. The head v would survive in every reduct of the product, again impossible. Therefore the open product has the display already.

The written X of the open λh:X has a reduct avoiding J. The occurrence is reached through products, a variable-headed application and a lambda annotation. Each of these positions survives reduction of the product. In the wrapped case Y might disappear completely when the identity contracts. Nevertheless **Y too** has a reduct avoiding J. In the open ordinary typing, the application I(Y) h forces Y convertible to the weakening of X, by variable generation, lambda generation and product injectivity. Join Y with the weakening of the J-free reduct of X. Both annotations have ordinary sorts in their own scopes. Thus the proof repeats at each selected annotation, since both instances have P. Induction to arbitrary finite depth proves the lemma.

**A consequence at an actual receiver.** Keep the synchronized choices above. At the original λh:X₀.(v h) a₀, let the declaration of v expose Πd:D.E. Then X₀ is convertible to the weakening of D. In particular it can lose v and **every younger variable** by reduction. During the run, consider the exact instant before v is supplied. The λh in question is still present in the body of that lambda binding v. Its current annotation X₁ is an instance of X₀ and still converts to D specialized by the older substitutions only. No head step has acted under the still present binder v. All subsequent substitutions on this surviving occurrence act only on v and younger variables, allowing weakening of the ambient scope. If its final annotation satisfies P, the erasure lemma gives P(X₁) in the open scope already. At that same supply the actual has a literal identity as root and its annotation Y₁ also satisfies P. Indeed the actual is supplied at the head, its free variables remain ambient, and its surviving copy is only weakened on the way to the selected use. Thus the two persistent computations are present **simultaneously before the supply**. The variable heading the open X₀ must already have received an argument by then.

In fact the receiver tree at X₁ has exactly the same direct and wrapped choices and the same number of head steps at each address as the later instance. The lemma reflects every required display. The open paths are preserved by substitution and the endpoints are already products, so determinism gives equality of the counts. This observation from independent review rules out a contribution of the supplied identity to those selected constructors even when its separate Y branch succeeds.

## Sixth test. Where the first head computation is already enough

There is a related alternative for **each** ordinarily sorted T satisfying P. Call a lambda occurrence demanding if it has either form

    λh:X. h a                 P(X)
    λh:X. (I(Y) h) a          P(X) and P(Y).

Search the syntax as it stands, without forcing any subterm. Either T already contains a demanding lambda, or the head path to its first product contracts a redex (λv:L.b) I(Y) with P(Y). In the latter case an open reduct of b contains λh:X.(v h) a where X already has P before v is supplied. The two displayed annotations at this open use are convertible after weakening Y. In particular an identity that would merely be discarded, with no such open use, is insufficient.

Indeed, the first product contains a demanding lambda. Take the first head step producing one. It must be in the contractum, since the argument list to the right does not change. An occurrence inside a copied image was already present in the argument, up to weakening. An older enclosing application on the head spine cannot itself be a lambda. At an old lambda a newly supplied identity as the wrapper gives the desired call at once. For this case, invert the open ordinary use of v h and the typed supply. Its open annotation X is convertible to the weakened domain of the product of v, hence to Y. The fifth test pulls P back to X. This argument works under any intervening binders.

Otherwise the call shape was already direct or wrapped. At least one open selected annotation R did not have P, but R[I(Y)/v] has P if the argument was an identity, or more generally R[d/v] has P for the supplied d. R is ready by the original use. Follow a finite escaping path in R up to the first open mismatch. All earlier displays on this path persist in the instance, and both their children have successful instances. The mismatch must be a constructor supplied by d as in the fourth test. A supplied whole codomain or argument lambda would give a demanding lambda in d, excluded by the first step choice. Thus d is an identity I(Y) with P(Y), and the mismatch is exactly the occurrence (v h) a underneath the displayed lambda. Its current X has P after substitution and therefore, by the open use argument, before substitution as well. The entire finite path can be realized by compatible reductions inside b. To enter an annotation do not contract the enclosing wrapper. This realizes an open reduct, without a claim that the step originally evaluated the subterms of b in that order.

Consequently, starting with any P input and moving to a strictly smaller selected annotation whenever there is already a demanding lambda, one eventually reaches a head supply of this kind. The contexts of these syntax descents may grow. At the supply one can continue with the actual Y, which is ordinarily sorted in the context of that head computation. This gives repeated active supplies of full P inputs interleaved with finite syntax descents. The older [C052 analysis](blocked-calls.md#2-what-must-go-wrong-at-the-open-receiver) also forces repeated supplies by other relations. Its fixed-context conclusion and this full-tree conclusion are not automatically simultaneous.

## Seventh test. Which arguments can cause both failures?

The [earlier reference argument](blocked-calls.md#the-actual-source-of-the-reported-type) traced one chosen identity through bare-variable returns. The [fresh-variable test](2026-12-14-head-provenance.md#following-the-source-of-the-type-itself) also allowed a stack of rigid variables and sorts. Here the stack may contain **arbitrary terms that cannot pass control to a lambda or flexible head**. The test applies to both choices at once.

Keep ambient and product variables rigid and lambda variables flexible. Any extra fresh variables in a test below are rigid. Call an expression passive if deterministic head evaluation neither terminates at a lambda nor at a flexible variable spine, counting also a bare flexible variable as such a spine. In particular any ready expression is passive. The other possibilities are a bare rigid variable, a rigid variable applied to at least one argument, a sort with any number of arguments, an applied product, and divergence. This classification ignores the insides of unconsumed arguments. It is a mathematical condition, with no decidability claim.

**Necessary sources.** In the original W, test the written lambda annotations and immediate application arguments V. Append m distinct fresh variables, for any m ≥ 0. Seek

    V z₁ … zₘ ⇝ x b₁ … bₖ

with flexible x and **some bᵢ reaching a lambda or a flexible variable spine**. In particular k ≥ 1. If no such position exists, there is finite escape. More precisely, if P(W), on a single infinite path there are infinitely many synchronized wrapped displays of the third test where **each** of the two actual annotations T = X, Y has

    T ⇝ Vρ c₁ … cₘ

for a source passing the indicated test, some substitution ρ and passive cᵢ in the current scope. The two sources can be the same. Both resulting expressions on the right satisfy P, since the paths are head paths. This assertion restarts at every new ordinarily sorted input satisfying P.

### Records for the proof

Use raw records with one entry at each immediate child as before. In addition, at a lambda annotation or an application argument t give a table indexed by n ≥ 0 concerning t with n fresh rigid variables appended. All entries below concern this application, even at n = 0.

1. Reaches a product, with a record of that product.
2. Reaches a lambda.
3. Reaches a bare rigid variable r.
4. Reaches an applied rigid variable, a sort with any stack or an applied product, or diverges.
5. Reaches a flexible head with only passive arguments. Provide a record for each argument and also for its first product whenever ready.
6. Has a head path to Vρ c₁ … cₘ as in the conclusion, with V and m passing the source test in the fixed original W. The path need not be maximal. No recursive entries are needed here.

The last case can overlap others after substitution. Keep the given choice. Require a finite natural rank bounding the ranks of **all** recursive entries strictly, including those in all rows of a table. A variable has a trivial record and can receive a table with no recursive data except, for a flexible variable, the records of fresh variable arguments. For a term supplied together with its own table take a common bound including that table. A passive value supplied separately will need its ordinary record and a record of its product if ready.

**Simple change.** Send rigid variables to supplied passive values and rename flexible ones to flexible ones. A passive term remains passive. The fourth outcome is unchanged as a class, since applying a passive value to a nonempty stack cannot give a product, lambda or flexible head. The third outcome can change to a product, a bare rigid variable or the fourth outcome. Each comes with the required data from the supplied passive value. In particular a bare reference to a rigid variable is treated separately from an applied one. A previously ready term remains ready with its old first product changed. In case 5 passive arguments that become ready for the first time must have headed to a bare rigid variable, so again their product records are supplied. In case 6 compose the substitution into ρ and change the stack, keeping the test in the fixed original syntax. Induct on the record for all previously required recursive data. At variables use the supplied records. Lifting weakens them and fixes the new variable. Weakening itself follows first by renaming in the same argument with no changes of case. This proof gives a uniform rank bound depending only on the old rank and the bound for the supplied data. Indeed on each recursive level one takes maxima with the supplied bound and adds the cost of one enclosing record.

**General change.** Rename rigid variables and replace each flexible variable by a term with a record and a table. Lift as usual. Again passive terms remain passive, now without changing any of the passive head classes. Cases 1–4 and 6 transport directly by simulation and record induction. In case 5 first transport the records of the stack by induction. Look up the table of the image of the head variable at the length of this stack. It uses fresh rigid variables. Apply the simple change sending just those variables to the transported passive arguments. The resulting entry follows the old head path, now to the actual image applied to those arguments. Prepending that path gives the required entry, even if the table returns case 6. This invokes no general change on a newly computed record. Uniformity in the row index follows by induction on the old rank. At this step the simple change uses the fixed bound for the image tables and the induction bound for strictly smaller stack records. Neither depends on the stack length. The image bound may contribute at every nesting level, as pointed out in independent review. A bound additive just once in the two initial ranks is unnecessary.

Head steps preserve records as a result. At the root use general change with the table of the argument. A step to the left retains the untouched argument table. To construct initial records, start with the immediate child records from structural induction. For any required table append fresh variables with trivial tables and use head preservation. At a flexible head the argument records are inside the resulting record, and head preservation on these gives any required product records. If some argument is not passive, take case 6 with V = t, m = n, identity substitution up to weakening and the fresh variables as passive stack.

To see that these initial tables have bounded ranks, stop at the first n giving anything other than a lambda. If there is no such n no recursive entries are necessary. Divergence persists on appending further arguments. A product followed by more arguments is blocked. A flexible head simply carries along the extra fresh variables. In case 5 reuse the old stack records weakened and add only trivial ones. In the initially offending case take case 6 independently at each longer length. The rigid and sort outcomes need no recursive data. This proves the bound and completes construction.

### Selection

Read row zero of each available table at the current display. The actual annotations are ready, so the rows are either case 1 or case 6. Prefer case 1 whenever possible. Its next product record is a strict subrecord of the current product record. As in the third test the other choice still permits progress by head preservation. Thus infinitely often **all** available choices are case 6.

For clarity, propagate the original green labels and their independent product fields from the third test as well, or take those fields in preference to either table. This causes no change to the record arguments. A direct call has that green field, and a joint failure cannot have either original green label. Hence these infinitely many steps are synchronized actual supplies as claimed. The test gives no bound on the intervening head paths or on ρ.

## What is left

Independent proof review checked the size example, the two synchronized conditions, the erasure step and the use of an open reduct at the first new demanding lambda. It also checked the passive argument proof with the rank and provenance qualifications above. No theorem in this note has been kernel checked. In particular none of the obstructions proved necessary has been shown sufficient. I have neither an ordinarily sorted term realizing the infinite tree nor a proof of finite escape for every such term.

This stops the attempt to propagate finite escape by choosing a side of the display alone. The two computations are already available before the identity supply, but the substitution producing them can itself use a higher-order value in an earlier flexible call. The proof bounds the records of the passive portions only. Even a proof of escape would leave the [paired-binder obstruction](2026-12-14-head-test-limit.md).

The next global question goes back to dependent domains. Can one change the declaration requested by an open call to a common reduct with its supplier while keeping sortings available for the codomains under **all** later applications? The erasure step used ordinary conversion to compare X with a type independent of the supplied variable. It gives no reduction-only sorting at that comparison. A proof of historical EP must also cover this change outside the special displays. The refuted printed rule is a separate statement.
