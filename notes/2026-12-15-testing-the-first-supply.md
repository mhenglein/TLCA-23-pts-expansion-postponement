# Testing the first supply against upper arguments

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7725200188) · [Problem](../research/problem.md)

**Results.** At H = ΠX:e.X → X the only possible upper arguments outside the lower class are convertible to the polymorphic identity. The [open telescope theorem](#fourth-test-all-open-domains-with-no-product-reduct) explains when this persists at dependent returns. At G = H → e the analogous identification of upper membership with handling would already solve EP. On failure even a fixed normal **lower** input can expose a hidden typing loss in a function handling G. The [same two fixed normal operands](#seventh-test-only-one-declaration-need-be-reducible) test historical EP with one possibly reducible declaration and Six with normal declarations. Both problems remain open.

## Plan before investigation

The [normal representation](2026-12-15-normal-inputs-for-head-observations.md#third-test-an-unconditional-representation) produces ordinary terms as reducts of normal expressions instantiated with upper arguments in the sense of [C033](../research/claims/C033.md). If these arguments could all be made lower then the [normal derivation lemma](2026-12-15-identity-self-loop.md#exact-normal-derivations) would give handling, ruling out the closed loss forced by any failure. Try to remove the obstruction at the first polymorphic identity. Test a monomorphic identity at a product and the following projections with arbitrary result type. Check what is essential about the demands on the argument of a projection, including when the local suffix is long. Seek a global proof or isolate a circular assumption. Pivot within eight unsuccessful tests.

## First test. Monomorphic identities

Use any table with e:e and (s,e,e), (e,s,e) for all s. Recall the [argument tests](2026-12-15-identity-self-loop.md#first-test-a-criterion-for-the-edge). Write L ⊆ U for lower and upper, defined by testing on U and L respectively, for any pair satisfying both equations. All arguments have ordinary D assignments with a D sort. A test after a permitted renaming into an R-valid context takes a finite argument list with ordinarily sorted product choices up to conversion. At every stop, including before the first argument, require handling of the assigned type. That means every reduction of the subject continues to an R typing at a reduct of the assignment. Handling is invariant under conversion of both subject and assignment. Membership shares this invariance where legality holds. A permitted renaming preserves all D and R judgments and these maps compose. The empty context has the unique permitted map to each R-valid context.

For a closed normal T of R sort e the following are equivalent.

* I(T) = λx:T.x is lower at T → T in the empty context.
* In every R-valid Γ, every upper at T is lower there.

The empty test follows from the normal R introduction. For every nonempty test I(T) a contracts to a. Thus the second condition suffices. Conversely, apply the first in each Γ to the given upper a and use the fact that a lower on an upper gives a lower by concatenation of lists. Product injectivity and ordinary conversion allow all choices of first product. The same holds for open T with the second quantifier restricted to permitted futures and T renamed accordingly.

In particular the property holds at e, which admits no further application. But already at the fixed **normal monomorphic input**

    H = ΠX:e.X → X

it is equivalent to historical EP in this table. Indeed i = λX:e.λz:X.z is upper at H and on failure the [closed witness](2026-12-15-identity-self-loop.md#third-test-requiring-just-the-empty-context) gives an upper g:H → e such that g i fails to handle e. Thus i is outside L. Conversely EP gives every legal triple in L. The same equivalence holds at H → e, with g in place of i. Both examples persist if T is preceded by any finite number of dummy arguments of type e. Wrap i or g in that many abstractions. For any partial prefix of lower inputs the residual term contracts to the remaining constant abstraction, a normal R term since g can be taken normal with an R typing. After the last dummy use upper membership. If this wrapper were lower one could extract a lower i or g using e at each argument.

## Second test. A projection on lower predecessors

Use the normal projection of the [first test of the representation](2026-12-15-normal-inputs-for-head-observations.md#first-test-an-exact-supply-inside-a-normal-projection), or more generally any closed normal R-typable

    r = λF:C.F q₁ … qₙ        C = ΠW.B

with C normal of R sort e, B of ordinary sort e in W. Require the assignment of r convertible to C → B(q), and each qⱼ closed normal and lower at the specialized declaration in W. In particular B(q) has ordinary sort e. The telescope W can be empty. Then r is lower exactly when in every R-valid Γ

    F upper at C   implies   F q₁ … qₙ lower at B(q).

This follows by the same calculation as for I(T), using normal R typing and conversion for the empty test. The conclusion with **upper** on the right is automatic by concatenation. In particular if B(q) is clear in the sense of [C036](../research/claims/C036.md#3-a-property-stable-under-substitution), the conclusion with lower follows too. This works for an arbitrary telescope, including a dependent return with unboundedly many binders, as long as this clarity condition is met.

With exact normal proofs of the declaration sortings in W, for a return B independent of W and closed normal of R sort e the criterion is exactly that for I(B). To see the necessary direction, let b be any upper at B in Γ. Use F = λW.b ignoring the new variables. For each partial list of lower inputs this constant function must handle the remaining product. If later declaration types depend on earlier arguments this assertion needs justification.

Proceed by induction on the remaining length with the supplied prefix consisting of arbitrary lower arguments at the indicated domains. The base case uses b. At a nonempty suffix the next annotation handles its prescribed sort by the [exact normal lemma](2026-12-15-identity-self-loop.md#exact-normal-derivations) under the lower prefix. Recover it at a further sorted reduct. In the extension, use the fresh variable as a lower addition at the original type. The body handles its type by induction. The remaining product handles sort e by the same exact normal lemma applied to its declaration sortings with the final B treated separately. More explicitly, at B use its closed normal R sorting. A product of a remaining declaration into that suffix uses the annotation calculation, a fresh lower variable and the rule (s,e,e). Request from this product the reduct of the body assignment returned by handling, sort a further reduct and introduce. This proves the empty test on the abstraction after each prefix. In a nonempty test at such an abstraction pass the next lower argument directly to the induction and use conversion at the head contraction. Thus F is upper. Applying the criterion yields lower membership of b by contraction. Sufficiency uses the automatic upper conclusion.

Consequently a projection can already be as hard as the original problem when the earlier actuals are all lower and the only dependence is **inside the telescope**. This qualification does not show that any particular cast returning H is indispensable.

## Third test. What can actually happen at H?

The [polymorphic stopping rule](2026-12-14-cofinal-families.md#a-polymorphic-stopping-rule) does not cover H, since the second input can become a function. There is nevertheless a complete classification at H. In an R-valid Γ, at the literal assignment H, the following hold.

1. **Upper membership is exactly legality and handling.**
2. **Every upper outside L converts to i.**
3. On failure of historical EP in this table **every** legal triple at H with subject convertible to i is upper outside L. Under EP all legal triples are lower.

Here there is no restriction on Γ, p:H, the supplied type A:e or its argument d:A beyond those in the proof. In particular none has to be normal.

### An open application

Take Δ ⊢D p:H and fresh variables X:e, x:X. Study

    t = p X x : X

in this open ordinary context. Neither t nor X can reduce to a lambda, by subject reduction and generation. In **every** reduct of t, throughout all subterms, neither X nor x occurs immediately applied to an argument. Such a call would force its declaration e or X to be convertible to a product, by ordinary generation in its local context. This is the direct-call observation of [C040](../research/claims/C040.md#2-where-the-recorded-products-come-from), used after each ordinary reduction.

Consequently every reduct of p A d comes from some open reduct u of t by replacing each occurrence of X and x by possibly different reducts of A and d respectively. Mark the replacements. A step within a mark preserves the assertion. Every other step lifts to the open term since its function lambda cannot have come from a mark. Substitution at that step may copy and erase marks. They are always weakened from Δ. This proves the assertion one step at a time.

If p A d ever exposes a lambda, the corresponding u cannot itself be a lambda. If u is X the lambda must come from A, impossible when A:e ordinarily. Hence u is x. Moreover

    p X x ↠ x   implies   p ≡ i .

To see this, a first contraction of the outer application requires p X to expose a lambda. Since X is a variable, p must have reduced to a lambda with body exposing the next lambda after substituting a **fresh variable**. Undo that renaming and the second fresh-variable substitution. One obtains a reduct λZ:D.λz:J.z of p. Ordinary subject reduction and generation make D convertible to e and J convertible to Z. Reduce to those normal forms. The same conclusion about the original p holds if the application was tested after a permitted renaming. Indeed renaming reflects reduction to i. Every redex comes from a redex before the renaming, and any leftover free variable would still be free. This also covers noninjective renamings.

### Handling the application

Suppose now Γ is R-valid and p handles H. It still does so after the test renaming to Δ by [C045 §2](../research/claims/C045.md#2-handling-a-reduction). Supply **any** ordinarily assigned A:e and d:A in Δ handling those assignments. Then p A handles A → A. The general fact used here is that handling composes at any argument with no lambda reduct. This follows from [the marked factorization](2026-12-14-cofinal-families.md#supplying-the-two-sides), since the first crossing would need that argument to reach a lambda. Equivalently use [C013](../research/claims/C013.md) and the matching of handling replies. A cannot expose a lambda.

For p A d, lift a given request to u as above. Join all surviving copies of d to a common reduct and use handling to obtain a further d′ with R assignment V below A. Join V and all surviving copies of A. Use handling of A at e to get a further K with Δ ⊢R K:e. Then d′ has R assignment K by reduction. Empty sets of copies cause no problem. In Δ,x:K, use the renamed p, K:e and the fresh variable x:K. Here K handles e by reduction from A and weakening, not by its R sorting alone. The composition fact at non-lambda arguments gives handling for p K x at K, first with K and then with x. Request the reduct u with K for X and x unchanged. In its answer substitute d′ exactly for x. This is a further reduct of the original request and its R assignment reduces from K, hence from A. This proves handling of p A d. No instance of R subject reduction was used.

### Finish the classification

Assume the legal p handles H. For p not convertible to i, p A d cannot expose a lambda by the open calculation. Thus it handles its type and continues to handle along every upper list by [neutral application](../research/claims/C037.md#2-why-a-gap-must-expose-a-lambda). Every upper argument handles its own assignment in the actual R-valid target. The empty test and stops at A or d already succeeded. Product injectivity and ordinary conversion allow arbitrary product choices in the tests. Therefore p is lower.

If p converts to i then p is upper, as i is upper. Conversely every upper handles by the empty test. Finally on failure choose the closed g of the first test with g i having a reduct with no R typing anywhere below it, by the [strong closed witness](2026-12-15-identity-self-loop.md#fourth-test-a-permanent-loss-with-finitely-described-upper-witnesses). Weaken g to Γ. That reduct still has the same property, since its further reducts are closed and [R strengthening on the subject](../formal/FrontierResearch/Thin.lean#L116-L131) drops the extra declarations. If p were lower then the upper g on this lower argument would handle e. The application converts to g i. This proves part 3, including in contexts with no closed values for some of their declarations.

In particular for G = H → e and g′ upper at G in any R-valid context,

    g′ is lower    iff    g′ i handles e.

For sufficiency, handling persists after renaming. Any upper argument in the target is lower or converts to i, and the return has no further test. Necessity follows by the upper membership of i. In the terminology of the first test, at these two types we can decide exactly which **argument comparisons** are relevant without deciding whether the final application handles its type.

## Fourth test. All open domains with no product reduct

The matching argument extends much further. This test uses **any** specification. Write a dependent telescope and result in an R-valid Γ as

    T = Πx₁:A₁. … Πxₙ:Aₙ.B .

Assume T ordinarily sorted. For each j assume Aⱼ has **no product reduct in its own open prefix**. Do not impose this condition after substitution. There is no such restriction on B for part 1.

1. Suppose Γ ⊢D f:T and f handles T. Then f handles after **every prefix of length ≤ n** of ordinarily admitted handling arguments, at the successive returns. In particular no sorting or normalization of a specialized domain is required beyond ordinary legality. This works also after every permitted renaming.
2. If B has no product reduct in the open telescope, then at T **upper is exactly legal and handling**. An upper f is lower unless it is convertible to a projection λx₁:A₁.…λxₙ:Aₙ.xⱼ with B convertible to the corresponding weakened Aⱼ.
3. For such a projection in U it is lower exactly when the following condition holds. In every permitted future and for every full list of n upper arguments, the jth argument is lower. Use its assignment in that list, up to ordinary conversion.

Thus the classification at H extends to dependent lists of arbitrary length, with a single projection exception at each possible returned position. The proof does not require that such a projection has an R typing. For n = 0 there are no exceptions. The open test differs from the [previous stopping rule](2026-12-14-cofinal-families.md#a-polymorphic-stopping-rule), where the domains had to stay nonproducts at all substitutions.

### One argument without an applied variable

Suppose f handles Πx:A.B and a handles A in the same R-valid context. Suppose no reduct of f x, for x fresh, contains x immediately applied, at any depth. Then f a handles B[a/x].

Lift a reduction request by marking a. Every step outside a mark comes from f x, since no step can use a marked lambda as function. Join the finitely many surviving copies of a and use handling to give them all the same further R reply a′:V with A ↠ V. If the lifted reduction never contracts the outer application, the request now has form f′ a′. Use handling of f at f′ and join its returned domain with V. Application gives the required assignment.

Otherwise there is an open reduction

    f ↠ λx:J.b,       b ↠ c

with the request continued to c[a′/x]. Indeed a fresh variable was substituted at the first outer step. Ask for handling of f at λx:J.c. Invert the answer. Its annotation J₁ and A have a common reduct A₁, the domain of the returned product assignment. Join A₁ and V at D. Request from f **again**, now at λx:D.c. Its answer has annotation K below D, so a′ has exactly type K by R assignment reduction. The body of this answer is a reduct of c, with R assignment reducing to the returned codomain, itself below B. Use exact substitution of a′ and reduce the resulting assignment accordingly. This is the required reply. This argument is [C013 matching](../research/claims/C013.md) with the application restriction on the receiving expression in place of a restriction on a.

### Iterate at a dependent prefix

Consider f x₁ … xₖ with all k inputs fresh in their telescope. No xⱼ can occur immediately applied in any reduct, by ordinary subject reduction and generation. This includes subterms in annotations and under additional binders. No-product exposure persists under weakening. More generally if renaming gives a product reduct then it reflects to a product reduct of the original term, since each step lifts and renaming preserves constructors.

Now supply the first k−1 actual arguments and leave xₖ fresh. In any reduct each inserted copy of an earlier actual is still only a reduct of that actual. Indeed all outside steps lift, by the same open observation for the first k−1 variables. None of the copies can contain the fresh xₖ. Hence xₖ still cannot be immediately applied in any reduct. In particular if xₖ was the entire function of an application outside the copies, it would already have been so before the replacements.

Apply the one-argument lemma to the actual prefix of length k−1 and the kth argument. Induction on k proves part 1. The chosen products can be changed to the displayed specialized products by ordinary substitution, product injectivity and conversion. All required conversions of handling follow by joining assignments. At no step did we infer an R sorting of a dependent instantiated domain merely from a sorting in the open telescope.

### The saturated term

Assume B has no product reduct. Lift the full application with all n inputs marked. If the result exposes a lambda it cannot have come from a reduct of the open application, by ordinary typing at B. It must come from a replacement, so

    f x₁ … xₙ ↠ xⱼ .

This same equation then holds **before** any test renaming, by reflection of reductions and freshness of the added variables. A variable map on Γ cannot rename an older free variable to xⱼ.

The equation forces the projection asserted in part 2. Peel off the last fresh-variable application. Before its root contraction the shorter prefix must expose a lambda. After that contraction the argument is just a fresh name, so all remaining steps can be taken under this binder instead by undoing the renaming. Thus the shorter prefix reduces to a lambda with the recorded body. Repeat backwards through the earlier inputs. Ordinary generation at each newly exposed lambda gives convertibility of its annotation to the corresponding Aᵢ, by product injectivity. Variable generation at the returning xⱼ gives the comparison to B. This reasoning applies also to an equation under extra unused fresh names. For n = 0 an exposure was impossible directly.

It follows that after a full handling list the result either has no lambda reduct or converts to the selected actual. For a lower list it thus passes every further lower list. In the first case use neutral handling. In the second the selected actual passes even upper lists. This proves upper membership of every legal handling head. Without a projection, upper lists work throughout, proving lower membership. For a projection, the condition of part 3 gives the same conclusion. Conversely a lower head on any upper prefix is lower at a sorted return by concatenating tests. The last return is sorted by ordinary substitution and converts to the chosen argument's type. The projection applied to the list converts to this argument, proving necessity.

## Fifth test. Can we also identify upper with handling at G?

**No shortcut of this kind unless EP holds.** Work in Ω⁺ for the universal question, or in ★ for EP in ★. For any lower bound on context length, failure is equivalent to the following phenomenon with **two fixed normal operands** in an R-valid context longer than that bound. Put

    B = ΠX:e.(X → e) → X → e
    D = ΠX:e.(e → X) → X
    w(p) = λX:e.λF:X → e.λx:X.F (p X x)
    v = λX:e.λx:X.k X (λd:e.x)                    k:D
    f = λp:H.t p (λd:e.h (w(p)) e) .

The notation w(p) denotes the open syntax, with no abstraction or application at p added. Free variables t,h,k have positions fixed relative to the end of the context. The judgments f:G and v:H are in R. The following conditions hold simultaneously.

* f handles G. The normal form of f i has R sort e.
* v is **lower** at H for every pair of argument classes under consideration.
* f v has a **normal form with no R typing**.

In particular f v itself has R sort e. All terms f, v, f i, f v and both indicated endpoints are independent of the input. Only the surrounding declarations can change. The input i remains the polymorphic identity. The argument causing the loss v cannot return its second argument to a continuation, even at a product instance.

### The variable with an unsortable assignment

Use the [second restricted test of C068](../research/claims/C068.md#the-two-restricted-tests) and its construction in the mixed extension as used in [C089](../research/claims/C089.md#tests). From failure take in an R-valid context

    A:e       a:J        A ↠ J

by R for the typings, with a normal and λd:e.a having **no** R type. Specifically, take the sorted precursor I as A, extend by g:W and put a = g e. Weak-head reduction W ⇝ e → J gives the displayed assignment. This uses only the indicated implication from EP failure to an instance of the restricted test. It can also be seen directly from [C029](../research/claims/C029.md) in Ω or ★. Take a failing direct call (λx:U.b) u with no R-typable reduct of b[u/x]. Invert for the introduction types. Extend by z:Πx:U.Πy:V.e with b:V under x:U. Use

    A = z u ((λx:U.b) u)      J = z u (b[u/x])
    W = (λx:U.Πd:e.z x b) u .

These have exactly the required R sortings of A and W by joining domains. For the universal question one must use the failure implication in the **test table**, since adding e to a failing system without reflection would not by itself preserve absence of R typings. In Ω⁺ use [the implication to direct calls](../formal/FrontierResearch/SortArgumentTest.lean#L36-L49) and [reflection of that test](../formal/FrontierResearch/NormalTelescopeCriterion.lean#L28-L39). The negative instance of λd:e.a persists under weakening by [strengthening](../formal/FrontierResearch/Thin.lean#L116-L131). Insert any desired padding with e.

### The two callers

Extend in order by

    c : A → e
    k : D
    h : Πw:B.w A F₀ a             F₀ = λy:A.e → c y
    t : Πp:H.(e → c (p A a)) → e .

These are R-valid. F₀ has type A → e. Both w A F₀ and p A have next domain A, which reduces to J. Reduce **only the domain** and apply to a. The first call returns e and the second returns A exactly. Thus both declarations have sort e. We have v:H by introduction. It is upper and lower by the third test since it is normal, R-typed and distinct from i.

In f the operator w(p) has R type B. The assignment of h (w(p)) reduces to

    e → c (p A a)

by supplying A,F₀,a and contracting F₀. Its codomain has R sort e as just proved. This types the inner lambda of f at e → c (p A a), so t accepts it and f has type G. In particular f handles G by normality.

For the identity input put r = λX:e.λF:X → e.λx:X.F x. Then

    f i ↠ t i (λd:e.h r e) .

This is normal. The assignment of h r reduces to e → c a and c a has R sort e by reducing the domain of c to J. Reduce the assignment of t i to accept the resulting lambda. This proves the first positive test even on the normal form.

### The lower input

On supplying v, reduce the inner calls in w(v). This gives

    w₁ = λX:e.λF:X → e.λx:X.F (k X (λd:e.x))
    f v ↠ t v (λd:e.h w₁ e) .

Again this is normal. The first product in the assignment of h w₁ is

    w₁ A F₀ a  ⇝  e → c (k A (λd:e.a)) .

Consequently **every** R assignment of h w₁ e reduces from c (k A (λd:e.a)). Indeed invert the spines at h, keep the original supplied argument w₁, and use [weak-head product factorization](../research/claims/C068.md#which-product-is-relevant) at the displayed head computation. This remains true under the unused d, and that binder can be removed from the body and the sorting by exact substitution of e.

Any R typing of the last normal form of f v would give an R typing of the inner lambda, hence a sorted R assignment for h w₁ e. But every reduct of the displayed codomain contains λd:e.a unchanged as an argument of a variable. Invert the applications and strengthen to get a typing where none exists. This proves the negative assertion. Conversely the negative assertion together with the R types f:G and v:H contradicts EP by ordinary subject reduction. The universal implication uses the same Ω⁺ equivalence as C089.

### Exactly which contraction loses the typing?

Independent review noted that the route from f v is unique and has length three. The first contractum has sort e by exact R substitution at H. In the second replace w(v) by

    w₂ = λX:e.λF:X → e.λx:X.F ((λy:X.k X (λd:e.y)) x) .

Here h w₂ e has assignment c ((λy:A.k A (λd:e.y)) a). The displayed inner operator has type A → A. Reduce its domain to J to accept a, retaining return A. So this assignment is R-sorted. The domain of t v reduces to the arrow from e into that very assignment by contracting just v A in the declaration. Thus the second contractum has R sort e. The unique remaining redex in the subject has a **variable annotation and a variable argument**. The loss occurs when it contracts under the binders of w₂. In particular the varying A was never written in the subject.

Thus failure is also equivalent in these settings to existence of a normal R-typed f:G handling e on i yet **outside U**. This last assertion holds for the specified f, not just some ordinary tester. On failure the test at i detects gaps among uppers at G, but checking it on a normal handling function without the upper hypothesis can miss a loss even on a lower input.

## Sixth test. How much of the context can be fixed?

The example of the fifth test can always use **exactly four declarations**, or those four after arbitrary unused padding. This does not bound the essential context inside their types.

Use the closed [C096 crossing](../formal/FrontierResearch/ActualIdentityFirst.lean#L55-L68) supplied in [both test tables](../formal/FrontierResearch/ActualIdentityFinal.lean#L62-L70). Under failure it gives closed U:e and u with an R assignment below U, and x:U ⊢R C:e such that J = C[u/x] has no reduct with any R sort in the empty context. Put

    A = (λx:U.C) u        W = (λx:U.e → C) u .

Both have R sort e, A ↠ J and W ⇝ e → J. Add g:W and take a = g e as above. Any R typing of λd:e.a would give a sorted assignment below J in this context by [C068 inversion](../research/claims/C068.md#which-product-is-relevant). Drop g from the sorting to contradict the loss. The original long telescope can be included in C by the construction of C096, with no numerical restriction here.

To omit c, replace each c y of the fifth test by Πl:(A → e).l y with l fresh. More precisely in F₀, use this expression at its bound y, and in the declaration of t use it at p A a. R sorting follows in the same way by looking up l. The negative proof uses the surviving product, inverts l's application and drops l as well. The new F₀ is still a single outer lambda and the codomain of its result arrow is this product. Head evaluation stops at that arrow. This leaves just g,k,h,t. One can prepend unused declarations and drop them by supplying e to each padding slot.

### A second fixed test using only one declaration

For comparison, swap the role of the predicate and operator in [C107](../research/claims/C107.md). Use B and r above and

    r′ = λX:e.λF:X → e.λx:X.F ((λy:X.y) x) .

Over all single R-valid declarations h:T, the following implication alone suffices for historical EP in the indicated test settings.

    λd:e.h r′ e has any R typing    implies    λd:e.h r e has any R typing.

Indeed, from failure use U,u,C from this sixth test, take F = λy:U.e → C[y/x] and T = Πw:B.w U F u. Its R sort e follows by reducing only the last domain to accept u. The assignment of h r′ reduces to e → C[(I(U) u)/x]. The instance has R sort e since I(U) u has exact R type U. This types the first lambda. The first product at h r however is e → J. Any R typing of the second lambda forces a sorted reduct of J, impossible by strengthening. Conversely ordinary subject reduction and EP give the implication.

Here the arrow is a single uniquely positioned identity contraction inside a fixed closed argument. Both endpoint arguments have R type B, with r normal. One could also use h:Πw:B.p w directly from the predicate comparison and the same two head paths. This exchanges C107's variable predicate in the subject for variability in a single declaration. Unlike [C116's separate one-step test](../research/claims/C116.md#a-separate-single-contraction-test), even the annotation of the contracted variable call is fixed and normal. The contraction takes place below binders. This single-declaration version makes no assertion about a lower argument.

## Seventh test. Only one declaration need be reducible

The two tests below use **the same fixed pair**, even with the same order g,k,h,t of the four free variables. Each declaration is closed on its own, with R sort e. Put k:D as before. In each test ask for

    f₀ = λp:H.t p r g (λd:e.h r (w(p)) g e)    : G
    v  = λX:e.λx:X.k X (λd:e.x)                 : H

in R. Keep f₀ i with an R-sorted normal form, and require that f₀ v lose **all** R typings only at the last of its three unique steps, with R sort e at each earlier stage. Both arguments v and i are upper, v is lower. The order of the two operator inputs to h here is r and then w(p).

* In Ω⁺, or separately ★, such an example with **k,h,t normal in their declarations** exists exactly on failure of historical EP in the corresponding question.
* Such an example with **all four declarations normal** exists exactly on failure of [Six](../research/claims/C103.md) in that table.

In the first statement even g's declaration may be required to have the form (λx:U.e → C) u of the sixth test. Adding any number of dummy e declarations before the four makes no difference. The original interior variable list is not bounded. The new step is to remove the reducible A from the two callers in the sixth test. The two clauses together do **not** equate failure of EP with failure of Six.

### Closed sorting data

Take a normal closed telescope Z with a closed normal [C089 supply](../research/claims/C089.md#tests) q, and E normal with Z ⊢R E:e. Put

    L = ΠZ.e                 b₀ = λZ.E
    P(b) = b q               P₀ = b₀ q .

In scope b:L we have P(b):e by R, joining each domain against the corresponding assignment of q. It is normal since b is a variable. Also L:e and b₀:L by R, with both terms closed normal. The same calculation gives P₀:e in R.

Use either of these two choices for g, and for a type N(b) and expression a(u) under b:L, u:N(b).

**General failure.** Take the sixth test's A, W, g:W, a(g) = g e. Choose Z,E,q with P₀ ↠ A by the [unconditional normal representation](2026-12-15-normal-inputs-for-head-observations.md#third-test-an-unconditional-representation) at A:e. Use N(b) = e → P(b) and a(u) = u e. Thus a(u):P(b) by R. The declaration W converts to N(b₀), since W ⇝ e → J and P₀ ↠ A ↠ J. In particular a(g) has an R assignment below P₀ and λd:e.a(g) has no R typing under g.

**Failure of Six.** Take a failing instance E(q) from the [closed equivalent of Six](../research/claims/C103.md#the-equivalences). Use

    g : ΠZ.E          N(b) = ΠZ.b Z          a(u) = u q .

Here a(u):P(b) by the same R spine calculation. The declaration of g is normal with R sort e. N(b₀) reduces to that declaration by contraction on the formal variables. Also a(g) has R assignment E(q) below P₀. Any R typing of λd:e.a(g) would sort a reduct of E(q) by [C103's inversion](../research/claims/C103.md#two-closed-normal-expressions-for-one-input), impossible.

Thus in both cases N(b) has R sort e in the generic scope. It is normal, as is a(u). Under g the two facts needed are exactly the convertible declaration and the obstruction at the normal expression a(g), with an R assignment below P₀.

### The same callers

Write S(P,y) for Πl:(P → e).l y. In the following two declarations j and w have type B from test five. Write P for P(b) under b:L. Each line is independent of the other declarations.

    h : Πj:B.Πw:B.
          j L (λb:L.Πu:N(b). w P (λy:P.e → S(P,y)) a(u)) b₀

    t : Πp:H.Πj:B.
          j L (λb:L.Πu:N(b). (e → S(P,p P a(u))) → e) b₀ .

The expressions are normal. In the generic scope a(u) has **exactly** type P, so each inner body has R sort e. Thus the arguments to j L have types L → e and L, giving the R sort of both declarations. The clauses are valid also when Z is empty.

Upon giving j the closed r, weak-head computation supplies b₀ before the Πu binder is reached. At h this uses the second argument w as well. Consequently the next domain is N(b₀) and admits g by joining it with its declaration. Retain the codomain. The two remaining assignments are, up to the indicated head steps,

    h r w g    : w P₀ (λy:P₀.e → S(P₀,y)) a(g)
    t p r g    : (e → S(P₀,p P₀ a(g))) → e .

We are now in the fifth computation with P₀ in place of A, a(g) in place of a and S in place of c. For clarity, at w(p) the first assignment reduces to e → S(P₀,p P₀ a(g)). The argument of S is R-typed at P₀ by keeping the return of p P₀ while reducing its domain. This proves the R typing for f₀. At i both inner terms reduce to a(g), which the variable l in S can accept at its assignment below P₀. This types the normal form on i. At the intermediate w₂ use the same domain-only reduction in the introduction type P₀ → P₀, as in test five.

At w₁ the head computation of the first assignment reaches

    e → S(P₀, k P₀ (λd:e.a(g))) .

No reduct of the codomain can be sorted. The variable l and then k force an R typing of λd:e.a(g). Drop l and all extra declarations by strengthening. This contradicts the choice of g in either case. Factoring the successive product exposures at h as in test five forces every assignment of h r w₁ g e below this very codomain, giving the loss.

Conversely either negative endpoint contradicts EP. In the all-normal case ordinary subject reduction gives a normal ordinary judgment with assignment e in a normal telescope. By C103 this contradicts Six. If padding was included the same reasoning applies directly. This proves both statements.

As noted in review, the second equivalence still holds when each declaration merely has a normal form. Use [C103's normalization of declarations](../research/claims/C103.md#what-this-leaves) on the last ordinary normal judgment, then transfer back by R assignment reduction on the variables. Thus an EP failure consistent with Six requires the exceptional declaration W to have **no normal form**.

## Outcome

Historical expansion postponement is **open**. These are informal arguments. Independent readings checked tests 1–3, 4–5 and 6–7, including the use of the closed C096 input and the order of the supplies to the two callers. No new kernel theorem is claimed.

The classification eliminates all other arguments at H from the gap between upper and lower. It does not show that every handling function at G is upper. In fact that assertion is as hard as EP, even restricted to functions that handle the application to i. No step assumes that each of the normal projections in the original plan can be made lower. Testing those with an arbitrary higher-order return on all upper inputs would already include the obstruction in the first two tests.

In particular, on an ordinarily sorted infinite [two-branch display](2026-12-14-head-provenance.md), the same implications would supply the failure in test seven, by the loss forced by the display. The three-step computation there cannot be the infinite display itself. Its possible failure is in typing its normal endpoint, through the assignment of a later application. The [paired binders](2026-12-14-head-test-limit.md) already show why the converse to a display obstruction needs a separate argument. The printed direction is separately refuted.

The remaining question from this route is whether one can deliver the **actual first return** of W by normal open syntax and normal actuals. The representation in test seven gives a term reducing to that return. This allows a sorted ancestor, and is insufficient to transfer a loss. Can we force the missing contraction before the first product is reached, or prove that some earlier residual already has the same permanent loss?
