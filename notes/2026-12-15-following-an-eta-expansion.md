# Following an η expansion through an assigned type

15 December 2026 · [Issue 137](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7734885351) · [Problem](../research/problem.md)

**Results.** A [finite transfer on R proofs](#fourth-test-a-finite-proof-check-for-the-two-normal-arguments) separates two obstacles. [One](#fifth-test-the-first-stop-on-its-own) occurs before sorting the return. [The other](#sixth-test-the-second-stop-with-a-permanently-neutral-function) can occur with a stuck function. Each still carries the full problem. A [single closed substitution](#eighth-test-undo-the-substitution-of-a-closed-expression-for-a-variable) preserves and reflects existence of R typings and R-typable reducts for ordinary subjects in R-valid contexts.

## Plan before investigation

Start at the [normal pair](2026-12-15-definitions-before-their-uses.md#two-normal-subjects-differing-by-one-η-contraction). The term with the extra lambda has an introduction using a sorted assignment. Try to transfer that assignment through the two arguments' actual computations inside their types. Track the old written annotation and the domain of a supplied function separately. Check whether β conversion of the outputs suffices, what happens to a copy of the extra lambda during typing, and which parts of a [two-branch display](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation) can be affected. Test against arbitrary local suffixes and nonfunctional product rules. Seek a global argument and pivot within eight unsuccessful tests. Do not assume the existence of a head display in an arbitrary failure, in view of the [paired binders](2026-12-14-head-test-limit.md).

Use ordinary D and reduction-only R as in the problem. In Ω⁺ or ★ take e, and in an R-valid context containing h:H write

    r⁺ = λX:e.λf:X → X.λF:(X → X) → e.F (λv:X.f v)
    r  = λX:e.λf:X → X.λF:(X → X) → e.F f
    n⁺ = h r⁺ e              n = h r e
    m⁺ = λd:e.n⁺             m = λd:e.n .

The d is unused, with weakening understood. The test assumes a **common R assignment** A of n⁺ and n and an R assignment e → A of m⁺. It asks whether m has any R typing. A normal argument can have a redex in its assigned type after supplying parameters of that type. Neither typing system uses η conversion.

## First test. How the two first returns differ

In any PTS put a mark on any number of extra lambdas. Besides ordinary syntax use a constructor with two children L,f rendered in two ways

    +    λv:L.f v             −    f .

Here the fresh v binds in neither input. Render the children recursively according to the same sign in each case. The visible lambda on the left has a weakening in f. No type compatibility is required for this raw operation. It commutes with simultaneous substitution, with the corresponding marked images used on each side.

**Head calculation.** If the plus reading reaches a first product by weak-head evaluation, so does the minus reading. The converse holds if the plus reading is ordinarily sorted. Their products are the two readings of the same marked product. The analogous assertion holds at a sort.

To prove this, expose the application spine syntactically. A mark at the head with an actual argument can be removed on the plus side by one head step, leaving that very argument applied to the function in the mark. Do nothing on the minus side. A mark at the head without arguments stops the plus side at a lambda. For the assertion **from minus to plus** one must exclude stopping there. In raw syntax f could itself be a product. Thus the converse above needs its extra hypothesis.

When the plus reading has an ordinary sort, a leading unapplied lambda at any such stage is impossible by ordinary subject reduction and generation. At an ordinary head redex take both steps together, substituting the marked argument into the marked body. This also handles extra operands following that redex. At a product or sort both sides stop. Other heads preclude the required evaluation. Only finitely many moves removing a mark can occur without a matched step, since these alone strictly decrease the marked expression. This proves the calculation in both directions as stated. In the unrestricted converse take f a product with no argument to see the issue.

### Apply this to the assigned type

Read h's declaration at its occurrence. It reaches a first product P by generation and exposure at the first application. On supplying r⁺ or r in the codomain of P, both resulting expressions reach first products again. Indeed in an R proof the assigned product used for h is a reduct of P by [head factorization](../research/claims/C038.md#1-the-descent-test). Thus each expression reduces to the product used for h applied to that argument. Conversely these first products can actually be used by R. Join only the domain of P to the assignment of the actual operand in the proof, retaining P's return, and similarly for the last operand e.

Use a single mark in r⁺, at λv:X.f v. The computation after the first application therefore ends at two readings of one product. Supplying e in its codomain yields a marked term M, with readings U⁺ and U, such that

    n⁺:U⁺ in R              n:U in R
    U⁺ ↠ A                   U ↠ A .

In fact **every** R assignment on either side is below the corresponding indicated return, by lookup, application inversion and factorization at the two products. The statements hold under weakening, including d:e. The mark may now occur repeatedly, even inside another mark. No step inside the body of the extra lambda while keeping that lambda was needed so far.

Invert the introduction for m⁺ under d:e. Use W for the body assignment at formation, before any reductions on the introduced product. We have

    U⁺ ↠ W ↠ A            W:t in R          (s,t,u) a rule, e:s an axiom .

Here and below U⁺,U,A carry the weakening where needed. For m it suffices to find **any** reduct of U with R sort t in this extension. More precisely having a reduct with a sort permitted as second input at some axiom out of e is equivalent to having any R assignment for m. This follows by the same inversion and by reducing the assigned U before introduction. Thus we need only follow the finite path to a sorted W. We cannot require W to be literally the reading on the other side.

## Second test. Project an arbitrary path to the sorted return

Add another constructor with three children L,D,b. Its two readings are

    +    λv:L.b             −    λv:D.b ,

using the corresponding readings of the children. Here b is in the scope of v. In particular a step in L is invisible on the minus side, and the chosen D is not altered by that step. If a nested change requires more than one annotation at a lambda, two visible ones suffice. The new constructor makes sense on arbitrary terms.

**Projection.** Given a marked term M with both constructors available and any reduction of its plus reading, the endpoint can be marked with the same two constructors so that its minus reading is a reduct of the initial minus reading. No type condition or join premise. This assertion is directional.

Follow one β contraction. In ordinary syntax keep the enclosing nodes, and at an ordinary applied lambda substitute the marked operand. At a lambda with two annotations substitute likewise, dropping both annotations. At an applied first constructor a contraction on the plus side gives f applied to the operand. The minus reading already has this application. In retained children use the same procedure at the given position. The only remaining case is a contraction at the application **inside** λv:L.f v. Its function f on the plus side must be a literal lambda.

* If f is an ordinary lambda λw:D.b, use the new constructor with L,D and b, identifying w with v. The minus side does nothing. If f has two annotations, take just its minus annotation as D in this construction.
* If f itself starts with the first constructor, say with children K,g, the result of the contraction is λv:L.g v. Keep the first constructor with L,g. The two minus readings are identical.

All formulas use weakening and the identity substitution for a fresh variable in the relevant body. A step strictly inside the weakened f comes from one in f by reflection through weakening. Substitution for ordinary or doubly annotated lambdas commutes with both readings by the usual lifting of the variable map. This proves the assertion by induction. At the second kind of constructor, steps in the common body lift under the actual binder. No choice of an antecedent for a disappearing binder is necessary.

Consequently on the path of test one we have an explicit pair

    W in R at t            W′ below U
    W ≡ W′                 W′ in D at some t′ .

Indeed W ↠ A, U ↠ A and U ↠ W′. Ordinary correctness at the application forming n gives U an ordinary sort by product generation and substitution, and ordinary subject reduction gives the last assertion. It would be unsafe to infer t′ = t from conversion alone. For our two tables, e:e and (e,t′,e) for every t′ suffice for introduction at **any** recovered sort.

## Third test. A comparison reaching the application rule in any PTS

It would be convenient to project the R proof of W to W′. Even if both expressions have D typings, a domain used on the plus side is also used there as the assignment of an argument. The **two markings** on that same expression may be different. The two minus readings need not be the same. Merely comparing modulo β and η would not justify a β-only application. This test resolves the comparison at application itself.

### Seeing the end of a product

Say a term ends at p after k products if it is β-convertible to a chain of k products ending at the literal sort p. The domains are arbitrary. Equivalently one can expose the products successively at the head, working with the bound variable in each codomain, and then expose the sort. Indeed by confluence a common reduct retains the products and sort. Weak-head standardization and product injectivity give the steps recursively. Conversely concatenate the exposures under the successive binders. For a given k at most one such p exists.

For either kind of mark of the second test the following rules hold.

1. If the plus reading ends at p after k products, then so does the minus reading.
2. If the minus reading does, then so does the plus reading **when the plus reading has an ordinary sort**.

Use the first test repeatedly in the codomains. At the new constructor a head step with an actual on either side consumes the two annotations together. With no operand both readings are lambdas. The steps to a product or sort on the plus side still require no internal steps. In the converse direction each new codomain has an ordinary sort by ordinary subject reduction and generation. No named sort or binder is identified across different assignments in these two rules.

For an assigned product allow one exception to an ordinary marking, at its **outermost domain** only. In this exception write the two assignments as

    Πx:L.C⁺                 Πx:D⁻.C⁻ .

Here C is marked as usual. Require a marked D with D⁺ ≡ L. It need not literally read L. Call this a separate domain. The two rules about the terminal sort hold unchanged for assignments with this exception. They use the codomain only, and in the second rule the plus product still has an ordinary sort. Under any reduction on the plus product, project the codomain and keep D unchanged. A reduct of L is still convertible to D⁺. On the minus product reduce only the codomain. Thus the exception can stay at the outside of the product, as long as no demand for sorting that product has been made.

### Comparing different markings

Suppose an R application on the plus side uses exactly

    f⁺ : Πx:L.C⁺                b⁺ : L .

On the minus side suppose there is an ordinary typing of f⁻ b⁻ and we have already obtained the two R assignments

    f⁻ : Πx:D⁻.C⁻               b⁻ : N .

Require the above witness D for the two domains and a marking on the pair L,N, possibly with a separate domain at the top of that pair. Also require a marking on the actual terms b⁺,b⁻ without that last exception.

**Claim.** D⁻ ≡ N, even when the specification is nonfunctional.

By ordinary generation f⁻ has some product type whose domain is an assignment of b⁻. Every two product assignments of that function have convertible domains by the [ordinary comparison of types](../research/claims/C026.md#why-the-test-works). Indeed either the assignments convert or they are product chains up to conversion, with convertible corresponding domains and distinct terminal sorts. Hence D⁻ is convertible to the assignment of b⁻ in that ordinary application. If N is not convertible to D⁻, the same comparison for b⁻ says that D⁻ and N end at **different** sorts after the same number k of products.

The plus domain L has an ordinary sort, by soundness, correctness and generation on the product assigned to f⁺. So N's terminal sort must be L's by rule 2. This is also the terminal sort of D⁺ since D⁺ ≡ L. Rule 1 gives this very sort on D⁻, a contradiction. This proves the claim.

Join the domains and retain the codomain. The two results C⁺[b⁺/x] and C⁻[b⁻/x] now have one ordinary marking by substitution. There is **no separate domain left**. This application argument needed neither a sorting of N nor an assumption about uniqueness of the domain sort of any product. It did need the ordinary typing of the minus application. It is invalid to infer that ordinary typing just by deleting an η expansion.

## Fourth test. A finite proof check for the two normal arguments

Use R proofs with valid-context lookup, literal sorts, ordinary product formation, application, introduction with separate formation premises, and assignment reduction. These are equivalent to the given R rules in R-valid contexts by generation and weakening. In particular we keep a proof for the **body assignment** at an introduction, separate from that for the domain. Scope can be enlarged by weakening the entire derivation before starting. Use the first kind of mark for a pending η expansion. Start without the second kind. We first give a sufficient calculation allowing two explicit reasons to stop.

* In projecting a β step, stop if a new pair of different annotations is required by the second test. More precisely, initially stop even when the annotations agree if the inside application would consume a literal ordinary lambda. The case of one pending mark consuming another pending mark is allowed.
* At an ordinary lambda introduction, stop if the projected body assignment still has a separate domain. An exception to this stopping rule will be given below.

These rules are about **the steps used in the proof**, not all reductions of the plus subject. Use the steps actually chosen in each assignment reduction. The operations below are finite even for open syntax with nonnormalizing types.

### Transfer

Given an R proof on the plus side, assume the minus subject has some ordinary typing in its own context. Require the same variables in the two contexts, with declarations paired by ordinary markings without separate domains. Require R validity of both. If the calculation finishes, it constructs a minus R assignment paired with the given plus assignment, possibly with a separate domain at the top. In particular a literal sort on the plus side is recovered **identically**, since neither mark nor the exception has a sort as its plus reading.

Proceed by induction on the R proof.

* At a variable use the pair of declarations, and at a sort the given axiom. At a product use both inductions at the literal inputs of the plus rule, extending by the actual minus domain once it has been sorted. The ordinary typings of the minus subjects come from generation of the given minus derivation. This also applies to ordinary lambda domains and bodies.
* At an application apply the third test. The marking returned for the function must display a product on the minus side since it does on the plus side. This uses the syntactic result of the induction, prior to further reductions. Both minus subterms have ordinary typings by generation.
* At an ordinary lambda process its domain and body proofs. If the assigned pair for the body has no separate domain, use this very marking as **subject marking** in the induction on the formation premise for the body assignment. The required ordinary typing of the minus assignment follows from correctness, using the just obtained R typing of the minus body. The exception would be a bare sort without an axiom. We justify this boundary below. Thus recover the literal second input of the plus formation rule and introduce in R. Pair the two assignment products structurally.
* At assignment reduction project along the actual path, retaining any separate domain just as in the third test. Reduce the minus assignment by the projected steps.

An introduction at a pending mark has a different calculation, given next.

For the bare sort boundary the minus body assignment is itself a sort, say p. The plus one has a sorting proof and the marking is ordinary. By rule 2 it ends at p with zero products, hence reduces to p. Ordinary subject reduction on its sorting gives an axiom for p. Thus the required minus typing exists also in this case. We did not infer a general R subject reduction assertion at this step.

### The pending mark

At the introduction for λv:L.f⁺ v obtain, before trailing reductions in its body,

    f⁺ : Πw:B.C        v:B        C[v/w] ↠ W .

Here the application and variable judgment are in the extension by v:L. The product on the function can be taken from the smaller proof at f⁺ **strengthened** to the preceding context. In detail, every assignment to the weakened f⁺ is independent of v, by [agreement](../formal/FrontierResearch/Thin.lean#L73-L131). Drop v also from its derivation, using lookup in the valid shorter context. This does not increase height in the indicated proof presentation. Indeed every subject of a structural premise is independent apart from the local binders entered on the way down, and its assignment is independent by agreement. For the extra formation premises this follows first for the written domain, and for the codomain from agreement at the body. Dropping the unused declaration in every node leaves the same inference, acting on a reduction path by the corresponding variable map. One may use the variable of the same index for an unused index being dropped, since that image is never inspected. This reasoning allows the unused name to precede any further binders of the subproof. It does not require an inhabitant of L.

After this strengthening the displayed B and C refer to that product, with the weakening implicit in v:B. Thus L ↠ B by lookup inversion, cancelling the weakening on both terms by a variable map. With w identified with v, the path to W starts exactly at C. Apply the induction to the smaller proof of f⁺ at that product in the shorter context. The required ordinary minus typing is precisely that of f⁻, the entire minus subject at this node. Obtain

    f⁻ : Πw:D⁻.E⁻           D⁺ ≡ B       E⁺ = C

where E is an ordinary marking and D covers also the case of a separate domain. Project the path from C to W in the marked body E. This gives a marking W,W′, or the first stopping reason. Reduce the assignment of f⁻ only in its codomain to obtain Πv:D⁻.W′. Return this paired with Πv:L.W using D⁺ ≡ L. No R sorting of D⁻ is needed at this stage. In particular the induction **does not** put the minus f back under a binder whose declaration it has not sorted.

This proves the transfer claim, including the induction measure. No introduction at a pending mark requires using the formation proof of that introduction on the minus side.

### Where the extra domain can be required

A separate domain can be created only at a pending mark. It survives trailing assignment reductions. An application discards it in both function and operand positions. An ordinary product or lambda produces an ordinary marking on its result. Hence the second stopping reason can occur only with a pending mark **as the whole immediate body of an ordinary lambda** at the current subject. This may be in the formation premise of an earlier introduction, in syntax originally found only in an assigned expression.

If D⁺ = L as syntax, there is no need for the separate domain. Use D itself to pair the domains, even if the two parts were reached by different proof routes. In particular if the written L is β-normal at this point and the function induction returned an ordinary marking, the equality holds since L ↠ B. A version covering nested pending marks is to keep the stronger witness D⁺ **below** L whenever possible. At a pending mark compose reductions. At a separate domain under a later reduction of L this stronger assertion may be lost, so keep just conversion in general. A **check** for a given run can instead pair the domains whenever a separate ordinary marking of L,D⁻ is explicitly available.

### Consequence for a failure

Start directly with the proof of m⁺ and the single mark on r⁺, with unmarked context. The ordinary typing of m follows by converting n from the shared A to the sorted return of n⁺ used for introduction, as in the proof of the normal test. We obtain the following necessary condition in either table, without changing the suffix used in a witness.

> If m has no R typing, then **every** R proof of m⁺ at the required assignment, with its actual paths, encounters at least one stopping reason. Either an inside application in a pending expansion consumes an ordinary lambda or an ordinary introduction requires a pending mark as its whole body with the indicated domain matching problem.

One can use every proof of m⁺ at any assignment once ordinary typing of m is known. The check may skip portions of the plus proof, specifically through a pending mark. This rules out proofs needing only head computations at tested assignments with no exposed pending marks in these immediate bodies. The conclusion also covers arbitrary further reductions whose projections avoid the two demands. It does not say that a stopping reason actually implies failure.

In fact, as pointed out in review, start directly at the first returns U⁺,U. For **every** path U⁺ ↠ W to an R-sorted expression, at any permissible second sort, project that path and then try the sorting proof at W. If neither stops, the projected W′ has the same R sort by transfer. The ordinary typing needed at W′ follows from the typing of U by the second test, without any W ↠ A requirement. Thus in a failure every such path and proof encounter a stop before finishing the sorting proof. No trailing assignment reduction after introduction can be responsible for this necessity.

## Fifth test. The first stop on its own

One might hope to avoid the first reason by trying a different order of reduction **to** W. If this could always be done, EP would follow. There is no requirement of successfully transferring a sorting proof in the following result.

**Assertion.** Use the first test with the two normal arguments and mark the first returns as there. Whenever the premises of the normal test hold, some path to an R-sorted reduct of U⁺ can be projected without consuming an ordinary lambda inside a pending expansion.

In either table this assertion is equivalent to EP. With EP the empty path works. Indeed U⁺ is ordinarily sorted. Conversely use [the normal test's data](2026-12-15-definitions-before-their-uses.md#two-normal-subjects-differing-by-one-η-contraction) under failure of EP. To fix notation again, [C089 Seven](../research/claims/C089.md#tests) gives normal Z and E, an R-valid Γ of arbitrary prescribed minimum length and the normal supply σ, with Eσ normal and without any R typing in Γ. Use

    Y = ΠZ.E       I = (λZ.E) σ      U₀ = Y → ΠZ.(λZ.E) Z
    V = Y → Y      q = λy:Y.y         a = (λv:U₀.v) q
    C(b) = Πy:Y.ΠΓ.Πl:((e → I) → e). l (λd:e.(b y) σ) .

We use U₀ here for the closed type to keep U for the first return. The facts needed are U₀ ↠ V normal, U₀,V,Y of R sort e, q of type V and C(b) of R sort e at b:U₀. In particular C(a) has R sort e, and no reduct of C(q) has any R sort by [spine inversion](2026-12-15-definitions-before-their-uses.md#eighth-test-one-variable-occurrence-in-a-closed-argument).

Take p = λs:V.s. For h as in the normal test, the first returns on the two sides are

    C((λv:U₀.p v) q)                     C(p q) .

The mark in the first expression is precisely on λv:U₀.p v. Both returns reduce to C(q). There is an R-sorted reduct C(a) on the plus side, by contracting p v before supplying q. The assignment of m⁺ can therefore be e → C(q). The normal test proves these facts with all actuals exhibited, including a sorting proof at the same declaration h on both sides.

In any projection avoiding that internal step, the marked argument of C can only be one of

    (λv:D.p v) q            p q             q            with U₀ ↠ D .

At each of the first two forms the whole application stays intact or reduces to the next form. The projection p and q are normal. Every R assignment of each form must be V. In the first form invert the applied lambda. Its body can only get V from the identity at V, and the successive assignment reductions and substitution keep this closed normal type. The other two forms are immediate. At the further application to y the only additional contraction is q y to y.

Apply the same spine inversion as for C(q). Reductions in Γ and I do not affect the forced assignment at the normal final supply. Reopening and strengthening recover a forbidden sorting of Eσ. Thus **every path to any R-sorted reduct must have contracted p v while still under the binder**, independently of how the end sorting was proved and even though the beta contraction on q is immediately available. This proves the equivalence. In particular the danger can occur with a closed normal supplied function whose body is a single variable.

## Sixth test. The second stop with a permanently neutral function

Could the other stop be removed whenever the supplied function is stuck at a variable? The answer would also settle EP. Use the same B₁,r⁺,r from the [normal test](2026-12-15-definitions-before-their-uses.md#two-normal-subjects-differing-by-one-η-contraction), so

    B₁ = ΠX:e.(X → X) → ((X → X) → e) → e .

First use a preceding variable g:G before h and keep m⁺,m unchanged. Then use just h as the ambient declaration. Both versions have normal subjects.

### A function for which the domain is the problem

Keep the data of the fifth test under failure of EP. Put

    X = C(a)                X ↠ C(q)          M = e → X → X
    Q = λb:U₀.e → (C(b) → X)
    G = Q q                 f = g e           under g:G .

The closed G has R sort e by the sorting of C in b:U₀ and reducing the assigned domain of Q to V to accept q. Its first product is e → (C(q) → X). Consequently f has R assignment C(q) → X and every R assignment reduces from it. The following two subjects under g have very different introductions.

    t⁺ = λd:e.λv:X.f v             t = λd:e.f .

At v:X reduce its assignment to C(q) and keep f's return X. This gives t⁺ the exact R type M. For t a putative introduction would require an R sorting of a reduct of C(q) → X. Invert the domain of that product and strengthen away the unused variables. This is impossible. Both terms have type M in D, since C(q) ≡ X. Here f is normal and it remains a variable application in every ordinary reduction of the subject.

The calculation also works for any f with that exact R assignment for which every assignment of **every reduct** is below C(q) → X. Require the bound also under unused declarations, equivalently by strengthening. Then no reduct of t has an R typing. We will use this generality below.

### Make the two returns join by β alone

The two t terms with f = g e are not β-convertible. A common body assignment in the original test is essential. Place t in a position that can be erased, but only when losing the desired choice of return. Use

    K = U₀ → M → U₀             p = λb:V.λs:M.b
    b⁺ = (λz:K.z q t⁺) p       b = (λz:K.z q t) p .

The two terms go to q by β alone. Since K ↠ V → M → V, p has an R assignment below K. The head z at K accepts q by domain reduction, then t⁺ at M, with exact return U₀. Thus b⁺ has R type U₀, and C(b⁺) has R sort e by exact substitution. The term b at the same type is legal in D.

**No reduct of C(b) has an R sort.** Every reduction of b retaining a reduct of t is useless, since an R proof of a subject containing that reduct would give one of it in the actual scope. The extra declarations can be removed or one can invert directly and strengthen the sorting of the closed reduct of C(q). In particular if the enclosing annotation K has reduced, this does not affect the argument. Before supplying p the head z is a variable, so the only way to remove t is to supply p, contract the call of the projection to q, and erase t at the second application. Reductions of M in p are immaterial. This leaves q. Until then b cannot be a lambda. At b y the only further step across that boundary is q y to y. Thus in the absence of t the same spine inversion as in the fifth test applies. This proves the claim with all reductions of C allowed. The fact that both b terms return q is insufficient by itself.

### A declaration for the fixed normal test

Define

    L = λj:X → X.e → C((λz:K.z q (λd:e.j)) p)
    H = Πw:B₁.w X f L .

Here and in weakening a term under fresh binders retains its original free variables. By the calculation at b⁺, this time using λd:e.j at M, L has R type (X → X) → e. At f use its R assignment C(q) → X by reducing the assigned input X → X of w X only in the first field. The return of w X is independent of this operand in its type. Thus H has R sort e under g. In the context g:G,h:H the first returns for h r⁺ e and h r e are exactly C(b⁺) and C(b), by head computation of r⁺ X f L and r X f L, including the last contraction on L. Use the shared assignment C(q). Introduce m⁺ using C(b⁺) and reduce afterwards to e → C(q). There can be no R typing of m, by the first test and the preceding impossibility.

In the marked first returns, the only mark is on λv:X.f v, the whole body of λd:e inside t⁺. Its function f is neutral. **No projection from the first plus return can consume an ordinary lambda in this mark.** All copies keep g free and the function f unchanged. The marked occurrence is under an unused binder d. In particular there is an R sorting at the empty path. When transferring that sorting, the computation can work back up from f at the exact C(q) → X. The resulting separate domain is C(q) in place of X at the introduction for t⁺. This is precisely the second obstacle.

### Keep one fixed extra operand and just one ambient name

Use the closed normal J of [C106](../research/claims/C106.md) and put

    J = ΠT:e.ΠF:T → e.Πx:T.F x
    f(d) = d U₀ Q q e
    H = Πw:B₁.Πd:J.w X (f(d)) L
    nᵢ = h rᵢ d e              mᵢ = λd:J.nᵢ .

The two rᵢ are the same r⁺,r as before. Here d is a further actual between rᵢ and e. Under d:J, f(d) has exactly the indicated assignment C(q) → X by reducing the domain to V at q and exposing the first product of Q q. Every reduct is still headed by d and all its assignments are below that product's codomain, by the spine inversion of the fifth test, allowing reductions of U₀,Q and q independently. Thus the same argument applies. The two bodies under h,d have shared assignment C(q), and the first lambda has R assignment J → C(q). The second lambda has no R assignment.

Consequently asking for any R typing of the second lambda under these three premises tests EP even with **one ambient declaration**, a fixed normal used binder and a variable-headed function at the sole residual mark in the first returns. One may require also that the plus first return itself have R sort e and that the occurrence of d in each normal body be linear. For the positive implication, the shared assignment again gives the ordinary introduction as in the fourth test. For the converse the construction established all these extra requirements. No change in the number of operands of the underlying C089 supply was required.

## Seventh test. Replace the stuck function by a closed term

In fact we can keep **exactly** λd:e.h rᵢ e with h alone. This time the function supplied to the marked expansion is closed and has no weak-head normal form. The idea of using a polymorphic term here is due to independent review. A trailing dummy argument will force all assignments of every reduct to reduce from a specified type. We prove that property in arbitrary contexts.

### One fixed term

In any specification with e:e and (e,e,e), write

    S = ΠT:e.T .

Use the existing [inhabitant](../formal/FrontierResearch/BlockedCalls/LossChain/Closed.lean#L12-L23) J₀ of S. Its R typing in ★ maps into the given table by replacing ★ by e, preserving applications, assignments and β reductions by induction. The term is closed. It has an infinite weak-head computation. For clarity, use the symbols of [C018](../research/claims/C018.md#a-loop-with-a-visible-identity), changing the final ★ in Δ to S, and taking the handler h₀ with body c Δ y (step c) **without** applying an extra F. Here step c is C018's S c, unrelated to our type S. This gives precisely J₀ with the displayed change of sort. Put cᵢ₊₁ = step cᵢ and hᵢ₊₁ = hᵢ⁺. Then

    cᵢ Δ hᵢ (step cᵢ)  ⇝  hᵢ Ω hᵢ⁺ (step cᵢ)
                        ⇝  cᵢ₊₁ Δ hᵢ₊₁ (step cᵢ₊₁) .

These are positive-length head paths. Indeed the head computations cᵢ p h ⇝ h Ω h⁺ and hᵢ x y c ⇝ c Δ y (step c) hold by the same inductions as there. Passing from c to step c changes only p, and passing from h to h⁺ changes only x. Neither change affects the indicated result. This argument does not require two stages of the computation to be equal.

Use O = J₀ S, itself of type S by R. It too has an infinite weak-head computation. By standardization no reduct of O can be a lambda. The extra application permits the following shorter proof of the last fact, also checked below. In the context T:e, J₀ T has type T, so none of its reducts can be a lambda by ordinary subject reduction and generation. Substitute the product S for T. This cannot create an opportunity to expose a lambda, by [reflection for non-lambda images](../formal/FrontierResearch/NeutralImage.lean#L60-L73).

### The assignment after two operands

Let T have R sort s in any R-valid context, with (e,s,e) available, and define

    o(T) = O (e → T) e .

This term has R assignment T exactly. It has no weak-head normal form and no reduct can become a lambda, sort, product or variable-headed spine. We claim that **every R assignment to every reduct of o(T) reduces from T**. The claim continues to hold under weakening.

Every reduct has the form O′ (e → T′) e with O ↠ O′ and T ↠ T′, since neither application can contract at the root. Invert the R typing to get an assignment Πt:A.B to O′. By ordinary subject reduction O′ has ordinary assignment S in this context. By the same comparison of two assignments as in the third test, the two products are convertible. Indeed S cannot convert to any tower ending in a sort, since its codomain is the variable t. Thus B ↠ t by product injectivity and irreducibility. The head computation of B reaches t, using standardization at this variable with no operands. This computation persists when supplying e → T′ for t. It reaches **that product itself as the first product**. Therefore every product used at the final application is a reduct of e → T′ by head factorization. Its result at e, even after reductions, is below T′ and hence below T. This proves the claim. Merely applying O to T without the two-step arrangement would not give this proof. An assignment with an extra computation before exposing T could still be available.

### Return to the two normal arguments

For the desired assignment the type C(q) → X is not R-sorted, so the direct construction o(C(q) → X) is unavailable. Use

    f = O G e               G = Q q

with the data of the sixth test. This G has the requisite R sort e and reaches e → (C(q) → X) by weak-head evaluation. The proof above applies verbatim up to the head computation B[G′/t] ⇝ G′ for any reduct G′. Continue to its first product. It exists by confluence, and is a reduct of e → (C(q) → X) by factorization from G. Thus f has R assignment C(q) → X by reducing the actual assigned G, and every assignment of every reduct is below it. This time all variables in f are bound internally.

Now repeat the sixth test with this f and H = Πw:B₁.w X f L, with only h:H in the context. The negative proof uses arbitrary reducts of f in t. The bound just proved is sufficient. There is no new opportunity to erase the lambda in t until the actual projection p discards it. There is no internal contraction of the pending expansion at its application to v, since no reduct of f can be a lambda.

**Consequence.** In either table it suffices to ask the original normal test with these additional requirements on the first returns.

* The plus return already has R sort e and the two first returns have the same reduct A, used in all three premises.
* There is only one mark. It is the immediate body of an unused lambda at e. Its function is closed, has an R assignment and no reduct of it is a lambda.
* On every reduction of the plus return it is impossible to trigger the first stopping reason.

With EP the conclusion follows directly, while the construction gives failure of this restricted test if EP fails. Moreover in the given sorting of the plus return one can use the indicated assignment of f, with the original mark as the only pending mark in t⁺. The second stopping reason is then encountered even with no earlier projection needed at the first return. Thus preventing all inside contractions at the extra lambda is not sufficient for the general proof. This also distinguishes the problem of returning a sorted product from applying a function known to be unable to expose a lambda.

## Eighth test. Undo the substitution of a closed expression for a variable

In a context Γ,x:T,Δ with R validity, replace x by o(T), including in the declarations of Δ. Assume the rules of the seventh test for T. There is no bound on either part of this context. The term o(T) in Γ need not yet be closed. Write ρ for this substitution, dropping x from the context and lifting under the suffix. The resulting context is R-valid by exact substitution.

**Reflection.** Given Γ,x:T,Δ ⊢D m:A, all the following are preserved **and reflected** by ρ, with A changed to Aρ for the test in the new context.

1. The subject has some R typing.
2. The subject has an R assignment convertible to A. Equivalently it has one below A.
3. If A is a literal sort, the subject has R type A.

These equivalences hold also when one may choose **some reduct of the subject** on each side while keeping the same choice of target assignment on that side. A purported typing may be at a reduct of mρ where different copies of o(T) have been reduced independently, including in annotations. No typability is assumed for reducts of o(T) in general.

### Syntax with one distinguished name

Use the plus side for terms with the supply already made, the minus side for terms in the original context. Keep all other variables as names on both sides. Instead of either kind of mark in the second test, allow an atom read as

    +    any particular reduct of o(T)             −    x .

Here the plus expression is weakened from Γ to the position of the atom. A reduct of the weakening is still the weakening of a reduct. This follows by reflection of a single contraction through an injective renaming, iterated. Alternatively choose fresh binder names throughout, since only names free in T can occur freely there. Use this atom at each occurrence of x. Ordinary common variables include all names of Γ and Δ. Pair Δ's declarations by the original markings on these declarations, before reducing any copies.

Both readings commute with substitution for a fresh **local** binder, as the atom depends only on Γ and possibly x. All raw reductions on the plus side project to reductions on the minus side. Inside an atom change its stored reduct and take no minus step. No application of an atom to any operands can contract its first application at the root. No surrounding substitution gives an atom a new free local variable. These facts prove the projection by induction. In particular given mρ ↠ v the endpoint v is paired with some m′ with m ↠ m′. The marking is not recovered by testing for equal syntax.

The terminal-sort rules of the third test work **in both directions without the sorting proviso**. At an atom neither side can reach a product or sort at its head with any list of operands. On the plus side the supplied term never exposes a lambda or those constructors. On the minus side x is a variable. All other head computations correspond step for step, including on the product codomains. No property of a product hidden inside a stored expression is needed.

### Rebuilding the typing

Take a paired subject with any R typing on the plus side, an ordinary typing on the minus side and R validity of its two paired contexts. The contexts may already have further local declarations with such paired types. There is a minus R assignment paired with the given plus assignment.

Use the proof transfer of tests three and four, with **no separate domains and no stopping cases**. At an atom, any R assignment descends from the weakening of T by the seventh test. Give x this assignment by lookup and reduction on the minus side. This is the very same expression over Γ on both sides, up to weakening, so use a structural marking with no atom. This is a conclusion about the whole atom. There is no need to read the R proof inside it.

At another variable, the markings on declarations supply the result, including after lifting. At an axiom or product the literal result sort is recovered. At application use the third test with the terminal-sort rules just proved. In particular two different markings of exactly the same plus type need not have the same minus reading. The ordinary typing of the minus application and the exclusion of incompatible terminal sorts suffice to give convertible domains. At a lambda first sort the domain and extend. Infer the body assignment pair. Use this pair as subject marking for the formation premise on the codomain, which is available in the smaller plus proof. The ordinary typing needed on the minus side follows by correctness or the bare-sort argument in the fourth test. Then introduce with the recovered sorts. For assignment reductions use the projection on arbitrary paths. This proves the claim by induction and gives exact recovery of any literal sort on the plus side.

Apply this to v and m′. The latter has the required ordinary typing at A by ordinary subject reduction. For the comparison to A suppose the given assignment on v converts to Aρ. If the recovered assignment on m′ fails to convert to A, ordinary comparison of the two assignments of m′ forces different terminal sorts after the same number of products. These same incompatible sorts must then occur on the plus side, using the two marking pairs separately. This contradicts conversion there. This proves reflection, including the zero-step cases by taking the original marking. For the converse use exact substitution on the given R proof. Any selected reduction of m also substitutes, so the existential versions follow.

### The entire context

With e:e and (e,s,e) for every s, apply the result in declaration order, including at every changed later declaration. Thus for a finite R-valid context Θ there is **one substitution into the empty context**, depending only on Θ, which gives all six equivalences at once for every ordinary judgment there. It supplies x:T by O (e → Tρ) e with the already chosen prefix substitution ρ. Reflect these substitutions in reverse order. In particular all actuals are closed applications with diverging head computation. No separation of the actuals by fresh tags is required. Two variables of the same type may be given the same actual.

This is more than preservation of ordinary typing when closing by a polymorphic inhabitant. For example take any failed Five or Seven from C089. Replace the whole target context by these closed actuals. The resulting closed term has an ordinary typing and **no reduct with any R assignment**. Its head in Seven is now divergent. This does not give normal actuals for the original telescope. They are used on the target, after the normal supply from the source has already been taken into account.

### Limits

We used the ordinary typing on the minus side. For example in ★ take distinct X,Y:★, x:X and f:Y → ★. The application f x cannot be typed ordinarily. Closing by the construction gives the same term for X,Y and makes the application R-typable. No general reflection of conversion was claimed.

If the closed image handles its assignment in the sense of [C037](../research/claims/C037.md), then asking below each particular m′ρ and reflecting the response gives handling for the original subject. In the converse direction an arbitrary closed reduction can change the stored copies of o(T) separately. A typing of m′ only gives the instance with the original copies.

In fact preservation of handling already on **one variable** would imply EP in the two tables, as pointed out in review. Given failure use [C096](../research/claims/C096.md#two-closed-tests) to choose closed T with R sort e reducing to T₀ with no R-sorted reduct. The variable x:T handles T trivially. But o(T) reduces to o(T₀), which has no R-typable reduct. Invert both applications in a proposed typing. Since no reduct of O can expose a lambda, the first operand must still be e → T₀′ with T₀ ↠ T₀′. Inverting at that product would give an R sorting of T₀′, an impossibility after removing any unused declarations. Conversely EP gives handling by ordinary subject reduction and recovery, so this boundary is exact.

For the [two-branch head test](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation), no supplied atom can become an identity or expose a product or lambda. Consequently each finite head test on a ready ordinary input has the same outcome in the original and in its image. Head steps and the fields selected after them correspond by the same argument as for terminal sorts. At a retained k or h no older free name can project to this freshly bound variable. An atom at a whole argument or a whole codomain can display neither the required lambda nor the product. No atom can display a literal wrapper. These observations apply anew in the scopes selected on either side at each depth. This separates closing a given head problem from extracting such a problem from a general failure. The [paired-binder obstruction](2026-12-14-head-test-limit.md) to the latter extraction remains.

## Outcome

These are ordinary mathematical arguments. Independent review checked the two projections, transfer and its application comparison, the construction for the unchanged neutral function, both ways of using one ambient name, and the reverse substitution proof. Review contributed the test starting at every sorted return, the use of a polymorphic divergent term for the closed form and the handling obstruction. The focused check below verifies the bound needed on the assignments of that divergent term.

Historical EP, Six and existence of an infinite two-branch display remain **open**. The [printed rule](../research/claims/C001.md) is separately refuted. Both obstacles persist even with β-normal subjects and a common assignment. This is a pair of conditional implications under EP failure. Neither construction supplies an actual failing input.

The next question is how far one can vary the closed representative of a declaration while keeping the ability to recover an open proof. Can one ensure a fixed assignment bound on every reduct while preventing independent computation of the type stored in the representative from causing the last loss? The present construction settles the bound and permits precisely that independent computation.

### Focused kernel check

Local base `f2d505902d6d67dad339fd2a296cfab91ce47c79`. In `formal`, Lean 4.33.1 with one thread, `lake env lean --stdin` on the following input succeeded. The three axiom reports list only propext and Quot.sound. Here `still` excludes lambda reducts and `Track` bounds the assignment of every R-typable reduct. The proof of `bounds` works in an arbitrary PTS with the indicated self-axiom, even without assuming the expression G or the last actual a is typed. It uses the common-domain result of C026 and compares the codomains by applying to a variable. The proof of `specialization` uses the reflection argument for J₀ S. The instance `unit` instantiates this with the existing inhabitant in ★. No kernel verification of the transfer across two proof trees, the infinite head computation or the general equivalences is asserted.

```lean
import FrontierResearch.FixedPredicateActual
import FrontierResearch.SortPaths
import FrontierResearch.PredicateHeadSplit
import FrontierResearch.BlockedCalls.LossChain.Closed
import FrontierResearch.NeutralImage
namespace FrontierResearch.GroundTest
open Tm FixedPredicate TwinStream Regular Spines
open ExtraArgument.Fixed (NF)
open BlockedCalls.LossChain
universe u
variable {S : Type u} {m n A B C E a : Tm S}

theorem headVar (h : Head m n) (p : Red m (var 0)) : Red n (var 0) := by
  induction h with
  | nil => exact p
  | cons s _ i =>
    rcases WeakHead.project s p with r | ⟨_, t, _⟩
    · exact i r
    · cases t

theorem feedVar (k : Stuck m) (p : ¬ Red m (var 0)) (l : List (Tm S)) :
    ¬ Red (feed m l) (var 0) := by
  induction l generalizing m with
  | nil => exact p
  | cons a _ i =>
    have q : ∀ {t}, Red (app m a) t → ∃ f b, t = app f b := by
      intro t d
      obtain ⟨_, _, g, _, u⟩ := Root.fromApp d
      rcases u with rfl | ⟨_, _, rfl, _⟩
      · exact ⟨_, _, rfl⟩
      · exact (k g).elim
    apply i
    · intro _ _ h
      obtain ⟨_,_,e⟩ := q h
      cases e
    · intro h
      obtain ⟨_,_,e⟩ := q h
      cases e

theorem principal (s : Red m (var 0)) (p : Red (m.inst a) (pi A B)) :
    Red a (pi A B) := by
  obtain ⟨_,_,h⟩ := HeadFrame.readyOf (WeakHead.standard p)
  rcases PredicateHead.splitPi (σ := single a) h with ⟨_,_,j⟩ | v
  · obtain ⟨_,_,b,_,_⟩ := (headVar j s).pi_inv
    cases b
  obtain ⟨l,g⟩ := PredicateHead.unique v
  cases l with
  | nil => exact (HeadFrame.mapHead g (single a)).factor p
  | cons y l =>
    have r : ∀ {t}, Red (app (var 0) y) t → ∃ z, t = app (var 0) z := by
      intro t d
      obtain ⟨_, _, k, _, w⟩ := Root.fromApp d
      cases NF.var.frozen k
      rcases w with rfl | ⟨_, _, eq, _⟩
      · exact ⟨_, rfl⟩
      · cases eq
    have k : Stuck (app (var 0) y) := by
      intro _ _ z
      obtain ⟨_,e⟩ := r z
      cases e
    have u : ¬ Red (app (var 0) y) (var 0) := by
      intro z
      obtain ⟨_,e⟩ := r z
      cases e
    exact (feedVar k u l (headVar g s)).elim

variable {P : Spec S} {Γ : List (Tm S)} {e : S} {o T G : Tm S}

theorem cod (ax : P.ax e e) (d : D P Γ m (pi (sort e) (var 0)))
    (r : R P Γ m (pi A B)) : Red B (var 0) := by
  obtain ⟨_,_,w,z⟩ := SortPaths.commonDomain (Subject.sound r) d
  obtain ⟨_,_,i,c,_⟩ := w.pi_inv
  cases i
  cases c.fromSort
  have y : R P Γ (sort e) (sort e) := (valid r).sorts ax
  have x : D P Γ (sort e) (sort e) := Subject.sound y
  have g : D P (sort e :: Γ) (app (m.ren Nat.succ) (var 0)) (var 0) :=
    Has.app (Has.wk d x) (Has.start x)
  have b := Subject.sound (Has.app (Has.wk (Has.reduce rfl r (.pi z .refl)) y) (Has.start y))
  have eq : (B.ren (under Nat.succ)).inst (var 0) = B := by
    rw [inst, sub_ren]
    have v : (fun i => single (var 0 : Tm S) (under Nat.succ i)) = var := by
      funext i; cases i <;> rfl
    rw [v, sub_id]
  change D P _ _ ((B.ren (under Nat.succ)).inst (var 0)) at b
  rw [eq] at b
  have np : SortWitness.NoPi (var 0 : Tm S) := by intro _ _ h; cases NF.var.frozen h
  have ns : SortWitness.NoSort (var 0 : Tm S) := by intro _ h; cases NF.var.frozen h
  obtain ⟨_,k,t⟩ := (SortWitness.uniqueAt np ns g b).join
  cases NF.var.frozen k
  exact t

theorem bounds (ax : P.ax e e) (d : D P Γ o (pi (sort e) (var 0))) (s : still o)
    (h : Head G (pi A B)) : Track P Γ (app (app o G) a) (B.inst a) := by
  intro n U w r
  obtain ⟨f, x, y, u, v⟩ := Root.fromApp w
  rcases v with rfl | ⟨_,_,rfl,_⟩
  · obtain ⟨o', g, j, k, t⟩ := Root.fromApp y
    rcases t with rfl | ⟨_,_,rfl,_⟩
    · obtain ⟨_,_,l,_,i⟩ := Pair.appInv r
      obtain ⟨_,_,z,_,c⟩ := Pair.appInv l
      have p := principal (cod ax (Subject.reduction d j) z) c
      obtain ⟨_,_,eq,_,q⟩ := (h.factor (k.trans p)).pi_inv
      cases eq
      exact ((Root.arg B u).trans (q.sub _)).trans i
    · exact (s j).elim
  · exact ((s.app G) y).elim
theorem specialization (ax : P.ax e e) (r : P.rule e e e)
    (d : R P [] o (pi (sort e) (var 0))) :
    ∃ z, R P [] z (pi (sort e) (var 0)) ∧ still z := by
  let T := pi (sort e) (var 0)
  have t : R P [] (sort e) (sort e) := .ax ax
  have g : R P [] T (sort e) := .prod t (.start t) r
  refine ⟨app o T,Has.app d g,?_⟩
  have h : R P [sort e] (app (o.ren Nat.succ) (var 0)) (var 0) :=
    Has.app (Has.wk d t) (Has.start t)
  have a : NeutralImage.SafeMap (single T) := by
    intro i A b k
    cases i with
    | zero =>
      obtain ⟨_,_,eq,_,_⟩ := Red.pi_inv (show Red (pi _ _) _ from k)
      cases eq
    | succ i => exact varStill i k
  intro A b k
  have w : Red ((app (o.ren Nat.succ) (var 0)).inst T) (lam A b) := by
    change Red (app ((o.ren Nat.succ).inst T) T) _
    rw [inst_ren_succ]
    exact k
  obtain ⟨_,_,q⟩ := NeutralImage.reflect a w
  cases Uniqueness.view (Subject.reduction (Subject.sound h) q) with
  | abs _ _ c =>
    obtain ⟨_,i,j⟩ := c.join
    cases NF.var.frozen j
    obtain ⟨_,_,eq,_,_⟩ := i.pi_inv
    cases eq

theorem unit : ∃ z, R Delay.P [] z anyTy ∧ still z :=
  specialization (e := ()) trivial trivial inhabit.1
#print axioms bounds
#print axioms specialization
#print axioms unit
end FrontierResearch.GroundTest
```
