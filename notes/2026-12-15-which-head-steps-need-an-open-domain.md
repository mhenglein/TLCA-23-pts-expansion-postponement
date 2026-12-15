# The first five head steps of a call on the polymorphic identity

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7753014589) · [Problem](../research/problem.md)

**Result.** The first four weak-head steps of v i preserve the R sort, for normal v at the type specified below. At step five, even with a single fixed reducible domain and only one redex left at the endpoint, recovery tests the full historical question in open contexts. In the empty context it tests Six. Neither failure is established. These counts are individual weak-head steps, distinct from the complete developments of [C092](../research/claims/C092.md).

## Plan

Follow [the first product of v i](2026-12-15-which-comparisons-can-force-a-head-display.md#eighth-test-two-closed-normal-functions-at-the-head-display) using the actual normal v. Test success at each step, locate the first possible dependent obstruction, try to create it from [C089](../research/claims/C089.md) and examine which local substitutions of [C117](../research/claims/C117.md) and [C118](../research/claims/C118.md) it would require. Check the two branches, the surrounding context and the paired binders separately. Pivot within eight unsuccessful tests.

## First test. Keep the free identity parameter until after the fourth step

Use R for reduction-only typing, D for ordinary typing. Assume e:e and the rules (s,e,e) and (e,s,e) for all s. Work over any R-valid Γ, with no normality assumption on its declarations. Write

    H = ΠX:e.X → X              i = λX:e.λx:X.x
    G = H → e                   I(X) = λx:X.x .

Let v be normal, including annotations, with Γ ⊢R v:G. Use weak-head steps only, contracting the root or a step in function position, stopping immediately at a product, lambda or stuck head.

**Theorem.** At every step up to and including the fourth, if reached, the term has R sort e. If a first product occurs within these steps it has that R sort, hence its codomain is R-sorted under its domain. With domain literally e, substituting e for the bound name preserves that codomain sort.

**Proof.** The first step requires v = λp:H.b. The annotation is forced by normality and introduction inversion. In Γ,p:H the body b has R sort e. For further computation keep p free and use just these moves in weak-head position, also allowing trailing arguments.

    p X           ↦ I(X)
    (λx:L.c) d    ↦ c[d/x] .

Every actual step after the first is the instance at p = i of such a move. Indeed if the operator at the contracted site becomes a literal lambda by the substitution alone, it was either a lambda already or p. Conversely these moves give actual steps. The opening rule preserves any R assignment by inversion at p and exact introduction of I(X). The beta rule does so whenever L is normal, since the argument must then have this exact assignment. Both statements lift up the spine without changing any argument or assigned return.

Starting at normal b, the first move can only create I(X) at the head with X and all trailing arguments normal. The next move can only discard that identity and expose the first trailing operand, still with the remaining normal arguments. Thus before the third move the open term is an application tree of normal leaves. Its head redex, if any, still has a normal annotation, or uses the first rule. This accounts for four steps in total. Exact R substitution of i finishes the proof. The [stdin proof](#lean-check-of-the-four-step-bound) below includes variable heads, arbitrary stacks and early stops.

## Second test. Which binder can matter at step five?

Assume step five is the first product and this product lacks R sort e. Then v is necessarily

    λz:H.z X (λx:D.λy:L.M) a d
    X = Πx:D.Πy:L.e .                                                 (1)

The roles of p above and z here are identical. All the following statements about the inside of (1) are in the scope with z:H left **open**.

* M is a literal product, and uses y. The first operand a is a lambda. L applies x in function position somewhere, possibly in an annotation.
* We have a:D and d at some reduct of L[a/x] by R. The term M[a/x] has R sort e under y:L[a/x]. No R assignment of d can meet the request L[a/x] by [C117 Fits](../research/claims/C117.md#the-comparison-and-the-repair-proof) at level zero. The same refusal holds after supplying i for z, using d[i/z] at L[a/x,i/z].
* In the latter domain **all** the redex operators are independent of their enclosing binders in that domain. Thus an initial dependence of an applied lambda's annotation on such a binder is unnecessary. Independence of the operator says nothing about dependence of the operand.

**Proof.** The fourth open move must be the first one which cannot preserve the assignment e. At the third move an opening of z would leave the new identity at a normal domain, so the third move must contract a literal lambda from a normal leaf. Call this lambda λx:D.c and the first pending argument a. The remaining arguments are still normal. In c[a/x] the only new redexes inside the body come from replacing heads x by a literal lambda. These have normal written domains, so cannot cause the failure. A new root on the spine can use a literal lambda supplied for the entire c, also normal. The sole remaining possibility is a lambda already at the root of c. Its annotation L can change to L[a/x]. Normality of that instance would again allow the move. Since L,a were normal, a must be a lambda and L must apply x.

To expose a product at this next step no trailing operand can remain, since its application node would persist. The new M after replacing x,y,z can be a literal product only from an original product or a variable. Only y could supply such a product, since both a and i are lambdas. But M = y has assignment L by lookup and normality. The assignment of d at a reduct of L[a/x] would then suffice directly at the outer sort e, by the reductions in the original application. More explicitly, X then has fields D,L,L by inversion, and L[a/x] reduces to e by the given result sort, so any reduct assigned to d reduces to e by confluence. Supply i exactly.

For M a product, inversion of the two introductions at normal X forces the two displayed domains and a literal result sort. The final result e forces that very sort e. At z X the arrow X → X is normal and the first operand after the introduced function has exact type D. This gives the stated typings, including the open sorting after supplying a. If y is absent, drop y by [strengthening](../formal/FrontierResearch/Thin.lean#L118) and specialize z. Either of the claimed comparisons for d would permit C117 substitution in the body sorting, before or after specializing z, giving the missing e. This proves both refusals.

For independence use the [normal input observation](2026-12-15-before-the-return-product.md#first-test-why-literal-delivery-cannot-work-for-arbitrary-products). In L[a/x,i/z] an operator at a redex either comes from an image or was inserted as a whole for a variable. Neither image can depend on any binder of L. New redexes inside a[i/z] likewise have an independently supplied operator. No computation under a binder has yet been made.

### Later first failures

This last part extends to any first loss along a longer head run. At a step

    (λx:A.b) a d₁ … dₙ    →    b[a/x] d₁ … dₙ

from R sort e to a term with no such sorting, A has an R sort, a has an R assignment below A and none of its R assignments can answer A by C117 at level zero. Indeed the substitution answer gives an assignment convertible to the required one at the contractum. Expose products and join domains with the old argument assignments up the spine. The final assignment converts to e. Every redex operator inside A is still independent, by preservation of the normal input observation at each head step. This assertion concerns the first loss of e. In a nonfunctional specification another sort is not excluded by this argument.

## Third test. Arrange the refusal in a fixed normal domain

Take Ω⁺ and e to test historical EP in all specifications, or ★ and its unique e to test EP there. Use [C089 test 1](../research/claims/C089.md#tests), with normal E of R sort e in a normal R-valid telescope Z and normal actuals σ in an arbitrary R-valid Γ at R assignments convertible to the specialized declarations. We want recovery of **some** R sort at **some** reduct of Q = Eσ. The construction will not put Q into the written subject. Neither normality of Γ nor a bound on its length is required.

Here are the **fixed** types and terms. The p below is a new variable at H, distinct from z in (1).

    U = ΠX:e.(X → e) → X → e
    r = λX:e.λF:(X → e).λw:X.F w
    rₚ = λX:e.λF:(X → e).λw:X.F (p X w)
    J₀ = Πt:(U → U → e).t r r
    J(p) = Πt:(U → U → e).t r rₚ
    A(p) = J₀ → J(p)                        j = I(J₀)
    X₀ = Πp:H.A(p) → e .

These have normal syntax in the indicated scopes. Both r and rₚ have R type U. All displayed types have R sort e. After p = i there is a unique two-step path

    A(i) ↠ A₁ ↠ (J₀ → J₀)

with exactly one contraction in each leg. The two steps at the single varying position are

    i X w   →   I(X) w   →   w .                                     (2)

Here X and w are locally bound in rᵢ. Each type has R sort e. The first redex has closed operator i, and the second has an annotation dependent on X. No other redex can be chosen at either step. We have j:J₀ → J₀, so j may be supplied by reducing the assigned domain A(i).

The following construction separates the two uses in [the open predicate](2026-12-15-which-comparisons-can-force-a-head-display.md#sixth-test-a-normal-predicate-for-the-full-problem). Add u:ΠX:e.X and, in that scope, put

    L = ΠZ.e                 b = λZ.E               Y = ΠZ.E
    R₀ = b σ                 a = u Y σ
    P(V,v) = Πj′:((e → V) → e). j′ (λd:e.v)
    T = Πf:L.Πw:f σ.e
    t = λz₀:U.λz₁:U.z₀ T (λv:T.v b a)
           (λf:L.λw:f σ.z₁ (f σ) (λx:f σ.e → P(f σ,x)) w) .

Here names in P are fresh. The letter a in these formulas denotes the neutral above, not the first operand in (1). In this section both σ and applications to σ retain all the original actuals. L,Y,R₀,T have R sort e. The applications of the telescopes use domain joins as in [C088](../research/claims/C088.md#1-a-normal-call). In particular b:L, R₀ ↠ Q, and **every** R assignment of a reduces from Q, with Q itself available. Start with u and use the literal products of Y before supplying σ. No sorting of Q is assumed.

The proof in the preceding note gives t:U → U → e by R. The two occurrences of the old operator are now different variables, each used once. In particular v b in the argument λv:T.v b a can accept a by reducing the assigned domain R₀ to Q. All applications written inside t are variable headed. There are two calculations

    t r rₚ  ↠  e → P(R₀,p R₀ a)
    t r r   ⇝  e → P(R₀,a) .                                        (3)

Both follow by head steps, using the outer r to supply b,a before the inner call. Neither calculation enters R₀. In the first, p is still a variable. The displayed return already has R sort e, since p R₀ a can take exactly R₀ by reducing the domain alone. The second return has an R-typed reduct iff Q has an R-sorted reduct in Γ, by [the pointwise inversion](2026-12-15-which-comparisons-can-force-a-head-display.md#seventh-test-a-fixed-contraction-with-normal-surrounding-syntax). On success that return itself has R sort e.

## Fourth test. Keep p free in the checking application

We must still introduce the lambda using the first return **before** p is supplied. A first attempt used the old checker with assigned argument domain e → P(R₀,a). This fails as an argument for the construction. In (3) the free head p need not disappear. The following repair passes p separately.

    K = Πq:H.Πf:L.Πw:f σ.((e → P(f σ,q (f σ) w)) → e)
    B(p,y) = Πu:(ΠX:e.X).Πs:J₀.Πl:K.
                l p b a (λd:e.y s t e) .

Here y:A(p), t and a use the bound u, and p is the isolated first argument of l. K has R sort e. In its telescope the call q (f σ) w has exact type f σ. Both K and B(p,y) are normal. In Γ,p:H,y:A(p) we have B(p,y):e by R. Indeed y s has type J(p), so y s t e receives P(R₀,p R₀ a) by (3). Introduce the lambda at the arrow with that very return. The domain expected after l p b a is exactly this arrow, since the reduction to accept a acts on the domain alone.

After p = i and y = j, the **only** redex in B(i,j) is j s. The i at l remains an isolated argument, including after the contraction. We have the pointwise equivalence

    some reduct of B(i,j) has any R assignment
        iff     Q has some reduct with an R sort in Γ
        iff     B(i,j) itself has R sort e in Γ .                     (4)

Indeed both j s and s can only take J₀, by inversion and normality. Thus every assignment of the final call in the lambda reduces from P(R₀,a), by the second head path of (3) and product factorization. A typing at either side of the contraction would sort such an assignment by inversion through the fixed products, application and lambda. Strengthen past unused declarations and apply the pointwise inversion at P. Conversely on success take P(R₀,a) itself. In the domain expected by l i b a, reduce i R₀ a to a. This types the unchanged subject as well as its normal reduct.

## Fifth test. Exact threshold for the first product

Put

    v = λz:H.z X₀ (λp:H.λy:A(p).e → B(p,y)) i j .                     (5)

The whole v is normal and z occurs just once. It has R type G in Γ. The first supplied function has type X₀ by the fourth test and formation. The next argument i has exact type H. At j reduce the assigned domain by (2), keeping e. After supplying i for z we have **exactly five** weak-head steps to the first product. With F the displayed lambda on p,y, these are

    v i  →  i X₀ F i j  →  I(X₀) F i j  →  F i j
         →  (λy:A(i).e → B(i,y)) j  →  e → B(i,j) .

Consequently each of the following demands at a first product Πr:e.N reached in **exactly five steps** tests historical EP in the two respective systems. Use every R-valid Γ longer than any prescribed bound and every normal v:G by R.

1. The product has R sort e.
2. Some reduct of N[e/r] has some R sort.
3. Some reduct of the product has any R typing.

EP suffices by ordinary subject reduction and formation inversion at the product, and exact substitution of e. Conversely each demand on (5) implies the middle condition of (4). In 3 invert the remaining product and substitute e. Thus any one of the demands is already enough on **just (5)**, even with the Seven input of [C089](../research/claims/C089.md) for an arbitrary lower bound on the local length. Failure would then mean absence of every R typing of every reduct on the right of the last arrow. The term has no redexes beyond the indicated j s, and all the varying syntax is inside B. There is no use of a closed specialization failure for this implication.

With **empty Γ** all three tests on (5) are equivalent to [Six](../research/claims/C103.md), by (4) and closed specialization. Demands 2 and 3 on arbitrary such closed v are also equivalent to Six. For 2 use the [first-product result](2026-12-15-before-the-return-product.md#eighth-test-one-fixed-declaration-and-no-assumption-of-six). For 3, under Six put g:Πf:G.f i and r:e. The normal g v r has the assignment N by reducing the assignment of g v, and N has an ordinary sort. C103 condition 5 gives an R-sorted R assignment, necessarily below N by first-product factorization. Strengthen away g, put the binder r back by formation using e:e and the mixed rule. This gives an R-sorted reduct of the product. The reverse direction uses (5) in either case. There is no inference from Six to **exactness** in demand 1 on unrestricted normal v. The instances of (5) have the additional property (4).

## Sixth test. Count every possible contraction

There is also a sharp bound counting **compatible** contractions, even though the observations are still head steps. Say the input has bound n if every sequence of individual beta steps from v i has length at most n. Include all annotations, arguments and bodies in this count. No step is taken in Γ or in an assigned type.

**Lower bound.** If head step j is the first loss of the R sort e, the input admits a path of length at least j+2. In fact one can take two additional steps and still reach the same head result. Thus a bound of six guarantees success on the entire head run. Under a bound of seven, the first loss would have to be at step five with a **normal** endpoint.

To see this, take the pending redex of the first loss and the refusal at its annotation A in test two. If A admits no two-step path, any redex in it has a normal annotation, independent of all surrounding binders. A has at most one redex, by reducing innermost first. Thus any path in A consists of [eligible steps](2026-12-15-which-comparisons-can-force-a-head-display.md#first-test-exact-transport-of-the-subject), and the actual assignment below A would permit exact-subject substitution by (3) of that note. This would give e by the same spine argument as in test two. Hence two steps exist in A. Insert them just before the selected contraction. The whole changed annotation is then discarded, as required. Apply test one to obtain the bounds.

### Attain seven without leaving a final redex

In the construction (5) replace B(p,y) in F by the following normal C(p,y). All uses of B inside this formula bind **fresh copies** of p,y.

    P₀ = Πp:H.Πy:A(p).B(p,y)
    P₁ = Πp:H.Πy:A(p).((e → B(p,y)) → e)
    C(p,y) = Πg:P₀.Πk:P₁. k p y (λd:e.g p y) .                         (6)

Both P₀,P₁ have R sort e in Γ. In the generic context C(p,y) has R sort e by using B(p,y) for the body assignment at d. This is the [C104 checker](../research/claims/C104.md) applied to the normal expression in test four. It leaves the endpoint **normal**. In Γ we have

    C(i,j) has an R typing    iff    Q has an R-sorted reduct .        (7)

Indeed every assignment of g i j reduces from B(i,j) by lookup and application inversion. Any R typing forces a sorted such assignment. Strengthen past unused binders, then use (4). Conversely a sorting from (4) allows the introduction. Both spines in C can take the arguments by domain joins, retaining their returns.

Here is the entire graph, up to bound renaming. After the initial four forced steps, put

    R(V) = (λy:V.e → C(i,y)) j        N = e → C(i,j) .

There are exactly the following remaining choices.

    R(A(i))   →   R(A₁)   →   R(J₀ → J₀)
         ↘           ↓           ↙
                     N

All the heads R(V) in this diagram are terms, distinct from the judgment symbol R. The written i in C is inert. The only initial redex is the call on i. The next three steps successively open i, discard I(X₀) and supply i for p. No other application has a lambda as function until the last of these substitutions. At that point (2) and the outer beta step give the diagram. There are eight vertices including the input, and the longest path has length seven.

If Q has no R-sorted reduct, **six** vertices have R sort e and **two** have no R typing. Test one covers the input and four successors. At R(A₁) both spines applied to i,y can still give the exact same returns by reducing the assigned domain from A(i) to A₁. The needed B(i,y) has R sort e under y:A₁. In (3) the second operator now uses I(X) w. The body receives P(R₀,I(R₀) a), sorted by giving I(R₀) a the exact R₀. Reduce the expected argument type at l i b a to match it. Thus R(A₁) still has R sort e. At y:J₀ → J₀ the variable itself suffices for the argument of g i, but a typing of C(i,y) would force a sorted reduct of B(i,y). As in (4), y s can take only J₀, so this is impossible. Consequently even the operator in R(J₀ → J₀) has no R typing. The final vertex N is excluded by (7).

**Sharpness.** Increasing the bound from six to seven for preservation of e on the head run tests historical EP in the open contexts of test five, and Six in the empty context. Necessity follows from (6)–(7), using the same supply quantifiers as before. EP suffices for every bound. For the closed sufficiency under Six, the first loss at this bound would be a closed **normal** term of ordinary sort e by subject reduction. Apply C103. The same argument allows any normal R-valid Γ on the positive side under Six. An arbitrary R-typed reduct at the first product would already suffice instead of exact preservation in the negative construction. None of these positive statements asks to preserve e on all compatible paths.

## Seventh test. Locate the new dependence at the bound

Under the bound of seven with a first product at step five lacking e, use (1). Put A* = L[a/x,i/z], the domain at the last head redex. Then the following more specific creation is necessary.

* A* has exactly one redex, and it is the supplied a at an application of x in L. Its contractum inside A* leaves just one redex. The latter has a **normal annotation depending on a binder of L**.
* In the original scope over z we have a = λw:D₁.λr:R.c, where w occurs in R. The occurrence in L is x t u, possibly with more operands. The first actual t, after substitution, uses a name bound in L. The second redex is the lambda on r applied to the next operand. In particular the type D of a has a second domain depending on the first parameter.
* If d is itself a lambda then **no** occurrence of y in M can apply it. This restriction is on M, not on the assigned types in its proof.

**Proof.** A* has maximum path length two. If it starts with two or more redexes, contract an innermost first. It has a normal independent annotation. Another original redex survives, by disjointness or because its head and application are retained. Its annotation is still independent, since reducing an independent operator does not introduce free names. It must be normal, since only one step can remain. Thus two eligible steps reach normal form. Any R assignment below A* reaches the same term, contradicting the refusal by exact-subject transport. Hence there is one initial site. There is also just one site after it. The first annotation is normal and independent. If the last were also independent the same comparison would apply. Thus the last has to depend on a surrounding binder. Deletion cannot be its only effect either, since deleting an unused binder is eligible.

The first site already exists in L[a/x] by test two. Hence the open syntax of L applies x to a first t. There is no other applied x and no new redex from z at this point. Write a = λw:D₁.b. The declaration D of x begins Πw:D₁.… by the normal typing of a. Examine the possible new redexes after supplying the first operand.

1. An application inside b can become a redex by receiving a lambda for w. Such a lambda from t cannot have a dependent annotation relative to this site. Indeed if t is a literal lambda in the original syntax, ordinary generation gives it type D₁ up to conversion. Both its written annotation and D₁ are normal. So D₁ must be a product and that annotation is exactly its first domain, not mentioning any of the intervening binders of L. The other ways for t to become a literal lambda are insertion of a or i as a whole. Both are independent. This also covers b = w becoming the operator of a trailing application. Any additional binders in b are fresh for the supplied term.
2. A bare z supplying i has first domain e. Only a literal lambda on r in b can leave the required new redex, with a next operand u already present at the site in L. The new domain depends on an intervening binder only through the substitution for w, since the other outer images do not mention these binders. Thus w occurs in R and the supplied t mentions a local name. Inversion at a and normality of D and of R give the stated second domain of D.

Finally the whole fifth result is normal by test six. A written application of y in M with a lambda substituted would be a redex there. No other substitution removes that application node. This proves the last assertion.

This isolates the creation absent in the starting annotation of [C118](../research/claims/C118.md), without any repeated copying. In (6) the two operands are X and w inside rₚ, and a of (1) is the polymorphic identity i. The endpoint hides the use of j in an **assigned** type. The syntax in (6) does not apply the supplied j.

## Eighth test. Follow the typed choices at the new redex

Suppose Q is lost. In the fixed example the refusal at A(i) can be seen without ranging over arbitrary raw substitutions for the surrounding variables. Use the actual target extended by u and s:J₀, weakening the data from test three. Start on the left at A₁ and on the right at J₀ → J₀. In the [C117 comparison](../formal/FrontierResearch/RigidPrefix.lean) use three product requests with s, t and e, in order. These are normal terms with exact R assignments J₀, U → U → e and e respectively. The same requests work already from A(i) by left reduction.

After s,t the right expression is t r r because the two earlier products are normal. The left expression reduces by the analogue of (3) to

    e → P(R₀,I(R₀) a) .

On applying to e, every response on the right is below P(R₀,a) by factorization, whereas the left return has R sort e. This one sorting demand defeats every reply, in the very same context. For the first two requests the right side can always be left unchanged at a demand for e at the corresponding stage. Even t r r has its R sort by exact application. This assertion concerns those requests, without changing the intervening arguments.

At the changed identity of (2) the substitutions used in this calculation are precisely

    X = R₀              F = λv:R₀.e → P(R₀,v)              w = a .

All have compatible R assignments. At w the R assignment Q is below R₀. This time **just the sort request itself** defeats comparison of R₀ with Q. Indeed R₀:e and Q has no R-sorted reduct, also after weakening by strengthening. In the other direction if Q recovers, (4) and (7) restore the head products. We have thus followed this dependent case back to the original actual supply. No well-founded decrease on these comparisons follows.

### Implication for the head question

An ordinary input sustaining [both branches](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation) in any table would force a **closed** witness to the bound-seven failure in ★ by the [failure of Six](2026-12-15-before-the-return-product.md#produce-f-from-p-directly) and (6). This is also possible directly with the pair v,w in [the preceding comparison](2026-12-15-which-comparisons-can-force-a-head-display.md#eighth-test-two-closed-normal-functions-at-the-head-display), making the same replacements in (3)–(6). The proof needs just the two output paths, the comparison of the assignment of a with R₀ and the corresponding untypability conclusion.

No subterm of **any** reduct of the resulting call can itself sustain the display. Each such subterm has a normal form by the explicit finite graph and compatibility. The head criterion survives reduction and then would require an infinite path of proper subterms of a finite normal form. This is consistent with the [paired-binder countertest](2026-12-14-head-test-limit.md) and gives the separation here within the one-sort table on the stronger premise of a successful display. On failure of universal EP alone one obtains the open test in Ω⁺, with the same bound on reductions of the **subject**. There is no normalization claim about its ambient declarations.

### Raw check of the length count

Independent computational control using [the C041 full-beta enumerator](../experiments/pair-witness/probe.py), SHA-256 `f77571f45c86d9bb90bf21471c447a4c48113193bd76b96c65955f40b26911b4`. Run on Python 3.12.4 from the repository root. Replace B(p,y) in the two **closed declarations** in (6) by the constant e. No reduction enters either declaration or instantiates their internal parameters in the subject. Thus this positive control tests the count without assuming a failure. Output was eight vertices, nine edges, and maximal paths of lengths 5, 6 and 7. The script checks raw reductions only.

```python
from runpy import run_path
p = run_path("experiments/pair-witness/probe.py")
e, step, closure, shift = p["E"], p["steps"], p["closure"], p["shift"]
def v(n): return ("v", n)
def pi(a, b): return ("pi", a, b)
def lam(a, b): return ("lam", a, b)
def app(f, *args):
    for a in args:
        f = ("@", f, a)
    return f
H = pi(e, pi(v(0), v(1)))
i = lam(e, lam(v(0), v(0)))
U = pi(e, pi(pi(v(0), e), pi(v(1), e)))
r = lam(e, lam(pi(v(0), e), lam(v(1), app(v(1), v(0)))))
rp = lam(e, lam(pi(v(0), e), lam(v(1), app(v(1), app(v(4), v(2), v(0))))))
def J(q): return pi(pi(U, pi(U, e)), app(v(0), r, q))
j = lam(J(r), v(0))
# rp below two more binders, the t inside J and the arrow out of J(r)
A = pi(J(r), J(shift(rp, 1)))
X = pi(H, pi(A, e))
K = pi(H, pi(A, pi(pi(e, e), e)))
# Inside the product on e, followed by products on g,k
C = pi(X, pi(K, app(v(0),v(4),v(3),lam(e,app(v(2),v(5),v(4))))))
F = lam(H, lam(A, pi(e, C)))
m = app(lam(H, app(v(0), X, F, i, j)), i)
assert shift(m, 1) == m
states = closure(m)
def lengths(t):
    ns = list(step(t))
    return sorted(n+1 for a in ns for n in lengths(a)) if ns else [0]
print(len(states), sum(len(list(step(t))) for t in states), lengths(m))
assert (len(states), lengths(m)) == (8, [5,6,7])
```

## Lean check of the four-step bound

The following block was checked on Lean 4.33.1 using `lake env lean --stdin` in `formal/`. Run counts individual WeakHead.Step constructors at the top of the run, irrespective of the number of left moves used to locate the redex. Move keeps the parameter at index zero. Layer and Tree are the two intermediate shapes in test one. The reported axioms of four are propext, Classical.choice and Quot.sound. The sharpness, classification and applications to the two-branch question above are ordinary proofs.

```lean
import FrontierResearch.ThreeInputsBoundary
import FrontierResearch.FixedPredicateTyping
namespace FrontierResearch.FourSteps
open Tm Regular WeakHead
open ExtraArgument.Fixed (NF NonLam)
open NormalTelescope (Rules anywhere)
open ClosedReturn (H identity)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e : S}
  {m n f g a b A T U w x y z : Tm S}
inductive Move : Tm S → Tm S → Prop
  | openAt {X} : Move (app (var 0) X) (lam X (var 0))
  | root {L c d} : Move (app (lam L c) d) (c.inst d)
  | left {v w d} : Move v w → Move (app v d) (app w d)
theorem pull (h : Step (m.inst (identity e)) n) :
    ∃ t, Move m t ∧ n = t.inst (identity e) := by
  induction m generalizing n with
  | var i => cases i <;> cases h
  | sort | lam | pi => cases h
  | app v d ih _ =>
    change Step (app (v.inst _) (d.inst _)) n at h
    generalize ht : v.inst (identity e) = u at h
    cases h with
    | left l =>
      rw [← ht] at l
      obtain ⟨t,s,rfl⟩ := ih l
      exact ⟨_,.left s,rfl⟩
    | root =>
      cases v with
      | var i =>
        cases i with
        | zero => cases ht; exact ⟨_,.openAt,rfl⟩
        | succ => cases ht
      | lam L c =>
        cases ht
        refine ⟨_,.root,?_⟩
        change _ = (c.inst d).sub (single (identity e))
        rw [sub_inst]
        rfl
      | _ => cases ht
inductive Layer : Tm S → Prop
  | base {X} : NF X → Layer (lam X (var 0))
  | more {f a : Tm S} : Layer f → NF a → Layer (app f a)
inductive Tree : Tm S → Prop
  | base {t} : NF t → Tree t
  | more {f a : Tm S} : Tree f → NF a → Tree (app f a)
theorem first (h : Move m n) (t : NF m) : Layer n := by
  induction h with
  | openAt => cases t with | app _ y => exact .base y
  | root => cases t with | app _ _ p => exact (p rfl).elim
  | left _ ih => cases t with | app u v => exact .more (ih u) v
theorem second (h : Move m n) (t : Layer m) : Tree n := by
  induction h with
  | openAt => cases t with | more l => cases l
  | root => cases t with | more l a => cases l; exact .base a
  | left _ ih => cases t with | more u v => exact .more (ih u) v
theorem trees (t : Layer m) : Tree m := by
  induction t with
  | base h => exact .base (.lam h .var)
  | more _ v i => exact .more i v
theorem parts (t : Tree (app f a)) : Tree f ∧ NF a := by
  cases t with
  | base p => cases p with | app u v => exact ⟨.base u,v⟩
  | more u v => exact ⟨u,v⟩
theorem keep (r : Rules P e) (s : Move m n) (t : Tree m)
    (h : R P (H e :: Γ) m T) : R P (H e :: Γ) n T := by
  induction s generalizing T with
  | root =>
    have l := (parts t).1
    cases l with
    | base q => cases q with | lam v => exact ThreeInputs.direct v h
  | openAt =>
    obtain ⟨_,_,p,d,_⟩ := Pair.appInv h
    have g : NF ((H e).ren Nat.succ) := .pi .sort (.pi .var .var)
    cases g.frozen (Pair.varInv p .zero)
    exact .reduce rfl (FixedPredicate.idTy r d) (ThreeInputs.one h)
  | left _ ih =>
    obtain ⟨_,_,l,u,k⟩ := Pair.appInv h
    exact .reduce rfl (.app (ih (parts t).1 l) u) k

inductive Run : Nat → Tm S → Tm S → Prop
  | stop {t} : Run 0 t t
  | more {j v q t} : Step v q → Run j q t → Run (j+1) v t
theorem finish (r : Rules P e) (v : Valid P .only Γ)
    (h : R P (H e :: Γ) m (sort e)) :
    R P Γ (m.inst (identity e)) (sort e) :=
  instantiate h (anywhere (ClosedReturn.fixed r).2.2.2 v)
theorem three {j : Nat} (r : Rules P e) (v : Valid P .only Γ)
    (h : R P (H e :: Γ) m (sort e)) (nf : NF m)
    (s : Run j (m.inst (identity e)) n) (k : j ≤ 3) : R P Γ n (sort e) := by
  cases s with
  | stop => exact finish r v h
  | more p t =>
    obtain ⟨_,p₁,rfl⟩ := pull p
    have h₁ := keep r p₁ (.base nf) h
    have l := first p₁ nf
    cases t with
    | stop => exact finish r v h₁
    | more q u =>
      obtain ⟨_,p₂,rfl⟩ := pull q
      have h₂ := keep r p₂ (trees l) h₁
      have b := second p₂ l
      cases u with
      | stop => exact finish r v h₂
      | more z e₁ =>
        obtain ⟨_,p₃,rfl⟩ := pull z
        have h₃ := keep r p₃ b h₂
        cases e₁ with
        | stop => exact finish r v h₃
        | more => omega
theorem stuck (h : NF m) (s : Step m n) : False := by
  induction s with
  | root => cases h with | app _ _ p => exact p rfl
  | left _ i => cases h with | app z => exact i z
theorem four {j : Nat} (r : Rules P e) (nf : NF f)
    (h : R P Γ f (pi (H e) (sort e)))
    (s : Run j (app f (identity e)) n) (k : j ≤ 4) : R P Γ n (sort e) := by
  have v := valid h
  cases s with
  | stop => exact .app (B := sort e) h (anywhere (ClosedReturn.fixed r).2.2.2 v)
  | more l t =>
    cases l with
    | left z => exact (stuck nf z).elim
    | root =>
      obtain ⟨_,_,d,b,_⟩ := Repair.generation h
      obtain ⟨_,_,eq,a,c⟩ := d.pi_inv
      cases eq
      cases nf with
      | lam a₀ n₀ =>
        cases a₀.frozen a
        exact three r v (.reduce rfl b c) n₀ t (by omega)
#print axioms four
end FrontierResearch.FourSteps
```

## Status and pivot

Independent readings checked the head bound, the possible new domains and the construction, including the graph at (6). The checker in test four was repaired after review found the problem with the open parameter. The inputs and the height calculation concern this particular question at v i, not arbitrary redexes. The [printed rule](../research/claims/C001.md) stays refuted.

**Historical EP, Six and finite escape remain open.** Pivot from bounding the subject computation. At the normal endpoint of (6), can the use of the identity in the assignment be checked by following only earlier calls in the proof of the product P₀? A measure on the number of contractions available in the subject alone would have to account for this hidden use.
