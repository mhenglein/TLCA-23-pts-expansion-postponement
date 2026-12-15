# Stages of the argument test

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7731408907) · [Problem](../research/problem.md)

**Result.** [Test eight](#eighth-test-a-closed-normal-term-at-the-first-stage-after-all-finite-ones) gives a closed normal term with an exact R typing that passes at stage ω+1. Historical EP is equivalent to passing at a finite stage in the indicated settings. [Test seven](#seventh-test-separate-the-finite-stages-from-every-maximal-refinement) gives a related term accepted by every maximal refinement. No failed historical judgment is known.

## Plan before investigation

In [C033](../research/claims/C033.md) a lower head confronted with a list of ordinary arguments can fail only because some argument is not upper. Try to make this descent strict by using the stage at which the head became lower. Locate the obstruction in the actual proof, including its assignment sortings. Check whether [the fixed lower argument](2026-12-15-testing-the-first-supply.md#fifth-test-can-we-also-identify-upper-with-handling-at-g) permits arbitrarily long delays. Test the [closed predicate return](2026-12-15-arguments-in-the-head-test.md#eighth-test-historical-ep-still-has-to-handle-a-call-between-two-functions-that-cannot-expose-products-or-sorts) and the [dependent identity](../research/claims/C096.md). The intended result is actual handling for all ordinary derivations or one permanent failure, without assuming the desired agreement. Stop or pivot by eight failed attempts.

## First test. When a lower head fails

Use ordinary typing D and reduction-only typing R. For the application tests use [the exact C037 conventions](../research/claims/C037.md#1-the-tests). A legal triple in Γ has m:T in D and a D sorting of T. Handling means that every reduct of m admits a further reduct with an R typing at some reduct of T in Γ. It is invariant under conversion of subject or assignment, by confluence, and persists under permitted renamings by [C045](../research/claims/C045.md#2-handling-a-reduction). A permitted future renames into an R-valid context preserving all D and R judgments. The maps compose and may identify variables. In an R-valid context they include the identity.

F(K) tests handling at every finite list of K arguments after every such map, including the empty list. At each application require ordinary typing at an ordinarily sorted product up to conversion, with ordinary argument at its domain, then continue at the instantiated codomain. End at any convertible type. The class F(K) consists of legal triples passing these tests. Write

    L₀ = ∅                Uₐ = F(Lₐ)
    Lₐ₊₁ = F(Uₐ)         Lᵦ = ⋃ₐ<ᵦ Lₐ       for nonzero limit β .

Here a,b in subscripts stand for ordinals α,β. These are subsets of the set of triples in a fixed specification. Since F reverses inclusion, L increases, U decreases, and the sequence stabilizes at the least fixed point L of F squared. At stabilization U = F(L), with L ⊆ U as in C033. Thus at every stage

    Lₐ ⊆ L ⊆ U ⊆ Uₐ .

A triple enters L at a successor stage. The U's at a nonzero limit are the intersection of their predecessors, since each failing list uses only finitely many L arguments. No corresponding statement that F takes descending intersections to unions is assumed. All classes persist under permitted futures by composition. They are insensitive to conversion at legal triples. At a subject in an R-valid context, U₀ is exactly legal handling by the empty test and persistence. At e with e:e this suffices even for L₁, since no argument can be appended.

**Strict descent.** If a head in Lₐ₊₁ fails handling on a typed list in a permitted future, some argument is outside Uₐ. Consequently this very argument, at its assignment there, fails handling in a further permitted future after a finite list of arguments in Lₐ. Every one of those arguments entered L strictly earlier than stage α+1. At α = 0 the new list is empty. Conversely a failed list on a member of Uₐ can only use a nonmember of Lₐ. These are direct uses of the tests, including their quantification over assignments.

The positive rules have the corresponding indices. A head in Lₐ₊₁ applied to an argument in Uₐ stays in Lₐ₊₁. A head in Uₐ applied to an argument in Lₐ stays in Uₐ. Here and below require an ordinarily typed application with the indicated legal triples and a sorted return. Prepend the first argument in each further test, using persistence after renaming and product injectivity. The same rules with L,U hold at stabilization.

These conclusions are about a head already in a specified class. A call of **two members of U outside L** can fail without either having an entry stage.

## Second test. A first conflict in the given proof

For this test use an R-valid target and an ordinary proof with explicit sorting premises for the introduced products and both of their components. One can use the enriched presentation in [C088](../research/claims/C088.md#3-normal-representatives-of-ordinary-judgments). Use any specification. Handle an unsorted literal assignment just by its empty test as explained below.

For any proof node, require that every ordinary simultaneous substitution **by lower images** at the respective specialized declarations into an R-valid target makes the subject upper at its specialized assignment. An unsorted literal assignment only requires handling in every permitted future. This convention includes an ordinary typing at a literal sort having no axiom. It cannot have a following argument and cannot be changed by conversion to a distinct sorted target, by confluence and ordinary subject reduction. Ordinary correctness of types covers every case.

Suppose this requirement fails somewhere. There is an application node with a single such substitution for which the following hold.

* The applied term fails its requirement. This gives failure to handle after a permitted map and a list of lower arguments, possibly empty.
* Both operands are upper outside L. So is **every function prefix of both operands**, after stripping any number of final applications. In the syntax of this proof before substitution both therefore have a literal lambda at the left end of their spines.
* No proper premise of this application fails its own universal requirement. This includes the stated sorting premises, regardless of whether their subjects occur in the surrounding syntax.

Choose a smallest failing subtree. Variable, axiom, conversion and weakening follow by the definitions. At a product, recover a further R sorting of the reduced domain at the original sort. Extend there with a fresh variable, lower at that domain and also at the original ordinary domain by conversion. Use the codomain premise at the request induced by the original product reduct. These two sort responses give a product response. For the variable fact use neutral application and the R lookup, as in [C037](../research/claims/C037.md#2-why-a-gap-must-expose-a-lambda).

At a lambda the nonempty test follows by passing the first lower argument into the body induction, then contracting and testing the rest. For the empty test after any future, take an arbitrary reduct of the lambda. Recover its domain at the original sort as just described and extend by the fresh lower variable. The body premise at its given reduction supplies an R reply at a reduct of the specialized original codomain. Request **that** reduction from the codomain sorting premise in the same extension. Reduce the body's assigned type further to the sorted reply and introduce the lambda. This is where one needs a premise about an assignment which might be absent from the written subject.

Thus the failure is at an application, whose children are upper by minimality. If the function were lower, applying to the upper argument would pass the tests. If the argument were lower, upper membership of the function would suffice. Both implications use just the empty test when the result is a literal with no axiom. For each prefix within either operand, its function takes an upper argument and is itself upper, so a lower function would again contradict the gap. A variable under the substitution would be lower. No sort or product can act as function, or be a gap by itself. This gives the assertions.

The analogous proof for the head test used the negation of [the product-path condition J](2026-12-15-first-bad-subterm.md#first-test-what-the-assigned-types-must-contain), including the formation argument there. The [new predicate-return restriction](2026-12-15-arguments-in-the-head-test.md#sixth-test-every-arity-and-a-recursive-exclusion-for-later-arguments) concerned that endpoint. Here every actual reduction request must be answered. For the closed call of test eight in that note the two operands would already be outside L although ordinary typed applications of them cannot expose products or sorts.

### Limits of the location result

For instance, start from the known implication of historical failure to an R typing at a sort with a reduct admitting no further R sorting, in a mixed system, by [C109](../research/claims/C109.md). The ordinary proof at this start fails the stated requirement at the identity substitution. The conflict lies in that finite proof. A normal body can still have nonnormal sorting premises. This is why a descent into just the visible subterms of the seven-node test in [C089](../research/claims/C089.md) would be insufficient.

## Third test. Strictness at every finite step

Work from now on in Ω⁺ for the universal question, or in ★ for its own question, using e in either system. Write N A for A → e. Use the [fifth test of the first-supply note](2026-12-15-testing-the-first-supply.md#fifth-test-can-we-also-identify-upper-with-handling-at-g). On failure of EP it supplies, in one R-valid context Γ, normal terms

    H = ΠX:e.X → X                v:H               f:N H

with R typings and with f v reducing to a normal expression having **no R typing at any assignment**. The conclusion here is conditional throughout.

We need the stronger information

    v ∈ L₁          f ∈ U₀ .

For f use normality and the R typing. Recall v = λX:e.λx:X.k X (λd:e.x), with k:ΠX:e.(e → X) → X. Test v in any future on U₀ inputs. A first input A handles e, so v A handles A → A. Indeed it contracts to the displayed inner abstraction. At any reduct of that abstraction, join the copies of A and take a further common R sorting at e. Use that same term in both positions to retype the abstraction by the original rules. For a second input a, the expression λd:e.a handles e → A. Get an R reply for a with assignment below A. Request this same assignment from the handling of A and reduce the reply's assignment to the sorted result before introduction. Now use the neutral application rule at k twice. This gives handling of k A (λd:e.a) at A and hence through any further list of U₀ arguments. The complete proof uses only handling of the arguments in the actual target. It gives L₁, including the trivial empty test. This verifies the required stage independently of a classification of all the inhabitants of H.

Put A₀ = H and for n ≥ 0 put

    Aₙ₊₁ = N (N Aₙ)
    a₀ = v                              b₀ = f
    aₙ₊₁ = λz:N Aₙ.z aₙ                 bₙ₊₁ = λw:Aₙ₊₁.w bₙ .

Then for every n in this **same context**,

    aₙ : Aₙ          aₙ ∈ Lₙ₊₁ ∖ Lₙ
    bₙ : N Aₙ        bₙ ∈ Uₙ ∖ Uₙ₊₁ .

All typings are exact by R. Every term and assignment displayed here is normal. For the positive membership induction the empty tests therefore pass. On a Uₙ₊₁ argument z, the contractum z aₙ handles e because z passes Lₙ₊₁ arguments. On an Lₙ₊₁ argument w, the contractum w bₙ handles e because w passes Uₙ arguments. The same reasoning works in every future. In both cases e forbids further tests.

For the negative memberships bₙ₊₁ aₙ₊₁ contracts in two head steps to bₙ aₙ. None of the calls handles e. Thus aₙ cannot already lie in Lₙ by bₙ ∈ Uₙ, and bₙ cannot be in Uₙ₊₁ by aₙ ∈ Lₙ₊₁. At n = 0 nonmembership in L₀ also follows by definition. This proves all the assertions.

It follows that **stabilization at any finite stage is equivalent to historical EP** in either test. With EP all legal triples are in L₁ by ordinary subject reduction and EP, using every ordinary spine. Without it each indicated difference is nonempty. This rules out a finite collapse theorem that would not itself need to address the whole problem. It does not yet exclude a bound depending on the type.

## Fourth test. Keep both assignments fixed too

Use the [cofinal family of operators](2026-12-14-cofinal-families.md#cofinal-families-allowing-cycles) with the normal operator body

    g(t) = (t → e) → H .

This gives closed terms Tᵢ for i ≥ 0, each R-sorted at e, each handling e and satisfying

    Tᵢ ↠ N Tᵢ₊₁ → H .

In the referenced construction the inserted expression at t has R sort e and no lambda reduct. The normal g is R-sorted in t:e and handles e. The calculation of one complete development therefore gives the indicated arrow with the next member as the argument of N. For Ω⁺ map the one-sort proof to the fresh e. All typings in the calculation use only e and the diagonal rule. Reductions of a closed expression using only e still use only e, so the same cofinal sequence covers every request there as well. This reasoning uses the cofinal family, not merely ordinary conversion to the arrows. Finite products of these closed types using nondependent arrows likewise have R sort e and handle e, by taking the two replies independently. In particular the same properties hold through every future.

Extend Γ from the third test by fresh neutral variables

    r:e → H       s:H → e .

The previous normal loss remains untypable by strengthening. The positive memberships persist by weakening. For every i define

    zᵢ = λx:Tᵢ₊₁.e

    aᵢ,₀ = λz:N Tᵢ₊₁.v
    bᵢ,₀ = λw:Tᵢ.f (w zᵢ)

    aᵢ,ₙ₊₁ = λz:N Tᵢ₊₁.r (z aᵢ₊₁,ₙ)
    bᵢ,ₙ₊₁ = λw:Tᵢ.s (w bᵢ₊₁,ₙ) .

Use each subscript pair as part of a single term name. The first ordinary assignment of aᵢ,ₙ is Tᵢ by conversion. Its exact R assignment is N Tᵢ₊₁ → H. The assignment of bᵢ,ₙ is N Tᵢ by R. Indeed reduce the assignment of w to N Tᵢ₊₁ → H. In the other direction at z aᵢ₊₁,ₙ reduce just the domain assigned at z, from Tᵢ₊₁ to the exact arrow assigned at that operand. The other applications and the formation rules now have the required R premises.

We claim that simultaneously for every i,n,

    (aᵢ,ₙ at Tᵢ)      ∈ Lₙ₊₁ ∖ Lₙ
    (bᵢ,ₙ at N Tᵢ)    ∈ Uₙ ∖ Uₙ₊₁ .

### Empty tests

In all the displayed lambdas the codomain of the introduced arrow is a closed normal type e or H. Given a request below a lambda, take a further R sorting of its changed domain by cofinality. In that extension the bound variable still handles the original domain, by the neutral variable rule at its declaration and conversion. For the introduction it suffices to handle the body at the constant codomain. In fact reduce its R reply's assignment to the required codomain, since that codomain is normal. Form the arrow and introduce. This also works after arbitrary permitted maps on the older context.

The constant bodies in zᵢ and aᵢ,₀ handle directly. For bᵢ,₀ the argument w zᵢ handles H by neutral application, and it has no lambda reduct. Therefore f (w zᵢ) handles e by the [matching lemma at an argument without a lambda reduct](2026-12-14-cofinal-families.md#supplying-the-two-sides), using f ∈ U₀. For the two inductive cases apply neutral application twice, using handling of the preceding pair in the extended context. The codomain at w is H after converting its assignment to the exposed arrow. All occurrences of the zᵢ annotations and of the preceding pair can be reduced independently. The handling arguments are stated at the unreduced bodies and therefore include these requests.

### Further tests and separation

A first U₀ input to aᵢ,₀ gives v, which passes the entire remaining U₀ list. This gives L₁. For aᵢ,ₙ₊₁ test a first Uₙ₊₁ argument z. The operand aᵢ₊₁,ₙ is in Lₙ₊₁, so z aᵢ₊₁,ₙ handles e. Then r applied to this result is neutral and handles H, and passes every further Uₙ₊₁ argument since all handle their own assignments. For bᵢ,ₙ₊₁ a first Lₙ₊₁ input w passes the Uₙ argument bᵢ₊₁,ₙ at the exposed arrow. Therefore s (w bᵢ₊₁,ₙ) handles e. This proves the positive memberships with all changes of future included.

For separation,

    bᵢ,₀ aᵢ,₀           ↠ f v
    bᵢ,ₙ₊₁ aᵢ,ₙ₊₁      ↠ s (r (bᵢ₊₁,ₙ aᵢ₊₁,ₙ)) .

After n such pairs of neutral heads the previous normal loss remains untypable at every assignment by repeated inversion. The result is still normal. Thus the same failures of membership as in test three apply at each i. Taking i = 0 gives **one fixed type T₀ on the left and N T₀ on the right, in a single context**.

If exact R typings at these very assignments are desired, use (λx:Tᵢ.x) aᵢ,ₙ on the left, reducing just the assigned domain of the identity. This contracts back to aᵢ,ₙ so membership is unchanged. The terms in this test have reducible annotations. The third test gave normal witnesses at the expense of changing types. Neither test has provided an actual instance of the initial loss.

## Fifth test. Sharp bounds on towers of normal types

An upper bound u at a fixed assignment means Uᵤ = U there, and a lower bound l means Lₗ = L there. Use R-valid contexts and quantify also over all their permitted futures. Write the two indices in order (l,u). They are bounds on stages, not bounds on typing derivations, context lengths or reductions.

For nondependent A → B, with all types ordinarily sorted, **finite** bounds (l₁,u₁) at A and (l₂,u₂) at B give bounds

    (max(u₁ + 1, l₂), max(l₁, u₂)) .

For the upper bound use the empty test, and then take the first L argument. At A it is in Lₗ₁, so a head at the proposed upper stage remains at that stage after this application. At B this already implies U, as required for the rest. For the lower bound write the proposed positive index as k+1. A head in L applied to an argument in Uₖ at A sees an actual U argument, so remains in L and thus is in Lₖ₊₁ at B. It accepts the entire rest of the Uₖ list. The empty test again passes. Both arguments use only product injectivity, ordinary conversion, the composition of futures and the respective application laws. They also apply at Πx:A.B if the bounds for B hold uniformly at the required substitutions. In the lower calculation it suffices to check B at U arguments. In the upper calculation it suffices to check B at L arguments.

At e the bounds are (1,0). At H they are also (1,0). Indeed [the classification at H](2026-12-15-testing-the-first-supply.md#third-test-what-can-actually-happen-at-h) proves U₀ = U. For p not convertible to the polymorphic identity i, it proves handling on both initial arguments under just handling of the inputs. The result has no lambda reduct, so this gives L₁ on arbitrary U₀ lists. For i use the cited exclusion from L in **all** R-valid contexts under EP failure. Under EP there is nothing left to prove.

Thus test three has bounds

    Aₙ        (n+1, n)
    N Aₙ      (n+1, n+1).

In particular the lower bound on the entry stage exhibited at Aₙ and the upper exclusion stage at N Aₙ are sharp on failure of EP. The bounds on the two other indices also follow from the arrow calculation, without asserting they are optimal.

For the [predicate return](2026-12-15-arguments-in-the-head-test.md#eighth-test-historical-ep-still-has-to-handle-a-call-between-two-functions-that-cannot-expose-products-or-sorts), put

    O = ΠX:e.X      D₀ = e → O       T = D₀ → O       Y = H → T .

At O the bounds (1,0) follow from the open telescope result in the same classification note. On a handling input, the result handles its type and cannot expose a lambda. The indicated projection would require X convertible to e. Hence D₀,T,Y,Y → T have bounds (1,1), (2,1), (2,1), (2,2) respectively. In particular the **closed upper conflict** of that test survives even with finite stabilization at both operand types. Finite stabilization at an assignment does not imply agreement there.

For the monomorphic identity q of [C096](../research/claims/C096.md), denote its closed normal input by V here. If q lies in Lₐ₊₁, every member of Uₐ at V in any R-valid context must belong to Lₐ₊₁ there. Apply q and contract. Conversely that inclusion suffices, since q passes the empty test and the first argument can pass the rest of the Uₐ list. The input type varies in C096. Even when this type has finite bounds, this argument needs an inclusion **across** the two classes. It supplies no such comparison from the path of R-sorted domains in C096.

## Sixth test. Strict stages without any permanent gap at these types

Can one rule out the delay of test three if the classes agree at all its assignments? No, unless historical EP holds. Change the seed to

    B = ΠX:e.X → e .

Here **U₀ = U = L = L₁**, since the [open domain theorem](2026-12-15-testing-the-first-supply.md#fourth-test-all-open-domains-with-no-product-reduct) gives handling up to the second argument on arbitrary handling inputs. The constant result e precludes any further test. Under nondependent arrows, agreement at the domain and codomain implies agreement at the arrow. Apply an upper head to an upper argument, which is lower by domain agreement. The upper result is lower by codomain agreement. The empty test also passes. Thus all finite arrow types over B and e have agreement, and the bounds of the fifth test still apply to the towers over B.

### A closed argument

Use the same R-valid data A:e, a:J, A ↠ J as in [the first-supply proof](2026-12-15-testing-the-first-supply.md#the-variable-with-an-unsortable-assignment). The term a is normal and λd:e.a has no R typing. Existence is conditional on failure of historical EP in the indicated question, including the mixed-table reflection for the universal question. Extra unused declarations may be added by weakening and strengthening. Choose the following closed normal v. The notation w(p) is open syntax, with no redex added at p.

    V(X,x) = Πl:((e → X) → e).l (λd:e.x)
    v = λX:e.λx:X.V(X,x)
    w(p) = λX:e.λx:X.e → p X x .

Add variables h,t to the context in this order, and define f by

    h : Πw:B.w A a
    t : Πp:B.(e → p A a) → e
    f = λp:B.t p (λd:e.h (w(p)) e) .

Both declarations are R-valid. For w A a or p A a reduce the last domain of the assigned product from A to J and apply to a. Both return e. The term v has R assignment B by formation and introduction. For p:B the term w(p) has R assignment B and h (w(p)) has assignment reducing to e → p A a. Hence the lambda in f has type e → p A a by the same sorting calculation. This gives f:N B in R. Both subjects and assignments are normal. In particular v is in L₁ and f is in U₀.

### A normal loss

The applied term has the following reduction, contracting the calls of v in w(v).

    f v ↠ t v (λd:e.h w₁ e)
    w₁ = λX:e.λx:X.e → V(X,x) .

The result is normal. The first product in the assignment of h w₁ is

    w₁ A a  ⇝  e → V(A,a) .

Thus every assignment of h w₁ e reduces from V(A,a), by inversion at h and [weak-head product factorization](../research/claims/C068.md#which-product-is-relevant). Every reduct of V(A,a) still contains λd:e.a as the argument of l. Any R typing of the normal result would sort some such reduct, by inversion at the abstraction around h w₁ e. Inverting formation and application and strengthening would type λd:e.a in the old context, a contradiction. Conversely such a loss contradicts EP by ordinary subject reduction.

This replaces the pair v,f in test three. In particular the same strict differences at every finite stage occur where **the eventual gap is empty at every displayed type**. In this version v contains no free k. The missing sorting is carried by an application in the declaration of h. The ordinary proof of the pair uses that declaration. The first conflict in test two is allowed to occur in its proof or in the older data.

It would be circular to count A as handling e merely because it has R sort e. In fact handling A would already sort a reduct of J. Reducing the assignment of a to that reduct would type λd:e.a. The open domain theorem cannot be used to handle w₁ A a on this information. That is exactly where the hypothesis fails.

## Seventh test. Separate the finite stages from every maximal refinement

This test has one closed normal type D₀′ and one closed normal term d, with a proof of d:D₀′ in R. For every specification with e:e and (e,e,e), the triple at the empty context belongs to the lower class of **every maximal refinement** of [C035](../research/claims/C035.md#2-fix-as-many-decisions-as-possible).

In Ω⁺ for the universal question, or separately in ★, the following are equivalent.

* Historical EP holds.
* The displayed triple belongs to Lₙ for **some finite n**.

Thus the gap between a finite proof by these stages and a proof by maximality is itself as hard to remove as the original problem. The theorem does not assert that the two methods ever disagree.

### The closed test

Use B of test six. Write

    P = λT:e.(T → e) → e → e
    C = ΠX:e.(X → X) → X → X
    Z(m) = m e P B
    D₀′ = Πm:C.Πx:Z(m).(Z(m) → e) → e
    d = λm:C.λx:Z(m).λz:Z(m) → e.z x .

All arrows associate to the right. With m a variable, Z(m) is normal and has R sort e. These declarations, formation and the application at z give the stated normal typings.

For this proof write K,J for the lower and upper classes of any maximal refinement. They satisfy K = F(J), J = F(K) and K ⊆ J. A gap here means J outside K. Every gap is tested with respect to this same pair. In particular there are no gaps at B or e, by test six or directly by their handling proofs. Membership in K or J is invariant at legal triples under conversion. The application and future rules of test one apply.

### What can an arbitrary iterator produce?

In a context Δ take **any ordinary** m:C. We do not assume termination or a Church numeral form. In a fresh extension by X:e, p:X → X, b:X, start with

    u = m X p b : X .

Consider any such open u:X, and write T(u) for the term obtained by putting e,P,B for X,p,b respectively. If T(u) reaches a product, then

1. u reduces to b and T(u) converts to B, or
2. u reduces to p v, with ordinary v:X, and T(u) converts to (T(v) → e) → e → e.

Indeed, trace a reduction to a product with the three replacements marked. The replacements are normal. Until a lambda supplied by a mark acts as a function, all steps lift to the open u. This argument also holds under binders and in annotations. A first such crossing **inside a proper subterm** need not be a head computation. To avoid this problem take only the deterministic weak-head path to the first product by [standardization](../formal/FrontierResearch/WeakHead.lean#L104-L111). Its first use of a mark must be at the head of the application spine.

An open reduct at type X cannot itself be a product or lambda. At the first exposed marked head, type generation rules out X, and forces zero arguments at b and exactly one at p. In fact X:e cannot have assignment X, b:X cannot be applied, and p:X → X at zero or at two or more arguments cannot return X. This proves the two cases, including ordinary typing of v. One can repeat at v indefinitely. All possibilities survive a permitted renaming of the older variables by doing the calculation with the renamed open term and fresh names.

### No gap along this iteration

Call a type red if it is convertible to some T(u) as above, allowing arbitrary ordinary open u:X in the indicated extension. Call a type blue if it is convertible to T(u) → e. Include these colours only at legal triples in R-valid Δ. A blue type cannot be a red type. Indeed B has codomain X → e after its first binder, and in case 2 the codomain is e → e. Neither can convert to the literal sort e by confluence.

An edge for K,J adds one argument triple to some class between K and J and changes the test of the source from pass to fail. Both endpoints are gaps. The target **with its actual assigned type** must occur at some position in an ordinary argument list for the renamed source. Otherwise a failing list could be replayed without the new triple. This includes changes of type made before selecting any of its products. The Lean check below makes this argument directly with C035 edges.

All edges out of red gaps must lead to blue gaps. Indeed in case 1 there is no gap at B. In case 2 only the first argument type T(v) → e can have a gap, since the second is e and no third is possible. An edge out of a blue gap must lead to a red gap since its only possible domain is T(u). This uses product injectivity and includes all permitted futures. Thus these gaps form a set closed under edges, with opposite colours at adjacent points. By [C035 §4](../research/claims/C035.md#4-no-closed-part-can-be-coloured) it is empty. In particular J = K at **every Z(m)** in an R-valid context. The argument covers an infinite chain in case 2 without assigning it a finite length.

### Applying the agreement

Test d on J arguments. A first m is in J, so Z(m) handles e. Indeed e,P,B are in K at their indicated assignments. For e and B this is normal R sorting with no further test. For P, on any handling input at e, the two occurrences needed to form the arrow and its domain can be sorted by handling. Equivalently use the open domain theorem for e → e. The application rule at m now suffices.

At the second argument x we have J and hence K by the just proved agreement. A third J argument z at Z(m) → e therefore gives handling of z x at e. No further argument can be taken. The same proof applies in each future.

For clarity check all partial stops. The empty test at d is immediate. At d m the first remaining abstraction has domain Z(m), handling e. At d m x the domain is Z(m) → e, also handling e. At a reduct of either abstraction recover a further R sorting of its changed domain, weaken to that extension, and use the fresh variable as a handling argument at the original domain by conversion. This suffices to handle z x at e when z is fresh, by neutral application. Introduce the inner lambda at the recovered domain and constant codomain e. For the outer introduction its body assignment may need to be reduced to a sorted reply from the handling of Z(m) → e, as in test two. All uses of an actual x under weakening are justified by persistence. Thus the stops pass. This proves d ∈ K. The same partial-stop proof also shows d ∈ U in the original classes by taking lower inputs throughout, without using agreement.

### Testing at finite stages

On failure of EP take v,f from test six and use its context Γ. In that context define

    V₀ = B                          Vₙ₊₁ = (Vₙ → e) → e → e
    c₀ = v                          cₙ₊₁ = λz:N Vₙ.λr:e.z cₙ
    g₀ = f                          gₙ₊₁ = λw:Vₙ₊₁.w gₙ e .

These terms are normal and have R assignments Vₙ and N Vₙ. We have

    cₙ ∈ Lₙ₊₁          gₙ ∈ Uₙ          gₙ cₙ ↠ g₀ c₀ .

The proof is exactly the two inductions of test three with the extra e slot. A Uₙ₊₁ argument z accepts cₙ. The partial stop λr:e.z cₙ handles e → e by weakening this handling. The ignored r adds no obligation after contraction. An Lₙ₊₁ argument w accepts gₙ followed by e, both in Uₙ. The reduction uses three head contractions per level.

At C take the closed numeral jₙ = λX:e.λp:X → X.λb:X.pⁿ b. It is upper in the original classes. Under lower inputs iterate the application law at p. At partial stops recover a sorted domain from handling X or X → X, adding the corresponding fresh lower variable. The result assignment X handles e, so the introduction uses a further sorted reply for the body assignment as in test two. This proves all the empty prefix obligations including the case n = 0. It also proves upper membership in each maximal refinement. Directly Z(jₙ) reduces to Vₙ.

Consequently the Uₙ list jₙ,cₙ,gₙ refutes Lₙ₊₁ for d after weakening to Γ, for each n. Its result contracts to g₀ c₀ and reaches the normal loss. Conversely EP gives d ∈ L₁, proving the equivalence.

There is a companion statement at **one more fixed normal type**. In Γ the normal terms

    hₙ = λp:D₀′.p jₙ cₙ gₙ       : N D₀′

have the displayed R assignment. Reduce the occurrences of Z(jₙ) in the assigned product as needed. Each hₙ is in Uₙ₊₁ because an Lₙ₊₁ argument accepts the three Uₙ arguments. But hₙ is outside **every** maximal upper class J, since d ∈ K and hₙ d reaches the normal loss. Neither these hₙ nor d require a reducible assignment in this test. The context for the hₙ may still contain reducible declarations.

### The limit of the colour argument

For this particular d, membership in the original L is equivalent to agreement of U and L at Z(m) for all m ∈ U at C in all R-valid contexts. Sufficiency is the same application argument. For necessity, suppose x is upper outside L at Z(m). Its failed U list can be taken in a future and the failure survives there with all data renamed. Z(m) handles e by the application calculation. The empty list cannot fail and case 1 is impossible. At a type in case 2 the failed list is either v alone, returning e → e, or v,a returning e. In the latter case take

    z = λh:Z(m).h v a .

In the former case extend by a fresh c:(e → e) → e and take

    z = λh:Z(m).c (h v) .

Both z are upper. The body handles e for every lower h by the application rule and neutral application. For the empty test recover the domain by handling Z(m) and apply this same argument with a fresh variable. In the one-argument case failure persists under the fresh c by inversion at c and strengthening. Thus z x fails handling e, contradicting d ∈ L. Any such gap at Z(m) requires **indefinitely many** instances of case 2. Indeed a finite end at B gives agreement by test six. An end without a product reduct also has agreement, since no argument list can then be nonempty, even after renaming. Apply the arrow argument back along any finite segment.

We cannot assume finite iteration for ordinary m. As a control take the [C018 construction](../research/claims/C018.md#a-loop-with-a-visible-identity) in ★, in the extension by X:e, p:X → X, b:X. Replace Δ by λx:U.E x → X and F by p there. Keep the other operations with this change in Δ. Now c Δ y (S c) has type X and p returns X. The calculation of the domains at E (d x), E Ω and of the type J Δ uses the same reductions as before. Write Mᵢ for the modified Tᵢ of C018. These calls have ordinary assignment X and reduce to p Mᵢ₊₁. Abstract X,p,b over M₀. The resulting closed m:C gives indefinite iteration. In particular no finite end at b is possible by confluence, since p is a variable. This control asserts neither upper membership of this m nor failure of any typing. It motivates the change in test eight.

## Eighth test. A closed normal term at the first stage after all finite ones

There is a way to force a **finite** case whenever a product can be exposed. Keep C, B and Vₙ of test seven. Use the following closed normal expressions, writing Q(t) for syntax.

    Q(t) = (t → e) → e → e
    E = (e → e) → e
    s = λk:e → e.k B
    p = λq:E.λk:e → e.q (λT:e.k Q(T))
    i = λT:e.T
    W(m) = m E p s i
    D* = Πm:C.Πx:W(m).(W(m) → e) → e
    d* = λm:C.λx:W(m).λz:W(m) → e.z x .

In every specification with e:e and (e,e,e), the closed triple d*:D* has **membership in L at ω+1**, the first successor of the first infinite ordinal ω. All displayed terms have their expected R typings, in particular s:E, p:E → E and W(m):e under m:C. There are no hidden substitutions in the syntax of d*. Its assignment is normal as well.

In Ω⁺ for the universal historical question, and in ★ for its own, **failure of EP is equivalent to entry of d* in L exactly at ω+1**. Equivalently, EP holds if and only if d* enters at a finite stage. This test concerns the actual C033 classes. No maximality or choice of a refined pair is needed.

### Why exposing a product forces a finite tower

Take any ordinary m:C and work with u:X in the same fresh extension as test seven, using the fresh names X,r,b with r:X → X. Now σ substitutes E,p,s for those three variables and fixes older ones. For every raw continuation k, if (uσ) k can reach a product then

    (uσ) k  ↠  k Vₙ       for some finite n .

Take the finite head computation to the first product. As before, any initial open head steps lift without consuming k. An open reduct is still typed at X and cannot be a lambda, product or sort. A stuck older variable would remain stuck. A marked head must be b by itself or r v with v:X. At b the result s k contracts to k B. At r v there are two more head steps

    p (vσ) k  ⇝  (vσ) (λT:e.k Q(T)) .

The remaining head computation is strictly shorter, so induction gives a reduction to (λT:e.k Q(T)) Vₙ, which contracts to k Vₙ₊₁. This is an induction on an actual finite computation. An open infinite iteration cannot produce a product here. In particular with u = m X r b and k = i, **W(m) has no product reduct or W(m) reduces to some Vₙ**. The Lean test below proves this disjunction in implication form, for an arbitrary specification and without assuming that the specialization is typed.

### Why the input tests are finite

Suppose m ∈ Uω at C in any R-valid context. Then W(m) handles e. Indeed E,p,s,i with their respective assignments are all in Lω.

* E and i pass L₁ directly. An input to i handles e.
* At e → e every legal handling argument belongs to L₁ by the open domain theorem. Thus s accepts a U₁ argument k, since it accepts B in L₁. The empty test passes by normal typing.
* For p take q ∈ U₁ at E and k ∈ U₁ at e → e. The continuation λT:e.k Q(T) belongs to L₁. On an input handling e, the arrows in Q and their components handle e by product formation. The application at k handles e because k accepts L₁ inputs. For the empty test use this same argument with a fresh variable, then introduce. Consequently q accepts the continuation. The stop after q uses the same proof with k fresh. All declarations for these fresh variables are closed normal with R sort e. This gives p ∈ L₂, and the preceding calculation gives s ∈ L₂.

Now take Uω arguments m,x,z for d* in any future. The classification just proved gives x ∈ Lω at W(m). With no product reduct this is already L₁. Otherwise use the agreement of test six at Vₙ and the finite bounds of test five at each particular Vₙ. There is no need for a uniform n. Thus z accepts x, giving handling at e. The partial-stop proof in test seven uses only handling of W(m), of x and the fresh neutral z. It applies unchanged. This proves d* ∈ F(Uω) = L at ω+1.

### Sharpness and another fixed normal assignment

In the setting of the equivalence, use the same Γ and jₙ,cₙ,gₙ as in test seven. Direct computation gives W(jₙ) ↠ Vₙ. Starting with jₙ, each iteration passes a continuation to the next, ending at s and then taking the n delayed Q constructors. The same Uₙ list thus refutes each Lₙ₊₁ for d* under EP failure. By union it is outside Lω. Under EP it is in L₁. This proves the claimed exact stage.

Moreover the normal R terms

    h*ₙ = λq:D*.q jₙ cₙ gₙ         : N D*

are in Uₙ₊₁ and outside U at ω+1, since d* belongs to L at ω+1 and h*ₙ d* reaches the normal loss. Thus at **fixed normal assignments** D* and N D*, even with the original classes, no finite bound as in test five on the lower and upper sides respectively can hold unless EP does. The upper side gives exclusions by ω+1, with no claim here about the first stage of each exclusion.

## Checks and limits

These are ordinary proof arguments. Independent read-only review examined the application laws, hidden sorting premises, the cofinal family and the induction on the pairs. It prompted the restriction to finite bounds in test five. For arbitrary ordinal bounds one can move the proposed lower stage up to a successor if the maximum is a limit. The review checked the maximal-refinement argument and supplied the converse for d and the infinite-iteration control. A final pass checked the finite tower implication, the distinction from handling W(m), and the partial stops and sharpness in test eight.

**Obstruction for the board.** A fixed normal closed term can be proved lower at ω+1 even though proving that it ever enters at a finite stage would settle EP. Freeze the attempt to solve the problem by bounding finite stages. The question left by [C089](../research/claims/C089.md) remains whether the substitution at an actual dependent return can lose all R sortings, with no limit on the local suffix. Handling the finite towers uses a specific computation before the type can be observed. Can a comparable restriction be obtained for a real first conflict in test two, where both operands would be upper outside L? Neither the [paired-binder countertest](2026-12-14-head-test-limit.md) nor the [closed predicate-return example](2026-12-15-arguments-in-the-head-test.md#eighth-test-historical-ep-still-has-to-handle-a-call-between-two-functions-that-cannot-expose-products-or-sorts) allows one to assume such a computation. Historical EP and finite escape for the two-branch display remain open. The [printed rule](../research/claims/C001.md) is separately refuted.

### Lean tests

Both blocks ran independently via `LEAN_NUM_THREADS=1 lake env lean --stdin` from `formal/` on Lean 4.33.1, local base `b23c7b0396a0793c31673ca489e9666b7c39ace8`. They check specific dependencies only. There is no formalization here of the ordinal construction or of the equivalence.

**Does a C035 edge give an ordinary argument position with the target's assigned type?** This test extracts a prefix ending at that exact domain with the endpoint in its actual context. It then checks the implication from two classes of positions to exclusion of a gap. The colours and their preservation for test seven are justified in prose. Both axiom reports were `propext, Classical.choice, Quot.sound`.

```lean
import FrontierResearch.Directed

namespace FrontierResearch.Stage
open Tm Spines Alternating Interval
universe u
variable {S : Type u} {P : Spec S} {B : Bounds P} {x y : Node S}

def Slot (P : Spec S) (x y : Node S) : Prop :=
  ∃ ρ args C s, Future P x.ctx y.ctx ρ ∧
    Spine P (D P) y.ctx (x.type.ren ρ) args (pi y.type C) ∧
    D P y.ctx (pi y.type C) (sort s) ∧ D P y.ctx y.term y.type

theorem extend {Δ A a C U V L} {s : S} {bs : List (Tm S)}
    (p : Spine P (D P) Δ U bs V) (g : Conv V (pi A C))
    (d : D P Δ (pi A C) (sort s)) (h : D P Δ a A) (q : Conv (C.inst a) L) :
    ∃ cs, Spine P (D P) Δ U cs L := by
  induction p with
  | nil k => exact ⟨_, .cons (.trans k g) d h h (.nil q)⟩
  | cons k l r j _ i =>
    obtain ⟨_, later⟩ := i g
    exact ⟨_, .cons k l r j later⟩

theorem edgeSlot (e : Edge B x y) : Slot P x y := by
  obtain ⟨M, _, _, _, h, n⟩ := e
  apply Classical.byContradiction
  intro no
  apply n
  refine ⟨h.1, h.2.1, ?_⟩
  intro Δ ρ w args T path
  apply h.2.2 w
  have keep {U V as}
      (p : Spine P (usePool (Pivotal.add M y)) Δ U as V)
      (pre : ∀ {L}, Conv U L →
        ∃ bs, Spine P (D P) Δ (x.type.ren ρ) bs L) :
      Spine P (usePool M) Δ U as V := by
    induction p with
    | nil c => exact .nil c
    | cons c d a m _ ih =>
      rcases m with old | eq
      · refine .cons c d a old (ih ?_)
        intro L q
        obtain ⟨bs, before⟩ := pre c
        exact extend before (.red .refl) d a q
      · obtain ⟨bs, before⟩ := pre c
        subst y
        exact (no ⟨ρ, bs, _, _, w, before, d, a⟩).elim
  exact keep path (fun c => ⟨[], .nil c⟩)

theorem twoColours (t : Tight B) (red blue : Pool S)
    (apart : ∀ z, red z → blue z → False)
    (rb : ∀ u v, red u → Slot P u v → Gap B v → blue v)
    (br : ∀ u v, blue u → Slot P u v → Gap B v → red v)
    (r : red x) : ¬ Gap B x := by
  intro g
  exact Directed.narrow t (fun z => Gap B z ∧ red z) (fun z => Gap B z ∧ blue z)
    (fun _ h => h.1) (fun _ h => h.1) (fun u p q => apart u p.2 q.2)
    (fun u v h e => ⟨(ends e).2, rb u v h.2 (edgeSlot e) (ends e).2⟩)
    (fun u v h e => ⟨(ends e).2, br u v h.2 (edgeSlot e) (ends e).2⟩)
    ⟨g, r⟩

#print axioms edgeSlot
#print axioms twoColours
end FrontierResearch.Stage
```

**Can an actual product observation bypass the delay in test eight?** The second test checks this for an arbitrary body of type X, under the three ordinary declarations at indices 2, 1, 0. The specialized seed contains an arbitrary B. `Data` records the three lookups, the exact images at them, and that every older name maps to a variable. The lookup of X is used to convert the operand back to X. The conclusion is a reduction to an actual finite tower. It uses no typing requirement on the continuation or on B. The axiom report was `propext, Quot.sound`.

```lean
import FrontierResearch.HeadFrame
namespace FrontierResearch.Strict
open Tm WeakHead Regular TwinStream Uniqueness
universe u
variable {S : Type u} {P : Spec S} {e : S} {Γ : List (Tm S)}
  {u v a b k A B T : Tm S} {σ : Nat → Tm S}

abbrev X : Tm S := var 2
abbrev XX : Tm S := pi X (var 3)

def newT (e : S) (t : Tm S) := pi (pi t (sort e)) (pi (sort e) (sort e))
def E (e : S) := pi (pi (sort e) (sort e)) (sort e)
def seed (e : S) (B : Tm S) := lam (pi (sort e) (sort e)) (app (var 0) (B.ren Nat.succ))
def op (e : S) := lam (E e) (lam (pi (sort e) (sort e))
  (app (var 1) (lam (sort e) (app (var 1) (newT e (var 0))))))
def wrap (e : S) (k : Tm S) := lam (sort e) (app (k.ren Nat.succ) (newT e (var 0)))

structure Data (e : S) (Γ : List (Tm S)) (σ : Nat → Tm S) (B : Tm S) : Prop where
  bx : Lookup Γ 0 X
  px : Lookup Γ 1 XX
  xe : Lookup Γ 2 (sort e)
  b : σ 0 = seed e B
  p : σ 1 = op e
  x : σ 2 = E e
  older : ∀ n, ∃ i, σ (n+3) = var i

theorem noPi (h : Conv (pi A B) (X : Tm S)) : False := by
  obtain ⟨_,l,r⟩ := h.join
  obtain ⟨_,_,rfl,_,_⟩ := l.pi_inv
  have vr {j : Nat} {t : Tm S} (g : Red (var j) t) : t = var j := by
    generalize z : var j = w at g
    rw [← z]
    induction g with
    | refl => exact z.symm
    | trans _ _ i k => exact k (i z).symm
    | _ => cases z
  cases vr r

theorem split (data : Data e Γ σ B) (h : D P Γ u T)
    (r : Step (app (u.sub σ) k) v) :
    (∃ w, Step u w) ∨ (∃ L b, u = lam L b) ∨
    (u = var 0 ∧ Conv T X) ∨ (u = var 1 ∧ Conv T XX) ∨
    (∃ a, u = app (var 1) a ∧ D P Γ a X ∧ Conv T X) := by
  induction u generalizing k v T with
  | sort => cases r with | left g => cases g
  | pi => cases r with | left g => cases g
  | lam => exact .inr (.inl ⟨_,_,rfl⟩)
  | var i =>
    cases view h with
    | varAt l c =>
      change Step (app (σ i) k) v at r
      match i with
      | 0 => rw [lookupEq l data.bx] at c; exact .inr (.inr (.inl ⟨rfl,c.symm⟩))
      | 1 => rw [lookupEq l data.px] at c; exact .inr (.inr (.inr (.inl ⟨rfl,c.symm⟩)))
      | 2 => rw [data.x] at r; cases r with | left g => cases g
      | n+3 =>
        obtain ⟨_,q⟩ := data.older n
        rw [q] at r
        cases r with | left g => cases g
  | app f a i _ =>
    cases view h with
    | app d g c =>
      cases r with
      | left s =>
        rcases i d s with ⟨_,w⟩ | ⟨_,_,rfl⟩ | ⟨_,q⟩ | ⟨rfl,q⟩ | ⟨_,_,_,q⟩
        · exact .inl ⟨_,.left w⟩
        · exact .inl ⟨_,.root⟩
        · exact (noPi q).elim
        · obtain ⟨l,t⟩ := piParts q
          have y : D P Γ X (sort e) := (valid g).vars data.xe
          have z := convSub t (single a)
          exact .inr (.inr (.inr (.inr ⟨a,rfl,.conv rfl g y l,c.symm.trans z⟩)))
        · exact (noPi q).elim

inductive Count : Nat → Tm S → Prop
  | done {A B : Tm S} : Count 0 (pi A B)
  | more {n : Nat} {a b : Tm S} : Step a b → Count n b → Count (n+1) a

theorem Count.exists {t : Tm S} (p : ToPi t) : ∃ n, Count n t := by
  induction p with
  | found => exact ⟨0,.done⟩
  | next s _ i =>
    obtain ⟨_,c⟩ := i
    exact ⟨_,.more s c⟩

theorem same (h : Step a b) (q : Step a k) : b = k := by
  induction h generalizing k with
  | root => cases q with | root => rfl | left w => cases w
  | left s i => cases q with | root => cases s | left w => rw [i w]

theorem Count.pop {n} (g : Count n a) (s : Step a b) : ∃ j, j < n ∧ Count j b := by
  cases g with
  | done => cases s
  | more t u => cases same t s; exact ⟨_,Nat.lt_succ_self _,u⟩

theorem wrapCall (e : S) (k a : Tm S) :
    Red (app (wrap e k) a) (app k (newT e a)) := by
  refine Red.trans .beta ?_
  change Red (app ((k.ren Nat.succ).inst a) (newT e a)) _
  rw [inst_ren_succ]
  exact .refl

theorem start (e : S) (B k : Tm S) :
    Red (app (seed e B) k) (app k B) := by
  refine Red.trans .beta ?_
  change Red (app k ((B.ren Nat.succ).inst k)) _
  rw [inst_ren_succ]
  exact .refl

theorem push (e : S) (a k : Tm S) :
    ∃ t, Step (app (app (op e) a) k) t ∧ Step t (app a (wrap e k)) := by
  refine ⟨_,.left .root,?_⟩
  have g : Step (app (lam (pi (sort e) (sort e))
      (app (a.ren Nat.succ) (lam (sort e) (app (var 1) (newT e (var 0)))))) k)
      (app ((a.ren Nat.succ).inst k) (wrap e k)) := .root
  rw [inst_ren_succ] at g
  exact g

def tower (e : S) (B : Tm S) : Nat → Tm S
  | 0 => B
  | n+1 => newT e (tower e B n)

theorem mapStep (s : Step u a) (σ : Nat → Tm S) : Step (u.sub σ) (a.sub σ) := by
  induction s with
  | root => rw [sub_inst]; exact .root
  | left _ i => exact .left i

theorem force {n : Nat} (data : Data e Γ σ B) (h : D P Γ u X)
    (c : Count n (app (u.sub σ) k)) :
    ∃ j, Red (app (u.sub σ) k) (app k (tower e B j)) := by
  induction n using Nat.strongRecOn generalizing u k with
  | ind n ih =>
    have w : ∃ t, Step (app (u.sub σ) k) t := by
      cases c with | more s _ => exact ⟨_,s⟩
    obtain ⟨_,w⟩ := w
    rcases split data h w with ⟨a,s⟩ | ⟨_,_,rfl⟩ | ⟨rfl,_⟩ | ⟨_,q⟩ | ⟨a,rfl,g,_⟩
    · have t : Step (app (u.sub σ) k) (app (a.sub σ) k) := .left (mapStep s σ)
      obtain ⟨_,l,b⟩ := c.pop t
      obtain ⟨j,r⟩ := ih _ l (Subject.reduction h s.red) b
      exact ⟨j,t.red.trans r⟩
    · cases view h with | abs _ _ q => exact (noPi q).elim
    · change ∃ j, Red (app (σ 0) k) _
      rw [data.b]
      exact ⟨0,start e B k⟩
    · exact (noPi q.symm).elim
    · change Count n (app (app (σ 1) (a.sub σ)) k) at c
      change ∃ j, Red (app (app (σ 1) (a.sub σ)) k) _
      rw [data.p] at c ⊢
      obtain ⟨_,p,q⟩ := push e (a.sub σ) k
      obtain ⟨_,l,b⟩ := c.pop p
      obtain ⟨_,m,d⟩ := b.pop q
      obtain ⟨j,r⟩ := ih _ (Nat.lt_trans m l) g d
      exact ⟨j+1,p.red.trans (q.red.trans (r.trans (wrapCall e k _)))⟩

theorem finite (data : Data e Γ σ B) (h : D P Γ u X)
    (g : Red (app (u.sub σ) (lam (sort e) (var 0))) (pi a b)) :
    ∃ j, Red (app (u.sub σ) (lam (sort e) (var 0))) (tower e B j) := by
  obtain ⟨_,c⟩ := Count.exists (standard g)
  obtain ⟨j,r⟩ := force data h c
  exact ⟨j,r.trans .beta⟩

#print axioms finite
end FrontierResearch.Strict
```
