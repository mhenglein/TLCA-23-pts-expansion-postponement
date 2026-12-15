# Which argument types the selector?

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7745294294) · [Problem](../research/problem.md)

**Result.** A dependent substitution with merely convertible R assignments can [run at every depth](#third-test-all-the-projections-of-a-dependent-telescope) with exact R assignments one step before each output. Conversely [the unchanged generator requires typability of all the input fields](#sixth-test-exactly-when-the-calculation-itself-has-r-proofs). [One identity removal](#eighth-test-a-sorting-at-every-stage-can-still-miss-the-necessary-comparison) after arbitrarily many successful exposures still tests the open problem.

## Plan before investigation

The [open return](2026-12-15-when-a-fresh-variable-receives-the-return.md#fourth-test-retaining-another-application-in-the-return) needs assignments of all reducts to retain the complete next application. Try to enforce that by a dependent second projection from the [three-entry calculation](2026-12-15-carrying-a-value-at-product-formation.md). Check first whether an extra field that already states the next type can suffice. Inspect an arbitrary selector application before the return, including changes under its binders. Check early choices for its type and operand. Test the strongest remaining possibility against [finite openings](2026-12-15-before-the-next-identity.md) and the [paired-binder limit](2026-12-14-head-test-limit.md). Target historical EP with its [unbounded suffix](../research/claims/C089.md). Require either a genuine infinite proof descent or a verified obstruction, pivot within eight unsuccessful tests and keep the dependent transport question explicit.

## First test. A field that knows the next type

Work in ★ with sort e and an R-valid Γ containing when needed

    α:e → e,    o:Πu:e.α u .

Use ⇝ for weak-head evaluation and ↠ for compatible reduction, allowing zero steps. Put

    Q(X,b) = Πg:((e → α X) → e).g (λd:e.b) .

The [observer test](2026-12-15-when-a-fresh-variable-receives-the-return.md#fourth-test-retaining-another-application-in-the-return) would succeed given ordinary bᵢ:α Xᵢ with

    bᵢ ⇝ o Q(Xᵢ₊₁,bᵢ₊₁)

if all R assignments to all reducts of bᵢ reduce **from** α Q(Xᵢ₊₁,bᵢ₊₁), also under unused weakenings. A typing of λd:e.b₀ would have to type the next such suspension, with reduced body, in a proper subproof. Try two fields, then add a third to record a whole application in advance. Here primes denote outputs.

    X:e, b:α X
    X′ = Q(X,b)                 b′ = o Q(X,b)

    X:e, b:α X, v:α Q(X,b)
    X′ = Q(X,b)                 b′ = v
    v′ = o Q(Q(X,b),v) .

All entries have the exact specialized R types. Now v recurs through a literal suspension and the declaration of v already contains a suspension. But the body there is b. Does returning this field force its assignment to contain the next suspension? We will locate the obstruction at the selector in the actual [ordinary generator](2026-12-15-before-the-next-identity.md#fourth-test-any-finite-list-of-dependent-fields-can-run), without inserting any identities in the terms.

## Second test. Sortings before and during selection

Say *typable* for having some R assignment and *sorted* for having R sort e. Every typable expression of ordinary sort e is sorted by ordinary uniqueness up to conversion, soundness and confluence. In an ordinarily typed application with both parts typable, expose a product in the operator's assignment. Join just its domain with the argument's assignment. Thus the application is typable, with no assertion about the sorting of the result.

Use independent fields, allowing dependence on earlier parameters. Write

    L × M     = ΠR:e.(L → M → R) → R
    pair(a,b) = λR:e.λk:(L → M → R).k a b
    snd p     = p M (λx:L.λy:M.y)
    fst p     = p L (λx:L.λy:M.x) .

For sorted L,M and a,b typable with assignments convertible to the respective L,M, the pair has **exact** R type L × M. Use k at lookup, change only its domains and keep the return R, itself sorted. Neither field requires a sorted assignment. For p merely typable at a type convertible to L × M, the projections have exact R types M and L respectively. Use the [open normal return](2026-12-15-after-the-projected-function-is-applied.md#first-test-recover-the-actual-argument-exactly). It is the variable R before supplying either argument. No evaluation of p is needed.

### An intermediate selection can still use a sorted assignment

Allow separate type arguments and selector annotations as in the [four cases](2026-12-15-numbered-copies-in-a-dependent-return.md#a-projection-assignment-calculation). Assume

    p ⇝ pair(a,b)                 m = p T (λx:D.λy:Z.y) ,

where a,b,L,M are over the original scope. If every typable reduct of b admits a sorted assignment, then **every typable reduct of m admits a sorted assignment**.

* Before either application contracts, recover the still present first argument T′ exactly. Indeed p′ reduces to a reduct of the pair by confluence. Its type compares to a tower beginning at e with open return R, by ordinary subject reduction and generation at k. Thus T′ has R sort e and the open normal return applies.
* If only the first contracts the subject has the form (λk:(L′ → M′ → T′).k a′ b′) s′. By head factorization any first lambda reached in p is a reduct of the written pair. Its open return R in the **declaration of k** is literally a variable, and the other parts ignore R. R validity at k gives a sorting of the particular T′ there by product inversion and strengthening. Rebuild the body at T′ by lookup and application using its actual operands' proofs and joining only domains. Form the introduction at that return and reapply to s′, again joining just the domain.
* After supplying the selector but before returning b′, there are one or two applications of its remaining lambdas, ending at the variable y. Inversion gives sortings of its actual annotations including Z′ on y. Reintroduce at that return by lookup, preserving it through applications as above.
* Finally use the hypothesis on b.

In particular b = o W qualifies for arbitrary W, since any typing of o W′ gives R sort e for W′, and then α W′ is a sorted assignment by lookup. The first projection has the analogous statement for a. This does not yet show that the original projection is typable.

## Third test. All the projections of a dependent telescope

Let Γ,Z be R-valid with Z = z₁:D₁, …, zₙ:Dₙ. Take an ordinary substitution θ for Z in Γ,Z fixing Γ. Require only that each θᵢ be typable. Its R assignment may be merely convertible to the specialized Dᵢ. Choose also a constant ordinary tuple d for Z in Γ with typable entries. One can use [the closed R inhabitant of ΠT:e.T](../formal/FrontierResearch/BlockedCalls/LossChain/Closed.lean#L12-L23) at each successive Dᵢ with the preceding constants substituted. Indeed they can then be typed at exactly those types, so each next declaration is sorted by exact R substitution.

**Theorem.** There are actual applications zᵢʲ over Γ for the fields at each j ≥ 0 such that, writing [<i] for the earlier indices,

    Γ ⊢R zᵢʲ : Dᵢ[zʲ[<i]]                 zᵢʲ ⇝ θᵢ[zʲ⁺¹] .

These are exact judgments and the paths take positively many steps. Every use of one field in a given output receives the same next application up to weakening. In particular the tuple one step **before** θ acts admits exact substitution in any R proof. We prove the assertion in tests three through five.

### Types used as parameters

Use the [translation with any finite number of fields](2026-12-15-before-the-next-identity.md#formation-and-operation). Recall the ordinary operations. A translated type A has entries A₀:e and

    Aᵢ : Rᵢ(A) × Dᵢ[z(A)[<i]]            zᵢ(A) = snd Aᵢ       (1 ≤ i ≤ n)
    Rᵢ(A) = Πx₀:A₀. … Πxᵢ₋₁:Cᵢ₋₁(A,x[<i−1]).e
    Cᵢ(A,u[<i]) = ((fst Aᵢ) u₀ … uᵢ₋₁) × Dᵢ[z(u)[<i]] .

Here C₀(A) = A₀. A translated term u at A has entries of types Cᵢ(A,u[<i]), with zⱼ(u) = snd uⱼ. Write projections and pairs with the two **literal** field types from the corresponding pair declaration. All ordinary typings and conversions are those of the cited construction. Call a tuple good if each of its entries is typable in the current R-valid scope. No exact R assignment at the written ordinary type is implicit.

Suppose A is good. Then the Rᵢ(A) are sorted, z(A) has exact R typings at Z and the following holds in any R-valid extension. For ordinarily typed earlier inputs u₀,…,uᵢ₋₁ which are typable, Cᵢ(A,u[<i]) is sorted. Each zⱼ(u) for 1 ≤ j < i has exact R type Dⱼ[z(u)[<j]]. The conclusions through index i only require the entries of A through i.

Prove this in increasing order. First A₀ has R sort e. At i form Rᵢ(A) using the preceding assertion on successively introduced variables. Form Dᵢ[z(A)[<i]] by the preceding exact assignments and exact R substitution. Thus the projections at Aᵢ recover both field types exactly by test two. In Cᵢ the application in the first field is typable by ordinary comparison and has R sort e. The second field is sorted by the same argument with u in place of A. Indeed at each earlier uⱼ both field types had sortings, so zⱼ(u) obtained its exact assignment by projection. These arguments also establish the next projection when uᵢ is supplied. There is no use here of exact substitution by the uⱼ themselves. For n = 0 only A₀ is needed and there are no calls to produce.

When reading a term at the translated sort s as a type use

    s₀ = e
    sᵢ = pair(λX₀:e. … λXᵢ₋₁:Cᵢ₋₁(s,X[<i−1]).Rᵢ(X), dᵢ) .

The ordinary field types at Xᵢ in the term and type readings agree up to conversion, since the first component of sᵢ on the indicated arguments returns Rᵢ(X). Their written projections can have different annotations. Choose **one reading** for a complete operation, including its list of earlier projections. The R calculation just given works afresh with those field types. It does not turn an R judgment into a different one by ordinary conversion.

The sort itself is good. Form sᵢ in increasing order, using the preceding fields for its two pair annotations. Under the indicated binders the variables X are typable, so Rᵢ(X) is sorted. Abstract the list by ordinary R introductions from the inside out. The body has assignment e, itself sorted, and each assigned product is formed by the same sortings. The second component dᵢ is typable by hypothesis and compares with the required second field type since the preceding projections reduce to the preceding constants. Use test two.

## Fourth test. Why the positive entries can be introduced

Work with a specific translated product H = Πx:A.B. Write [x:A] for the full list of n+1 successive binders with types Cⱼ. The ordinary formulas are

    H₀ = Πx₀:A₀.B₀
    Hᵢ = pair(λf₀:H₀. … λfᵢ₋₁:Cᵢ₋₁(H,f[<i−1]).Π[x:A].Cᵢ(B,y[<i]), θᵢ[z(A)])
    y₀ = f₀ x₀                         yⱼ = (fst fⱼ) x₀ … xₙ     (j > 0).

For the projection in yⱼ use Cⱼ(H,f[<j]) for its two fields. The type of B is read under [x:A]. Its entries, including its projections' annotations, are weakened appropriately under the extra variables.

**Product.** If A is good and B is good in the extension, H is good. The extension is R-valid by test three. For H₀ use that B₀ ignores every positive input, so its sorting strengthens to the extension by x₀ alone. At each i use H through i−1 to sort the two field types of Hᵢ, as for s. All the binders in the first field have sorted domains. For j < i the yⱼ are typable in order, by the projections of test three and ordinary application comparison. Thus Cᵢ(B,y[<i]) is sorted there, and the product and abstractions are typable by R formation and introduction. For the second field apply exact R substitution by z(A) to the **given R typing of θᵢ**. Its resulting assignment compares with the required second type by the ordinary typing of θ and reduction of earlier projections at H. This suffices for the pair. Its R assignment is itself sorted.

**Abstraction.** Suppose H, A and the open body m at B are good and each mᵢ, **including m₀**, has a sorted assignment. Form

    f₀ = λx₀:A₀.m₀                    fᵢ = pair(λ[x:A].mᵢ, dᵢ) .

At zero require the sorted assignment in the scope with x₀ alone. In the calculation below we always give it there. This supplies a typable f₀ with sorted assignment. At i form both fields of Cᵢ(H,f[<i]) by test three, using just the preceding f entries. Use these very fields as annotations for the pair. Its first input is typable by successive introductions with the sorted assignment of mᵢ. The ordinary comparison uses that the yⱼ in the product formula reduce to the mⱼ at the bound arguments. The dᵢ compare by the earlier second projections at f. Again we have a sorted assignment.

**Application.** For a translated application of f to a with this H, assume H,f,a good. Use the formulas for y with a in place of x. Each entry is typable by test three and application comparison. At a positive index the first projection actually receives as type argument

    (fst Hᵢ) f₀ … fᵢ₋₁ .

It therefore has this exact R assignment. Reduce the assignment through the literal pair Hᵢ and the f binders to

    Π[x:A]. Cᵢ(B,y[<i])

using the y with formal x's. All operands are the original ones in this assignment. Join only the domains as the a's are supplied. This gives the **exact** R return

    Cᵢ(B[a],y[<i])

with the actual y's. In this identity the same H is used in **all** first projections of f and in the product formula for Hᵢ. The pair annotations in yⱼ agree literally by substitution. Merely having chosen convertible products separately would not justify the identity.

Consequently if **B[a] is good**, all positive entries of this application have sorted assignments by test three. The hypothesis concerns the actual specialized codomain. Typability of an open B alone does not justify it. At zero the projected argument is unavailable and no such conclusion is made. These two restrictions are why a proof about the source calculation is still needed.

## Fifth test. The actual next stages

Here is the verification for [the C018 calculation](2026-12-15-carrying-a-value-at-product-formation.md#a-typed-input-calculation). Use exactly the operations of tests three and four. All letters in the next display are whole tuples, including s. The separate zeroth entries are the original syntax with s read as e. These use just the zeroth context variables. The notation q,h avoids confusion with the entry types Cᵢ.

    P X = X → s                       N X = P (P X)
    U = ΠX:s.(N X → X) → N X
    τ = λt:N U.λX:s.λf:(N X → X).λp:P X.t (λw:U.p (f (w X f)))
    σ x = x U τ                       D x = τ (σ x)
    p⁺ = λx:U.p (D x)                 h⁺ = λx:U.h (D x)
    J p = Πx:U. σ x p → p x           Ω = τ (λp:P U.J p)
    E x = Πp:P U. σ x p → p (D x)     Δ = λx:U.E x → s
    L = Πp:P U.J p → p Ω              S q = λp:P U.q (p⁺)
    F = λt:s.Πz:t.s
    q₀ = λp:P U.λh:J p.h Ω h⁺         h₀ = λx:U.λy:σ x Δ.λq:E x.F (q Δ y (S q))
    qⱼ₊₁ = S qⱼ                       hⱼ₊₁ = hⱼ⁺
    X₀ = Ω         Xⱼ₊₁ = D Xⱼ        p₀ = Δ         pⱼ₊₁ = pⱼ⁺
    Mⱼ = qⱼ Δ hⱼ qⱼ₊₁ .

Use the displayed types in the abstractions and the result types specified below, at each lambda using the product of its domain and that result. All these expressions are finite abbreviations. In particular S q, p⁺ and h⁺ are open expressions, without an additional application to q,p or h. For ordinary verification use

    σ (D x) p ≡ σ x (p⁺)              σ Ω p ≡ J (p⁺)

from the cited calculation. Each is an equality of tuples by beta computation with these same operations. They give h⁺:J (p⁺) for h:J p and S q:E (D x) for q:E x. Also q₀:L, S q₀:E Ω and h₀:J Δ up to conversion. Hence hⱼ:J pⱼ, qⱼ₊₁:E Xⱼ. The argument on the middle application of Mⱼ₊₁ fits since σ Xⱼ Δ ≡ J pⱼ₊₁. At j = 0 use h₀:J Δ directly. These ordinary comparisons are used only where test four permits them.

### Specializing every product at an application

Here is a list of the products to use and the additional goodness checks. It also orders the constructions, to exclude circular uses of test four. At variable inputs assume typability in scope. At positive indices lookup has a sorted assignment by test three. Throughout, when we need only typability of an application, even the extra test on its specialized codomain can be dropped.

1. For good types X, the products P X and N X are good. Thus U is good. At w X f use U and then (N X → X) → N X. Both specialized codomains are good by these same formations. For f, p and t in τ use N X → X, P X and N U respectively, returning X,s,s. At zero both applications immediately within the two lambda blocks, namely the p call under w and the t call under p, have assignment e by ordinary comparison. This gives τ with a sorted assignment in all entries, taking N U → U for its type. **At zero this R type is exact**, since the domains and the final e are the written ones.
2. For good x:U the applications in σ x and D x use U, (N U → U) → N U and N U → U, with good specialized codomains. Applying σ x at p or p at an argument uses N U or P U, returning s. Thus J p, E x, p⁺, Ω, Δ and L are good. Here the last applications in p⁺ have sort e at zero. The body of λp:P U.J p, the body of Δ and that of F are products with sort e at zero. This also gives F at s → s. At positive indices literal products and abstractions have sorted assignments by test four.
3. For h (D w) or h Ω use J p. The specialized type is σ t p → p t with t = D w or Ω. This is good by steps 1–2. Use that latter arrow when supplying h⁺, returning p Ω, again good. For q (p⁺) use E x or L according to q. The specialized types are σ x (p⁺) → p⁺ (D x) and J (p⁺) → p⁺ Ω, good by steps 1–2. No head evaluation of p⁺ is needed for these checks. This handles all the **positive** body entries at the shifts and at the return of q₀.
4. In h₀ at q Δ y (S q) use E x, σ x Δ → Δ (D x), then E (D x) → s. Each specialized codomain is good by steps 1–2. Use s → s at F. Its last result is s and the zeroth body has R assignment e. Take the written product ending in s as the type at this abstraction block. It converts to J Δ. For M₀ use L, J Δ → Δ Ω and E Ω → s. For Mⱼ₊₁ use precisely the three products for the inner call of h₀ with Xⱼ supplied at x. Their specialized codomains are again covered by steps 1–2.

### The remaining zeroth entries

Only here suppress all translation and work with the zeroth terms, in the zeroth context. In the generic q₀ body use h at lookup J p. Supplying Ω need not use an exact Ω typing. Join only the domain. The second application then returns exactly p Ω, a sorted application. Thus the body has a sorted assignment once the h⁺ argument is typable.

For the zeroth shifts h⁺ and S q, use the following observation from independent review. In generic bodies the variables h and q have lookup products with first domains U and P U respectively. In the iteration **every hⱼ and qⱼ is a literal lambda at that very first domain**. From its already obtained R typing take the product at introduction, before assignment reduction. In either case we have an R assignment Πv:A.B with A exactly U or P U, and B sorted under v:A. The actual arguments for the shifts have **exactly those types**.

* For w:U, w U τ has type N U, by the written return in U and the exact typing of τ. Thus D w = τ (w U τ) has exact R type U.
* For p:P U, p⁺ has exact R type P U by the preceding calculation and introduction.

Apply the recovered product directly and substitute into the R sorting of B by exact R substitution. This gives a sorted assignment to the shift body, regardless of the form of B in the iteration. No sort preservation at a reduced body is used.

This completes the order of construction. Form both generic shifts at variables, then q₀ and h₀. Iterate the shifts at their actual terms and form each Mⱼ. No shift with an unknown first domain was used. By tests three and four, reading each Mⱼ at s as a type gives exact R typings at all Dᵢ for the projections zᵢ(Mⱼ), with the preceding projections supplied literally.

### Are these the projections in the computation?

Choose zᵢʲ = zᵢ(Mⱼ) with the **type** reading of test three. Check the positive head steps with all projection annotations kept. At a translated lambda a first projection returns the n+1 lambdas of its first field, discarding the annotations of the selector and its other field. Applying the entries supplies the corresponding variables in every written annotation of the retained body. No operand is evaluated. This also works under first projections on a function spine and the final second projection.

The shifts in qⱼ change only the first input, passing pⱼ to q₀. The h⁺ in q₀ uses J p, hence the shift then passed is exactly hⱼ₊₁ with J pⱼ in its projection annotations. The shifts in hⱼ change only the first input, passing Xⱼ to h₀. Its remaining inputs are hⱼ₊₁ and qⱼ₊₁. Consequently the occurrence q Δ y (S q) in the argument of F becomes Mⱼ₊₁ with the three application choices of step 4. In particular S q here uses E Xⱼ, as required at qⱼ₊₁. The first S q₀ outside uses L. When F returns the product with domain t, its second field is literally θᵢ on type projections at t. Use that field by the last selector, which discards its own annotations. The substitution t := Mⱼ₊₁ gives precisely the projections z(Mⱼ₊₁), since the type projections are written using Rᵢ(t) and the earlier second projections recursively. None was evaluated. All these facts follow through substitution under fresh binders as the tuple operations use the same expressions with the names replaced capture-free. They give the claimed positive head paths. In particular we did not transfer an R typing between different fillings of an erased calculation. This finishes the theorem.

## Sixth test. Exactly when the calculation itself has R proofs

There is a converse even when the Dᵢ are nonnormal. Keep Γ,Z R-valid and the constant tuple as in test three, and θ an **ordinary** substitution. Construct the same raw applications. If n > 0, **one R typing of one of the unchanged zᵢ⁰ suffices to recover typability of every θⱼ in Γ,Z**. Thus test three has an exact hypothesis for this generator. This does not apply to an arbitrary term computing the same outputs.

### Projected variables as names

In the input list [t:s] take uⱼ = zⱼ(t), with the **type** reading of each projection, as used in the second component at a product with domain t. The t entries are variables. Under binders weaken them as usual. The uⱼ have the form

    tⱼ Dⱼ[u[<j]] (λa:L.λb:Dⱼ[u[<j]].b) .

The declaration of tⱼ in [t:s] is a Church pair, with its actual term reading of the fields. For any reduct of this displayed name, **every R assignment reduces from Dⱼ[u[<j]]**. Indeed no application in its two-node spine can contract and lookup at tⱼ returns a tower with literal return the first input. Invert and project twice, allowing changes in the actual operands and the assigned product fields. This proves the bound without identifying the selector annotations with the fields in the declaration.

Here we need the [name reflection argument](2026-12-15-normal-names-for-declarations.md#first-test-invert-whole-names) with **all reducts** of each name allowed. Use a grammar over Γ with local variables, all constructors and an atom for any such reduct of uⱼ. The variables t₀,…,tₙ are forbidden outside atoms. Parsing is unique since only tⱼ with j positive can head an atom and its spine has length two. Additional operands are outside. Write π for replacing any of these atoms by zⱼ. The grammar is closed under reduction and π takes reductions to reductions. An internal contraction of an atom only changes its allowed variant. No atom can supply a lambda. Other contractions use commutation with substitution of local variables, since all atoms omit those names.

If a subject in this grammar has an R typing in Γ,[t:s], possibly with a local extension in the grammar, its assignment also parses, and π gives an R typing in Γ,Z with the corresponding extension. Assume the translated extension valid at entry. Use the rules with lookup and explicit formation premises as in the linked argument. At an atom, the assignment bound just proved gives grammar membership and an assignment reducing after π from Dⱼ. Lookup and assignment reduction suffice. For other variables use lookup. Application uses structural parsing of a product and commutation with local substitution. At a product sort the domain first and then use the extended context for the codomain. At introduction first extract the sorting of its written domain from formation. Translate the body and its assignment in that extension, then use formation on the assigned codomain there. Sorts and assignment reductions are immediate. No typability of a changed atom is assumed unless actually used by the proof.

### The occurrence in the unreduced computation

A typing of zᵢ⁰ types its operator M₀ at index i. This entry contains **all** h₀ entries as operands, since every positive application passes the whole tuple. For each positive j, in h₀ at entry j the application of F contains F at entry j via a first projection. Inside the first field of that literal lambda entry, under [t:s], is the product with domain t at entry j. Its second field is exactly θⱼ[u]. By the subterm premises of R, each such occurrence has a typing in its actual scope. Strengthen away unused declarations, keeping Γ,[t:s]. The projection annotations in this occurrence do not refer to the surrounding pair binders or the handler variables. The grammar argument therefore gives an R typing of θⱼ in Γ,Z. This proves the converse. When n = 0 the list of requirements is empty.

This also explains why proving typability of an arbitrary self-substitution by first proving typability of a generated component would require a further idea. On the unchanged component the entire input problem is already present.

### Focused check on both projection rules

With Lean 4.33.1 at `6722b38` in `formal/` use `lake env lean --stdin` with this block. The first result gives the literal projection argument as assignment from a comparison at the operator. The second bounds all assignments at all reducts of a variable projection by the original argument, with no requirement on its normality. [Track](../formal/FrontierResearch/FixedPredicateTrack.lean#L12-L16) quantifies over compatible reductions of the entire application. Both checks reported only propext and Quot.sound. These checks are for arbitrary tables. They do not formalize the translation.

```lean
import FrontierResearch.FixedPredicateTrack
import FrontierResearch.ContextForce
namespace FrontierResearch.OpenSelect
open Tm Regular FixedPredicate ExtraArgument.Fixed
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {A B t p s U V : Tm S} {e : S} {i : Nat}

theorem select (x : R P Γ p U) (h : Conv U (pi (sort e) (pi B (var 1))))
    (y : R P Γ t (sort e)) (z : R P Γ s V) (g : Conv (B.inst t) V) :
    R P Γ (app (app p t) s) t := by
  obtain ⟨_,r,l⟩ := h.join
  obtain ⟨_,_,rfl,d,k⟩ := l.pi_inv
  cases d.fromSort
  obtain ⟨C,_,rfl,b,a⟩ := k.pi_inv
  cases NF.var.frozen a
  have f := Has.app (Has.reduce rfl x r) y
  change R P Γ _ (pi (C.inst t) (t.ren Nat.succ)) at f
  obtain ⟨_,j,m⟩ := (Conv.trans (.symm (.red (b.sub (single t)))) g).join
  have w := Has.app (Has.reduce rfl f (.pi j .refl)) (Has.reduce rfl z m)
  rwa [inst_ren_succ] at w

theorem bound (v : Lookup Γ i (pi A (pi B (var 1)))) :
    Track P Γ (app (app (var i) t) s) t := by
  have f : Track P Γ (app (var i) t) (pi (B.inst t) (t.ren Nat.succ)) :=
    Track.neutral (variableAt v) .nil
      (fun r => by cases NF.var.frozen r) t
  have w : Track P Γ (app (app (var i) t) s) ((t.ren Nat.succ).inst s) :=
    Track.neutral f .nil
      (fun r => by obtain ⟨_,eq,_⟩ := ContextForce.spine r; cases eq) s
  rwa [inst_ren_succ] at w

#print axioms select
#print axioms bound
end FrontierResearch.OpenSelect
```

## Seventh test. Why postponing the assignment can work forever

Use the two substitutions of test one. For the first obtain

    Xʲ ⇝ Q(Xʲ⁺¹,bʲ⁺¹)                 bʲ ⇝ o Q(Xʲ⁺¹,bʲ⁺¹)
    Γ ⊢R Xʲ:e                          Γ ⊢R bʲ:α Xʲ .

These are actual finite R proofs at every stage. At bʲ the assignment α Xʲ is sorted. It cannot be a reduct of α Q(Xʲ⁺¹,bʲ⁺¹), since Xʲ is an application and no reduct of the product Q is an application. Thus the assignment bound of test one already fails at the start of each stage. For the second substitution,

    vʲ ⇝ o Q(Q(Xʲ⁺¹,bʲ⁺¹),vʲ⁺¹)       bʲ ⇝ vʲ⁺¹
    Γ ⊢R vʲ:α Q(Xʲ,bʲ)                 Γ ⊢R bʲ:α Xʲ .

The displayed assignment of vʲ already contains a suspension. Yet again one cannot require every assignment to reduce from the assignment displayed at the o endpoint. Even the argument of α would have to reduce from Q(Q(Xʲ⁺¹,bʲ⁺¹),vʲ⁺¹) to Q(Xʲ,bʲ). The surviving inner product in the annotation of g prevents that. When typing the actual suspension at bʲ simply use its sorted assignment α Xʲ. Both computations therefore avoid the proposed infinite descent in finite proofs.

More generally, if θ itself admits exact R substitution, the list at every **finite uniform unfolding** still admits exact substitution. Substitute zʲ⁺¹ into θ's R proofs by [exact transport](../formal/FrontierResearch/Regular.lean#L77-L91) and iterate. In particular any R proof over Γ,Z with the generated calls inserted can use exactly its corresponding instantiated assignment. This assertion does not synchronize separate internal changes of a field in different copies.

For instance take the [closed lambda-domain example](2026-12-15-numbered-copies-in-a-dependent-return.md#sixth-test-a-closed-ordinary-realization-in-). Use X:e,r:X and

    U(X,r) = Πg:((e → X) → e).g (λd:e.r)
    X′ = Πa:U(X,r).e                      r′ = λa:U(X,r).e .

Use d₁ = d₂ = e as constants. Both specialized assignments are exact by R formation and introduction. The theorem gives **the unexpanded projections** Xʲ,rʲ with

    Xʲ ⇝ Πa:U(Xʲ⁺¹,rʲ⁺¹).e                rʲ ⇝ λa:U(Xʲ⁺¹,rʲ⁺¹).e
    ⊢R rʲ:Xʲ                               ⊢R U(Xʲ,rʲ):e .

This strengthens the positive control in the [forced deferral result](2026-12-15-numbered-copies-in-a-dependent-return.md#eighth-test-what-is-forced-on-r-proofs-themselves). Its proof of necessity of a nonproduct body assignment applies verbatim with no inserted identities. Both annotations in the selector are the very same application Xʲ, and the selected pair field has the indicated lambda. Every assigned product in the four cases retains a domain with a suspension at the next stage. Following formation premises cannot go on indefinitely. Thus even here the bare projections admit R proofs while **every** proof of **any** reduct of the indicated U terms still requires a nonproduct assignment to a body reaching a lambda. There is no implication that each reduct is typable.

Finally the [fixed function and its operand problem](2026-12-15-a-certificate-for-the-shifted-arguments.md#seventh-test-one-fixed-function-for-which-a-first-product-would-suffice) use a substitution with [exact R proofs](2026-12-15-a-certificate-for-the-shifted-arguments.md#checks-and-boundary). Using the products above, at every actual stage the closed Fʲ,fʲ have exact R assignments e and Fʲ → e respectively. A successful ordinary operand would still yield a counterexample by that argument. It could also be required to have a **sorted R assignment convertible to Fʲ**. Indeed fully expand the operand by [identities at variable uses](2026-12-15-supplying-an-argument-last.md#preparing-the-declarations-and-the-term), obtaining such an assignment. The application still reduces to the original one and hence reaches a product if that one did. It then already has R sort e by joining just the domain at fʲ. This would give no R proof at the first **exposed** product. No such operand has been found.

## Eighth test. A sorting at every stage can still miss the necessary comparison

The forward construction in tests three to five also works in a table with e:e and (e,e,e), over any R-valid Γ, for declarations Dᵢ of R sort e. Require actual R assignments for dᵢ and θᵢ **convertible to their respective specialized declarations**. To check this extension, keep a chosen R assignment convertible to the indicated ordinary type at each use of typability in the construction. At sort e it reduces to e. At application use the chosen comparisons and product projection, joining just the domain. The resulting assignment compares with the actual ordinary return by substitution. A change of chosen ordinary type in this calculation is always by a displayed conversion. Pair and projection give their exact results by the open tower argument, which uses only the given comparison. Products and the introduction products use (e,e,e) and their indicated domains and body comparisons. Exact substitution preserves the comparison of θ's assignments by congruence. All zeroth calculations are over e with only the chosen axioms and rules, so can equally be imported from ★ by replacing its sort with e, then weakening. This covers every use of uniqueness in the forward proof. We do not assert uniqueness or the full statement about arbitrary assignments in the larger table.

### One removal after any number of successful exposures

Use the [fixed two-parameter source](2026-12-15-after-the-projected-function-is-applied.md#fourth-test-one-fixed-normal-source-with-two-parameters), in Ω⁺ or ★ with the respective e. Recall

    A = e → e                  a₀ = λx:e.x       a₁ = λx:e.e → x
    H = ΠX:e.X → X             i = λX:e.λx:X.x
    G = A → H → e              C = ΠF:G.F a₁ i
    T(F) = C → e → F a₀ i
    S(F,z) = Πh:C.Πk:((e → F a₀ i) → e).k (λd:e.z h e) .

Take a normal lambda f of exact R type G in Γ longer than any prescribed ℓ and require f a₁ i ≡ e → f a₀ i. Put b = λh:C.h f. Apply the construction with the **fixed three declarations** and outputs

    F:G, z:T(F), L:e
    F′ = f                   z′ = b             L′ = Πr:S(F,z).L .

Use (f,b,e) also for the constant tuple. The written outputs are normal. The first and third typings are exact by the cited source proof and product formation. For b we have C → f a₁ i by R introduction, convertible to T(f). This is the only inexact input needed. Write Fʲ,zʲ,Lʲ for the calls. Then

    Lʲ ⇝ Πr:S(Fʲ⁺¹,zʲ⁺¹).Lʲ⁺¹              Γ ⊢R Lʲ:e .

At **every** positive finite depth, open the products on the right there from L⁰. Every resulting term has R sort e, by exact substitution at each separate domain and the sorting of the last L. No reduction under an earlier domain is needed. In any chosen nonempty subset of the shown domains we can next reduce the two calls at stage j to

    Fʲ ⇝ f               zʲ ⇝ I(T(Fʲ)) b ↠ I(T(f)) b          I(B) = λv:B.v .

Indeed the second selector receives the pair's first and second components. Just after consuming the first the remaining lambda is this identity because its annotation ignores the first field. The annotation is literally T(Fʲ) from the projection in test five. Reduce its copy of Fʲ independently. The domains now read S(f,I(T(f)) b). They are still sorted, since T(f) is sorted, b has a convertible assignment, and joining only the identity's domain gives I(T(f)) b exactly T(f). This proves all indicated sortings even with changes at several positions.

**Test.** After contracting just one of these last identities, must some reduct of the entire resulting expression have an R sort in Γ? The universal assertion at **any fixed positive depth**, even with the changed position prescribed, is equivalent to the corresponding historical EP.

Indeed EP implies this by ordinary subject reduction. Conversely the chosen domain now reads S(f,b). Any R sorting of any reduct includes a sorting of a reduct of this domain by product inversion. The earlier products do not bind any variables used by the domain or its reducts. Strengthen back to Γ. The fixed-source equivalence then gives EP, universal for the test in Ω⁺ and for ★ alone in the other case. In particular in a hypothetical Seven failure the same input f works at every depth, at every indicated position, and all further compatible reductions after even one removal fail. The new test adds no bound on the length of the old local context. It illustrates a limitation of the positive theorem. Even sorting the literal next product at every stage of an unbounded computation would leave the problem of a single **use** of the dependent field.

## Evidence and next question

These are ordinary proofs, apart from the two selector checks above. Independent review required the zeroth abstraction typing in test four, simplified the zeroth shifts to exact arguments, and checked the choices of projections, the converse, the application to the fixed function and the specialization to Ω⁺. The argument concerns the specific generator with the stated annotations. The [finite opening bound](2026-12-15-before-the-next-identity.md#third-test-a-bound-from-just-the-first-exposure) still prohibits a successful two-branch tree from forcing ever deeper levels by a generically typed input.

**Open.** Can the fixed function's operand at its concrete closed type give a responsive equality probe? Any such operand can now be studied with both the generated operator and the argument assigned R types, even sorted ones. The remaining need is transport to an exposed product under that actual supply. The [paired-binder example](2026-12-14-head-test-limit.md) still rules out relying on finding the display inside every hypothetical failure. Historical EP remains open. The [printed rule](../research/claims/C001.md) is refuted.
