# Lambdas in assignment comparisons

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7742172928) · [Historical problem](../research/problem.md)

**Ordinary proof.** Historical postponement holds in every PTS when all assignment comparisons in the input proof can use the contractions described below. This includes substitutions into lambda bodies returning products or sorts. Test seven also frees unused declarations. The restriction concerns steps in comparisons, with no bound on contexts and no normalization hypothesis. The general question remains **open**.

## Route before investigation

The [head test](2026-12-15-conversions-needed-by-the-probes.md) forced substitutions into lambda bodies during assignment comparison. Try a restriction on these comparisons which suffices for **actual historical postponement**. Include all the free variables of each lambda, its annotation, and dependencies through intervening declarations. Keep an R answer for each lambda, with its particular assignment, while allowing the application result to depend on the actual argument. Test substitution, arbitrary compatible reduction and the formation of the changed introduction product together. Check [C017](../research/claims/C017.md), [C068](../research/claims/C068.md), [C089](../research/claims/C089.md), [C096](../research/claims/C096.md), [C106](../research/claims/C106.md) and the [paired binders](2026-12-14-head-test-limit.md). Look for a relaxation or an equivalence at the remaining crossings. Pivot within eight unsuccessful tests.

## First test. Which occurrences are protected?

Work in any pure type system. Let fv be the set of free variables including those in annotations. For an expression m compute a subset L(m) of fv(m) as follows.

    L(x) = L(s) = ∅                          variable x, sort s
    L(f a) = L(f) ∪ L(a)
    L(λx:A.b) = fv(λx:A.b)
    L(Πx:A.B) = L(A) ∪ (L(B) ∖ {x}) ∪ (if x ∈ L(B) then fv(A) else ∅) .

These formulas use fresh names and ordinary alpha conversion. Thus a lambda takes account of the whole expression. At a product we also count uses through the type of its bound variable. For example in Πy:x.K (λz:e.y) the variable x matters, even though it occurs outside the only lambda when K is a variable.

Permit a beta contraction (λx:A.b) a exactly if x ∉ L(b). Use compatible permitted reduction ↝, its reflexive transitive closure ↝* and conversion ≈. This places **no** restriction on the redexes which may occur as syntax in a subject, a declaration or an assignment. Only steps actually used for comparison need permission.

For raw simultaneous substitution σ,

    L(mσ) ⊆ ⋃{fv(σx) | x ∈ L(m)} ∪ ⋃{L(σx) | x ∈ fv(m)} .

Induct on m. At a lambda use the ordinary free-variable formula. At a product the freshly bound name can only be in L of the changed body if it already belonged to L of the old body. The images of older names avoid that binder. Thus whenever the extra domain term contributes, the first union covers its changed free variables. Application, variable and sort cases are immediate. In particular permission persists under substitution. Also a permitted step never increases L. At the root use the formula with the one supplied argument, whose free variables can contribute only via L(a). The other contributions are in fv(λx:A.b). In enclosing constructors use monotonicity of both L and fv under that change, including the test for the product binder. Thus a permitted root stays permitted under preliminary permitted steps inside it.

It follows by the [parallel argument](2026-12-15-conversions-needed-by-the-probes.md#first-test-keep-a-supply-of-comparison-steps) that ↝ is confluent, with substitution and product projection for ≈. The rule is unchanged under injective renaming and reflects as well as preserves steps there. No evaluation bound is assumed.

Write D₀ for ordinary typing with ≈ as the comparison, retaining the sorting premise. Write R₀ for R restricted to ↝* on assignments. These are restrictions of the given systems. If a finite ordinary proof has common reduct paths meeting this test at **each** conversion, it is a D₀ proof. Conversely D₀ comparisons have such paths by confluence.

## Second test. Remove local validity from the bookkeeping

We use two auxiliary judgments in arbitrary raw telescopes of scoped declarations. Bindings may depend on older ones. All expressions are scoped in the indicated telescope. Let R° have lookup at the declared type, the sort axioms in any telescope, product formation, full abstraction including the formation premise, application and assignment reduction by ↝*. There are no validity premises. In R₀-valid contexts these proofs give R₀ proofs by induction. At product formation the domain proof justifies extension. At abstraction use the formation premise first. Strip final assignment reductions and invert product formation, weakening into the given scope as needed. Its domain is exactly the required declaration, since the subject of that premise is the literal product. This justifies the extension without an assumption of R₀ subject reduction.

One thinning fact is useful. In a prefix Δ followed by any list Ξ, suppose an R° subject uses only names from Δ. Its assigned type also uses only Δ, and the same judgment holds in Δ. More generally keep any subset of declarations closed under the free names in the kept declarations and containing all free names of the subject. Induct on R°. At a variable the closure condition supplies the names in its declaration. The two binder rules keep the new variable as well. At application both assignments are covered by the two inductions, hence so is the return after instantiation. At reduction, free names do not increase and the same steps are possible with the unused declarations removed. This is the validity-free form of [thinning](../formal/FrontierResearch/Thin.lean#L116-L131).

Call an injection ρ of the names of Γ into those of Δ admissible if each declaration at the image compares by ≈ with its original declaration renamed by ρ. This includes weakening, and we allow independent changes up to ≈. The telescopes are still raw. The injections compose and lift through binders with corresponding declarations.

For a lambda l in Γ and an assignment T use the assertion G(Γ,l,T) defined by

    for every admissible ρ into Δ and every lρ ↝* v
    there is V with Tρ ↝* V and Δ ⊢R° v:V .

This is simply a predicate, using the R° just defined. It persists under admissible injections by composition, under changing T by ≈ by confluence and assignment reduction, and under permitted reduction of l by preceding the request with that reduction. In particular no induction on G is used.

### Why a dropped dependency does not need a term of its declared type

Let Γ = Γ₀,x:D,Γ₁ and let σ supply a scoped a in Γ₀ for x, leaving all other names unchanged. The changed context is Γ′ = Γ₀,Γ₁σ. Define the support of l in Γ to be fv(l) closed transitively under names of declarations, going backwards in Γ. Suppose x is outside this support. Then

    G(Γ,l,T)   implies   G(Γ′,lσ,Tσ) .

Indeed take an admissible ρ from Γ′ into Δ. On the support, keep exactly the images in ρ. The declarations used there are unchanged by σ and use only this same support. For all remaining names of Γ, including x, append fresh variables to Δ with the original declarations renamed, in original order. This gives an admissible injection θ of Γ into Δ followed by the new suffix. Order between independent names is immaterial, since admissibility compares the assignments in the full telescopes.

Now lθ = (lσ)ρ. Take the requested reduct there and use G with θ. Its subject still uses only Δ. By thinning so does the returned V and the judgment holds in Δ. In Tθ ↝* V replace the fresh names by their intended images under σ followed by ρ, using aρ for the fresh stand-in for x. This gives (Tσ)ρ ↝* V by raw substitution. No typing of a at D was needed. In particular T itself need not have been chosen to avoid x.

## Third test. Keep the evidence at a lambda while reducing a whole term

The second auxiliary judgment J uses lookup, sort, product and application as in R°. It allows assignment change by ≈ with no sorting test. Its lambda rule is exactly

    Γ,x:A ⊢J b:B                G(Γ,λx:A.b,Πx:A.B)
    ------------------------------------------------
                  Γ ⊢J λx:A.b : Πx:A.B .

This rule does not ask J to check the formation premise. G is the entire evidence for later use of this introduction as an unapplied lambda. The body judgment will be used at a beta step. These definitions do not refer recursively from G back to J.

**Transport.** J persists under the admissible injections. Induct on the proof. Convert at lookup, lift the map in the two binder cases, use composition at G and use commutation of renaming with instantiation at application.

**Substitution.** In the notation of test two suppose Γ ⊢J m:T, Γ₀ ⊢J a:D, and x is outside the closure of L(m) under the declarations of Γ. Then Γ′ ⊢J mσ:Tσ.

Induct on the J derivation, tracking the following condition. For each lambda in the subject the support at its actual scope of occurrence avoids x. This is exactly x ∉ L(m) when x is the last external name. With a suffix Γ₁ we require avoidance **also through the declarations of that suffix**, taking the closure of L(m) under external declarations before testing x. This stronger formulation is the substitution statement for a nonempty suffix. The point of this qualification is that, for example, a lambda mentioning y in Γ₁ can use x through y's declaration.

At a variable different from x use the specialized declaration. At x weaken the given argument judgment into Γ′. Application and conversion use the ordinary substitution identities and stability of ≈. At a product pass the support condition to both premises. The extra term fv(A) in L at a product is precisely what is needed for the new binder. At a lambda the entire support avoids x, so the body in the extension inherits avoidance and the last assertion of test two transfers G. This proves the strengthened substitution statement. At the root where the beta rule supplies the argument, Γ₁ is empty. All older declarations avoid x, so the original permission suffices.

**Reduction.** If Γ ⊢J m:T and m ↝* v then Γ ⊢J v:T at the **same** assignment. For one step use induction on the derivation. At a root redex invert the function proof. After stripping conversions the introduction has a J body with some assignment B and a product assignment Πx:A.B. Project the comparison with the product used at application. Convert the argument at A, substitute as just proved, then convert back using the instantiated codomain comparison. In function position replay the application. At a change in an argument the return compares by ≈ using the permitted reduction in that argument and congruence. At a product change the components as indicated, transporting the body premise when the domain changes. At a lambda, for a body step use the induction on the body and persistence of G. For an annotation step A ↝ A′ transport the J body to the changed declaration. Reduce the subject in G and change its assignment to Πx:A′.B by ≈. Introduce and convert back. No J proof for A is needed. Final assignment changes replay. Iterate the result.

**Inference.** For any Γ ⊢J m:T there is V with T ↝* V and Γ ⊢R° m:V. Induct on J. Lookup and axiom have exact answers. Product formation has two literal sort targets, hence two exact answers and the same rule. Use G with identity and zero steps at a lambda. In an application the function reply lies below the application product, so is a product with the two fields reduced. Join its domain with the argument reply by confluence, reduce just that domain and the argument assignment, then apply. The result lies below the original instantiated codomain by substitution, with the actual argument unchanged. At a conversion join the old reply with the requested type and reduce its assignment further. No regularity of an R° assignment has been assumed.

## Fourth test. Historical postponement for these comparisons

Now every D₀ derivation yields J at the same judgment. Induct on the derivation using admissible weakening. Lookup, axiom, product, application and conversion use the corresponding J rules. At abstraction we already have both

    Γ,x:A ⊢J b:B              Γ ⊢J Πx:A.B:s .

The formation proof is available here even though the J introduction rule does not request it. To establish G, fix an admissible ρ into Δ and a reduct λx:A′.b′ of the renamed abstraction by permitted steps. Thus Aρ ↝* A′ and bρ ↝* b′, with lifting understood. In Δ,x:A′ use transport of the body, J reduction and inference. This gives

    Δ,x:A′ ⊢R° b′:B′          Bρ ↝* B′ .

Transport the second J judgment and reduce its **subject** to Πx:A′.B′. This is a permitted reduction by the two paths just obtained. J inference at the literal sort gives its exact R° formation. Thus the R° introduction at Πx:A′.B′ answers the request in G. This completes the D₀ induction.

**Theorem.** For every PTS, Γ ⊢D₀ m:T implies historical postponement, with every assignment reduction and the last comparison itself using only permitted steps. In fact this also holds with m replaced by **any** compatible permitted reduct, at the unchanged request T.

For an R₀-valid Γ, transport to J, reduce its subject as requested, use inference and restore validity. Every D₀-valid Γ is R₀-valid. Induct along it applying the preceding result to each declaration at its literal sort in the already recovered prefix. The original contexts of D₀ derivations are D₀-valid by the ordinary typing rules. Thus there is always an R₀ assignment below T. For a literal sort this is T. Otherwise ordinary correctness for D₀ gives a D₀ sorting of T, whence the same argument at that sort gives the exact R₀ sorting needed for a final expansion. Correctness uses unrestricted substitution of **D₀-typed** arguments, since ≈ commutes with all raw substitutions. More explicitly, in the application case invert the sorting of the function's product type, substitute the argument into the codomain sorting and keep its sort. At introduction the formation premise suffices. The other cases use the axiom or declaration, formation result or conversion premise. Product inversion strips final conversions and weakenings, using distinctness of literal sorts under ≈. D₀ subject reduction for permitted steps follows by the usual induction with context change for convertible well-sorted declarations. At a root redex invert introduction and compare product fields, convert the argument to the original domain using its sorting, substitute and convert to the requested result using its sorting. At an argument step the instantiated codomains compare because that step is permitted. At an annotation step rebuild formation using the reduced domain and context change, and convert back at the original product. At a step down just the function spine, including the root, the argument never changes. This last proof thus gives D₀ subject reduction also for **ordinary head steps** even when these steps themselves are forbidden in comparisons. The restricted substitution lemma of test three is used only for the separate J reduction proof.

This is a restriction on conversion **proofs**, including all subderivations, with no requirement of functional tables, normal forms of subjects or assignments, or a bound on the number of local parameters. It does not establish the theorem for D. The [refuted printed rule](../research/claims/C001.md) asks for the opposite direction of the final comparison.

### Independent changes at all positions of the judgment

In fact change the declarations independently to permitted reducts in their original order, change the subject to a permitted reduct and the requested type to a permitted reduct too. The theorem still holds at this simultaneous target. Transport J on the identity map of names from each old prefix to the changed prefix. Reduce the declaration being formed, apply inference at a literal sort and restore validity in order. Likewise transport the subject and type judgments, using J reduction on the subject and on the sorting of the requested type. The inferred assignment joins the changed request by confluence and R₀ permits the last reduction. A bare sort is unchanged. This strengthening arose in independent review.

## Fifth test. Let a lambda return a sort or product

One important part of the support restriction can be dropped **for every table**. Say b is observable here if b has an ordinary beta reduct which is a sort or a product. Equivalently use an ordinary weak-head computation to that constructor, by head standardization. This concerns the body b as a subject. It does not mean that an arbitrary assignment of b exposes a product.

Use the operations above with L computed recursively as before, except that

    L(λx:A.b) = L(A) ∪ (L(b) ∖ {x}) ∪ (if x ∈ L(b) then fv(A) else ∅)

whenever b is observable. Otherwise use fv of the whole lambda. In particular these new sites may put the argument in the body and the annotation of this lambda, subject to the recursive tests inside them. The extra fv term still keeps dependencies through x for deeper protected positions.

Ordinary observability persists under substitution and arbitrary compatible reduction by confluence. Thus in the L substitution proof a previously observable body stays observable and one becoming observable only shrinks the proposed bound. The same applies to nonincrease under the new permitted steps. All comparison facts remain valid for the enlarged permissions. Support avoidance now concerns only the lambdas with **unobservable** bodies, including their dependencies.

### A second introduction

Use the old J introduction only with unobservable body. At an observable body allow instead

    Γ ⊢J A:p         Γ,x:A ⊢J b:q        Ax(q,r)       Ru(p,r,s)
    ------------------------------------------------------------
                    Γ ⊢J λx:A.b : Πx:A.q .

Here q itself is a sort. In inference both premises give exact answers since p and q are literal sorts. Form the product at s using the axiom at q and introduce at the displayed assignment. Transport, substitution and reduction at this introduction use just the two subproofs, with context transport at a changed annotation and final conversion of the product assignment. In substitution the body and annotation have the required support avoidance by the new clause and the inclusion of the external declarations.

The two rules are disjoint for a reason. Observability is invariant under compatible reduction. During substitution a formerly unobservable body might in general become observable, but at a protected lambda the supplied parameter does not occur at all. Thus in the substitution lemma the old rule still applies exactly where G is transported.

For D₀ introduction at an observable b with assignment B, head subject reduction for D₀ types its exposed sort or product at B. Hence B compares by ≈ with a literal sort q by generation. The original formation premise yields D₀ sortings of A at p and of B under the binder at r for some Ru(p,r,s). The latter sorting gives the axiom Ax(q,r). Indeed B reduces by permitted steps to q, so D₀ subject reduction and sort generation give that exact axiom, since distinct sorts cannot compare. Use J induction on the body, converting its assignment to q. The domain premise is obtained from the original product formation proof, whose formation node precedes the introduction. When that node lies under weakenings, transport from its prefix. Introduce by the second rule and convert the result to Πx:A.B. At an unobservable body use the original G proof unchanged. Thus the full conclusion of test four holds with the new permissions.

## Sixth test. Keep only application bodies in ★

There is a larger class for ★, with its only sort e. Use G **only** when the immediate body is an application without a sort or product reduct. More precisely for λx:A.b use the following clauses.

* At the indicated applications use fv(λx:A.b).
* At b = x use L(A). At b = y a different variable use fv(λx:A.y). We keep that external variable so that changing it into an application is still forbidden in the J substitution argument.
* Else use the product clause of test five. This includes lambda bodies that are themselves literal lambdas.

**Repair after independent review.** The first version used L(A) ∪ {y} at an external variable. That would permit (λz:e.λx:z.y) e. Substitute c d for y with c:e → e and d:e. The application activates full protection, losing permission because z now matters. Retain all free variables at this variable case until test seven. The substitution bound now holds by the free-variable formula in the external case and the induction for A at the identity. For a nested lambda the inductive calculation on its L gives the product clause as before. Compatible reduction cannot change a variable or remove the root of a literal lambda. An application exposing no product or sort can remain in that class or become a lambda or variable, in which case the new L is bounded by the old free variables. An observable application remains observable. Thus L does not increase. This gives both closure conditions including when the redex is inside a lambda's domain.

### A variable or literal lambda has a better reply

In order to retain thinning in the raw telescopes do **not** give every declaration an unconditional sort judgment. Instead add an auxiliary conclusion P(Γ,m,T) to R°. Use the following simultaneous inductive rules, all with the new permissions.

1. P at a variable with precisely its lookup assignment.
2. P at a lambda with the two usual R° premises, at its introduction assignment.
3. P at λx:A.b with assignment Πx:A.B when Γ ⊢R° A:e and P(Γ,x:A,b,B).
4. P implies R° at the same terms. Retain the other R° rules of test two.

In an R₀-valid context, P implies both the stated R₀ typing and R₀ sorting of the assigned type at e. At a variable use validity. At the usual introduction use the formation premise. In the third rule extend by the exact domain and use the induction for P to obtain the body and the sorting of its assigned type. Form and introduce. The corresponding restoration for R° uses this simultaneous proof. Thinning including the free names of the assignment is simultaneous as well. For the usual introduction first thin the body proof, which gives support of B in the extension, then thin the formation proof. In the third rule thin the domain and the inner P.

Given an R° typing of a variable or literal lambda at V, there is some E with P at that same subject and E ↝* V. Strip the final assignment reductions. The last lookup or introduction itself gives P if it was not already supplied. Such a statement about an arbitrary application would have to provide an actual sorting of a suitable assignment.

### Use in J

Use the old G rule at the protected application bodies, the rule of test five at observable bodies, and at variables and literal lambdas use

    Γ ⊢J A:e          Γ,x:A ⊢J b:B
    ---------------------------------
        Γ ⊢J λx:A.b : Πx:A.B .

In inference the domain has an exact R° answer. The body gets V below B and hence a P witness at E above V by the preceding calculation. Thus E ≈ B. Rule 3 gives the same lambda in P with assignment Πx:A.E. Join E with B and reduce the assignment further to answer the request. This is where working in ★ is used.

During substitution the variable case of the guard ensures that a variable body stays a variable. If that variable is the binder x, its declared type A can change. The new J domain premise allows exactly that change. The induction through a body which is itself a lambda uses the product clause to ensure support avoidance at every deeper protected position. During reduction in the new rule, transport across an annotation change and replay the body proof after any body step. A variable body cannot step and a literal lambda stays a lambda.

There is one issue at an old G introduction. An unobservable **application** body can reduce to a variable or lambda. At such a step we cannot simply use the old G rule at the new syntax. For this reason add Γ ⊢J A:e as a premise to **all** G introductions in this test. This extra proof transports by induction, including along steps in A and all permitted substitutions. It gives the new rule when the body ceases to be an application. For a step inside A with the application retained, use both this induction and the usual G transport. The D₀ induction always has this domain premise by the original formation proof. The proof of G in test four uses the strengthened J judgments with no change. This completes the theorem in ★ with the larger class.

## Seventh test. Free the unused domain as well

There is another change which works in **every table**. Use test five with this replacement clause at an unobservable b.

    L(λx:A.b) = L(A) ∪ (fv(b) ∖ {x}) ∪ (if x ∈ fv(b) then fv(A) else ∅) .

It is enough to protect the **body** including all its dependencies. For instance x may now occur in A in a constant lambda λy:A.b when y is unused by b, if it meets the recursive restrictions inside A and does not affect the support of b. This case allows the declaration of y itself to change under substitution. The same change applies at the remaining protected applications of test six in ★. There we must also use L(A) ∪ {y} at a variable y different from the binder. This time even if substitution changes y to a protected application the fresh binder cannot occur in it, so only L(A) is needed for its domain. This adjustment also handles the reduction of a protected application ignoring the binder to such a y.

The raw substitution proof works as for a product with fv in place of L at b. If the inner binder was unused, substitution of older variables cannot make it used. Nonincrease under reduction uses the same fact for reduction of the body. In ★ a formerly protected application can become a literal variable or lambda. The new support is still contained in the old one, since when the newest name does not occur, no free variables of its declaration are added except the recursive L of the declaration.

### Evidence at the body

For this variant replace G at a protected lambda by the following assertion H, now defined at **any subject**. In the context Θ, H(Θ,b,B,q) says

    for every admissible ρ into Δ and every bρ ↝* v there is V with
    Bρ ↝* V,     Δ ⊢R° v:V,     Δ ⊢R° V:q .

The last sorting is at the **specified q**. Use the rule

    Γ ⊢J A:p        Γ,x:A ⊢J b:B        H(Γ,x:A,b,B,q)       Ru(p,q,s)
    -------------------------------------------------------------------
                     Γ ⊢J λx:A.b : Πx:A.B .

The other rules, including those for observable and other unprotected bodies, are as before. H has the same persistence under admissible injections and reduction of its subject as G. No general change of the B argument of H is required or asserted. Indeed a join with a new assignment need not retain the sorting at q.

H transfers under an actual substitution avoiding the support of b by the fresh-suffix proof in test two. Thin the v:V judgment first, obtaining that V also uses only the old prefix, then thin the V:q judgment. The permitted assignment path specializes as before. At the protected lambda this is exactly the support assertion provided by the new guard, with the current binder included in the scope of b. In particular, when the binder is used, every dependency through A was retained. When it is unused, its changed domain need not even be convertible to the original in this transfer.

In J substitution one uses H transfer and the two subproof inductions. In J reduction an annotation step uses the domain induction and changes the body context by ≈ in J and H. A body step retains the assignment B and uses H persistence for that step. If the residual body belongs to a new unprotected case in ★, the two J premises are available as required there. In inference use the exact domain answer and take v = b in H at the identity. Its two replies form the introduction product at the same rule and type the lambda. All of this precedes the induction translating D₀ proofs.

At the latter induction, the original formation gives both domain and codomain J sortings by their earlier proofs. To obtain H, transport the J proofs of b:B and B:q under the requested map in the **whole** scope Γ,x:A. Reduce the first subject to v, infer V below the transported B, then use J reduction to V in the transported second proof. Its inference gives the exact sort q. This closes the induction. The context and target conclusions of test four follow unchanged.

## Eighth test. Where the restriction enters the fixed tests

In [C089](../research/claims/C089.md) require that the **chosen** R derivations (including declaration sortings, validity and the arguments' typings) use only permitted reductions of assignments. Also require permitted comparison paths at the supplies, including the changed local declarations. Then in the sorted test there is the answer

    Γ ⊢R₀ E(σ) : e

already without reducing E(σ), and also at every permitted reduct. In the fixed tests the five nodes have an R₀ answer below their transported request and the seven have R₀ sort e. This works for arbitrarily long local suffixes, with no need to bound even the closed prefix.

Indeed R₀ embeds in D₀. At reduction use D₀ correctness and permitted subject reduction on the previous assignment's sorting, or equality for a bare sort. Supply each argument in order, converting at its required declaration using the transported source sorting. These are ordinary D₀ substitutions, which need **no** permission for substituting the argument into the source subject. Apply the theorem. The normality assumptions of C089 are unnecessary for this implication. The analogous argument covers the fixed declaration change in [C106](../research/claims/C106.md) for R₀ proofs, since the contracted identity there has variable body and passes the root test. In the identity supply version use D₀ conversion at the fixed requested domain. The given old R derivation in C106, however, can reduce arbitrary assignments. Even the unique redex condition of [C096](../research/claims/C096.md) by itself does not test the occurrences inside a redex body. In the direct-call version of [C068](../research/claims/C068.md), a returned type can depend on a parameter passing into precisely the protected lambda.

### A boundary even with a normal source and closed prefix

In ★ write e for the sole sort, and set

    A = e → e                         K = A → e
    i = λs:e.s                        T(u) = Πk:K.k (λh:e.u h)
    f = λu:A.T(u)                     N = Πk:K.k (λh:e.h) .

Here i:A and f:K by R with no conversion. Under u:A, h:e the call u h has assignment e, so the inner lambda has assignment A and the call on k has sort e. This sorts T(u), and the same formation sorts N. The only redex of f i is its root. Contracting it would substitute for u in the unobservable application body u h under λh:e. Every version above forbids it. Hence f i and N are distinct permitted normal forms. They compare in ordinary beta by two contractions, first the forbidden one, then i h.

Take normal source p:K, v:p i, k:Πz:p i.e and E = k v. Send p to the closed normal f and keep v,k at N and Πz:N.e. All the displayed input typings are by R₀. The comparison at v necessarily uses a forbidden step since f i ≉ N by confluence. Yet E(σ) already has R₀ sort e, by lookup and application. Arbitrarily many unused local declarations of type e may precede v. Thus failing the comparison test is compatible with success. This is a control on the **specified supply**, not a separation theorem for the sets of derivable judgments.

## Checks and limit

Independent readings of tests one to four and five to seven produced the simultaneous conclusion and the variable-case repair above. The following is a focused Lean check of the thinning step, **not** a formalization of R° or of the theorem. It uses the repository's original unrestricted R and Red and the private lemma move. Run the contents of [Thin.lean](../formal/FrontierResearch/Thin.lean) followed by this block in the same Lean input. This checks the last-variable instance even with the shifted subject reduced, an arbitrary supplied term a, and no independence assumption on V or T.

```lean
namespace FrontierResearch.Thin
open Tm Regular
universe u
theorem sortedTransfer {S : Type u} {P : Spec S} {Γ : List (Tm S)}
    {A m n V T : Tm S} {q : S} (v : Valid P .only Γ)
    (r : Red (m.ren Nat.succ) n) (h : R P (A :: Γ) n V)
    (d : R P (A :: Γ) V (sort q)) (w : Red T V) (a : Tm S) :
    ∃ U, Red (T.inst a) U ∧ R P Γ (n.ren Nat.pred) U ∧ R P Γ U (sort q) := by
  have l : Closed (A :: Γ) id (fun i => Nat.succ (Nat.pred i)) := by
    intro i X k c
    cases k with
    | zero => cases c
    | succ _ => rw [ren_ren, ren_ren]; rfl
  have g := (move h l (through r (by rw [ren_ren, ren_ren]; rfl))).1
  have y : (V.ren Nat.pred).ren Nat.succ = V := by
    rw [ren_ren]
    rw [Spines.renId] at g
    exact g.symm
  have z := (congrArg (fun x : Tm S => x.inst a) y).symm.trans (inst_ren_succ _ _)
  refine ⟨V.ren Nat.pred, ?_, drop v h r, drop v d (m := V.ren Nat.pred) (by rw [y]; exact .refl)⟩
  rw [← z]
  exact w.sub (single a)
#print axioms sortedTransfer
end FrontierResearch.Thin
```

Lean reported only propext and Quot.sound. In particular this check keeps q fixed.

**Status.** The comparison theorem and applications are ordinary proofs. Unlike the marked normalization implication of [C017](../research/claims/C017.md), the hypothesis is local to the selected comparisons in a derivation. It neither implies finite escape in the unrestricted [paired-binder test](2026-12-14-head-test-limit.md) nor supplies an infinite ordinary example. The original dependent-domain transport problem remains open. Can one retain just the sorting of a chosen assignment under a protected lambda, even when the actual supplied parameter affects the body?
