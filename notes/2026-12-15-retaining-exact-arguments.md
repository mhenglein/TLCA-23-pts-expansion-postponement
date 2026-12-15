# Retaining exact argument proofs

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7722658336) · [Historical EP](../research/problem.md)

## Plan before investigation

In the [minimal failure argument](2026-12-15-bounds-under-substitution.md#counting-just-the-formation-premises-of-lambdas) a later proof has to count more passages from a lambda to its formation proofs. The last control shows that simply inserting an argument proof can increase this number. Add exact R substitution as a primitive rule and count the maximum on its two premises. Try to recover the same descent with this count. A parallel step on an instance can contract a newly supplied lambda with an argument already in the open term. First check whether such a step can always be postponed until the open calculation has passed. Check the domain and codomain, including changes under other binders and in the substituted function. Compare [C006](../research/claims/C006.md), [C117](../research/claims/C117.md), [identity deletion](2026-12-15-actual-applications.md#fourth-test-follow-the-identity-through-the-entire-proof) and the [independent test on ordinary decorations](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/1432a7a0f0f4dee281800d14af2d2650ce90c08b/notes/overnight-identity-r2.md#2-charge-only-a-return-to-a-stored-type). Stop within eight unsuccessful tests.

## First test. Pull the new contractions back to their head variables

Fix x free in b and absent from a, using fresh bound names. Consider any one parallel step b[a/x] ⇒ n, including its action on annotations. The following factorization is purely syntactic.

* Take a parallel step b ⇒ u.
* Replace each free x in u by an independently chosen a′ with a ⇒ a′. If a was literally λz:L.c, one may also mark individual applications x d in u. Instead of substituting into that head x, replace the application by c′[d′/z], with c ⇒ c′ and d′ the recursive result for d. Ordinary constructors use the structural clauses, so a new head call formed by one of the replacements is not marked again.

Some choice gives n exactly. Write u ≫ n for this second operation with x,a fixed. The converse need not be used. A mark in u might be on an application which only appeared during b ⇒ u.

First, ≫ commutes with substitution for another variable y, distinct from x and fresh from a. In the marked clause substitution does not touch c′ and goes through to d′. Copies of a marked argument carry its marks. For the factorization induct on b and invert the parallel step. At x choose the specified reduct of a. The structural cases are immediate. At a contracted application whose left child was already a lambda, use the two factorizations on its body and argument, contracting in the first phase. Use the substitution fact for the second phase. The only remaining way for that child to be a literal lambda after substitution is if it was x and a was a literal lambda. Retain that application in the first phase and mark it in the second. This proves the assertion. Bound variables including the parameters of other open proofs are renamed as needed.

We also need a projection:

    u ≫ n,  u ↠ v   imply   ∃w, v ≫ w and n ↠ w .

For an ordinary contraction at the root, its head was a literal lambda, so the second operation was structural there. Contract in n and use the substitution fact. At a marked x d the only possible ordinary step in u is in d. Project it inside d and reduce all occurrences in c′[d′/z]. Other internal steps use compatibility. Iterate the one-step argument. In particular **different copies of the supplied term need not have chosen the same parallel reduct**.

## Second test. An exact condition at the new head calls

Work in an R-valid prefix Γ with a:A and A:s in R. Suppose the following local conditions hold, also allowing arbitrary R-valid extensions when testing an argument.

1. Every a ⇒ a′ has a′:A in R in the prefix.
2. If a = λz:L.c, write A = Πz:D.E, as forced by R generation. For every c ⇒ c′ and every R-typed d at any reduct of D in the extension, require

       c′[d/z] : E[d/z]   in R .

   Weaken the outer expressions into the extension throughout. Both the subject and the assigned result in this clause are exact.

These conditions suffice to transfer a **whole** R proof in Γ,x:A,Θ across the second operation. Allow its local suffix Θ to be changed by ≫ to any R-valid suffix in the target over Γ. If the proof has u:T and u ≫ n, there is an assignment W with T ≫ W and n:W in R in the changed context. The only copies of x in the changed material are those bound by the distinguished declaration. All other variables are kept by name.

Here are details. Use induction on R with lookups directly in valid contexts, explicit formation components at introduction and weakening obtained by renaming. Lookup at x uses condition 1 and at other variables uses the changed or unchanged declarations. Assignment reduction uses projection. At an unmarked application the new function assignment is still a product with fields obtained by ≫ and the new argument assignment is obtained by ≫ from the old domain. The two new domains may differ but both are reducts of the old domain with a supplied for x. Indeed u ≫ n always gives u[a/x] ↠ n. Join them, retaining the new codomain. Application and the substitution fact give the required relation on the result.

At a marked application the original function was exactly x. Its assigned product reduces from A by R inversion at that variable. Hence the domain and codomain contain no x and reduce from D and E in the direction D ↠ domain, E ↠ codomain. The argument induction therefore gives the exact old assigned domain. Use condition 2 for the new application result and reduce its assignment to the old codomain at the new argument. This is the required ≫ instance. At product formation use the changed domain, sorted at the same literal sort, to extend for the second induction. At introduction first obtain the changed annotation with its exact sort. In that extension the body induction gives an assignment W related by ≫ to the original body assignment. Request **that very change** in the smaller codomain sorting proof. Its literal sort is retained. Introduce at the product of the changed annotation and W. Arbitrary inner binders, dependent codomains and arbitrary many marked calls are allowed.

In particular conditions 1 and 2 hold if a is normal and either is not a lambda or has **normal annotation** L. For a normal lambda generation gives D = L and the body has R type E under z:L by assignment reduction from its introduction type. An argument at any reduct of D then has exactly this type D, so exact R substitution works. Here only D must be normal. E can depend on z and contain nonnormalizing redexes.

## Third test. A proof rule with a normal intermediate type

Use the proof presentation of the [minimal failure argument](2026-12-15-bounds-under-substitution.md#statement). Work over already R-valid contexts. A proof passes when every single parallel step on the subject, in **every** pointwise R-valid reduct of its context, has an R assignment reducing from the old one. The output proof need not have the initial height or shape. Add the ordinary substitution rule

    Γ ⊢ A:s       Γ ⊢ a:A       Γ,x:A ⊢ b:B
    ──────────────────────────────────────
                Γ ⊢ b[a/x]:B[a/x] .

This rule will be called a cut. For now take A normal. If a is a literal lambda, require its proof to end with an introduction followed by zero or more assignment reductions, so that the body and formation proofs are visible. The intermediate type may be open and depend on every previous variable. Both application of this rule and expansion into an ordinary R proof are sound by exact substitution. No assignment conversion is being added.

**Lemma.** A cut passes if its premises and their subproofs pass.

Fix any pointwise R-valid reduct Δ of Γ. The first premise gives A:s in Δ. The second gives a′:A in Δ for every a ⇒ a′, because A is normal. In case a = λz:L.c write A = Πz:D.E. Then D and E are normal, L ↠ D and the visible body assignment reduces to E. The actual c′ in the first test may be chosen independently at each crossing. Pass the original body proof at c ⇒ c′ in Δ,z:D. This extension is valid by inversion of the recovered sorting of A. The returned assignment reduces to E by confluence and normality. Thus c′:E there. Any actual argument at a reduct of D in any further R-valid extension of Δ has exactly type D there. Weaken and substitute to verify condition 2 in the second test. This proof does not require the written L to be normal.

At a parallel step of b[a/x] use the first test to obtain b ⇒ u followed by u ≫ n. The third premise passes in Δ,x:A and gives u a type V below B. Apply the second test to this R proof. The assignment W of n is below V[a/x] and hence below B[a/x], as required.

One can instead allow any A when the following is established separately. In each reduced prefix Δ choose a single R-sorted reduct A′ of A. Require the second test there at A′, including exact typings of every a′ at A′ and the second clause for any marked calls. Then pass b ⇒ u in Δ,x:A′. This version explains why one cannot in general use different recovered assignments in different copies. One change to the open declaration must still work at every marked call.

## Fourth test. How to count a cut when its conclusion is a lambda

**Proposed rule, not established.** Give each ordinary proof leaf rank zero. At an introduction put

    rank = max(body rank, 1 + domain sorting rank, 1 + codomain sorting rank).

At other ordinary inferences take the maximum of the premise ranks. At the cut give the b premise its own rank and charge the other two premises **one extra only if b[a/x] is literally a lambda**. Take the maximum of the three numbers. For a cut giving a sorted expression there is never this extra charge.

Here is the reason for the exception. The original proof of a lambda subject, which can be an applied function, might now end in cuts. We need the following inversion for **any** proof of λy:L.c at an assignment T.

* There is a product Πy:L.F reducing to T, with proofs of c:F and of both formation premises at some original product rule.
* The body proof has at most the rank of the whole proof. Both sorting proofs have strictly smaller rank.

An attempted verification goes as follows. Introduction and assignment reduction are immediate. At a cut there are just two possibilities. If b is x then a is the lambda. Inversion on its proof recovers the desired data, since all assignments of x in R reduce from A, using expansion of the cut rule to ordinary R for this lookup fact. If b is a lambda, apply induction to the third premise. One would like to substitute the first two premises into its two formation proofs by new cuts. Neither result is a lambda since each is sorted. Hence both have strictly smaller rank than the original cut. For the body **and the codomain sorting** under y there is a scoping issue, addressed next. The rank calculation on those substitutions therefore remains conditional. The assignments and product reduction are carried by substitution.

### Substitution beneath the recovered binder

The rule written above only acts at the last declaration. To form the new body proof we need the form with a suffix. Consider the natural extension sending Γ,x:A,Θ to Γ,Θ[a/x]. A pointwise reduction of the latter can contract calls across the substitution in the declarations of Θ. The third test required a valid open reduced context **before** supplying a. The given validity of the specialized reduct supplies no such context.

This lifting of contexts is false even syntactically. Let A = ★ → ★, a = λz:★.z and take the single declaration y:x ★ in Θ. Its specialization reduces to y:★. The declaration in the open context is normal. No reduct of it specializes literally to y:★. This is a benign example for R in which opening the declaration in the proposed way fails. It leaves the proposed inversion without the body proof required for passing the next step. There is no rank bound here for arbitrary cuts with a local suffix.

## Fifth test. Expose only the proofs that must actually be inspected

There is a way to keep the original last-variable cut, keeping its **unweighted maximum** even at a lambda conclusion. We impose a condition at just two uses of proofs.

* In an application whose function is a literal lambda, the function proof ends in its introduction followed by zero or more assignment reductions.
* At a cut whose a is a literal lambda, require this of the proof of a as in the third test.

No such requirement is made of a lambda as the argument of an ordinary application, a body of another lambda, or the root conclusion of the entire proof. In particular a cut can return a lambda. Neither constraint looks at lambdas which might appear only after reduction. Use only cuts on a final variable as in the third test, with normal A. Take the maximum of the **three unaltered ranks** at every cut. Keep the ordinary ranks in the fourth test.

**Theorem.** In every table, if historical EP fails there are R-valid pointwise related contexts Γ,Δ, a term T, a sort s and an integer k ≥ 2 as in [the preceding theorem](2026-12-15-bounds-under-substitution.md#eighth-test-an-unconditional-obstruction-with-no-substitution-left). One can require **strict growth in this new rank**, comparing a proof of T:s in Γ to every proof of the last still sorted iterate before the first missed s in Δ. Here both sides use the new proof rules and the two visibility conditions. Every premise in the initial selected proof passes, including premises of cuts. There is also a version with T an application below.

For the proof, ordinary R derivations are available without cuts, and all new proofs imply R by expansion. Minimize (rank,height) among proofs not passing. There is one by C006 if historical EP fails. All proper premise proofs pass, since the conditions restrict uses but are inherited by taking subproofs. The last rule cannot be a cut by the third test. A root contraction of an applied lambda has its original formation premises available by the first visibility condition. Thus in the retained-lambda and contracted-application cases both required sorting proofs still cost strictly less. All uses of a returned typing in the argument are ordinary R inferences. The **answer** in the definition of passing does not have to be exhibited with low rank.

For the descent to an application we must be a little more careful. At a sorted product whose proof ends in a cut, projection to its two fields is not justified by the very inversion that failed above. We handle this issue separately.

In the two-condition version keep T as given by the minimal proof. The proof of T:s is a formation premise, with rank strictly below the minimum for a nonpassing proof. Exactly as before, the proofs at the last still sorted stage fail to pass, giving the strict increase. This statement does not require T to be an application.

For an application T add a third condition on the presentation. Starting at either formation premise of **any lambda introduction**, if the sorted subject is a literal product, require a product formation followed only by assignment reductions. Repeat under both fields of this product. Stop at any other shape. Again all ordinary R proofs qualify, and any subproof inherits the restrictions. Minimize in this class instead. The product descent is now available at every required position. At a product in T one can descend into either formation premise without raising the rank. Choose the field with permanent loss as in [the application descent](2026-12-15-bounds-under-substitution.md#an-application-suffices), extending the target by a sorted reduct of the developed domain when necessary. A variable or sort is excluded by passing at the literal sort, and a lambda cannot be sorted. This gives the application statement in the three-condition class.

No claim about the unrestricted rank in the fourth test enters either theorem. The visibility of the original premises at selected positions is part of the measure on **proofs**, with no change to the set of derivable R judgments.

## Sixth test. The earlier harmless growth disappears

Use the [control](2026-12-15-bounds-under-substitution.md#counting-just-the-formation-premises-of-lambdas)

    P = Πf:((★ → ★) → ★). f (λu:★.u)
    k:(P → P) → ★ .

The term k ((λX:★.λh:X.h) P) of sort ★ has an ordinary proof with rank 1. After the root of the argument contracts, the term k (λh:P.h) needs rank at least 2 without cuts, since the sorting of P under the lambda must itself sort the identity's product. With cuts the new argument proof is just the exact specialization

    X:★ ⊢ λh:X.h : X → X         at P:★ ,

with k weakened in as appropriate. The cut has rank 1 and its lambda result is the argument, not the function. Its actual P is a product and its intermediate type ★ is normal. All three conditions are met. The final application therefore has rank at most 1. A zero-rank proof cannot introduce any lambda, even by substitution of terms without lambdas, as follows by induction. Thus the new minimum is 1. This verifies that the increase required by the fifth test excludes a mechanism which the earlier count did not.

## Seventh test. Simultaneous specialization with dependent declarations

The single declaration need not be normal. For example it suffices that **its first complete development is normal**, as suggested in review. The argument extends to whole telescopes, with a restriction on where that normal form can be reached.

Use a final telescope Z of arbitrary finite length, with entries xᵢ:Aᵢ. For a simultaneous substitution σ take terms aᵢ over Γ alone. The new cut has premises

    Γ,Z₍<ᵢ₎ ⊢R Aᵢ:sᵢ         Γ ⊢R aᵢ:Aᵢσ       for each i
    Γ,Z ⊢R b:B

and conclusion Γ ⊢R bσ:Bσ. In Aᵢσ only the earlier actuals are needed. This is admissible by repeated exact substitution. Require a choice, for each entry, of

    Aᵢ ⇒ Dᵢ       with Dᵢσ normal .

In particular Dᵢ itself is normal. The development comes **before** specialization. Normality of the first development of Aᵢσ alone would allow contracting redexes created by σ and is not the stated condition. Apply the actual-argument visibility requirement of the fifth test to each literal lambda aᵢ. Use the unweighted maximum of all premise ranks.

**Theorem.** Both rank conclusions in the fifth test hold with these cuts.

It suffices to prove passing for a cut when all its premise proofs and their subproofs pass. In a pointwise R-valid reduct Δ of Γ, pass the first proofs in order at Aᵢ ⇒ Dᵢ, with the preceding declarations changed to the preceding D's. This gives the R-valid open telescope Z′ over Δ with declarations xᵢ:Dᵢ. The recovered assignment at any aᵢ ⇒ aᵢ′ reduces from Aᵢσ, hence reduces to Dᵢσ by normality and confluence. Thus all these actuals can be typed in Δ at Dᵢσ exactly. In particular the unchanged actuals specialize the earlier declarations exactly. By R substitution each Dᵢσ itself has sort sᵢ there.

For aᵢ = λz:L.c, write Dᵢσ = Πz:H.K. The visible introduction has L ↠ H and a body assignment reducing to K, by product projection. Pass its body proof at any c ⇒ c′ in Δ,z:H, valid by inversion of the sorting just obtained. Its returned assignment reduces to K by confluence with that normal form. Thus c′:K and we can use the second test at H,K in every valid extension of Δ.

Factor a step of bσ by the first test, now allowing any xᵢ as a marked head with its own aᵢ. Its induction and projection are unchanged since the actuals are over Γ alone. Pass the b premise in Δ,Z′ at the resulting b ⇒ u. Transfer the obtained R proof of u by the second test with all replacements together. In detail, u ≫ n now always yields uσ ↠ n. Every Dᵢ therefore has the unique image Dᵢσ, which is exactly the typing needed for lookup. At a marked call the open assigned product of xᵢ must be Dᵢ itself by inversion and normality. In particular Dᵢ is already syntactically a product. The two fields, which may use earlier x's, have unique images H,K since these are normal. This gives precisely the needed argument assignment H at the changed argument d′ and the required return K[d′/z]. Other cases are as in the second test, including validity of the changed suffix of binders introduced within the proof. This proves passing with an assignment reducing from Bσ. The remaining minimality argument is unchanged, since the proof even with this cut is still finite and all proper premises have at most its rank.

For instance, in ★ take the P of the sixth test, u:P and Z given by X:★, y:X. The specialization of (λh:X.★) y at P,u is an application with a literal lambda. A single simultaneous cut gives it rank 1. Its generic introduction is visible and the actuals are a product and a variable. With ordinary proofs alone the instantiated introduction would cost at least 2. This example uses a dependency between cut entries. The cut eliminates a final telescope, **without** trying to lift the reduced context past a specialized local suffix as in the fourth test.

## Eighth test. Growth created inside a declaration

Even unrestricted final-telescope cuts cannot make this minimum nonincreasing under reduction. Here is a countertest in ★. Use the following declarations and abbreviations.

    m : (★ → ★) → ★
    F = ★ → ★ → ★                 a = λZ:★.λu:★.Z
    P(f) = ΠZ:★.m (f Z)           for f:F
    Q = ΠZ:★.m (λu:★.Z)
    k : (Πh:Q.m (λu:★.★)) → ★

The step of interest is

    k (λh:P(a).h ★)   →   k (λh:Q.h ★) .

Both sides have R sort ★. The context is valid by the displayed products, and the argument on the right has exactly the product requested by k. On the left first derive

    f:F ⊢R λh:P(f).h ★ : Πh:P(f).m (f ★)

with m,k in the prefix. Both formation premises have lambda-free proofs. Apply the cut at a:F. The assignment Πh:P(a).m (a ★) reduces to the domain of k. The proof of a costs 1, has a visible introduction, and F is normal. The left side therefore has a proof of rank 1 even with all three requirements. The right side has an ordinary proof of rank 2.

**Lower bound.** Call a lambda occurrence λh:L.b distinguished if

* L is a normal product ΠZ:C.E with an occurrence of its Z **inside a lambda** in E, and
* h occurs as the function of an application h d somewhere in b, referring to this very binder.

Any proof whose subject contains such an occurrence has rank at least 2. This holds even for arbitrary well-typed simultaneous final-telescope cuts, ignoring all normality and visibility restrictions on cuts.

Induct on proofs. For ordinary rules propagate the observation to the premise containing the occurrence. At the distinguished introduction itself the domain sorting has rank at least 1 because a rank-zero proof always has a lambda-free subject. At a cut, if the occurrence comes from inside an inserted term use that actual's premise. Otherwise its outer lambda was already present in the generic subject, with some annotation L₀ specializing to L. The application of its h must have been present too. No supplied expression can refer to that binder, and substitution cannot change a nonvariable into a variable. In the generic subject the head h must therefore admit a product assignment. To see this, expand cuts into ordinary R proofs, invert up to the occurrence and down to h d, then use lookup inversion. Thus L₀ reduces to a product. Since L₀ specializes to a normal term, it is itself normal and is already a product. The chosen reference to Z below that product cannot have been supplied by substitution either. The full path from the binder to this reference, including the lambda, was present before substitution. The generic occurrence is distinguished, proving the induction step.

On the right in the example h is applied and Q has the required bound Z below λu. This proves the strict increase. The example also works with a fixed prefix throughout. It is the contraction of a Z **inside** P(a) that puts the reference under the lambda. Exact specialization alone did not require the increased rank.

### Arbitrary jumps in a single complete development

The increase is unbounded even with **all three** visibility conditions. A recursive control suggested in review for unrestricted cuts works here by introducing its parameters under product binders in the subject. No lifting of a cut across a reduced local context is required.

Use ★ again and a context consisting just of t:★ → ★. Fix n ≥ 1. Start with p₀(Z) = ★, P₀ = ΠZ:★.★. First use **generic** variables in the following order for i from 1 to n, with Pᵢ₋₁ and pᵢ₋₁ using the previous variables.

    Fᵢ = ΠZ:★.Πh:Pᵢ₋₁.pᵢ₋₁(Z)
    Mᵢ = ΠZ:★.(Πh:Pᵢ₋₁.pᵢ₋₁(Z)) → ★
    mᵢ : Mᵢ
    fᵢ : Fᵢ
    pᵢ(Z) = mᵢ Z (fᵢ Z)
    Pᵢ = ΠZ:★.pᵢ(Z)
    aᵢ = λZ:★.λh:Pᵢ₋₁.h Z

All generic types and the expressions pᵢ(Z) are normal, lambda-free and R-sorted at ★. In particular fᵢ Z has exactly the domain requested by mᵢ Z. In the prefix through mᵢ the actual aᵢ has type Fᵢ with visible introductions and rank 1. Indeed h Z has type pᵢ₋₁(Z), and both introductions use only lambda-free formations. All product proofs at these formations are visible.

Begin with Pₙ:★. For i descending from n to 1 first cut the **last** variable fᵢ at aᵢ, then form the product binding mᵢ with domain Mᵢ. Earlier f's are still free when the cut is made. Hence every cut has normal intermediate type and visible actual. The changing expressions and declarations under the products are part of the subject. Finally apply t to the resulting product. This gives an application with sort ★ and a proof of rank 1. In notation with bars denoting full replacement of the f's by their successive actuals it is

    t (Πm₁:M̄₁. … Πmₙ:M̄ₙ.P̄ₙ) .

Its complete development replaces p̄ᵢ(Z), P̄ᵢ by qᵢ(Z), Qᵢ given by

    q₀(Z) = ★                         Q₀ = P₀
    qᵢ(Z) = mᵢ Z (λh:Qᵢ₋₁.h Z)        Qᵢ = ΠZ:★.qᵢ(Z) .

Indeed the literal redex āᵢ Z develops with the domain of its inner lambda developed too. The same calculation applies in each M̄ᵢ, at a fresh variable Z. The result is normal and R-sorted by the displayed rules with the developed declarations. In detail the inner lambda has product Πh:Qᵢ₋₁.qᵢ₋₁(Z), precisely as requested by the new mᵢ Z. The sorting of each Qᵢ has ordinary proof rank at most i by induction, since its new lambda uses formation premises for Qᵢ₋₁ and qᵢ₋₁(Z) of rank at most i−1. These bounds apply to the developed declarations as well.

For the matching lower bound, a chain of length 1 consists of a lambda applying its bound variable. A chain of length j+1 starts at such a lambda with normal annotation ΠZ:C.E, with a chain of length j starting in E and a reference to this Z **in the body of that inner starting lambda**. A proof with a chain of length j in its subject has rank at least j. For a cut the same reflection as in the lower bound above works recursively. If the outer lambda persists generically, its applied variable forces its first product, and the occurrence of Z keeps the next lambda in the generic syntax. Repeat under that lambda, using inversion in the expanded R proof each time. For the ordinary introduction at the start of the chain descend into its domain sorting and charge one. This proves the bound by induction on proofs, with a single introduction sufficient at length 1.

The developed Qₙ contains a chain of length n. Hence the required rank increases from 1 to n in one complete development. Even the lower bound allowing unrestricted cuts holds, whereas the upper bounds meet all three conditions. Both subjects have their prescribed sort and the second is normal. The construction rules out a bound depending only on the starting rank and number of developments. It even works from a closed application by taking λX:★.X in place of t. Its introduction is visible at rank 1, and the root contraction leaves the same developed product.

## Outcome

The new count eliminates a class of harmless increases due to ordinary substitution. It still sees increases in proofs of sorted applications when reduction creates a dependency under a binder in a domain. In the last control that dependency is essential to the rank, even with unrestricted cuts, but the resulting term and its type are normal. No later loss is possible there. Can an essential dependency of this kind recur in the part of a sorting proof responsible for a **permanent** loss? In particular, a lower bound on the new rank without an obstruction to returning a sorted assignment is insufficient for the [two-branch test](2026-12-14-head-provenance.md) or the original dependent-domain transport problem.

**Historical EP remains open.** This concerns the historical rule throughout, apart from the separate refutation of the printed rule recorded in the problem statement. All new arguments are informal. An independent review checked the factorization and transfer, identified the scoping correction to the failed inversion and suggested the weakened normality premise. The same reviewer checked the simultaneous version and both controls, suggested the iteration for unrestricted cuts and checked the version with binders satisfying all three visibility requirements.
