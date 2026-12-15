# What must happen before the return product?

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7725891903) · [Problem](../research/problem.md)

**Results.** [Six](../research/claims/C103.md) in ★ implies finite escape for the two-branch head test in every specification. More precisely, starting with a hypothetical infinite display tree, we can [construct a failure of Six](#produce-f-from-p-directly) in ★ using just one fixed normal declaration. The construction allows unbounded dependent local contexts. Neither hypothesis has been established. Historical EP is open.

## Plan before investigation

The [fixed lower argument test](2026-12-15-testing-the-first-supply.md#seventh-test-only-one-declaration-need-be-reducible) uses three normal declarations and one that may have no normal form. With four normal declarations it tests [Six](../research/claims/C103.md). Seek to remove this last distinction, or exhibit a reason it is essential. Start with the application in the declaration W from [C096](../research/claims/C096.md). Its first product exposes a loss after passing an argument into a potentially long local telescope. Can a normal representation give that first return, rather than an earlier expression reducing to it? Test immediate delivery against a beta redex constructed under an intervening binder. Check which expansions preserve absence of every reduction-only sorting and the role of the [two-branch test](2026-12-14-head-provenance.md). Compare [C107](../research/claims/C107.md), [C114](../research/claims/C114.md), the [paired binders](2026-12-14-head-test-limit.md) and [delivery to a continuation](2026-12-15-sorting-the-actual-head-run.md#second-test-deliver-a-term-unchanged-to-a-continuation). Require full ordinary hypotheses, retaining arbitrary dependent contexts. Stop or pivot within eight unsuccessful tests.

## First test. Why literal delivery cannot work for arbitrary products

Suppose an application of normal closed terms reaches a product by weak-head beta steps. No redex already present in that product can have its function lambda depend on a binder surrounding the redex **inside that product**.

Indeed the property that at each redex the applied lambda has no dependence on any binder enclosing the redex holds initially. All initial applications outside normal leaves are at the top level. It survives a head step. A redex inside a substituted argument comes with the same independence and is weakened across the new binders. A surviving redex from the body had the independence before substitution, and the replacement terms cannot depend on intervening binders. At a newly created redex within the body the function lambda is an entire replacement for a variable. Outside the body a newly exposed function on the head spine is at top level. This proves the assertion by induction. The observation still holds when using normal telescope expressions applied to normal supplies by first abstracting the normal expressions.

In ★ the closed product ΠX:★.(λz:X.★) ((λt:★.t) X) would be a bad example for this test because its argument need not have type X. Instead use the R-sorted

    ΠX:★.Πx:X.(λz:X.★) x .

The operator of the redex depends on X. It cannot be the literal product delivered in this way. This does not exclude delivery of a reduct, but a reduct of the **field** may lose the assigned sort one needs in the calculation. Or it may be enough to produce a different term whose R typings would imply the missing ones.

## Second test. Keep the source assignment at a change of type

Work in ★ with the [Six hypothesis](../research/claims/C103.md), equivalent to the existence of an R-sorted reduct for each closed instance of a normally R-sorted normal expression in a normal telescope with a [C089 supply](../research/claims/C089.md#tests). This hypothesis will be discharged in the implication proved below. The notation N means proofs by the common rules, with normal subjects, assignments and declarations throughout. Whenever using an N term t:A as data we require **also an N proof of A:★**, including at intermediate results of the constructions. We will not infer that extra sorting from normality of a derivation.

Use the [representation conventions](2026-12-15-normal-inputs-for-head-observations.md#fifth-test-move-the-change-of-type-to-the-function-alone). Z is an older normal telescope with closed normal actuals q under the C089 hypotheses. Δ is a normal local suffix. Take N sortings for the declarations. In Z,Δ let D and T have N sort ★ with D(q) ≡ T(q), substituting only the older variables. Put

    C = ΠZ.ΠΔ.(D → D)
    F = λZ.λΔ.I(D)                  I(D) = λv:D.v
    r = λf:C.f q .

Use disjoint names for copies of telescopes. In the empty scope C:★ and F:C by N. In f:C give f q the assignment (ΠΔ.(D → D))(q) by joining domains and leaving the codomains unchanged. This last expression has an R-sorted reduct by Six. Reduce the assignment to that reduct to introduce r. This gives r a closed R assignment convertible to C → (ΠΔ.(D → T))(q). All three terms C,F,r are normal.

In the generic context insert a parameter c:C → ΠΔ.(D → T) after Z, before Δ. Supply it by r. Now

    J = c F Δ     has type D → T by N .

The trailing Δ denotes the actual variables. Thus J m changes an N assignment D to T without changing the use of m as a whole argument. When more older declarations are later inserted, this operator still takes just the old parameters in its own copy.

After the older supply and **any raw map** a of Δ the following hold for j = r F a, writing L = D(q,a). The notation means application of r to F and then to a in order.

1. For every raw payload m, j m reaches m by head steps before computing in m.
2. Every reduct of j m is a reduct m′ of m or an application j′ m′ with j ↠ j′ and m ↠ m′. Every lambda reduct of j is I(L′) for some L ↠ L′.
3. At every R typing of any reduct j′ of j its assignment reduces **from L → L**. Consequently if j′ m′ has an R typing, every assignment of this application reduces from L.

There are no typing requirements on the local map or the payload for these assertions. Use the actual scope after substitution when reading L. The statements continue to hold after arbitrary further maps.

**Proof.** The head computation discards r, supplies q and then a under F, and finally discards I(L). Before the r contraction the head is r applied to F, with the local list trailing. Neither closed term can reduce internally. Every R assignment of r reduces from C → (ΠΔ.(D → D))(q), by inversion at r and then the [variable spine](../research/claims/C088.md#1-a-normal-call) at f. This uses the open f at its written C, before substitution. Invert the applications of r in order. The assignment returned for r F reduces from the indicated instantiated product over Δ. Substituting the current actuals, which may be reducts of a, gives the bound L → L.

After discarding r the head starts as F with the complete list q,a. At any stage some leading binders have been consumed. The remaining head is a reduct of the remaining lambda block with the consumed inputs supplied. The unconsumed inputs are reducts of the corresponding original inputs. This invariant follows directly by induction, using compatibility of substitution when a head contraction consumes one more. The remaining block always ends in a literal identity. Its annotation is a reduct of D with the consumed inputs supplied, the remaining variables still free. Invert any R typing through the remaining lambdas. Each product assigned by introduction can only be reduced. The last identity body is the newest variable and its assignment reduces from its annotation. Applying the trailing arguments therefore gives an assignment below L → L. Formally the entire assigned type of the remaining block reduces from its displayed product over the remaining binders with that identity arrow at the end. This follows backwards by inversion and componentwise product reduction, so the original displayed telescope need not have an R sorting in the target. The lambda head of j alone appears only after all arguments are consumed. These observations prove all three assertions, including the empty-list cases.

## Third test. What if one identity is passed along?

Here and below specialize to ★. Suppose we have an ordinary input with [the two-branch property P](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation). Thus each first product has literal codomain

    Πk:Z.k (λh:X.h a)       or       Πk:Z.k (λh:X.(I(Y) h) a) ,

with P at X, and also at Y when present. All finite paths are required. Erase sorts to ★ and close the input by ordinary substitution, using the inhabitant at ΠA:★.A of the [closed calculation](2026-12-15-sorting-the-actual-head-run.md#seventh-test-a-closed-loss-at-one-actual-identity). This preserves P. Contract all literal I(Y) d in the input, including any newly appearing ones. Each step strictly decreases size and preserves ordinary typing and P. Call the resulting finite closed syntax W. We retain Six as a hypothesis and aim for a contradiction.

Use original occurrence labels at every inspected node, allowing arbitrary copying and unboundedly many different environments. As in [the disjointness calculation](2026-12-15-sorting-the-actual-head-run.md#first-test-two-incompatible-uses), at a wrapped display the receiver label originally has form

    λh:X.(u h) a

with u bound by an earlier lambda. The identity supplied there originated at a literal identity, by freshness. A variable can pass on an entire argument, including an identity, a receiver or a whole codomain. The written type T of u exposes two products

    T ⇝ Πz:D.B        B ⇝ Πy:E.R        X ≡ D

with weakening understood. The second exposure uses application at the fresh h. The binder of u itself cannot be observed as a receiver because no instance of T has P. It cannot be an identity either. These are statements about occurrences in W, even if other copies of these lambdas have different uses.

The [function-only translation](2026-12-15-normal-inputs-for-head-observations.md#fifth-test-move-the-change-of-type-to-the-function-alone) changes an application f d to (J f′) d′. For a direct call this is useful. Keeping the source assignment at h bounds the result by the actual return from the translated X. For a wrapped call changing the assignment of u may instead expose the return in T, which need not give a reduct of Y. Changing the assignment of **h as argument** also has a difficulty. Elsewhere this same receiver label may be applied as an ordinary lambda, and h may itself receive an identity. Passing J h would then put an extra computation around an identity at a different wrapped display. At an intermediate reduction its assignment need not reduce from that identity's arrow.

We will give u a separate variable v for each such receiver occurrence, each with its own written domain, and supply **u itself** to all these variables before running the body of the lambda binding u. This will leave every argument position unaltered. There are two issues.

* A use of u and a use of v can occur in convertible types. Merely giving these variables convertible declarations does not make the types convertible. We must compare **after actually substituting u for v**, even to arrange operations inside the body.
* The expression X may mention u and arbitrary younger names. The declaration for v must already be available without them.

## Fourth test. Supply copies before comparing

We spell out the general construction for the first issue. It also fixes the order of the inductions. Work with a normal N telescope of generic variables with an ordinary interpretation θ into a possibly open ordinary telescope Γ. This means ordinary typed images, in order. We require each variable of Γ to have an N representative at a type interpreting to its declaration up to conversion, with the variable itself as interpretation. In use these are actual variables. Extend by local N declarations with corresponding ordinary variables at convertible declarations as often as desired.

At the base the generic variables are Z,Δ of the second test, interpreted by q and the local names. At a later stage they can include copies of local variables and extra parameters with specified interpretations. Allow insertion before the current local suffix. Existing proofs and expressions then weaken, and their interpretations are unchanged. A new operation in the current scope can extend this prefix.

The operation needed is the following. Given N types D,T whose interpretations are convertible, construct a neutral normal J with an N proof of J:D → T. After interpretation J is a program as in items 1–3 of the second test with L = Dθ, under arbitrary further substitutions. Call this a mark. At the base we have it by that test.

### What marks give

First, in any such scope with marks we can represent any ordinary Γ ⊢ t:A by normal generic syntax with an N assignment, with interpretations convertible to t,A respectively. At a sorting judgment we can require the exact assignment ★. Include normal sortings of the generic assignments.

For clarity use the [enriched induction of C088](../research/claims/C088.md#3-normal-representatives-of-ordinary-judgments), with this different operation of changing an assignment. Represent a variable by its given name, and ★ by itself. Represent both fields of a product at ★, extending under the first. At introduction represent the annotation at ★ and use the body representative at its obtained assignment. At application represent the product fields at ★, the second under the first, and change both the function and argument by marks to the resulting product and its exact domain. Both become neutral, giving normal subject and return by exact substitution. At ordinary conversion keep the existing assignment, which still compares. To require a literal sort change to ★ by a mark if necessary. Each change compares by the ordinary interpretation, and each mark disappears by head steps on its payload. This induction only gives conversion for the subject, which is sufficient for auxiliary types.

Second, given N proofs of f:S, S:★, d:U, U:★ and an **ordinarily sorted** product Πx:Uθ.B with Sθ ≡ Πx:Uθ.B, we can build a normal application

    (J f) d

with an N assignment interpreting to B[dθ/x]. Indeed represent B:★ under the additional x:U, getting B₀:★. Use the product Πx:U.B₀[p U x/x] as target of the mark, where p:H, H = ΠA:★.A → A, is the first parameter of Z interpreted by the closed polymorphic identity. The neutral wrapper makes even the actual return normal. This operation does not insert a mark on d. The interpreted head reaches fθ applied to dθ without any steps in either one. The chosen ordinary B has its sorting by ordinary generation and context change. We can iterate this operation at an arbitrary ordinary application spine of interpreted N terms.

### Insert one block

Fix an existing scope with these operations, at any local suffix. Add a block of fresh variables w₁,…,wₘ with N declarations Aᵢ. For each one give N proofs dᵢ:Uᵢ and Uᵢ:★ *before its own declaration*, such that after the previous images Uᵢ and Aᵢ interpret to convertible types. Interpret wᵢ by the interpretation of dᵢ, recursively, leaving the ordinary context Γ unchanged. In particular dᵢ may be the name being copied. The Aᵢ need not agree generically with Uᵢ.

We have marks inside this new scope, even under an arbitrary subsequent ordinary local suffix Λ. For D,T there as above, insert at the end of the block

    w : ΠΛ.(D → T)              d = λΛ.I(D)
                                 U = ΠΛ.(D → D) .

Interpret w by the indicated d with the preceding images. This is legal by the comparison under the interpreted Λ. Use w Λ as J in the local suffix. This is a neutral normal N term. After interpretation, also after arbitrary raw substitutions, this mark is the applied lambda block from the second test, with only the local part of the list. The same proof gives all three assertions. Previously inserted w's can occur freely in D,T and in Λ. No substitution identifying two variables **inside an N judgment** has been used.

### Discharge a finite block at the head

If b:V and V:★ are given by N at the end of such a block, there is a normal expression with an N assignment **outside** the block whose interpretation reaches the exact interpreted b by head steps and whose assignment interprets to the interpreted V up to conversion. This also works at an arbitrary old local suffix. Allow the outside operations to add parameters to older blocks. We use this result when the computation will be run at the head.

Write θ for the outside interpretation and δ for the successive interpreted d's. Build outside programs eᵢ delivering δᵢ at Aᵢ(θ,δ), in the sense that

    K(A,d) = ΠP:(A → ★).(Πx:A.P x) → P d
    eᵢ has an N assignment interpreting to a type convertible to K(Aᵢ(θ,δ),δᵢ)
    eᵢθ P k ⇝ k δᵢ .

The head equation stops at the displayed application, with no evaluation of the actual δᵢ. Here are the details adapting the [ordinary delivery argument](2026-12-15-sorting-the-actual-head-run.md#composition-in-a-dependent-telescope).

Given an outside N term f whose assignment interprets to an ordinarily sorted Πx:A.B up to conversion, and a delivery e for d at A, represent the ordinary λx:A.B in the outside scope. Call the result M. Build e M f by the function-only application operation twice. Its assignment interprets to Mθ d ≡ B[d/x]. Its interpretation reaches fθ d at the head. The extra marks on functions are consumed before the indicated uses. In particular f is passed to e M **as it stands**.

To construct eᵢ use the outside N term

    λw₁:A₁.…λwᵢ₋₁:Aᵢ₋₁. λP:(Uᵢ → ★).λk:(Πx:Uᵢ.P x). k dᵢ .

Its N assignment ends in K(Uᵢ,dᵢ). The use of the exact Uᵢ makes this a common-rule proof, including the sorting of P dᵢ. Successively use the deliveries already built for w₁,…,wᵢ₋₁ as just described. The resulting term delivers δᵢ at the required type. For the head equation unwind in reverse order, reaching the written abstraction applied to exactly the previous interpreted images, then contract its binders. Only the comparison **after these images** is needed for the type of the new delivery. For b start with λw₁.…λwₘ.b and perform the same sequence for the whole block. This proves the assertion for b, with all head equations valid also after further raw substitutions.

This construction uses marks of the outside scope exclusively in discharging the block. In particular the list being discharged cannot grow during the discharge. While working inside, one new request adds just one member with its specified N term, and does not need to discharge anything to provide that mark. Nested uses are finite by the syntax recursion below. There is no bound on the length of Λ and no need for a dependent application to respect an equation between *free* aliases.

### Why require the extra sorting?

Here is a check from review. In ★ set H₀ = ★ → ★ and i₀ = I(★). Take

    g : Πx:H₀.x ★
    k : Πx:H₀.(x ★) → ★
    j : Πx:H₀.k x (g x) .

The declarations have normal common-rule sortings. There is a common-rule proof of j i₀ : k i₀ (g i₀) with normal subjects and assignments throughout. But sorting that assignment by the common rules forces g i₀ to have assignment i₀ ★, which is a redex. Thus the extra N sorting requirement above matters. Copies are variables at declarations with their N sortings, and the new U at a mark has its N sorting directly by formation. The return in the function-only operation has its N sorting by substitution of the neutral p U d. In the delivery abstraction the sorting of Uᵢ is used both for the domains and to give P dᵢ its N sorting.

## Fifth test. Build each copied domain before its binder

Translate W with N proofs of the representative and sorting of its assignment. Interpretations of the subject and of the assignment must convert to the old subject and ordinary assignment. Keep the literal assignment ★ when requested, using one final mark on the subject if needed. Use this option at product fields, lambda annotations and the root. Use the original ordinary scopes, with generic variables as in the fourth test. Choose the special labels of the third test from the original tree once and for all. Decidability of the label sets is unnecessary.

At the base use the auxiliary representation on the ordinary closed inhabitant at ΠA:★.A and change by a mark to this **exact normal product**, even if the assignment was already this product. Denote the resulting neutral by j₀. We can give any N type V the normal neutral inhabitant j₀ V of exact type V. By normal neutral substitution, an arbitrary suffix of N declarations can be filled in order with these terms, retaining N derivations. Their interpretations need not be normal.

Use variables, ★ and products with their original constructors. Use the function-only operation at applications, always translating the argument in ordinary mode. At a lambda translate the annotation and translate the body in ordinary mode, introducing at the resulting product. In particular identities remain literal identities, with translated annotations. The changes to these instructions are as follows.

### At λu:T.b supplying a wrapped display

For each wrapped receiver label l in the scope using this u as in the third test, prepare a separate type **before binding u**. Call its original annotation Xₗ. Temporarily extend at generic declarations for u and every younger variable in scope at Xₗ, in order. Use auxiliary representatives of the original declarations at ★. In this calculation these names are ordinary variables and have **no copies**. Keep all the facilities and copies of earlier binders.

Translate Xₗ at ★ recursively in this scope. Fill the temporary suffix with the neutral inhabitants just described. The result Dₗ has an N sorting in the earlier scope. Its interpretation converts to the D of the third test, since Xₗ ≡ D and D involves none of the temporary variables. This reasoning uses ordinary substitution for the temporary names. The same substitution on interpreted syntax is obtained by interpreting the generic substitution, since all parameters introduced in the older prefix have images independent of this temporary suffix. A new mark for a term in that suffix takes the local names as explicit arguments.

Prepare the type

    Tₗ = Πh:Dₗ.Πy:Eₗ.Rₗ

by representing the two remaining ordinary fields after the exposures in the third test, using auxiliary representatives at ★ under the preceding generic binders. The interpretation is convertible to T by context change. These choices do not require any relation between the observed trees of two convertible annotations.

Now bind u at its translated annotation. Start a block of the fourth test, with one vₗ:Tₗ for each prepared type and with dₗ = u for each. In translating b make these copies available. Discharge the resulting block, including added marks, by the fourth test **inside the body of λu**, then introduce the lambda. Its interpreted body reaches the translated b with the prescribed images by head steps. Thus it converts to b. No assertion about the body without this supply is needed. If this lambda is consumed the operations to discharge the block run before any computation in b. Its label cannot be an observed receiver or identity by the third test.

### At the receiver itself

At a direct receiver use the ordinary function-only operation. Its interpreted body is

    (J h) a′

where the source of J is the actual translated annotation of h. Here and below the programs and their inputs can have all the surrounding images supplied. At a wrapped label l with a copy available, bind h **at Dₗ**. This is legitimate since its interpretation converts to the original Xₗ. In its body use

    (J (λy:Eₗ[h]. vₗ h y)) a′ .

The notation Eₗ[h] uses h in place of the first product variable. The lambda within parentheses has its exact N typing at the second product by variable applications. Substitution of variables preserves the N sortings. Its application to a′ uses the fourth test's function-only operation, with J chosen there. After interpretation vₗ is literally u. The interpreted body reaches u h a′ by head steps involving only the mark and this extra lambda. Its ordinary assignment compares by application generation and substitution. There is **no operation on h as argument**, or on the final a′ as argument. In particular, if this same receiver is called during evaluation, both arguments passed on that path are the intended ones.

In temporary calculations a wrapped label may involve a variable with no copy available. In that case use the usual translation of the whole lambda with ordinary applications. We justify below that this case is never needed as a wrapped observation.

Every recursive call for the main translation is on a strict subterm of the current syntax, including the separate calls on Xₗ inside the construction for λu. Even when Xₗ contains occurrences using u, the temporary calculation uses no copies for u, and the call does not refer back to its own construction. At any older binder all its required labels have already been prepared by the time we process its body. The auxiliary representative induction is independent of these special rules. Thus this is a finite construction, potentially with many copies of an original subterm. It yields

    Z ⊢ W′ : ★    by N,       W′(q) ≡ W .

Here q is a closed normal supply as in the second test. All blocks other than Z have been discharged.

## Sixth test. Follow the actual observations

We do not require W′(q) itself to have P. We obtain a class of translated nodes, including W′(q), closed under the following observations.

1. Each node reaches a product by head steps. Its codomain, up to outer marks on the whole field, is a product with body an application, again up to marks on that body. The argument of that application is a receiving lambda. The operator of the application is k, the newest product variable, possibly with a mark.
2. At the receiving lambda the body is either (J h) a′ as above, or

       (J (λy:E. I(Y′) h y)) a′ .

   The annotation X′ of the receiving lambda is another node, as is Y′ in the second case. The mark in the first case has source X′. The mark in the second case need only satisfy items 1 and 2 of the second test. No relation between X′ and Y′ is required here.

These observations include arbitrary further raw substitutions, with fresh bound names. In particular, no sorting properties of the substituted expressions are needed in the next test.

### Keeping track of the two computations

Use occurrences with environments as in [the head simulation](2026-12-15-sorting-the-actual-head-run.md#sixth-test-do-the-selected-observations-survive). On the original side evaluate by pushing an argument occurrence with its environment, entering a lambda body with that argument for the new name, and following variables through their images. Retained binders give fresh free names on descent. This implements head evaluation by substitution composition. On the new side use the chosen translation at each occurrence, interpreted as in the fourth test, with the corresponding environment of new values. At an ordinary variable image use its associated new value. Block variables already have the specified interpretations. Free names introduced in the temporary calculations may have arbitrary new values as explained below.

At an application every extra mark on the function disappears by head steps. At a consumed lambda the block, if present, is discharged by the proved head equations. At an applied receiver the body is processed just as for the original spine. In the wrapped rule remove the mark and contract the extra lambda, leaving the unchanged operand h with its actual image and the translated argument a′. Thus each operand on the original stack comes with the corresponding translated operand, including along variable aliases. In particular an original variable passing on an identity argument passes on a **literal** translated identity. No reduction is needed on the operand itself. These comparisons apply to every finite initial part of a run finishing at a product, by induction on the machine instructions. A stop at a free variable as head cannot occur in such a run.

At the product, a mark added by sorting mode in its codomain can remain outside the whole codomain. A whole variable giving the displayed inner product or lambda is traced through the unevaluated argument images. It was an ordinary argument, hence has no extra outer mark from sorting mode. At a literal inner product the application of its bound k is old by freshness, so it has exactly the stated form, with a possible outer sorting mark and a mark on k. The same freshness argument gives the indicated receiver and identity labels. The identity's body remains the bound variable. The children at direct and identity annotations are the recursively translated annotations with the associated environments. These facts also hold if an original term with free names has the indicated actual run as a substitution instance, provided the open run itself passes the display tests. Every reached constructor and the head path are then retained under substitution. In particular the same labels of W are inspected.

### Reopening the younger variables

At a wrapped receiver the new X′ instead uses the calculation of Dₗ. Consider its original Xₗ with the images of names **before u** from this occurrence, leaving u and all younger names at Xₗ as distinct fresh variables. Denote this open term by X*. It is ordinarily sorted. Indeed the older images are the images when the enclosing lambda binding u was entered, with possible weakening. Written annotations under an unconsumed binder have not been reduced. The preceding images are typed at their specialized declarations by ordinary generation, application inversion and subject reduction, as in [the occurrence argument](2026-12-15-sorting-the-actual-head-run.md#third-test-what-can-be-used-as-a-supplied-value). Extend by the original younger declarations at those images. Retained product variables may be renamed freshly. No earlier image depends on the newly opened names.

The observed child is an instance of X*, and X* is convertible to the specialized D avoiding all the opened names. The [erasure lemma](2026-12-15-use-both-annotations.md#fifth-test-variables-that-can-be-erased) gives P at X* itself. More precisely its entire computation to each tested product, the displayed constructors and both choices in any wrapped display give those in the instance by substitution. Therefore we can continue the original run for this child at X* and the new run at the temporary translation with those names given their neutral inhabitants. These names are rigid on the original side. They cannot supply a whole required product, receiver or identity, or become the head of a computation reaching a product. The actual choice on the translated side is immaterial at these positions. All previous environment images are kept in the translation prepared at the binder of u. A variable alias for a still earlier binder at that time gives exactly its older variable after interpretation.

To make explicit the induction when this happens more than once, keep an ordinarily typed original open computation with P and a substitution taking its tested paths to paths of the original tree of W, preserving labels. Start with equality. Ordinary descent into either annotation keeps this relation by substitution. Reopening uses the preceding argument in the current open computation, composing the new instance substitution with the old one. The actual computations in the opened syntax again have ordinary typings by generation and subject reduction. New temporary names and previously opened names still in use are free variables, with their corresponding new images. In any temporary calculation the only earlier lambda variables without copies at a relevant wrapped label are precisely such rigid names. They cannot be used as the observed identity. A lambda variable actually supplied an identity at a wrapped observation has its prepared copy, since the instance has that same observation in W. This proves the assertion left over in the fifth test.

Equivalently, start a new pair of runs at each child just specified. The argument proves the two observations at the root and at every pair reached after finitely many choices. It uses P at **both** children, including for the erasure argument. After obtaining this family we may close the new nodes under arbitrary raw substitutions, by stability of head paths and of the three mark properties. No assertion about ordinary typing after those additional substitutions is used.

## Seventh test. All returns lack R typings

Let t be any of the translated nodes. For every raw substitution σ, product tσ ↠ Πr:A.B, raw argument d and reduct B[d/r] ↠ C, the term C has **no R assignment in any context**. A product reduct itself therefore has no R typing either, by formation inversion and using the variable as argument after weakening.

For a precise decreasing measure use the syntax-directed version of R dropping all context-validity premises, taking any declared variable at lookup, using the product, application and abstraction rules with their usual typing premises and using assignment reduction. There is no explicit weakening rule. All actual R proofs give proofs here. Renaming by a map preserving declarations is height preserving by induction, extending the map under binders. Thus weakening is admissible and the original start and weakening rules cause no problem. At a lambda the proof still includes the body typing **and** the sorting of its introduction product. Measure by proof height in this larger system. All the assignment inversions in the second test work in this system, since they used only syntax and the direction of assignment reduction.

Suppose a counterexample of least height exists in the larger system. By [head factorization](../formal/FrontierResearch/TwinStream.lean) and stability of the sixth test under substitution, C reduces from the corresponding instance of the first codomain of t. Peel away the outer marks. A surviving application of a mark to a reduct of the payload has a smaller typing premise for that payload, and when the mark has disappeared only a reduct of the payload remains. Invert formation of the inner product and peel any further marks. The application to the receiving lambda persists, since its operator reduces only to a marked k or to k. Thus the proof contains a typing of a reduct of that receiving lambda.

Use the following consequence of abstraction inversion. At any such lambda typed in the proof, with actual annotation L, we have a body assignment G under the new variable at L. The sorting proof for the introduction product contains a proof for G in that same scope, of strictly smaller height than the lambda typing. Use the introduction product before any reductions of the assigned product. We will obtain a counterexample with just such a G.

* At a direct receiver with original translated annotation X′, the actual annotation reduces from the current instance of X′. The body still applies either h or a reduct of the mark applied to h to some argument. In either case every assignment of the operator reduces from that instance of X′, by lookup or the source bound on the mark. Invert the final application. Its assigned product is a product reduct of the instance of X′, and G reduces from its codomain at the actual argument. This contradicts least height at the child X′.
* At a wrapped receiver first suppose the extra lambda on y survives. It is present with a typing, either as the operand of a remaining mark or as the function at the final application. Use abstraction inversion **at this lambda**. Its body is h y or (I(L) h) y with L a reduct of the appropriate instance of Y′. Indeed reductions can act inside the annotations and contract the inner identity, but no other head step can occur in this body. If the extra lambda has been consumed, the outer receiving lambda has body of the same two forms with an actual argument in place of y, possibly further reduced. Use abstraction inversion there. In both cases h has its actual declaration, weakened if necessary. A typing of I(L) h can only have an assignment below L, by lookup at the identity's own variable, abstraction inversion, application and assignment reduction. The variable h alone can only have an assignment below the instance of X′. Thus for either body the final application puts the new G below a codomain instance at the child Y′ or X′, respectively, again a smaller counterexample.

These cases include reductions under the marks before their head steps and reductions under the extra lambda before its application. Weakening or substituting in a child is allowed in the challenge, including when the child occurs under several more binders than the previous node. This completes the descent.

### Consequence for normal judgments

Let W′(q) ⇝ Πr:A.B be the root observation. It has ordinary sort ★ in the empty scope by ordinary substitution and subject reduction. Give the closed A:★ a normal representative A₀:★ in a normal telescope Z₀ with closed normal actuals q₀, such that A₀(q₀) ≡ A. Use the auxiliary representation or the [unconditional representation](2026-12-15-normal-inputs-for-head-observations.md#third-test-an-unconditional-representation). In the normal R-valid telescope

    g : ΠZ.W′        s : ΠZ₀.A₀

the normal term

    m = g q (s q₀)

has ordinary assignment B[s q₀/r], ordinarily sorted. Every R assignment of m reduces from **this very return**, by lookup, application inversion through q, and head factorization at the next product. The seventh test excludes any R sorting of any such assignment. Indeed in this example one can assign m the unsimplified return in R by reducing the assignment of g q to its first product and joining the argument domain with the assignment of s q₀. Thus it is precisely the further requirement of a sorted assignment that fails.

This contradicts condition 5 of [C103](../research/claims/C103.md#the-equivalences). It proves

    Six in ★   ⇒   a finite escape at every ordinarily sorted ready input
                    in every pure type system .

It gives no bound on the depth of an escape, or on the context lengths in the input or in the translated calls. The two declarations in the last telescope are closed and normal, and can contain arbitrarily long telescopes inside them.

## Eighth test. One fixed declaration and no assumption of Six

There is a direct construction of the failed normal judgment on the hypothesis P alone. First we give the exact scope of the fixed test. Use any table with e:e and (s,e,e),(e,s,e) for all s, as in C103. Write

    H = ΠX:e.X → X        i = λX:e.λx:X.x
    G = H → e             C = ΠF:G.F i .

The following statements are equivalent.

1. Six in this table.
2. For every closed normal f with closed R type G, if f i reaches Πr:e.B by weak-head evaluation, then B[e/r] has a reduct with some R sort in the empty context.
3. For these same f and exposures, λd:e.g f e has some R assignment under the sole normal declaration g:C.

For 1 ⇒ 2, we have g f : f i and f i : e in R. Hence g f e has the literal assignment B[e/r] by reducing the assigned product. This assignment has an ordinary sort, by ordinary subject reduction and formation inversion followed by substitution. By condition 5 of C103 this normal term in its normal telescope has an R-sorted R assignment. Every such assignment reduces from B[e/r] by head factorization and variable inversion, including when weakening the judgment into a larger context. Strengthening on the closed subject drops g from that sorting. For 2 ⇒ 3 take the sorted reduct as the body assignment and use the mixed product rule. Conversely inversion at the lambda in 3 forces an R-sorted assignment of its body, giving 2 after strengthening.

For 2 ⇒ 1 take any [closed specialization challenge](../research/claims/C103.md#the-equivalences) Z ⊢R E:e at closed normal actuals q. Use

    L = ΠZ.e         b = λZ.Πr:e.E          f = λp:H.p L b q .

The binder r is fresh. All three expressions are normal. L:e and b:L in R by formation and introduction. The variable call p L b has assignment L, and joining the successive domains with the assignments of the actuals gives e after q. Thus f:G in R. Now f i reaches Πr:e.E(q) at the head, with no step in E(q). This gives the required sorted reduct. The implication still works if 2 and 3 are restricted to this displayed shape of f with **r unused**. Neither the length of Z nor the arities of its members were bounded. This equivalence concerns Six. The [general transport problem](../research/claims/C089.md) also permits a local suffix with nonnormal declarations.

### Produce f from P directly

Return to ★. In the construction above, use one more block, initially empty, **outside** the translation of the entire W, including the preparation of j₀. Place it after p:H with interpretation i. All marks in the translation and its auxiliary calculations are now made by the block clause, even at the outermost scope. Thus none of them require Six. Only the final discharge to the outside remains.

For this discharge we need the function-only operation and auxiliary representation in the outside scope. The head equations alone suffice there. Use the [unconditional operator](2026-12-15-normal-inputs-for-head-observations.md#fourth-test-a-function-that-computes-to-an-identity) of that proof, with all its closed normal projections and transported telescopes. It has an N typing D → T as required and reaches the payload unchanged at the head after interpretation. Its source bound from the second test here is **not** needed or asserted. Indeed the outer discharge runs entirely at the head, ending at precisely the translation with the block variables replaced by their prescribed images. None of the outside operations are inserted in these images. The extra parameters of Z for this discharge were inserted only after the block and its terms were fixed. Equivalently use the fourth test's delivery formulas with these weaker marks on their outside applications. All functions, predicates and operands in those formulas have their N assignments and N sortings as before. If the final N assignment only interprets to a type convertible to ★, use the same outside operation once more to obtain the exact ★. This too disappears before any step in the delivered expression. Thus we have an unconditional normal W′:★, with normal closed q, such that W′(q) reaches the very first product required by the sixth and seventh tests. The seventh test only uses that product and the subsequent nodes.

We can require its first domain to be literally ★. Starting from a closed W with P, write W ⇝ Πz:A.B₀ and let a be any closed ordinary inhabitant of A, using the same inhabitant of ΠX:★.X. Instead start the construction at

    Πr:★.Πk:((Πh:W.B₀[a/z]) → ★). k (λh:W.h a) .

This is ordinarily sorted and has P at a direct root. The initial shortening of literal identity redexes preserves the outer domain and the direct call. The domain ★ needs no mark and is retained by the interpretation. In the closed result of the outer discharge let L = ΠZ.★ and set

    f = λp:H.p L (λZ.W′) q .

This f has closed R type G by the same calculation as above. Now f i reaches the required first product with domain ★. The actual first codomain has **no R-typable reduct after any substitution and any choice of argument in any context** by the seventh test. In particular 2 and 3 fail, using exactly the one fixed declaration g:C. This is a transformation conditional on the original P input and its observed labels. It does not give a particular f or a decision procedure for the observations. This last construction does not require the final unused-variable restriction of the implication 2 ⇒ 1. The marks in the computed codomain may take r as a parameter.

## Limits and next question

**Historical EP, Six and the existence of an ordinary input with P all remain open.** The new implication is stronger than the implication from P to failure at some reduct of a closed normal call. Here the loss is already forced at the **first** product, even if we allow arbitrary further reductions of its instantiated codomain. The [paired-binder countertest](2026-12-14-head-test-limit.md) prevents treating P as an inspection that must succeed somewhere in each failed judgment. Nor have we extracted P from any other test of historical failure. The [printed rule](../research/claims/C001.md) remains refuted.

In [C107](../research/claims/C107.md) allowing arbitrary predicates gives EP while normal predicates give Six. The eighth test uses no premise about a second computation at a delayed operator. Allowing arbitrary closed R-typed f:G there, with just the same first-product requirement, likewise tests the corresponding EP in ★ or Ω⁺. In one direction use ordinary subject reduction and EP at the sort of B[e/r]. In the other, on failure [C096](../research/claims/C096.md) gives an R-sorted X, a closed actual q with an R assignment below X, and h:X ⊢R M:e with M[q/h] lost. Use the constant function

    λp:H.(λh:X.e → M) q .

It has R type G and applying it to i gives the required first product. One can likewise keep the same sole declaration g:C for that comparison. This last observation does not make f normal.

The proof for P preserves a missing sorting by following either the variable used directly or the actual identity passed to a copy. In a general failed supply the next function can instead be a lambda whose body has a dependent return. The two uses of the same binder need not agree before supply. Can the copy construction keep enough of that body to reflect a recovered assignment through the **actual** argument, or can such a mismatch sustain a failure? This remains the transport obligation even if the two-branch test is eliminated.

Informal proofs only. Independent review covered tests 1–4, 5–6 and 7–8. The extra sorting requirement and control for N and the final conversion to a literal generic ★ are explicit following review. No new kernel proof or negative instance is claimed.
