# When the next domain uses the argument

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7751997854) · [Historical question](../research/problem.md)

## Plan

Try the [two reductions around an R reply](2026-12-15-testing-the-next-domain.md#eighth-test-remove-all-graph-conditions) when a later domain is a previous argument. Start with a function on Z:e followed by z:Z. Check the application rule before and after assignment reduction. Test against [the earlier negative example with a lower input](2026-12-15-testing-the-first-supply.md#fifth-test-can-we-also-identify-upper-with-handling-at-g). Separate a type argument that receives a generic reduction from a change confined to the specialized supply. Include [C089](../research/claims/C089.md) with unbounded local suffix, [C092](../research/claims/C092.md), the additional lambda, paired binders and the two-branch test. Pivot by eight unsuccessful attempts.

## First test. A return to the fixed argument of the earlier control

Use any pure type system with e:e and (e,e,e). Use H(a,A) in an R-valid context to mean that every reduct of a can be further reduced to a term with an R assignment below A. Write D for ordinary typing. Keep a fixed R-valid Γ and put

    Y = ΠZ:e.Z → e
    Γ ⊢D d:Y        H(d,Y)
    y:Y             (generic declaration).

Thus we are interested in supplying a **function** as an argument, including to a term with mere H. Its two inputs have nonproduct domains before specialization. This makes d good as an operator accepting handling inputs by [the open-domain result](2026-12-15-testing-the-first-supply.md#fourth-test-all-open-domains-with-no-product-reduct). It does not settle the present question.

In a generic R typing of the full call y U a there are proofs

    U : e       a : V       U ↠ V .

Indeed the first assignment at y is normal. After the first application the domain can reduce independently of the literal U. The return is always e. At an actual reply to the second argument, one may need a **later** version of the first argument. Trying to resupply U at that point by the [two inequalities of test eight](2026-12-15-testing-the-next-domain.md#the-change-in-the-r-induction) would work if V were U. Otherwise a later translation of V can be strictly below every translation of U obtained just by reducing the supplies. For instance take U = (λr:e.r) e and V = e. Neither mentions y. A new response on U can clearly fix this example.

A genuine obstruction to universality is the [sixth test on argument stages](2026-12-15-stages-of-the-argument-test.md#sixth-test-strict-stages-without-any-permanent-gap-at-these-types). Use its closed normal

    d₀ = λZ:e.λz:Z.Πl:((e → Z) → e).l (λb:e.z) .

On failure of EP the example gives a **normal** operator at Y → e with an exact R typing yet a permanent failure after supplying d₀. The operator handles, and d₀ even accepts all handling inputs. Its occurrence of y in the written body of the operator is applied to two bound variables. A separate occurrence in the sorting of a return is y U a with U:e, a:V, U ↠ V by R and with no R assignment for λb:e.a. In particular H(U,e) cannot hold. Request V, and a further R sorting at e would allow the introduction. The declaration quantifiers in that example allow arbitrarily long contexts. The [equivalent name test](2026-12-15-naming-terms-in-a-proof.md#sixth-test-fixed-normal-terms-suffice-at-a-dependent-input) uses the same d₀.

So a proof criterion must distinguish at least the relevant argument occurrences **inside the typing proof**. We will recover arbitrary cofinal replies if the type arguments at full calls pass a test. At partial calls we will not require any additional response. The special choice d₀ also permits a converse for a full call on its own.

## Second test. Keep the first argument flexible at a full call

Write σ for substitution of d for y and nothing else. For a generic expression w over Γ,y plus a local suffix define a set M(w) of actual expressions. Use the ordinary marking on the head y from [C087](../formal/FrontierResearch/NormalReturn.lean). Write C(f,a) for the special call, substituting directly if f is a literal lambda, otherwise building f a.

* At y take any reduct c of d. At the other variables and at sorts keep the symbol. Under binders lift, leaving the new name unchanged. At products and lambdas use an arbitrary member for each field.
* At an application not headed by y use application of the two chosen members, even at a redex.
* At y U use C(c,u) for u in M(U). At y U a use C(C(c,u),v) for v in M(a), but now **any u below Uσ**. For still longer y spines append the remaining argument members by ordinary application.

All choices are local to their occurrences. In particular the partial call case requires u in M(U). A full call has no further argument in an ordinarily typed generic expression, since its assignment is e. We specify the longer case only to state raw closure laws. All states are finite expressions, and M is a relation. The second argument chosen at a full call is allowed to mention the first expression as a subterm, with its own separate choices.

### Laws on raw syntax

Every member is below wσ. The set is nonempty and directed by reduction, meaning that any two members reduce to a common member. Induct on syntax with y spines treated as units, using confluence for the choices c and for unrestricted u. The special call is monotone in both arguments, since one contracts after reducing the components in the rebuilt case, if needed, and substitutes the component reductions in the contracted case. If one uses a term merely reducing to each of the chosen arguments, the corresponding special call still reduces to the required one.

Two further laws will be used.

1. Substituting a member for an unmarked **local** variable (fresh for Γ and d) in a member reduces to a member for the generic substitution. All instances are capture-free.
2. If w ↠ t, every member for w reduces to a member for t.

For the first law, in an existing y spine use induction on the components. At an unrestricted u, substituting a member gives a reduct of the newly instantiated first argument, as required. At a contracted special call use commutation of substitution with instantiation. At a retained special call the substitution may enable a further contraction. If substitution creates a new y spine, append the new arguments by applying the special calls where necessary. Appending an argument to a partial call can change a restricted choice to an unrestricted one, always allowed since it was below ordinary substitution. An existing full call stays full. At all other constructors use congruence. These observations also give weakening and invariance under renaming of the local variables.

For the second law take one generic step. At a root redex contract the ordinary instantiated redex in the member and apply law 1. Inside a y spine use induction on the appropriate component. A step in an unrestricted first argument can be joined with its existing choice by confluence after σ. For other constructors lift the reductions, possibly completing newly created y spines by special calls, as in law 1. Iterate. The laws are in the forward direction. In general an arbitrary reduct of a member need not reduce to any new member for the unchanged generic term.

## Third test. Recover the two applications in reverse order

Take a generic R proof w:W over Γ,y,Δ with an arbitrary further local suffix Δ. Use lookup and axiom leaves and strip weakening as in [test eight](2026-12-15-testing-the-next-domain.md#the-change-in-the-r-induction). Assume R validity of the generic context separately. For **every full call y U a used in that tree**, including those in extra premises sorting assignments, impose

    H(Uσ,e) in every R-valid Γ,Ξ with Ξ pointwise convertible
    to the specialized local declarations at that use.             (A)

There is no such test at a partial call y U. All these occurrences are in the subjects of subproofs. A call used only inside a conversion target, with no proof of that target, is not separately tested. R does not have a conversion rule with a new sorting premise.

Work in Γ,Δ′ R-valid where each declaration of Δ′ reduces to some member for its counterpart in Δ. Then for every r in M(w) there is

    Γ,Δ′ ⊢R v:V       r ↠ v ↠ r′ ∈ M(w)         V ↠ T ∈ M(W).       (3)

The displayed inequalities concern the whole subject and assignment. The fields of v need not all come from one fixed choice for d.

### Proof

Induct on the proof tree as above. At a final assignment reduction keep v and use law 2 on the previous assignment member. At lookup other than y use the given declaration comparison, or identity on Γ. A sort is unchanged. For y itself start with any requested c below d. By H and normality of Y take a further R reply at exactly Y. The returned subject is again a member.

At products and lambdas the domain induction supplies an exact sorting of its answer because the assignment reduces to a member of a literal sort. The only member for a literal sort is that sort. The second subject inequality in (3) gives the extension hypothesis. At products take the codomain reply in this extension and form. At lambdas take the body reply first. Its assignment reduces to a member for the generic return B. Ask for (3) at this very member in the proof of B's sorting. Reduce the body's assignment to the sorted response and introduce. The remaining comparisons follow fieldwise at both constructors. All the extensions being used meet the pointwise condition of (A), since members reduce from ordinary substitution.

At a rebuilt application with generic product Πx:D.B and operand a, the function's returned assignment reduces to a product of members. Join its domain member with the operand assignment member at D by directedness. Reduce both assignments and apply. The instance of the codomain member at the actual operand reply reduces to one at an operand member by (3), then to a member for B[a/x] by law 1. The two subject comparisons are by congruence.

Here is the rule at the two marked applications. The type Y has a normal first domain e and normal open second domain Z. After any request c on d, expose as many as possible of the two leading lambdas, without supplying them. Ordinary generation shows their written annotations reduce to e and Z respectively. Make these changes first, then take a further response from H at Y. Write c′ for that response. It has the exact R assignment Y and retains the indicated annotations. Consequently, for u′ of R sort e,

    C(c′,u′) has exact R assignment u′ → e .

Use inversion and substitution if c′ is a lambda. In addition, if C(c′,u′) is a lambda then its written annotation is u′. Indeed u′ cannot be a lambda, so the only way to obtain this lambda is from the second lambda of c′. Thus with v′:u′ exactly, the second special call has exact R sort e.

* At a partial call use induction on the first argument with the given member u to get a reply u′ of R sort e, reducing to another member. Use c′ as above, weakening from Γ. The result has assignment u′ → e, which reduces to a member for U → e. The subject comparisons hold by monotonicity of C.
* At a full call use the actual proof of a:V₀ **first**, for the V₀ below U from test one. The designated member of a gives by induction a reply v′ with an assignment convertible to Uσ. Indeed it reduces to a member for V₀ and V₀σ reduces to that same member. Join this assignment with the requested unrestricted u. By (A) take a further u′ with R sort e. Now v′ has R assignment u′ by reduction. Apply the two special calls as above. The subject reduces from the requested member and reduces to another member, using the further member of a and keeping u′ as the unrestricted first argument. Its assignment is exactly e.

This proves (3). No induction on an R proof obtained by requesting u′ is involved. In particular that proof may contain more contractions and different intermediate assignments than the whole tree we started with.

## Fourth test. From an answer to all requests

Let the generic declarations Δ and w:W [recover together](2026-12-15-testing-the-next-domain.md#fourth-test-the-dependent-supply) over Γ,y:Y. Suppose the replies can always be taken with R proofs meeting (A), for each declaration and for the subject. Then **the specialized list recovers together** over Γ. No earlier bound is needed on the lengths of these proofs or of their local telescopes.

Indeed use the ordinary translation E from C087 contracting at all y spines, at the actual d or any of its reducts. In typed generic syntax there are no spines past the second input. Each E result is a member of M. Let δ be complete development. We need

    δ(E_d(t)) ↠ E_{δd}(δt) .

The proof is the [application comparison of the preceding note](2026-12-15-testing-the-next-domain.md#comparing-any-reduction-request), with the following check at an actual contracted y spine. At the first input the translated argument has ordinary type e, so cannot be a lambda. At the second, if the translated function is a lambda, d has two literal leading lambdas. Write them as λZ:L.λz:J.b. In the open body z has an assignment convertible to Z, so is **never applied** there, also under binders and in annotations. This is by ordinary generation and subject reduction. Substitution for Z of the translated first argument cannot introduce any such application. The argument is weakened under z and cannot be the new variable z. Thus development commutes with plugging the second argument even if the second argument is a lambda, by [devInst](../formal/FrontierResearch/NormalReturnShape.lean). The same analysis applies starting with any other reduct of d. This comparison does not demand that the assignment used to supply the second argument be sorted.

As in test four of the preceding note, bound the original specialized requests by r developments. Proceed to E at the developed actual and the r times developed generic fields. Obtain the generic R replies below those fields. Their E translations are further reducts by monotonicity, hence eligible starting members for (3). Use (3) at each declaration in order, extending by the returned subject at its exact sort, then at w. A member for the generic answer's assignment reduces from the original specialized assignment. This gives the claimed joint recovery. For an operator handling Πy:Y.B we can take the generic application to the variable y, which handles by the neutral argument rule. The hypothesis on its R replies is still needed.

### Necessity at the full call

In Ω⁺ and ★ for d₀ itself, if the instance of a full call y U a handles e in any of the actual contexts, then Uσ handles e there. In fact the call reduces to

    Πl:((e → Uσ) → e).l (λb:e.aσ) .

For any requested reduct of Uσ reduce it in that annotation, then obtain an R-sorted further product. Domain inversion twice and codomain inversion once supply an R sorting at **some** sort of a further reduct of Uσ under an unused e binder. Drop that binder by strengthening. To obtain e rather than some sort, use [isolation of e](../research/claims/C099.md#proof). The generic typing U:e supplies ordinary type e at every such reduct by ordinary substitution, transport and subject reduction. The arbitrary-specification assertion here only gives some sort. This is a local converse at a full call. No converse has been inferred at a hidden proof occurrence from H of the outer subject.

## Fifth test. Arbitrary dependent argument lists with exact domains

For a different sufficient condition, drop (A). Allow any specification and any normal assignment

    Y = Πz₁:D₁.…Πzₖ:Dₖ.B

ordinarily sorted in Γ. Require each Dᵢ to be a nonproduct in its **open** prefix. Initially take B to be a literal sort. Keep Γ ⊢D d:Y and H(d,Y). There is no assumption on the number of leading lambdas of d apart from what ordinary typing forces. The generic Γ,y:Y here is required R-valid.

Use the following test on a generic R proof, including each extra formation proof in its tree. At every y-headed spine require the i-th operand to have been supplied in R at the **literal** Dᵢ[u₁,…,uᵢ₋₁] for the preceding written arguments. One can present each such spine by the lookup followed by its applications without intermediate assignment reductions, then reduce the final assignment as desired. We require this form in the proof. Other heads are unrestricted. The requirement is on the proof being used, not on all possible proofs. In particular a spine's operand may itself have to **reduce** its available assignment to this requested domain.

**Conclusion.** For this proof we have the ordinary two inequalities at E,

    Eρ(w) ↠ v ↠ Eθ(w)      Γ,Δ′ ⊢R v:V      V ↠ Eθ(W),

at any request ρ on d and some further θ on d. Here Eρ is the original C087 translation, with no unrestricted choices. Use R-valid Δ′ with declarations reducing to Eρ of the generic ones. Consequently test four holds with the indicated generic replies meeting this proof test in place of (A).

### Matching all the dependencies

There are three differences from nondependent rows.

1. The fresh variables zⱼ cannot be applied **anywhere** in later fields of Y. Each has a normal nonproduct assignment. Invert any such application, using ordinary typing in the open telescope, including weakenings. For the same reason none can be applied in the corresponding open body of an actual exposed prefix of d. Its declarations are convertible to the Dⱼ. In both statements include written annotations. Thus arbitrary substitution into these positions cannot make a new redex at a substituted variable. In particular for any later field F, including the remaining product or its final B,

       Eρ(F[u₁,…,uᵢ]) = F[Eρ(u₁),…,Eρ(uᵢ)] .

   Use the indicated simultaneous substitutions with lifting past any remaining binders. The variables of Γ are fixed. Prove the identity by structural induction. No applied head of F is a substituted variable, and y is not in F. Even if a uⱼ is itself y-headed it is never given an additional argument by this operation.

2. After any starting request on d expose the maximum leading prefix, counting up to k. Each written domain is convertible to the corresponding Dᵢ under the preceding binders. Reduce to those normal annotations, then obtain an H reply c:Y exactly. For a list of exact R arguments at the successive literal domains, the successive special calls have the exact remaining assignment. Until the exposed prefix runs out, each annotation at position i has become Dᵢ with the earlier **actual** operands substituted. Use inversion of introduction and exact substitution at it. If the open body stops being a lambda before k, it is not a previously bound variable either, since its type is still a product. It thus stays a non-lambda upon supplying the earlier operands, which may now be lambdas. Further special calls build applications. At k no further argument can be required.

3. In the R induction of [test eight](2026-12-15-testing-the-next-domain.md#the-change-in-the-r-induction), keep all other cases and take a full written y spine with p ≤ k inputs as a unit. **Process the argument proofs in order p,…,1.** When taking the i-th reply, start at the latest state produced so far. Its assigned type reduces to

       Dᵢ[Eτ(u₁),…,Eτ(uᵢ₋₁)]

   for the ending state τ of that reply, by the literal-domain hypothesis and part 1. The earlier arguments are still to be processed. Each of their replies vⱼ will reduce **from** Eτ(uⱼ), by monotonicity in the state and the first subject inequality. Thus we can reduce the assignment of vᵢ to Dᵢ[v₁,…,vᵢ₋₁] exactly. This direction of the comparison is what failed for U ↠ V in test one.

After the operands take c as in part 2 starting with the final state. Apply the special calls. Their exact assignment reduces to the translated remaining row at c by the second subject inequalities and part 1. The subject itself lies between the two required translations by monotonicity of special calls. All common-state choices are finite. This proves the R assertion.

For the development comparison, use part 1 at every exposed prefix of d or its reduct. Substituting other earlier operands does not introduce a use of the next bound variable as an operator. Indeed the inserted operands are fresh for it, and an earlier variable cannot be an operator there either. Every lambda reached by successive special calls before k is one of the original leading lambdas, since an earlier input cannot by itself supply a function for the next position, by part 2. Thus devInst applies at each contracted call. The remaining proof of joint recovery is test four with the ordinary E inequalities.

The two inequalities apply to a **single generic R proof** and a request of the form Eρ(w) obtained by reducing the supply. In that use it needs no claim on all generic reducts. In particular for a fully normal exact derivation in the sense of [N](2026-12-15-identity-self-loop.md#exact-normal-derivations), every applicable spine meets the test and all generic requests are trivial.

## Sixth test. Continue past a variable return

In test five allow B to be any normal nonproduct in the open telescope. If d has a reduct consisting of k lambdas returning one of their parameters, call d a projection at this length. If **d is not such a projection**, the same result holds. Keep the requirement of literal domains at the first k applications of every y spine in the proof. Later applications can use assignment reductions as usual. For k = 0 a projection is impossible.

To see this, a lambda after supplying k arguments could not have come from a further open lambda in d, since B is a normal nonproduct. It could only have come from returning a substituted variable at that point. Earlier returns of this kind were excluded by the other k−1 product suffixes. Thus all special calls beyond k rebuild ordinary applications. The R proof uses the result of test five through k, and then the usual rebuilt-application induction at subsequent calls, allowing arbitrary reductions of the instantiated B by translation monotonicity. The development comparison at those calls is the non-lambda case. In using the k initial calls as a unit one can strip the final assignment reductions to the required product for each later application.

With a projection, exactly the same proof applies if all the generic terms used in the development comparisons and R answers have no y-headed application with more than k inputs. At k there is no need to exclude a lambda result unless it is going to be used as a function immediately. In particular this last version can be used for an exact **normal** generic proof with no such longer applications. Normality keeps the terms in the development comparison fixed and one can reuse the original proof as the generic reply. The [identity control](../research/claims/C092.md) has k = 2 and **three** inputs. Its third input is the application which this version leaves untreated.

### Exact and partial calls have different requirements

For the original Y of test one, if a proof meets the literal-domain test then test five handles it even at a first argument U for which no H hypothesis was available. In particular no test of the form (A) is needed in this case. Conversely test four permits arbitrary changes in the domain when (A) holds. The two arguments make different choices at a full call. At a partial call the visible assigned domain U has to be retained up to translation. The proof using (A) avoids prescribing the whole translation again at a **full** call with output e. It does not transform an arbitrary full call to one using the literal domain.

## Seventh test. Use as many rounds as needed on a declaration

The two proofs above treat translated applications inside a generic proof. Here is a different answer for **simultaneous** substitution. It has no condition on those applications. Check just the declarations and actuals. The matching may use arbitrarily many successful contractions inside one dependent domain, and different numbers at different declarations. This answers a part of the question about the first unmatched lookup in [C090](../research/claims/C090.md).

Fix a set of free names F, taken from the target context Γ. Bind fresh outside F. Write →c for compatible contraction of a redex (λx:A.b) a when **at least one** of the following holds.

* A is β-normal and its free names are in F.
* x does not occur free in b.

Write ↠c for its reflexive transitive closure. In particular a bound name enclosing a redex in a term cannot justify the first condition. When starting with an open expression in Γ we may treat **all** variables of Γ as fixed. Under additional binders keep F unchanged. Substitution laws for this relation always fix F. Conditions for a step can become true as a result of earlier steps. For instance a lambda annotation may have just lost its dependence on all the surrounding binders. The first condition is the exact substitution case of [the earlier omission argument](2026-12-15-omitting-a-finite-family-of-binders.md). The erasure condition is useful even when a binder has a reducible domain.

**Theorem.** In any specification let Z ⊢R w:W and take an R-valid context Γ. Suppose a simultaneous substitution σ from Z to Γ meets this condition at every lookup z:A (the type A is in the full context).

    σ(z) ↠c v         Aσ ↠c V         Γ ⊢R v:V .                      (4)

Then

    wσ ↠c u           Wσ ↠c U         Γ ⊢R u:U .                      (5)

One can also impose **any** further finite ↠c requests on wσ and Wσ, independently. Require u,U to be below those requests by ↠c. The original R proof can use unrestricted assignment reductions. No normalization of Γ, σ, w, W or Aσ is needed.

### Two kinds of reduction

Let J develop the redexes eligible for →c in the original term. Recurse in all fields, and at a selected redex return the developed body instantiated with the developed operand, even when the body will discard that operand. At any other application rebuild after developing. Then t ↠c Jt. A selected redex stays eligible under substitutions fixing F and reductions of its fields. Substitutions are capture-free, so a deleted binder cannot acquire an occurrence this way.

Here are the details permitting both kinds of reduction in the same argument.

1. For R₀ equal to either ↠c or ordinary ↠,

       (Jb)[Ja/x] R₀ J(b[a/x])              (x outside F)
       m R₀ n  implies  Jm R₀ Jn .

   For the first assertion use structural induction. At a selected redex instantiation commutes with the substitution and both component comparisons pass through it. At an unselected application compare both components, then possibly contract a newly selected redex. Both relations are stable under substitution fixing F and under reduction of a substituted operand in all its copies. For monotonicity consider a single step. In a field of a selected redex use persistence and these two stability properties. At other constructors use compatibility, contracting after the component comparisons if the new application is selected. At a selected root use the first assertion. At an **unselected** root the step can only be ordinary, so contract the rebuilt application by ordinary reduction before invoking the first assertion. The ordinary monotonicity assertion does not require that the original redex be eligible.

2. If m →c n by one step then n ↠c Jm. At the root develop the two parts under instantiation. Inside a selected application use induction on the component stepped and development on the other, then contract the persistent redex. At all other constructors use congruence. Consequently after k successive steps the endpoint goes by ↠c to Jᵏm, by part 1. In particular ↠c is confluent. If m ↠ t and m ↠c n, then

       n ↠ Jᵏt        for k the length of the second path.           (6)

   Indeed go first to Jᵏm, then use **ordinary** monotonicity. The path from t to Jᵏt is by ↠c.

3. If Ξ ⊢R m:T and Ξ′ is R-valid with each declaration reducing by ordinary reduction to J of the old one, then Ξ′ ⊢R Jm:JT. Work in the lookup presentation of test three. Use reduction for lookup, the two formation premises for extension, and ordinary monotonicity at reductions of the assignment. A rebuilt application gives the instantiated developed assignment, which reduces to the required one by part 1. At a selected redex the function is now λx:JA.Jb. Its R introduction product reduces to the developed product used in elimination. For a selected normal domain, JA is A and cannot reduce further. Thus the developed operand has the actual introduction domain. Invert and substitute, reducing the obtained assignment to the required instantiated one.

   In the deletion case, the body Jb has no x and is R-typed under the written declaration x:JA. Neither its introduction return nor any reduct of that return contains x. Indeed, typing a term without the last variable in R gives an assignment without that variable. More generally keep a suffix whose declarations omit the variable, and use induction, including on the body typing at introduction. At application the operand and the product assignment both omit the variable, at reduction no free variable is introduced, and lookups are from the prefix or the indicated suffix. Strengthen the body proof retaining this assignment, dropping x (see [the renaming argument](../formal/FrontierResearch/Thin.lean) for strengthening). Reduce the assignment to the elimination return, on which instantiation has no effect. In either selected case finish by part 1. This argument uses absence of expansions in R. It does not assume arbitrary subject reduction for R.

Take Ξ′ = Ξ in part 3, since each declaration develops from itself. Iteration proves the additional request assertion whenever (5) is available. For example join u with the request on wσ by part 2 and do the same independently for U. Develop u and U the same sufficiently large number of times to get below both joins.

### Transport

Prove (5) by induction on the R tree. For lookup take (4). At a literal sort the assignment can be kept. At reduction of the assigned type use (6), where m is the old specialized assignment and t the new one. This gives a new ↠c response on the assignment, using ordinary R assignment reduction. At formation of Πx:A.B use the induction answer on A at its exact sort, extend by that answer taking x itself for the new supply, then use induction on B. The old lookups weaken and the new one meets (4) by construction.

At introduction first obtain the same extension. The body reply has assignment B₁ below Bσ by ↠c, where B is the introduction return and the substitution leaves x fixed. The sorting proof for B gives B₂ below Bσ by ↠c at the required literal sort. Request the path to B₁ on this latter answer, using parts 2 and 3 above. Thus some B₃ with B₁ ↠c B₃ has the required R sort in the very extension already in use. Reduce the body's assignment to B₃ and introduce. Both fields have only made ↠c moves.

At elimination the returned product has domain A₁ and codomain B₁ below Aσ and Bσ by ↠c. Join A₁ with the operand answer's assignment by ↠c. Reduce just the domain in the product and apply at the join. If the original operand is a and the answer is a′, the returned assignment is B₁[a′/x], reached from (B[a/x])σ by ↠c using both stability properties. This time the returned subject is simply the application of the two replies. This finishes the proof.

## Eighth test. The first lookup outside this argument

Apply test seven directly in [C089](../research/claims/C089.md), taking F to include **all** final target names. At (4) the subject is already the normal actual q, so the test is just

    Aσ ↠c V       Γ ⊢R q:V .                                        (7)

A sufficient condition is that Aσ have a β-normal form reached by ↠c. Every supplied assignment then reduces to it by ordinary confluence. The result at Five is some R typing of the unchanged subject and at Seven the original sort e. At the sorted-expression test it is an R-sorted reduct at the original sort, cofinal just for ↠c requests. The target context and the retained local suffix in the two fixed tests can have any length. The same theorem allows some nonnormal V with no further convergence hypothesis. It does not assume that the proof can be normalized before checking (7).

At the **oldest** lookup failing (7), every ↠c request on Aσ has a further ↠c reply with the original R sort by (5) on the earlier declaration proof. Use the final target already as context for this calculation. None of these replies gives the actual its requested type. In fact no assignment of q can reduce to **any** ↠c reduct of Aσ, even one without an R sort. Choose any ordinary join with the supplied assignment. On **every** path from Aσ to this join, at least one step contracts a used binder whose annotation contains a redex or depends on a surrounding bound name. This is also true after any ↠c prefix when choosing a new join. A first excluded step with a normal annotation must therefore be inside a binder.

### A separation at a dependent declaration

Take ★, or just e:e and (e,e,e) in Ω⁺, and use

    y : ΠZ:e.Z → e        supplied by d₀
    h : ΠX:e.Πb:y e e. X → X
                          supplied by λX:e.λb:P.λu:X.u
    P = Πl:((e → e) → e).l (λr:e.e) .

The generic declaration of h has an exact normal sorting, as do the assignments at which the two closed actuals are introduced. The second actual has exactly the assignment displayed for h with P in place of y e e. In its specialized declaration the call d₀ e e gives P in two ↠c steps. Thus (7) suffices for **any** generic proof on this telescope. But a single complete development leaves the second redex, and the second actual cannot take that developed declaration by R. Its inner written annotation P is already normal, so R inversion rules out the larger one. No normal type of independent arrows ending in a nonproduct can be convertible to this assignment because of the occurrences of X. This separates the lookup test from [both options of C090](../research/claims/C090.md#1-two-sufficient-conditions) at the second declaration. At the first declaration d₀ has neither Ready nor a simple type. The second annotation of d₀ can be any raw term after the first input, and its two-input product uses its first binder in the second domain. It also has no [C102](../research/claims/C102.md#what-is-proved) leading-sort or independent-first-arrow alternative. This separation concerns the hypotheses, not failure of any conclusion. Even a source with these two parameters can be used in the fixed tests by adding locals, for example g:e → h e b e with an earlier b:y e e and the target b:P, g:e → e.

### Two sharp limits

* Permitting a normal annotation to depend even on **one** surrounding product binder, in the case of an identity applied to a variable, already raises the full question. In [C106](../research/claims/C106.md) use the substitution of h:J by itself for source h:J′. With this extra step the lookup would pass immediately. The old and new types have no other redexes. Even the conclusion of **some** R typing somewhere below the subject gives historical EP in the indicated system tests. This is an implication to EP. The stronger requirement of reaching such an answer just by a chosen restricted relation is a separate condition. In the varying [C096](../research/claims/C096.md) route the step crossing from a successful to a lost declaration must also use its parameter and mention a surrounding binder in the annotation, by (5) on the original body with the changed lookup. Every annotation there is normal.
* Both the extra-lambda example of the [preceding investigation](2026-12-15-testing-the-next-domain.md#sharpness-a-second-leading-lambda-already-gives-the-whole-problem) and the three-input [C092](../research/claims/C092.md) identity call have R-typed initial applications. They ask for **arbitrary** later requests. In the extra-lambda test d (d s) starts at U = K → e, which is normal, and the loss excludes any assignment. C092 starts at e and its permanent loss excludes all sorts. At any permanently lost later development in either construction, no path to that development can consist of →c steps alone, by part 3 of test seven. This restriction does not follow merely by counting leading lambdas. For a C088 projection supplied at C → Y, the open head F of the projection can be used with all earlier actuals. The barrier for (7) can already be that Y after supplying the earlier parameters has no ↠c reduct which the projection can return by R. The ordinary conversion in the [normal representation](../research/claims/C088.md#2-a-change-of-type-in-normal-syntax) need not come with such a path.

### Check and status

The exact assignment in the deletion step of test seven was checked with Lean 4.33.1 on stdin. From the repository root take [Thin.lean](../formal/FrontierResearch/Thin.lean) (SHA-256 `16386739aec109f6d4571df66f192c24cf360510847b1a55b9069042fff3fbac`), remove its closing `end FrontierResearch.Thin` and append the following before piping to `lake env lean --stdin` from `formal/`. This uses the private renaming lemma in its original namespace. The reported axioms were propext and Quot.sound. There is no condition on the written domain A or on the number of reductions used in obtaining T.

```lean
theorem deletionExact {a : Tm S}
    (d : R P Γ (app (lam A (m.ren Nat.succ)) a) T) : R P Γ m T := by
  obtain ⟨_,_,f,_,r⟩ := Pair.appInv d
  obtain ⟨B,_,h,b,_⟩ := Repair.generation f
  obtain ⟨_,_,e,_,w⟩ := h.pi_inv
  cases e
  have c : Closed (A :: Γ) id (fun i => Nat.succ (Nat.pred i)) := by
    intro i X l q
    cases l with
    | zero => cases q
    | succ _ => rw [ren_ren, ren_ren]; rfl
  have eq := (move b c (by rw [ren_ren, ren_ren]; rfl)).1
  rw [Spines.renId] at eq
  have s : B.inst a = B.ren Nat.pred := by
    have z : B = (B.ren Nat.pred).ren Nat.succ := by rwa [ren_ren]
    exact (congrArg (fun v => v.inst a) z).trans (inst_ren_succ _ _)
  have g := drop (valid d) b (Red.refl (t := m.ren Nat.succ))
  rw [lower, ← s] at g
  exact .reduce rfl g ((w.sub (single a)).trans r)
#print axioms deletionExact
end FrontierResearch.Thin
```

The remaining arguments are ordinary proofs. Independent reading checked the two applications, the arbitrary suffix, the variable return, both reduction relations, the erasing case and the dependent example. The two initial application assignments were distinguished on review. A single proof in test five now explicitly covers requests obtained by reducing just the supply. The results here do not change the earlier equivalences.

**Historical EP is open.** A term sustaining the [two branches](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation) would also force the failed change in C106, by its consequence for EP. The [paired binders](2026-12-14-head-test-limit.md) do not force the display from such a change. In particular test seven allows dummy deletions and places the remaining condition on the other binders. The printed rule remains [refuted](../research/claims/C001.md).

Can one follow just the actual uses of the surrounding variable in the annotation along both branches of the head test, and force a failure to reach the next product before an unrestricted substitution at that variable is needed?
