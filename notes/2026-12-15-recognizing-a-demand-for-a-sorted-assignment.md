# Recognizing a demand for a sorted assignment

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7728548095) · [Problem](../research/problem.md)

**Question.** Does the [test using marks in a proof](2026-12-15-naming-terms-in-a-proof.md#eighth-test-where-the-dependency-matters) apply to arbitrary dependent bodies, even when products come from reducing computed assignments?

**Results.** [The literal residual call](#fifth-test-the-actual-residual-call) admits an exact criterion in terms of **all** reducts that have an R proof. It is no longer a finite inspection. A comparison on the enclosing products can sometimes [wait longer](#sixth-test-a-projection-can-wait). [Eliminating two variables together](#seventh-test-two-ways-to-eliminate-a-variable) is equivalent to historical EP, even for a term with a normal form. Under failure there would be [arbitrary finite alternatives](#eighth-test-which-sets-of-arguments-can-be-required) in the demands on an argument list. Historical EP and Six are open.

## Plan before investigation

Use a fresh neutral head to distinguish an input type even after it has lost all sortings. Invert every R derivation over such an input, accounting for every reduct, implicit assignment and new binder. For the converse, test independent reductions of the type parameter in an arbitrary instance, with attention to assignments that can be proper expansions of e. Finally test the criterion on the dependent projection and the failure data in [C089](../research/claims/C089.md) and [C096](../research/claims/C096.md). Pivot within eight unsuccessful tests.

## First test. A proof requirement

Use [C099's assumptions](../research/claims/C099.md) on a sort e. In particular e:e, both mixed product rules hold and e is isolated for Joint. The main applications are Ω⁺ for EP in all PTSs and separately ★ for EP in ★. Write EP below for the corresponding question when making claims about either of these two systems.

Work with

    X:e, x₁:X,…,xₙ:X ⊢D B:e .

Allow n = 0. Fix an arbitrary subset I of the indices. Say an R proof **avoids I** when it never introduces a lambda with entire body xᵢ, i in I. Use literal variables weakened into their actual scopes. Use a proof tree with lookup at the declaration, axioms, application, formation, introduction and assignment reduction. At introduction use the domain sorting, body typing and sorting of the chosen body assignment, with the corresponding product rule. The root context is R-valid. Include all these premises, including hidden sortings, and no extra validity subtrees. This presentation follows from weakening and inversion of the product sorting, and conversely gives the usual R judgment. No proof of a particular kind is fixed in advance.

Take any R-valid Γ and supply

    Γ ⊢R A:e
    Γ ⊢R aᵢ:Wᵢ       Wᵢ ≡ A      for i in I
    Γ ⊢R aᵢ:A                      otherwise.

Then an R proof of B:e avoiding I gives

    Γ ⊢R B(A,a₁,…,aₙ):e .

Here and below substitution is simultaneous. No normality or reduction order on A or the aᵢ is imposed.

### Forward proof with independently chosen copies

More generally, each copy of X may be replaced by **any** A′ ≡ A with Γ ⊢R A′:e. In this stronger version A itself need only have ordinary sort e. Require for i outside I that aᵢ has R type at **one** such A′. Keep the same compatibility requirement as before for i in I. Replace each xᵢ by its one fixed aᵢ. Call any such image a variant for this proof. Additional local declarations are variants too, and unrelated choices are allowed in different declarations and judgments.

Every variant of an R subject in the proof, in any corresponding R-valid extension, has an R assignment that is a variant of its assignment. At xᵢ in I alone we require just convertibility with the uniform instance of the assignment. All variants of an expression are convertible to its uniform instance. Every reduction of a generic term can be performed on a variant with a variant result, by doing just the generic steps and copying or erasing replacements by substitution at a contraction. Extra redexes need never be taken.

Prove the assertion by induction on the given proof. At X use the stipulated R sorting. At xᵢ use the assumptions. Other variables use their actual declarations. Axioms are unchanged. At an application the generic function cannot be xᵢ, since the neutral X cannot convert to a product. Hence we have a variant product. Join its domain with the assignment of the actual operand by reducing both, leaving the return untouched. Substitution for the local binder gives a variant of the return. Reduction of an assignment lifts by the preceding observation, or preserves compatibility in the exceptional case. At formation both premises give the literal sorts and the first makes the extension valid. A sorting premise cannot have a distinguished xᵢ as subject, by inversion. At introduction the body is not an exceptional variable. Therefore the assignment from the induction is itself a variant and we may use the induction for its sorting **on that variant**. This supplies the product and the introduction. The conclusion follows since the final assignment e is unchanged.

## Second test. A single family of inputs detecting every unavoidable introduction

Suppose EP fails, in the indicated sense for Ω⁺ or ★. We construct one Γ,A and a list of actuals for each n,I that work for **every** B simultaneously. No normalization of the original specifications or upper bound on local contexts is assumed.

By [C096](../research/claims/C096.md#two-closed-tests) there are closed L,u and a term m under y:L with

    ⊢R L:e      y:L ⊢R m:e      ⊢R u:V      L ↠ V
    m[u/y] has no R-typable reduct.

Use X,C,q there for L,m,u. The sorting of m is given in that construction. For the last line, C096 gives loss of every R sort. The ordinary sort e persists by ordinary substitution at L and subject reduction. By [isolation](../research/claims/C099.md#proof) **any** R typing supplies the literal e by reducing its assignment. Thus the stronger last line holds. The arbitrarily long local suffix of C089 is bound inside these data.

In a new context declare h first, then the indicated independent variables after h, using

    h : Πy:L.Πz:e.e
    A = (λy:L.h y m) u         J = h u (m[u/y])
    W = (λy:L.e → h y m) u
    gᵢ:W    aᵢ = gᵢ e          for i in I
    aᵢ:A                       otherwise, with aᵢ a fresh variable.

The declarations are R-sorted, A:e by R, A ↠ J, W ↠ e → J, and each gᵢ e has R assignment J. Use introduction at the original domain L and reduce the assigned domain to V for the application. This is the [fresh head construction](../research/claims/C079.md) with the lost term placed in an operand of h.

Three properties persist in arbitrary further R-valid extensions.

1. No reduct of J has any R typing, since inversion would type a reduct of m[u/y], which can be strengthened to the empty context. Every assignment to gᵢ e reduces from J. Indeed every product below W has domain e and return below J, by inspecting the first root contraction and subsequent reductions. Thus gᵢ e cannot have an R-sorted assignment.
2. Every reduct of A is either (λy:L′.h y m′) u′ with the three fields reduced independently, or a reduct of J. In particular none is a lambda, product or sort. Every R assignment to any such reduct is **literally e**. For a retained call invert at the lambda and at h, whose saturated return stays e. For a contracted call use 1.
3. Every variable introduced outside I has only assignments below A. Thus every assignment at any aᵢ is a reduct of A, whether or not it has a sorting.

Use [strengthening and agreement](../formal/FrontierResearch/Thin.lean) here and in what follows. In particular assignments to a term from a prefix can be taken back to that prefix with the term.

### Inverse substitution

Treat each whole reduct of A as an atom standing for X, and each aᵢ as an atom standing for xᵢ. The grammar otherwise contains only sorts, later local variables and ordinary constructors, with weakening of the atoms. It has no independent use of h or any gᵢ. The parse is unique. Specifically a contracted atom headed by h cannot parse structurally since it has exactly the two operands. In an uncontracted atom the inner h y m′ cannot itself be an atom, since y is the immediate bound variable and the first operand in a contracted atom is weakened past this binder. The other fields are independent of h and gᵢ. The gᵢ occur only in their own fixed one-argument heads. Fresh variables for indices outside I are reserved for their respective atoms.

The grammar is closed under reduction and opening atoms takes reductions to reductions, possibly empty. Indeed no atom can expose a lambda, and the aᵢ are normal. Opening commutes with substitution for a later local variable, since the atoms are weakened past it. These assertions concern raw terms, including every reduction of an assignment.

If a subject in the grammar has any R typing, the assignment belongs to the grammar and the opened judgment has an R proof avoiding I. Allow later declarations in the grammar with both extensions valid. Induct on the R proof, **stopping at whole atoms**. At an atom use properties 2 and 3 and generic lookup. At other variables use the corresponding declarations. At application the assigned product is structural and we can open both premises and the return substitution. At formation open the first sorting before extending and then the second. At introduction do the same for the annotation, open the body typing, then open the sorting of its assignment, now known to parse. No introduction here can have opened body xᵢ for i in I. Such a body would have to be literally gᵢ e before opening, contradicting 1 by the actual sorting premise. Axioms and assignment reductions follow from the grammar properties. This proves the claim even if no proof of the generic subject was initially available.

## Third test. Exact and eventual sorting

Under failure of EP the inputs of test two constitute a simultaneous test for every B of test one. Each of the following rows consists of three equivalent conditions.

| Generic R proof avoiding I, at sort e | R typing at the inputs of test two | R sorting at e at every uniform supply of test one |
| --- | --- | --- |
| of B | of the literal instance | of the literal instance |
| of some reduct of B | of some reduct of the instance | of some reduct of the instance |

Indeed opening the given typing gives an avoiding proof, of B or of a reduct as applicable. Reduce the assignment to e by isolation using ordinary subject reduction. Conversely apply test one, doing the generic reduction after instantiation in the second row. The last column implies the middle column. No assumption of EP failure is needed for the implication from the first column to the last. With EP true the last column always holds by ordinary substitution and EP at a literal sort. Thus for each row the uniform property on the right holds **iff EP holds or the left condition holds**.

For example all possible sets of indices that must be protected against the weakest supplies can be read off from the proof trees. For each tree take the set of indices used as entire bodies of introductions anywhere in it. An admissible choice of protected indices, those outside I, must contain such a set for at least one tree. This is exact under failure of EP. There can be infinitely many trees even when the number of sets is finite.

## Fourth test. Reflecting a proof through a change of the type parameter

Consider the one-variable case X:e,x:X. We now need to handle an ordinary image A of X, on which initially we have only Γ ⊢D A:e. Assume Γ R-valid. Keep x as a variable v with Γ ⊢R L:p and L ≡ A as declaration. Additional local variables may follow.

Call an expression a **tagged image** of a generic expression if it is obtained as follows, with no uniqueness of parsing required.

* Each copy of X becomes any D term of sort e over Γ convertible to A.
* Each copy of the literal sort e can independently become any D term of sort e over Γ convertible to e.
* Each x becomes v. Other constructors, local variables and other sorts are structural.

Use the same condition for each additional local declaration. Both extensions must be R-valid. Choices are weakened past v and the additional declarations. Each image converts to the uniform substitution X ↦ A, x ↦ v. The relation commutes with substitution for an additional local variable, choosing the given images at every copy. Any reduction **of an image** can be projected to a reduction of the generic term with the resulting term still an image. For a step inside an inserted expression do nothing generically and use ordinary subject reduction. A step through a constructor is structural. A root contraction cannot use a lambda supplied by either of the first two clauses since no term of ordinary sort e reduces to a lambda. It therefore comes from a generic contraction and uses the substitution property. In particular a reduct of B(A,v) has the form of a tagged image of some B₀ below B, with **no replacement of e** needed. The permission to replace e will be needed on the assignment side of the next argument.

### Reflection lemma

Suppose a generic subject m is D-typable and a tagged image m′ has an R assignment U. Then m has an R assignment T with U a tagged image of T. If m has some ordinary sort and U is a literal sort p, T can be taken to be p.

For the last assertion observe that a generic T with literal sort image p is either that sort itself or X. The replacement for e could be a literal sort only if it is e. The possibility X is excluded by [C099](../formal/FrontierResearch/FreshApplied.lean) applied to two generic assignments of m, a sort and the neutral X. These cannot be convertible and X cannot end in a sort.

Prove the first assertion by induction on the actual R proof, using the last observation for smaller proofs. Keep the indicated correspondence on additional local declarations.

* At a generic X or e, stop. The image has ordinary sort e over Γ, so its actual assignment is convertible to e by isolation. By strengthening and agreement this assignment is weakened from Γ. It has ordinary sort e there. Indeed ordinary regularity gives either a literal sort, necessarily e and itself sorted by e, or an ordinary sorting. In the latter case reduce to e and use isolation at e:e. Thus this entire assignment is an allowed image of the generic assignment e. This is why the second tag is needed. For example an operator declared with constant return (λz:e.z) e can supply A at that unreduced assignment.
* Lookup at x gives L, an allowed image of X since L has ordinary sort e by conversion of the subjects to a common reduct and isolation of e. Other lookups and the remaining axioms are immediate. A final assignment reduction uses projection on the assignment obtained by induction and the generic R reduction rule.
* At formation the original ordinary formation gives ordinary typings of both generic fields. Recover the actual premise sorts by induction, first extending by the recovered domain. Apply the very same rule.
* At application let the recovered operator assignment be T. Its image is a product. T must itself be a product Πz:D.F. The only nonstructural possibility is X, and this is ruled out by ordinary application generation and [common domains](../formal/FrontierResearch/SortPaths.lean#L90-L100). The generic operator has an ordinary product assignment, so all its assignments expose products. The image of e cannot be a product by conversion.

  Recover the argument at S. We have D ≡ S, where D here denotes the recovered domain. Indeed the argument has **some** ordinary assignment convertible to D by application generation and common domains. If that assignment were incompatible with S, the [clash lemma](../formal/FrontierResearch/FreshApplied.lean#L84) would give product chains ending in two distinct sorts, allowing chains of length zero. Ordinary substitution preserves the two ends, as does conversion. Yet D and S have a **common tagged image**, namely the actual input type of the application. They therefore become convertible under uniform substitution. Distinct ends contradict confluence. Join D and S by reduction and change only the domain of the recovered product. The actual return is an image of the recovered return by local substitution.
* At introduction recover the annotation sorting as at formation. Ordinary generation supplies generic body typability. Induction gives an assignment T for the generic body, whose image is exactly the assignment being sorted in the actual proof. To recurse on its sorting, T must itself have an ordinary sort. This follows by ordinary regularity unless T is a bare sort. The bare e is sorted. Any other bare sort is unchanged in its image and the actual sorting forces an axiom by inversion, available in the generic valid context too. We can now reflect the sorting of the actual assignment at the same literal sort and use the actual product rule for introduction.

This proves reflection. In particular it did not require unique ordinary assignments, a sorted reduct for every declaration, or that every R application with a sorted result was originally introduced at a sorted function type.

## Fifth test. The actual residual call

Return to B in X:e,x:X. Let Return(B) be the [C112 condition](../research/claims/C112.md#what-a-failed-call-must-supply) at the particular origin

    X:e, y:X ⊢D (λx:X.B) y : e .

That is, under every ordinary map and independent reductions of the three fields, every R typing of the retained application must admit a C112 answer for its literal contractum at the assigned result. Consider the condition

    For every B ↠ B₀ with X:e,x:X ⊢R B₀:e,
    some R proof of this very judgment avoids x.

For Ω⁺ and separately ★,

    Return(B)   iff   EP holds or the condition holds.

**Proof of sufficiency.** EP suffices by [C112](../research/claims/C112.md#the-comparison). Suppose instead we have the stated condition, under just the hypotheses of test one. Choose any actual R typing

    Γ ⊢R (λv:L.b) d : U
    Γ ⊢D A:e     A ↠ L     B(A,v) ↠ b .

The original argument y may have an arbitrary ordinary image reducing to d. Application and introduction inversion give an R sorting of L, an R typing of b under v:L, and an R assignment W of d below L. These reductions need not be synchronized. By test four, b is an image of some B₀ below B with just X replacements and v. Reflection gives a generic R typing of B₀, hence an R sorting at e by ordinary subject reduction and isolation.

Choose an avoiding proof of B₀:e. Every actual replacement A′ for X in the particular b has R sort e in Γ. Indeed every subterm of a subject with an R typing has some R typing in its local context by inversion including the annotations of introduced lambdas. Strengthen the typing of each such A′ to Γ and use isolation. There need not be any such occurrence. Apply the forward proof of test one with d:W at x. This uses only the permitted R-sorted copies A′, since W ≡ A. It gives the exact judgment

    Γ ⊢R b[d/v] : e .

The ordinary sort e of the original call persists through the actual map and reductions, so U ≡ e by isolation, even if U is an expansion of e. Hence U ⪯ e by the [simple comparison](2026-12-15-naming-terms-in-a-proof.md#fifth-test-all-simple-inputs-work), giving the required answer.

**Necessity if EP fails.** Take the inputs A,a of test two, with one index in I. For any R-sorted B₀ as displayed we have a genuine R-typed instance

    (λv:A.B₀(A,v)) a : e .

Use exact substitution for the parameter A:e first, then reduce the assigned domain to J for the application. Map X,y to A,a by ordinary typing, using conversion to A for a. The only reduction needed in the open body is the path B ↠ B₀ under that substitution. Return(B) supplies an R typing of the literal B₀(A,a). Test two opens it to an avoiding proof, reducible on the assignment side to e as required. This proves the equivalence.

## Sixth test. A projection can wait

Use the [projection](2026-12-15-naming-terms-in-a-proof.md#sixth-test-fixed-normal-terms-suffice-at-a-dependent-input) with arbitrary B as in test five, namely

    U = ΠX:e.X → e        b = λX:e.λx:X.B
    r = λp:U.ΠX:e.Πx:X.p X x
    V = ΠX:e.Πx:X.B .

The comparison r b ⪯ V is valid if Return(B) holds. Use [contraction at an origin](2026-12-15-moving-a-product-through-a-call.md#contracting-copies-of-an-application) three times. The first two origins have closed normal annotations U and e respectively, hence satisfy Returns by exact R substitution. The third is precisely the origin of test five. This proof permits arbitrary reductions inside b.

If B has an R sorting but **no reduct** has a proof avoiding x at e, the comparison is equivalent to EP. EP gives the comparison by C112. On failure instantiate the two products of the left reduct ΠX:e.Πx:X.(λv:X.B(X,v)) x with A,a from test two, after ordinary weakening. On the left the final retained call has R sort e by the proof in test five. Every possible response on the right is a reduct of B(A,a). Test three rules out any R sorting there.

Between these sufficient conditions consider

    B = (λf:(e → X).e) (λd:e.x) .

This has R sort e, and the written introduction makes avoidance impossible for this very judgment. Thus Return(B) is equivalent to EP. Nevertheless r b ⪯ V holds unconditionally. Reduce V to U and compare r b to U. Until the head contraction of r, the left member is convertible to U and has no product at the root. All its possible R sorts are e by isolation. After that step it is a product ΠX:e.Πx:X.F with F ↠ e, also after any reduction. At a sorting request take U itself. At the first input A use U as exposed product. The new comparison has form

    Πx:L.G   ⪯   A → e        with A ↠ L and G ↠ e .

These conditions persist under left reduction and ordinary substitution, and the left product has ordinary sort e by generation, conversion of the supplied argument, substitution and subject reduction. At a sorting request the left has R sort e. Its domain L is R-sorted. Use L → e on the right, continuing with A replaced by L. The mixed rules permit this reply. At an input the left return still reduces to e and compares to e by the simple comparison. This proves the proposed comparison, hence the one with V by right expansion. So if EP fails, even an unanswered literal residual call need not defeat the comparison. A proof on the right may delete the demand by computation.

## Seventh test. Two ways to eliminate a variable

Can two proofs genuinely need different inputs? We first make this question precise on the **free variables of sorted reducts**. Take R-valid Γ and extend it by X:e,x₁:X,x₂:X. Suppose in this extension

    T:e       T₁:e       T₂:e        by R
    T ↠ T₁          T ↠ T₂
    x₂ absent from T₁       x₁ absent from T₂ .

Ask only for **some** reduct of T with an R sort in this same context in which neither x₁ nor x₂ occurs freely. There is no requirement to follow both branches. We can even restrict T to have a β-normal form. For Ω⁺ and separately ★, this assertion is equivalent to EP. The harder direction will use one term whose only possible reduct omitting both variables is the unchanged seven-node term of C089.

With EP, take a common reduct of T₁ and T₂. Reduction cannot introduce a missing free variable. Ordinary subject reduction gives e and EP gives this same sort by R.

### A way to retain one chosen variable in a sorting

Suppose EP fails. Take the failure of [C089 Seven](../research/claims/C089.md#tests) in Γ, with generic normal Z = (zⱼ:Dⱼ) and supply σ = (qⱼ). In Z we have

    E = k (λd:e.g e) : e        by R
    Eσ = E       with no R typing in Γ .

Here the distinguished g and k are local variables supplied by themselves. They may have different declarations in Γ. Its local length can exceed any prescribed bound. Introduce X and the xᵢ by weakening, choosing fresh names throughout.

Each qⱼ has **some R-sorted R assignment** Vⱼ convertible to the specialized Dⱼ. For the retained locals use their declarations. For a closed normal argument keep the R assignment of the supply. A closed normal subject cannot be a variable-headed spine, and an application headed by a sort or product has no typing. At a lambda take the introduction product before any assignment reduction, still convertible to the supplied assignment. At a sort or product its assignment is a literal sort. This literal is ordinarily sorted since the specialized Dⱼ is ordinarily sorted by substitution using the earlier actuals and reduces to the literal. Hence an axiom is available and sorts it also by R. No sort for the specialized Dⱼ in R is asserted.

Put

    Pᵢ = Πl:((e → X) → e). l (λd:e.xᵢ)
    Kᵢ = Pᵢ → Pᵢ          tᵢ = λs:Pᵢ.s .

These are normal and have respectively R sort e, R sort e and R type Kᵢ. Each Kᵢ permanently contains the introduction with body xᵢ.

For any N with Z ⊢R N:e, allowing the X,x parameters throughout, use the following expression Fᵢ(N,σ) in the target. Define generic declarations successively with decoded variables δᵢ(zⱼ) = wⱼ tᵢ.

    Hⱼ = Πs:Kᵢ.Dⱼ[δᵢ]           (using just the earlier decoded variables)
    Fᵢ(N,σ) =
        (λw₁:H₁.…λwₙ:Hₙ.N[δᵢ]) (λs:Kᵢ.q₁) … (λs:Kᵢ.qₙ) .

All s binders in the construction of Hⱼ and in these actual arguments are unused. Z is freshened when used on both sides.

* Every Hⱼ has R sort e by the mixed rule, since the previous decoded variables have the specialized assignments exactly. Indeed wⱼ tᵢ has assignment Dⱼ[δᵢ] by application. Exact R substitution gives the body R sort e and permits the abstraction with assignment Πw₁:H₁.…Πwₙ:Hₙ.e.
* Each actual has R type Kᵢ → Vⱼ. The formal Hⱼ after the previous applications reduces to Kᵢ → Dⱼ[σ] by reducing the constant functions applied to tᵢ. Join the domains with the assigned types of the actuals at each step, preserving all returns. Thus Fᵢ(N,σ) has R sort e.
* By consuming the block and decoding each variable, Fᵢ(N,σ) ↠ N[σ]. No internal step of N or any qⱼ is needed. For the identity supply in Z take the literal variables and their declarations. Substituting σ afterwards into Fᵢ(N,id) gives exactly Fᵢ(N,σ), since the source declarations and the body are already under their new binders with all zⱼ replaced.

Use two successive copies, with independent names, setting

    T  = F₁(F₂(E,id),σ)
    T₁ = F₁(E,σ)                 T₂ = F₂(E,σ) .

The displayed typings and reductions for the question follow. For T₁ do the inner reduction under the outer abstraction, using substitution compatibility. For T₂ do the outer reduction. Each of T₁,T₂ reduces to the normal E. The proof of each branch uses just its indicated xᵢ among these two variables, including inside all its premises.

### What if some of the reductions were done out of order?

We prove that every reduct of T which lacks both displayed introductions λd:e.xᵢ is **literally E**. In particular this holds if it omits both free variables. Normalization of the other annotations after supplying σ is not necessary.

Ignore the contents of an Hⱼ while its binder survives, except that it still has the literal subdomain Kᵢ. Ignore also entire supplied operands for indices other than the two positions g and k. The following description justifies ignoring them.

At each of the two blocks the remaining part of its head spine consists of the as yet unconsumed w binders in order, with exactly their corresponding operands. Under the remaining outer binders sits the inner block or its result. Under the remaining inner binders sits the expression

    r_k (λd:e.r_g e) .

Each of the two r's, and each corresponding remaining supplied operand after stripping its initial λs:Kᵢ, consists of the decoded reference w tⱼ at the corresponding enclosing block j or the final variable for that position, possibly inside a chain of wrappers

    (λs:Kⱼ. (–)) tⱼ .

The final variable may be g or k itself. The variables for the two positions never mix. A remaining operand for an inner binder may still refer to an outer w. All the wrapper binders are unused.

This description holds initially by the two substitutions. To check it through a single step, an annotation of a remaining w binder can change only past its fixed first domain Kᵢ. A live reference w tⱼ uses the normal tⱼ and a variable until the binder for w is consumed. All other operands are used only inside ignored fields, or passed to the corresponding binder and thence into such fields. Indeed the only source variables used in E are g,k, and in the inner supply each variable occupies just its own position. Neither the earlier annotations nor any erased operand is substituted for one of the two distinguished variables. Consuming a relevant w binder replaces each live use w tᵢ by a wrapper of the displayed form, including live uses inside an inner operand. Reducing a wrapper deletes one link. No other step can affect the displayed expression. In particular each r reduces only towards a variable, never to a lambda in function position. An unfinished inner block is never in function position with further outer operands beyond its own, since it is inside the body of the outer block until that block is consumed. This verifies the description also for reductions under the remaining binders.

A surviving block binder or wrapper has a whole Kᵢ, hence one of the prohibited introductions. If none survives, the two chains give just k and g. The only possible result is E. By strengthening, this E still has no R typing in the extension of Γ. This proves the converse and the equivalence.

In particular, in the family of sets of free variables of R-sorted reducts of a given R-sorted T, existence of a member **contained in the intersection** of any two members is equivalent, as a uniform assertion, to EP. The positive implication follows as above by confluence and the negative one already uses just two optional variables and a term with a normal form.

## Eighth test. Which sets of arguments can be required?

Under failure of EP **every nonempty upward closed family** of subsets of {1,…,n} occurs in test three, in both rows for the same B. The body B itself has an R sorting before specialization, and the displayed subject contains no lambda with body any of the xᵢ. Thus the incomparable demands can arise solely from choices in the implicit assignments. Here a subset lists the protected inputs, those outside I.

First fix a nonempty set C of indices. We want the single requirement that at least one index of C is protected. Iterate the construction of test seven, one layer for each index of C in any fixed order, with σ on the outer layer and identity on all others. Write T(x) for this expression. The reductions retain any one chosen layer by deleting all others, using the two substitution identities of test seven repeatedly. That remaining layer has an R sorting using just its own variable from the list. Every reduct containing none of the corresponding literal introductions is E. Indeed the same spine description applies by induction on the number of layers. At each inner level its two distinguished operands after stripping their initial lambdas are references at the preceding level, with any intervening wrappers. A consumed binder replaces the reference by that level's wrapper, with the preceding reference or variable inside. At no stage does an irrelevant variable enter either chain.

Abstract the x's **within the declarations**, using a fresh list y of n variables of type X. Over X:e,x₁:X,…,xₙ:X form the following body, with ΠΓ binding all the target locals, weakened past the parameters.

    F = Πy.T(y)
    H = Πy.(e → T(y)) → e
    B_C = ΠΓ.Πf:F.Πh:H. h x₁ … xₙ (λd:e.f x₁ … xₙ) .

All the products needed for these declarations exist by the mixed rules. Formation uses T(y) at the fresh list, so does not force any of the original marks. For any i in C, type the spine f x₁ … xₙ at T(x) and then at its reduct with only layer i retained. Sort that last assignment as above and introduce at d. The assigned final input domain of h x₁ … xₙ reduces to the required arrow. This proves B_C:e by R, avoiding all original indices besides i. In particular the written use of xᵢ as an operand does not itself require a mark.

Conversely let any reduct of B_C have an R proof at e avoiding every index of C. Invert to the lambda at d, which is still present with the same body since the displayed final application is normal. Every assignment of its body is below T(x). Indeed the declaration of f is a reduct of F, and any application along the spine just substitutes the corresponding xᵢ into a remaining product reduced from the indicated one. Assignment reductions preserve the bound. The introduction premise therefore gives an avoiding sorting of some reduct of T(x). A written introduction λd′:e.xᵢ in that reduct would force the very step to be avoided, by inversion down the written subterm. Hence the reduct is E. This is impossible even in the changed context. Drop d,h,f by strengthening, restore the original Γ one declaration at a time by supplying its variables at the reduced declarations, and remove the unused parameters by strengthening. For this last step X and the xᵢ can be placed **after** Γ by renaming and weakening the declarations, which do not use those parameters. Equivalently use exact R substitution of e for X and each xᵢ, leaving Γ unchanged. This gives the excluded R typing in Γ.

For any nonempty upward closed family use a finite conjunction of these requirements. For each maximal excluded subset take its complement as C. It is nonempty, since the full set is allowed. Combine the B_C by nondependent arrows ending in e. The empty conjunction is e. Formation gives the proofs whenever all clauses are met. At any reduct each domain still gives its own R sorting by inversion. Each such actual sort is e by isolation and ordinary subject reduction. Extra earlier arrow binders are unused. In the preceding impossibility argument restore Γ first. Move Γ before the entire prefix by a declaration-preserving renaming, possible because Γ is independent of the parameters and previous arrows. Then remove the prefix newest first by strengthening at E. This uses no inhabitants of the additional arrow domains. This proves the classification, including n = 0.

By test three the same family describes what succeeds on **every** uniform supply with the indicated protected indices, both for literal sorting and for existence of a sorted reduct. For example, a requirement of at least one of two indices has no individually necessary index.

## Limits and next question

These arguments are informal. The verification of C089 and C096 is used as stated. No new kernel result is claimed. Independent static review covered the supply and inverse construction, reflection at a nonfunctional application, the comparison, the two layers of test seven and the realization in test eight. The forward lemma now permits one choice of sorted assignment per protected actual. The spine invariant was corrected to include an unapplied binder's **decoded reference** w t as well as the final variable at the end of a chain.

The construction is conditional throughout. It neither supplies a failure of C089 Seven nor proves that the two variables can always be removed together. In particular the [paired binders](2026-12-14-head-test-limit.md) and the [two-branch head test](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation) have not been shown to realize the demand in test seven. The [printed rule](../research/claims/C001.md) remains refuted separately.

The new question is whether a variable whose **only** role is to survive in annotations of still available binders can be removed while retaining some sorting. The two reductions of test seven can remove either variable. If every R proof of a sorting of a reduct has to retain at least one, what stops the two proofs from being combined at their first different dependent returns? Confluence alone combines the subjects but gives no accompanying R typing.
