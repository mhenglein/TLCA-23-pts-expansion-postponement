# Naming open terms in a typing proof

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7727966208) · [Problem](../research/problem.md)

**Result.** For a fixed projection on [simple inputs](#fifth-test-all-simple-inputs-work), every use carries through. For a polymorphic argument with an exact normal proof, [the finite inspection](#eighth-test-where-the-dependency-matters) either proves the comparison or shows it equivalent to historical EP. The decisive occurrence can be [absent from the written body](#why-inspecting-the-subject-alone-is-insufficient). EP is open.

## Plan before investigation

The [application construction](2026-12-15-erasing-an-operator-in-a-spine.md#fifth-test-type-the-program-generically) uses literal representatives of the leaves under binders. Can an auxiliary normal context supply those representatives, even of an arbitrary lambda with a nonnormal body? Try hiding R-typed expressions behind fresh heads. Require typing in the auxiliary context **before** replacement, then try to transport the proof by interpreting a whole application of each head at once. The first risk is the same function used at different assignments. The second is substitution of two arguments with a dependency between them. Check the implications at [C089](../research/claims/C089.md), [C096](../research/claims/C096.md) and the original dependent call. Pivot within eight unsuccessful tests.

## First test. A symbol for an open body

Use any PTS. Fix R-valid contexts Δ and Γ. Declare certain free variables of Δ to be symbols with arities n. Use a grammar in which each symbol c is used as c t₁ … tₙ, with all arguments in the grammar. The whole application can itself be a function. Include all nonspecial variables, sorts and the ordinary constructors. Binders introduce nonspecial variables. Arity zero is permitted.

For each symbol choose a body b over Γ with n additional formal variables. Interpret a whole use by

    π(c t₁ … tₙ) = b[πt₁,…,πtₙ] .

Choose images in Γ for the other variables of Δ. Extend under binders keeping the new variables, acting structurally otherwise. This differs from the [fixed names](2026-12-15-normal-names-for-declarations.md#first-test-invert-whole-names) in two ways. Arguments are arbitrary terms and replacement performs the displayed substitutions **immediately**, even when argument images are not normal. The body can use its formal variables any number of times.

The head and arity determine the parse uniquely. The grammar is closed under substitution for nonspecial local variables, with π commuting with such substitution. At a symbol use, compose the substitutions into b and use freshness. The grammar is also closed under reduction, and π takes reductions to reductions. A symbol with its arguments has neutral head. Steps in the arguments can be repeated at every copy in b. All other cases use compatibility and the substitution equation. New redexes after interpretation need not be contracted.

Assume the following data, using declarations weakened into Δ.

* For an ordinary variable of Δ its declaration is in the grammar and its image has the translated assignment by R in Γ.
* For an arity n symbol let its declaration be Πz₁:D₁.…Πzₙ:Dₙ.B. Require all displayed fields in the grammar. In this first version each Dᵢ is normal and independent of the earlier z's. Require R sortings for the πDᵢ and the R typing b:πB under Γ,z₁:πD₁,…,zₙ:πDₙ. The result B may depend on all the arguments.

Then for any Δ ⊢R m:T with m in the grammar, the assignment is in the grammar and Γ ⊢R πm:πT. This holds also with additional local declarations in the grammar and their literal translations in the respective valid contexts.

**Proof.** Use the proof induction of whole-name inversion, with validity at the root and lookup available throughout. At a whole use invert its application spine back to the declaration. Assignment reductions may occur at every prefix. Each argument tᵢ has R type Dᵢ because the corresponding input, even after substituting previous operands, is still that normal Dᵢ. The resulting assignment reduces from B[t₁,…,tₙ]. Both claims follow by induction on the spine length, keeping the entire remaining product as an upper bound by reduction. Use the smaller proofs on the arguments and weaken the given typing of b as necessary. Exact R substitution yields the required typing by the substitution equation, followed by the translated assignment reduction. No sorting of B after instantiation has been assumed.

Use ordinary lookup at all other variables. Application above a symbol use works as elsewhere, since a product on the assignment side parses structurally. At abstraction inspect the formation premise to get the smaller domain sorting, then the body to see that its assignment parses, then transport the entire formation and introduce. Formation itself uses both original sorts and extends with the translated declaration. This completes the induction, with assignment reduction accounted for by preservation of reductions.

## Second test. One function, many uses

For instance work in ★, with A:★ by R and x:A ⊢R B:★ over Γ. Suppose g has R type Πx:A.B. In the normal auxiliary context use

    X:★       Y:X → ★       f:Πx:X.Y x .

Use X as an arity zero symbol for A, Y as an arity one symbol for B, and f as an ordinary variable with image g. This is permitted even if Πx:A.B is not normal. The declaration of f translates to **exactly** Πx:A.B. Interpreting Y merely as the term λx:A.B would instead give Πx:A.(λv:A.B[v/x]) x, an expansion which g need not have in R. Separate applications of f can produce results at unrelated instances of B. A proof by R at any one of them translates exactly. For distinct R assignments to the same g one may use different f's with the same image, checking their data separately. A generic calculation that needs the two f's to be convertible must still justify this in Δ.

If Γ,x:A ⊢R b:B we can also use a symbol c:Πx:X.Y x for b. Then c t translates to b[πt/x]. In particular b can be a lambda and depend on the current argument inside its annotation or body. No normality of b or B is necessary. With several independent input types one may replace X by their whole telescope, even if the output depends on all the arguments.

At a function taking just one X the issue of a first **product** in its output has not been bypassed. For example with A = ★ and B = ★ → ★, ordinary g ★ has a product assignment. But in the generic context with u:X the expression f u can have only assignments convertible to Y u. That variable head cannot expose a product. If desired, here we can instead give f the literal declaration Πx:X.★ → ★. This change is sound precisely because we have verified that product in the given assignment.

## Third test. A dependency can change the assigned type

In ★ let Δ contain

    Y:★ → ★       d:Y ★       c:ΠX:★.Πy:Y X.Y X .

Interpret Y at arity one as its formal argument and c at arity two as the second formal argument. Interpret d by a variable u:★ in Γ. The bodies have the required R assignments in their own extensions. But take L = (λx:★.x) ★. In Δ,

    c L d : Y L

by R. Reduce just the input domain for d. The claimed exact translation would give u:L in Γ, impossible by variable inversion. The written domain Y X is even normal and has no applied occurrence of X. The step was **inside the supplied argument**. This control does not refute recovery up to conversion or the historical rule.

More generally take as symbol the second projection

    c : Πr:(U → e).Πy:r b.r b

with fixed closed normal b:U by R and U:e closed and normal by R. The interpreted body is just y. Consider one particular r and one z with z:V and r b ↠ V. Take r closed and normal of R type U → e, and V closed and R-sorted. The constant use c r z has R assignment r b. Every R assignment of that use reduces from r b. We ask when this **whole use** can be replaced by z. Both the use and its replacement are normal. They may be further applied or passed as arguments.

## Fourth test. An exact test for the fixed use

Keep the projection assumptions and work in the mixed tables. For the normal-context statement also require V normal. Allow an arbitrary further R-valid context after c,z in which c is not used, and give z the same declaration after dropping c. One may take z before c. Use only the fixed whole name c r z in the subject, weakened where appropriate. Its replacement commutes with substitution at all later binders and preserves reduction.

If

    r b ⪯ V

in the empty context, **every** R typing of such a subject translates to an answer at the translated assignment, using z for c r z. In fact every assignment to the name is below r b. The comparison weakens, using ordinary weakening, and cuts on the left. The [comparison version of whole-name inversion](2026-12-15-erasing-an-operator-in-a-spine.md#sixth-test-use-a-comparison-at-a-whole-name) applies with all other variables unchanged. An answer suffices for an actual typing and gives a literal sort whenever requested. A sorted assignment can be recovered too by applying the answer to the translated sorting.

Conversely, with no later declarations, requiring the answer for just c r z at r b forces r b ⪯ V **in the context with z:V after dropping c**, since z has only reducts of V as assignments and the right side may expand. This forces the empty-context comparison if V has a closed ordinary inhabitant, by supplying it for z. The sufficiency result does not need such an inhabitant.

## Fifth test. All simple inputs work

Take U to be a tree of literal sorts and nondependent arrows, with the required ordinary sorting. The fixed-use comparison of the fourth test always holds in any PTS admitting these data. This includes arbitrary arrow order. Compare the larger class of simple assignments in [C090](../research/claims/C090.md#1-two-sufficient-conditions). We need a comparison **after arbitrary later arguments**, not just cofinal sorting at the input.

First, in a fixed context every T ≡ L ≡ V with L such a closed simple tree gives T ⪯ V. Use all such pairs. Ordinary substitutions and left reductions preserve them. For any R sorting of T, ordinary subject reduction gives L exactly that sort by normality. A tree of sorts and arrows takes any of its ordinary literal sorts by R in a valid R context. Indeed at a literal sort use axiom generation and at an arrow use product generation and induction at the two literal sorts. Hence reduce V to L and continue. At a product on the left, L must be an arrow and V reduces to it. The returns still compare with the closed remaining tree, by injectivity and substitution. This proves the comparison.

Second, a contraction with annotation convertible to such an L gives a forward comparison on any D-typed expression containing it. Regard the redex in its own context as a C112 origin. In every ordinarily substituted instance the written domain and the actual assignment from R application inversion compare by the first paragraph, since both convert to L. The exact C112 substitution of an answer gives Returns. Use [the marked-step calculation](2026-12-15-moving-a-product-through-a-call.md#contracting-copies-of-an-application) with this origin. That calculation uses only Returns and ordinary typing for this implication, in any PTS.

### Which contractions can occur?

In a D-typed term call a redex simple here when its lambda annotation is convertible to a closed simple tree and the redex has **some** D assignment convertible to a closed simple tree in its local context. This property of all redexes survives one step of reduction.

* An existing redex whose components change keeps the two conversions by ordinary subject reduction, ordinary change of declarations and substitution. This includes residuals copied from the operand, with weakening. For those inside the body use the ordinary assignment at the written binder when supplying the operand.
* A substitution creating a redex at a variable in function position supplies a literal lambda there. Before substitution the variable had a type convertible to the closed simple annotation of the contracted redex. Generation at its immediate application makes that simple tree an arrow. After substitution, generation of the supplied lambda at the arrow gives the required domain conversion. The application has the corresponding simple return up to conversion, since the original variable application had that assignment up to conversion before substitution.
* A contraction releasing a lambda to the left of a pending operand uses the simple **result** typing. Ordinary subject reduction gives the released lambda an assignment convertible to that simple tree, which must be an arrow. Its written annotation converts to the domain. To obtain the immediate application's simple return, use the released lambda at that product, joining its domain by ordinary conversion with the operand's type from the existing application. More explicitly, inversion at any other product assignment of that same lambda gives a domain convertible to the very same annotation. The domain has an ordinary sorting by formation inversion. Thus the operand types at the desired domain even in a nonfunctional system.

These are all creation sites. The argument uses local ordinary typings, restored under context conversion if enclosing annotations change. In particular it has not inferred uniqueness of ordinary result types.

In r b the two terms are normal. If the root is a redex its annotation compares to U and its result has sort e as assignment. All steps from r b therefore use annotations of the indicated kind. Use the second paragraph on each step of the given path to V and compose. This proves the claim **without** a termination argument. The same proof works from any D-typed r b satisfying this initial condition on its redexes.

## Sixth test. Fixed normal terms suffice at a dependent input

The following test in Ω⁺ is equivalent to historical EP for all specifications. Separately in ★ it is equivalent to EP there. Write

    P(X,x) = Πk:((e → X) → e). k (λd:e.x)
    U = ΠX:e.X → e
    b = λX:e.λx:X.P(X,x)
    r = λp:U.ΠX:e.Πx:X.p X x
    V = ΠX:e.Πx:X.P(X,x) .

All four terms U,b,r,V are closed and normal with the required R typings, V:e. Take the **fixed normal declarations**

    z:V        c:Πp:(U → e).Πy:p b.p b .

Allow an arbitrary older R-valid context and further R-valid declarations not using c. Ask whether replacing the single whole name c r z by z in a normal R-typed subject retains **any R typing**. All occurrences of c there must be in that one name. For a related test allowing nonnormal subjects one can restrict to

    λd:e.(c r z) A a

without requiring A normal. A normal-subject version with a different placement of the arguments is given below. The fixed comparison r b ⪯ V in the empty context is likewise equivalent to the corresponding EP.

### Proof using two application requests

EP implies comparison by [C112](../research/claims/C112.md#the-comparison), since r b ↠ V. A comparison implies typing after erasure by the fourth test. On failure, take in some R-valid Γ

    A:e        a:J         A ↠ J

by R with a normal and λd:e.a having no R typing. We may take a = g e by [C079](../research/claims/C079.md#one-root-contraction-suffices), using the mixed construction as in [the earlier check](2026-12-15-testing-the-first-supply.md#fifth-test-can-we-also-identify-upper-with-handling-at-g). The prefix Γ can be arbitrarily long.

Move the comparison to Γ by ordinary weakening. On the left take the reduct

    ΠX:e.Πx:X.(λv:X.P(X,v)) x .

Its right partner V is normal. Apply first at A and then at a, using ordinary conversion to type a at A. The left return (λv:A.P(A,v)) a has R sort e. Indeed P(A,v) has that sort under v:A. Reduce the assigned input to J to apply to a. The right return P(A,a) has **no R-sorted reduct**. Only the annotation on k can change. Any R sorting of any reduct would give a typing of λd:e.a there by inversion. Drop the unused k by strengthening. Thus even a request for the first sort after those two applications cannot be answered.

For the typing test use λd:e.(c r z) A a in the enlarged context, with fresh names. Give c r z the left product above by reduction. Reduce the domain for a to J leaving the return unchanged. The assigned return has the indicated R sort e so introduction works. After replacing c r z by z even **a reduct** of the subject would force an R-sorted reduct of P(A,a). Indeed the head z stays a variable and all assignments of the application reduce from P(A,a), including if A was reduced first. Remove the unused d by exact substitution of e. Place z and c **after** Γ and drop them by strengthening on the reduct of P(A,a).

### Normal source and normal target

Use the following declarations in order over Γ,z:V,c as above, with t a fresh variable for the last one. Write

    L = (λv:A.P(A,v)) a
    D(s) = Πk:((e → L) → e). k (λd:e.s A a)
    t : Πs:(r b).D(s) .

The new declaration does not mention c or z. Its R sorting follows from L:e and s A a:L under s:r b as above. This time the actual rewrite is

    λd:e.t (c r z)        to        λd:e.t z .

Both terms are normal and fixed, including the closed r. The first has an R typing. The input c r z has assignment r b **exactly**, so the assignment D(c r z) of the body is sorted by R substitution. After erasure the argument z is still accepted by reducing the domain of the assigned product of t to V. But every assignment of t z reduces from D(z), by inversion at t. Thus an R typing of the second lambda would give an R sorting of a reduct of D(z). Drop the unused d and t. The inner k retains its application and the inner lambda retains the variable-headed z spine. Invert that application and strengthen away the unused k to obtain an R typing of a reduct of λd:e.z A a. This is impossible by the preceding proof.

The comparison in the empty context suffices for this erasure even with arbitrary older or later declarations of the indicated kind. Indeed it weakens to any R-valid prefix. Thus already the last **fixed normal rewrite** with just that one occurrence in the subject is equivalent to the corresponding historical question. It is not a β rule at c, which is a variable.

## Seventh test. Cut the comparison at a single identity

There is a slightly smaller fixed comparison. Put

    V′ = ΠX:e.Πx:X.Πk:((e → X) → e). k (λd:e.(λv:X.v) x) .

Then V′ ⪯ V in the empty context is also equivalent to EP, in each of the same two systems. Both types are R-sorted, with a single redex in V′. On failure give exactly the same two inputs A,a. In the left return (λv:A.v) a has assignment A despite the use of J as input, so the return has R sort e. The right return is still P(A,a). The same contradiction follows. Conversely use EP and C112. In contrast to [C106](../research/claims/C106.md), there is no predicate parameter in this comparison. It concerns two **specified** calls, the second on a normal argument, followed immediately by one sort request.

More precisely, on failure any comparison strategy from V′ to V can be defeated by ordinary weakening, these two application requests and that sort request. No reduction of the left member is needed. The first input can itself be required to have a normal form. Use the actual failure of [C089 Seven](../research/claims/C089.md#tests) in its R-valid target Γ₀, with the notation of [C096](../research/claims/C096.md#where-the-bad-step-would-be). Put

    A = (λZ.E) σ          J = Eσ = E
    g′ : (λZ.e → E) σ     a = g′ e .

The head calls give the exact R sorting of A and the new declaration by domain joins. A reaches J by head steps with a normal endpoint. Every R assignment of a is below J by first-product factorization. Here J is already normal and has no R typing, also after adding g′ by strengthening. Thus λd:e.a has no R typing. This supplies the same attack in Γ₀,g′ with the arbitrary lower bound on |Γ₀| retained. The right comparison term V is normal, and all the declarations just added in this paragraph have normal forms. No normalization of the original Γ₀ declarations has been used.

This sharpening also applies in the sixth test. Even the added declaration of t has a normal form in this example, since L normalizes to P(J,a) and a is normal. Normality of the argument in the second call does not make its assigned type R-sortable. The earlier calls that supplied its declaration need not have occurred in a normal context.

## Eighth test. Where the dependency matters

Here is a **classification for an arbitrary normal body with an exact normal proof**. Use ★ or Ω⁺ as before. Fix

    X:e, x:X ⊢N B:e .

Use N for a proof by the common rules with normal subjects and assignments throughout, using only e as sort. The context is just the two displayed variables. Use lookup at the actual declaration, formation with two sorting premises, application with exact product and domain, and introduction with premises for the body, its annotation's sorting and its assigned type's sorting. Thus the proof includes the sorting of the body assignment at each lambda. No other context validity proofs enter the tree. One may pass to this presentation using weakening and inversion at the introduction product. Replace P by B **throughout the sixth test**, using

    b = λX:e.λx:X.B              V = ΠX:e.Πx:X.B

and leaving U,r fixed. Use B(A,a) for the simultaneous substitution.

Inspect the finite proof, including those sorting premises. Mark every introduction whose entire body is the distinguished x, weakened to its actual scope. The annotation of that lambda is immaterial. Occurrences of x inside an application argument do not by themselves give marks.

* If no mark occurs then r b ⪯ V. The normal projection rewrite of test six works for this B, with answers even on arbitrary uses of the fixed whole name.
* If any mark occurs then r b ⪯ V is equivalent to the corresponding historical EP. So is the single fixed normal projection rewrite for that B. The same two application requests suffice on failure.

The second alternative is conditional. We have no negative instance of the comparison. Here is the proof.

### What survives in an instantiated proof

In an ordinary target Γ take A:e by D. Consider either of the two interpretations σ below.

1. Replace X by A. Keep x as the newest variable v with an R-sorted declaration L below A, over R-valid Γ.
2. Replace X,x by A,a in the failure construction of the seventh test. Thus a is normal neutral, has ordinary type A and every R assignment of a is below A, even after weakening.

Write Δ for the actual base after these choices. In both cases the images give an ordinary substitution. Under subsequent binders permit the new declarations to be any reducts of the instantiated declarations, with the extension R-valid. Ordinary conversion preserves the original ordinary judgments there. For each N judgment m:T under these binders, suppose a reduct m′ of mσ has **any** R typing. Then

1. every resulting assignment reduces from Tσ, with one exception below,
2. each child judgment of the N inference has an R typing at a reduct of its instantiated subject, allowing the indicated extensions,
3. in case 1, if the N proof has no mark, we can take an R proof at the given assignment in which no introduced lambda has entire body v and no application has immediate function v, including in the needed sorting premises.

**Exception.** When m = λΞ.X, allowing an empty block Ξ, its N assignment is ΠΞ.e. The actual assignment has the form ΠΞ′.Q, where the fields of Ξ′ reduce from their instances and Q is weakened from Γ and convertible to e. The terminal Q need not be literally e. For instance at X take A = f e with f:Πu:e.(λz:e.z) e. It has R sort e, but also the unreduced return as an assignment.

For the third assertion use the same presentation of proofs with lookup and no extra context validity subtrees, now allowing assignment reductions.

Prove the assertions together by induction. First note that X and x cannot be applied in any subject of the N proof. Their types e and X cannot be products. Every application in a normal subject has a variable head. Thus no step of the instance can cross a boundary of the original constructors, except that a variable image can reduce internally. At any application node the head variable is unchanged, with this remaining true after reducing the operands. In case 1, a reduct of an instance can be literally v only at the original variable x. Reducing a copy of A cannot introduce v.

* At e, or a product, any R assignment is a literal sort by inversion, hence the original e by ordinary subject reduction and [isolation](../research/claims/C099.md#proof). At the product invert the formation at the two reduced fields and use induction in their scopes. At X any R assignment Q of a reduct of A converts to e by isolation. By strengthening and agreement the whole typing comes from Γ, including its assignment. Weaken that proof, so in case 1 there are no hidden applications or introductions using v there.
* At x use the stated bound or variable inversion. Other variables use lookup at declarations reduced from their instances. In particular an assignment of a later variable may contain v without the variable lookup requiring any sorting subproof at that use.
* At application invert at the actual function and operand. By induction the assigned product reduces from the original instantiated product. The exception cannot apply to the function, which is neither X nor a lambda. Its return at the actual operand therefore reduces from the original return at the original instantiated operand, using also reduction of the operand itself. This gives the bound through any final assignment reduction. Induct on both children. The function cannot be v by the head observation.
* At introduction invert at the actual annotation and body. Obtain the R sorting of the annotation, the body typing and the sorting of **its actual assignment** by inverting the introduction product before assignment reduction. In the ordinary case of assertion 1 the body induction bounds that actual assignment by the instantiated N assignment. Thus its sorting is precisely at a reduct of the subject in the N sorting premise. Induct on that premise and on the domain. The R assignment of the whole lambda reduces from the instantiated N product by the annotation reduction and the body bound.

  In the exceptional body case, invert the actual sorting of ΠΞ′.Q down its products. Match each domain premise with the corresponding one for ΠΞ.e by induction, since each domain was reduced from its instance. At the terminal e of the N proof there can be no mark. Its instance has the axiom typing. For the **actual** terminal Q use its given sorting, strengthened to Γ and weakened back, so it introduces no uses of v. This also gives an R sorting of a reduct of the whole N premise ΠΞ.e for assertion 2, by forming ΠΞ′.e with the domain sortings obtained and mixed rules. Rebuild the actual formation with its own rules for assertion 3. The exception passes through the new lambda and through any subsequent product reduction, since a reduct of Q is still weakened from Γ and convertible to e.

  In both cases use induction at the annotation. In case 1 a lambda with body v at this node would have been marked. Reassemble the proofs at the given assignments.

In particular the recursion covers hidden sorting proofs that arise only **after** inferring a return. It did not assume that a chosen sorting of an arbitrary reduct transports along a further reduction.

### The unmarked proof gives an answer at every residual call

In case 1 take an actual Γ ⊢R d:W with L ↠ W. In an R proof under v:L satisfying assertion 3, substituting d preserves the **exact instantiated assignment** of any subject other than v. At v itself it gives an assignment convertible to the required one. Prove this with additional declarations above v, translating those declarations literally whenever the extensions are R-valid. At an application the function is not v, so has its exact product. If the operand is v, join its compatible assignment with the domain, reducing only that domain in the product. Apply keeping the exact instantiated return. At a sorting premise on v a compatible assignment reduces to the requested literal sort. Formation and introduction therefore give valid translated extensions. An introduced body cannot be v, so the induction supplies its exact assignment as well as the two sortings. Lookup and assignment reduction follow directly, retaining the comparison in the exceptional variable case.

Use C112 at the origin

    X:e, y:X ⊢ (λx:X.B) y : e .

At any R-typed instance after an ordinary map, its written domain L reduces from the image A of X, its open body reduces from the instance of B with x still a variable and the actual d has some assignment W below L. These reductions need not agree on any copies. Invert the introduction and use case 1. The open body has an R assignment convertible to e by isolation. Reduce it to e. The preceding substitution gives the actual contractum R sort e. Any R assignment of the original application converts to e by isolation, so compares to e by the first paragraph of test five. Thus Returns holds with the **actual** instance, including when d is a lambda.

Contract the first step of r b by the closed normal annotation U. Indeed all its images are normal so the same marked-step calculation as in the fifth test applies. In the result contract the call of b at X by the annotation e. This leaves exactly the displayed origin under the two products. Use Returns there to finish the marked comparison. Transitivity gives r b ⪯ V.

### A mark forces the bad sorting

In case 2 suppose a reduct of B(A,a) had an R typing. Follow assertion 2 down the N proof to a mark. The corresponding lambda has a reduced annotation but still has body a by normality. An R typing of this lambda supplies an R-sorted assignment of a in the extension. Strengthening and agreement remove **all** the additional declarations from both judgments since a comes from Γ. Thus λd:e.a would be R-typable in Γ by the mixed rules. This contradicts the seventh test. Consequently no reduct of B(A,a) has any R typing.

On the other hand L = (λv:A.B(A,v)) a has R sort e. Use exact substitution of A:e in the original proof before supplying the second argument, and then join at J. The two challenges and the proof with the declaration of t in test six apply verbatim, with this L and B(A,a) in place of the former returns. This proves both equivalences, without a normal-form assumption on the old context.

### Why inspecting the subject alone is insufficient

For a positive example take B = Πg:X → e.g x. Its normal proof has no mark. For a negative-side example use P of the sixth test and take

    B = Πg:(Πy:X.P(X,y)).
        Πt:(Πy:X.(e → P(X,y)) → e).
        t x (λd:e.g x) .

The written uses of x are just operands. The displayed P's use their own y. But g x has exact N assignment P(X,x), and the introduction at d requires **sorting P(X,x)**. This proof contains a mark at λd′:e.x. All intermediate assignments are normal, so the example meets the exact hypothesis and the second alternative applies.

## Remaining question

The arbitrary syntax of the interpreted open bodies creates no problem with independent inputs in the first test. In the dependent projection the type of the second input is the only place where earlier computation can change the required assignment. For the particular polymorphic type of test eight a single leaf in a proof is decisive. This result also explains why cofinal sorting of the entire product is insufficient. The two later inputs reactivate a demand that was invisible before specialization.

Can an unsortable assignment persist when the first input A above has a normal form, the second is just g′ e, and the demand is traced **through the proof of that assignment** rather than the generic program? The proof analysis above uses exact normal derivations. Its induction does not extend directly to an R application whose function type becomes a product only after reduction. This leaves the [C089](../research/claims/C089.md) transport question and the ordinary [two-branch test](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation) open. Historical EP and Six remain open. The [printed rule](../research/claims/C001.md) is separate.

These are informal proofs. Independent review checked tests 1–5, 6–7 and 8. The last review caught the incorrect inference from an assignment convertible to e to a literal assignment bound by e. The exception at X and at lambda chains ending in X, and the use of comparison at the residual call, are repairs checked in review. No kernel result is claimed.
