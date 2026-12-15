# Requiring all requests at a type argument

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7747332718) · [Problem](../research/problem.md)

**Historical EP remains open.** Demanding handling at a sort admits the earlier projection, including all its dependent uses. [One fixed higher-order function](#third-test-all-arguments-can-handle-and-the-level-two-question-is-still-exact) still tests historical EP at level two, even with [normal inputs meeting arbitrarily many finite levels](#fourth-test-impose-any-fixed-number-of-levels-on-the-normal-probes). On the positive side, [test seven](#seventh-test-use-the-actual-returned-assignment-in-c087) extends the two normal argument classes of C087 to replies on the applied subject at its dependent assignment, in arbitrary specifications.

## Route before investigation

The [fixed projection](2026-12-15-which-computations-need-the-argument.md#eighth-test-one-fixed-projection-at-level-two) would be safe if its first argument passed every index of the test. That argument has a sort as assignment, so it can never expose a lambda. Require all requests there, then extend the requirement to all arguments if possible. Test which applications incur a new obligation and whether it can be discharged exactly. Compare [C033](../research/claims/C033.md), [C089](../research/claims/C089.md), [C092](../research/claims/C092.md), [C105](../research/claims/C105.md), the [fixed head problem](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation), [paired binders](2026-12-14-head-test-limit.md) and the simultaneous [R2 work](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7746986860). Use arbitrary local contexts. Pivot after at most eight unsuccessful attempts.

## First test. Demand handling at some domains

In any pure type system use the [finite trees of requests](2026-12-15-which-computations-need-the-argument.md#third-test-charge-the-contraction-in-a-request-for-an-r-typing). In a request m ⇒ₙ u take a prefix of k ≤ n weak-head contractions, then keep the constructor and use the remaining allowance n−k in each field independently. Every compatible reduct is a request at some level. Write Hₙ(m,T) when each such u has a further reduct w with R assignment some reduct of T. H means Hₙ for every n, or handling. All terms are ordinary terms and the ambient context is R-valid.

Select a class C of raw expressions considered as types. Require it invariant under conversion and fresh weakening, in both directions. Consider especially these three choices.

* No types.
* All types with no product reduct, which include all sorts.
* All types.

Call a domain selected when it belongs to C. Use the following version of the [finite test](2026-12-15-which-computations-need-the-argument.md#fourth-test-an-application-with-no-unbounded-argument-condition). Say m:T passes at n when it has that ordinary typing and, in the current context and every R-valid extension, the following hold.

1. Hₙ(m,T).
2. If m reaches a first lambda λx:L.b in k head steps, use any ordinarily sorted product Πx:D.B convertible to T and any j with k+1+j ≤ n. For every ordinary a:D passing at j, require b[a/x] to pass at j at B[a/x]. **If D is selected, require this only of inputs a which also handle at D.**

In the rest of this note “passes” uses this version, with the chosen C fixed. The test recurses only at smaller levels even when all domains are selected, since H is independent of passing. The proof of [assignment invariance](2026-12-15-which-computations-need-the-argument.md#fourth-test-an-application-with-no-unbounded-argument-condition) is unchanged. H itself transfers to convertible assignments by joining the assigned types. It persists through extension because the requests on weakened terms correspond to weakened requests, and replies weaken. Passing is downward closed and persists under extension. With the first choice of C we recover the original Kₙ.

**Application.** At an ordinary application f a with f:Πx:D.B, to pass at n the following suffice.

1. The function passes at n.
2. The argument has Hₙ at D.
3. If f can expose a lambda in k < n head steps, the argument passes at n−k−1. In this case, if D is selected, it must also handle at D.

In the third item “must” specifies a premise of this sufficient test. The proof is the same split on consumption as before. For a request keeping the last operand, use Hₙ on both components. For either a request consuming it or a clause 2 test of the application, use the argument just at index n−k−1 with the actual k and invoke the function test. The extra premise is used only here. The head length does not change after weakening, and all the premises persist in extensions. At zero this argument always needs only the two H₀ replies.

**Limit of the new premise.** Assume e:e and (e,e,e). With the second or third choice of C the projection λX:e.λy:X.λd:e.y passes at **every** level at ΠX:e.X → e → X. Its first input U:e necessarily handles. Its one-input result handles by responding to any request on U with an R-sorted domain, as in the earlier projection proof. Given a second input v:U passing at j, the result λd:e.v has Hⱼ at e → U. Indeed use the Hⱼ reply at v, then request the actual returned assignment as a reduct of U and sort a further reduct at e. For the remaining clause 2 the supplied third input is ignored. Transfer the test on v at the smaller index into the extension and across the chosen convertible return. Product injectivity and ordinary conversion allow all the intermediate product choices. This proves the assertion even for U and v in a nonempty extended context.

## Second test. A sufficient condition when all nonproduct domains are selected

Use the second choice of C. At a type D with no product reduct, H implies passing at every level, for an ordinary typing at D. Indeed a head lambda of its inhabitant would force D to be convertible to a product, hence to have a product reduct by confluence. This is what allows a change to the proof under a binder.

Use the [ordinary proof presentation](2026-12-15-which-computations-need-the-argument.md#fifth-test-the-bound-variable-plays-two-different-roles). In a chosen derivation, distinguish some lambdas whose written domain **after every ordinary substitution** has no product reduct. In particular one can distinguish all lambdas with domain a literal sort. The condition is imposed in the local scope before the domain is extended. Call an enclosing variable temporary when it is bound by an undistinguished lambda. Initial variables and product variables are never temporary. Use the following two restrictions.

* At each lambda λx:A.b, the assigned type B in its introduction premise b:B contains no free **strictly enclosing** temporary variable. As before, x itself may occur.
* At each application f a using Πx:D.B, if a has a free temporary variable, require that under **every** ordinary substitution in that scope either D has a product reduct or f does not expose a lambda.

The second condition holds in particular for an application at a literal product domain. There is also a useful variation. In testing the second condition restrict to substitutions sending all enclosing product variables to pairwise distinct variables. Allow the other images to mention these variables and impose no freshness restrictions on those other images. This permits an entire variable-headed call with a product variable at its head. Put this restriction **only on product variables introduced in the traversed proof**, not initial variables, for which arbitrary all-level supplies will be used. Impose the same restriction in the first condition on distinguished domains if desired.

**Claim.** Under these conditions, after any ordinary substitution by images passing at all levels, the conclusion passes at all levels. The [exact subject conclusion](2026-12-15-which-computations-need-the-argument.md#sixth-test-keep-the-literal-subject) with the new subtree test and new all-level hypotheses also holds.

Here is the necessary change in the induction. Require passing at n for temporary names free in the immediate subject, and passing at every index for all nontemporary names. As before require ordinary typing throughout. All product variables are supplied by distinct fresh variables as they are introduced. At a distinguished lambda the actual in clause 2 handles by the choice of domain, product injectivity and assignment invariance. It therefore passes at all levels. At an undistinguished lambda it passes at the indicated smaller level. On a retained lambda the new variable passes at all levels in either case. This gives exactly the promotion needed for B on the actual assignment request, since earlier temporary names are absent there.

At application take the two subproofs at n. The extra H premise of test one, if needed, can be obtained by the argument subproof at every index. Indeed a specialized nonproduct domain and an operator exposing a lambda imply that the argument has no free temporary variable. No assumption about variables occurring merely in its assignment is needed. These observations complete the induction at all constructors. For the literal subject proof specialize the traversals just as in the earlier sixth test, using the present result for the assignment formation proofs. In that use each assignment proof starts anew.

Thus older sort parameters can be used inside later body assignments, including inside dependent codomains. There is a price when a finite qualification of a function is all that is available and its value is *passed to another application as part of a term at a nonproduct domain*. In particular having no product reduct before specializing D is not enough to justify a distinguished lambda.

## Third test. All arguments can handle and the level-two question is still exact

Write Ω⁺ or ★ as in [C089](../research/claims/C089.md), with the indicated sort e. Use the following fixed closed expressions. To keep H for handling, put

    D = ΠX:e.X → X           i = λX:e.λx:X.x
    F = D → e
    Q = λq:F.λy:q i.λd:e.y
    T = Πq:F.q i → e → q i .

All are normal, with Q:T and i:D by the common rules. In particular q i has the exact assignment e. Use **any of the three policies** of test one.

**Theorem.** Q passes at 1. Asking that Q pass at 2 is equivalent to historical EP in ★ when testing in ★, and to universal historical EP when testing in Ω⁺. In a failure we may require both actual probes to be normal, R-typable and to handle at their ordinary assignments. The second one can pass at every level. This is true even when we require handling at *all* argument domains.

For level one take any q:F passing at zero. Reduce it to an R witness at F, which is normal. The first return can now use the R-sorted reduct q′ i of q i as its binder domain and form both lambdas. This suffices for the zero check. At level two, for q passing at 1, the first return always has H₁. Indeed q i has H₁ by the application theorem. The argument i has H by normality and the common rules and passes at zero. For each request in q i take the resulting sorted reduct, as in the level-one proof. All choices of convertible products can be handled by assignment transfer as before.

### Place a normal supply in a probe

Take the same data Z,E,σ as in the [earlier projection](2026-12-15-which-computations-need-the-argument.md#from-the-normal-supply-test) and work in Γ,g:ΠZ.E. All names are fresh. Write

    L = ΠZ.e
    f = λz:L.z σ
    a = λZ.E
    q = λx:D.x (L → e) f a
    v = g σ .

This uses the call of [C092](../research/claims/C092.md) with the general open telescope data of C089. Empty Z means L = e and a = E. All displayed operands are normal. For z σ and g σ, join the argument domains as in the earlier proof. They have R assignments e and E(σ) respectively. The mixed rules give L:e and a:L, and f has R type L → e. The three applications headed by x give e with the written declaration D. Thus q has R type F by introduction, and the ordinary type of v can be changed to q i since

    q i ↠ f a ↠ a σ ↠ E(σ) .

Both q at F and v at q i handle. Each subject is normal, and the R types just obtained reduce from the indicated ordinary types. Also v passes at every level since it has no lambda head.

**q passes at level one.** For the only additional check, take any input u at D passing at level zero, in any R-valid extension. It has a reduct with R assignment D by normality of D. Substitute that reduct exactly into the R typing of the body of q. This gives the required H₀ at e. No bound on the further behavior of u is needed, even for the weakest policy. As throughout, arbitrary choices of the product assignment can first be brought back to the written domain, and the return transferred by conversion with ordinary typing.

Now Q passing at 2 allows q at level 1, then v at level 0. It demands a K₀ reply, in the sense of the current test, for λd:e.g σ at e → q i. This normal term must itself have an R assignment. The [checked extraction](2026-12-15-which-computations-need-the-argument.md#kernel-check-of-the-extraction-in-test-eight) yields exactly some R-sorted reduct of E(σ) in Γ. Thus C089 gives the conclusion. Conversely, under EP all ordinary judgments pass all levels, by the same induction on the index as for the earlier projection. This proves the equivalences, including with normal probes and arbitrary local length.

### Where did the price go?

The assignment of y in the innermost lambda is q i. Here q is bound by a strictly enclosing lambda at F, a product. The new rule for nonproduct parameters cannot be used on it. For the strongest policy one knows H on q itself, but H on **q i** is the request at issue. The first probe is already R-typed at a [polymorphic tree](../research/claims/C105.md). That result can type an exact substitution into an R judgment. It does not supply handling after arbitrary further reductions of the resulting subject.

## Fourth test. Impose any fixed number of levels on the normal probes

Suppose the historical property fails. For each prescribed r ≥ 1 we can require q to pass at r, still using just the level-two conclusion for Q. The same probes work for all policies in test one. They may depend on r.

We need a small observation on a spine. Let an ordinarily typed head h pass at n at the product assignment used in the typing. Suppose the i-th argument, counting from 1, handles at its required assignment. Additionally require it to pass at n−i if i ≤ n. Then the whole application passes at n. Apply test one repeatedly. To expose a lambda in the operator at the i-th use, at least i−1 steps are necessary since each of the preceding arguments has been consumed. Hence any extra level demanded is at most n−i. The intermediate assignments may be changed by ordinary conversion. The proof makes no assumption on how long it takes to expose their products.

Before the telescope Z in test three insert r dummy variables of type e and supply e for each. They are unused in Z and E. Recalculate L,f,a with this longer telescope and list. No dummy application is needed in v, since E(σ) remains the same. In particular q i still reduces to the same expression. We show that the recalculated q passes at r.

1. The new f passes at r at L → e. It is normal and has the exact type in R. For the input z:L passing at j < r, we need its spine at j. All operands are normal and handle at their respective ordinary assignments by the supply condition and joining their assignments. The first j can only be dummies e, which pass at every level. The spine observation gives the result.
2. The new a passes at r at L. It is a closed normal abstraction with the dummy lambdas first. After any i ≤ r of these arguments, the term with r−i dummies left is independent of all consumed values. It is still normal and has its remaining type by R. Induction on the number of dummies left gives passing at that number, using only the zero test for the original λZ.E. Transfer across arbitrary convertible choices as before.
3. The expression L → e is normal and R-sorted at e, so passes there at all levels. Use the spine observation on the body of q for any input at j < r. Its three arguments handle, and by 1 and 2 all their required levels hold. This proves the assertion for q since it too is normal and has its written R type.

If every level-two instance with these restrictions passed, the derivation of C089 in test three would go through. This is stronger than delaying a closed computation by inserting beta redexes in the first probe. Here there is **no redex in either probe**, including the annotations. All the delay comes in the use of a varying telescope. Nothing here establishes that **one** q can pass at every level and still work as a counterexample. Indeed this latter claim is false. The identity i passes at every level when nonproduct domains are selected, by test two. The first parameter X has domain e, the only older name used in the inner assignment. Thus q passing everywhere then makes q i handle by application at every level. This suffices for λd:e.v by the sorting argument of test one. For the other policies one can check i directly. Given U:e passing at j, its returned λx:U.x at U → U passes at j by replying to each domain request at j and returning any supplied argument unchanged.

## Fifth test. Keep just one free declaration and the same second probe

In fact in the above failure tests one can take q **closed**, g the only free name, and v = g e. One can append arbitrary unused R-valid padding or adjoin g after weakening into an arbitrarily long R-valid context of dummy declarations. The full unbounded local context of the original problem may be inside the closed expressions in this argument.

Suppose the appropriate historical property fails. We first find closed data

    W:e by R             W ⇝ e → J             J has no R-sorted reduct
    Z normal, E normal, Z ⊢R E:e, σ a closed normal supply, E(σ) ↠ J .

The head path to the displayed product stops immediately on exposure. There are two cases.

* If [ClosedSpecializes](../formal/FrontierResearch/NormalTelescopeSpecialization.lean) fails, use its Z,E,σ with lost J = E(σ). Put W = (λZ.e → E) σ. The mixed rules and the domain joins of test three give its R sorting at e. Its first head product is exactly e → J.
* If ClosedSpecializes holds, take the [closed crossing from C096](../research/claims/C096.md). In renamed notation there are R typings of A:e and x:A ⊢ C:e and of a:Y with A ↠ Y, such that J = C[a/x] has no R-sorted reduct. Set W = (λx:A.e → C) a and I = (λx:A.C) a. Both have R sort e by changing the two function assignment domains to Y before application. W has the required first product and I ↠ J. [C088 factorization](../formal/FrontierResearch/NormalTelescopeFactor.lean) with its ClosedSpecializes hypothesis now applies to the closed sorting of I. The resulting Z,E,σ give E(σ) ↠ I. This use of factorization is conditional on the hypothesis in this case only.

Take q from the preceding test with these data for any prescribed number of levels. Declare g:W. The normal g e has R assignment J and thus passes at q i at all levels. But **every** R assignment of g e reduces from J. By variable and application inversion the function assignment must reduce from W, and [head factorization](../research/claims/C068.md#which-product-is-relevant) makes every product reached in this way a reduct of e → J. Substitution into its unused codomain and final assignment reduction retain the bound. In particular an R typing of λd:e.g e would give a sorted reduct of J in the extended scope. Remove d and g by strengthening along that reduction, contrary to the choice of J. The same argument removes padding.

Equivalently the second probe can be just the variable g by replacing Q with

    λq:F.λz:(e → q i).λd:e.z e .

Its type is Πq:F.(e → q i) → e → q i. The variable g passes at e → q i at every level by lookup, assignment transfer and the given conversion W ≡ e → q i. At level two the returned term would be the same λd:e.g e. This version separates the two questions of typing a **normal callable value** and checking what happens in its **returned assignment after supplying e**. Both versions require only one restricted input to be closed. As before EP suffices for every check.

## Sixth test. Keep handling and the finite test separate

The distinction is useful precisely when an argument handles but need not pass at all levels. Use the policy selecting **all** domains. We give a second sufficient condition for arbitrary PTSs. The tests below are semantic sufficient conditions on a finite ordinary proof. In particular they do not require a decision procedure for exposing a lambda.

Use [C013](../research/claims/C013.md#a-split-for-substitution) in the following form. If f handles at Πx:A.B and a handles at A, then f a handles at B[a/x] whenever **at least one** of f and a has no lambda reduct. For the operator this follows by component requests. For the argument it is the factored case of [Functions.combine](../formal/FrontierResearch/Functions.lean#L132-L160). Even after a contraction supplying the argument, any subsequent request can be met by first reducing the body and argument separately and then substituting, since the argument cannot expose a lambda. Reply on the argument first. Ask the function to reduce its annotation to a join with the argument assignment and use its next R reply at the resulting declaration. The new annotation reduces from the argument assignment. Thus the substitution is exact on these replies. No closure of R under arbitrary reductions is assumed.

### Three conclusions in one traversal

Use the ordinary proof presentation of test two. The permitted initial substitutions into R-valid targets provide ordinary typings at all specialized declarations. For each initial variable choose the following guarantees, respected also in extensions.

* The image handles, with no further test.
* It handles and passes at the current n.
* It passes at all indices, hence handles.

We may additionally specify that a name is sent to a variable. A newly added variable at a declaration convertible to its unspecialized counterpart after the earlier substitution passes at every level at that latter type by lookup and conversion. Use the following three possible goals for a subtree.

    H    handles
    N    passes at the current n
    U    passes at every index

At a fixed n these are statements about the actual instance, at its specialized assignment. U implies the other two. More generally H implies U for any ordinary subject with no lambda reduct, even at a product assignment. At an application we can demand that a side have no lambda reduct **after substitution**. To check such a side condition uniformly, quantify over ordinary maps with the stated guarantees, including possible choices under preceding binders. It suffices to use any larger class. For example a sort as the operand's type suffices for that operand. A head variable fixed as a variable suffices for the operator or operand. Treat every goal uniformly for every n.

1. Lookup uses the stated guarantees. In addition, an image known to handle with an ordinary assignment having no product reduct gets U, since clause 2 is vacuous. An axiom gives U. At conversion keep the goal on the earlier proof.
2. At a product, H on both components gives U on the product. On entering the second component use the fresh variable with the third guarantee, sent to a variable.
3. At an application either of the following suffices for H.
   * Obtain H for both components and rule out a lambda reduct on at least one side.
   * Obtain U for both components.

   For N use N on the function, and N **and** H on the argument. For U use U on both components. If the function has no lambda reduct, N on the function and N on the operand suffice for N. If the result has an assignment with no product reduct, H on that result suffices even for U.
4. At a lambda for H require H on its domain, its body and its body assignment. In both premises under the binder add a fresh variable with the third guarantee, sent to a variable. There is no remaining demand on the body with an arbitrary argument.
5. For N at a lambda, one can again require H on the domain, and H on the assignment sorting under the fresh binder. Require N on the body under a fresh variable and also under an arbitrary supplied argument with the **second** guarantee. For U use this same rule at every level, requiring the earlier temporary images used in the N proof to pass at all levels if they are to be used there at arbitrary indices. In particular when no such images are needed, simply check that rule uniformly with all other hypotheses independent of n.

At any use of an all-level premise the hypotheses on earlier images are the **actual** ones, without silently increasing an index. A sufficient way to check U by a new proof with arbitrary n is to forget the passing part of every earlier second guarantee, retaining H. In the same way H can be established for all n without changing the hypotheses by simply using the first guarantee for such images.

### Verification

Induct structurally on the ordinary proof, allowing all requested goals, all indicated instances, all extensions and every n. A product reply at any reduction is obtained by replying to the domain, extending by the resulting R-sorted domain, and replying in the body there. Its head cannot be a lambda. The application rules use respectively C013 and test one, at a fixed level or every level. To retain a lambda in H, reply to both its domain and its body in this order, extending as at the product. Request the assignment actually obtained from the hypothesis H on the body type there. Sort a further reduct, reduce the assigned type of the body and introduce with the original rule. This gives precisely the chosen lambda goal H including internal reductions in both fields.

For N the same retention proof works with Hₙ for the domain and body and full H for the body type. For the remaining application tests use the smaller index j of the supplied input. Earlier second guarantees descend to j. The input handles at the chosen product domain because all domains are selected. Transfer this and passing at j to the specialized annotation, use the body induction, and transfer back to the actual instantiated return as in test two. In the U case perform this argument separately for every n with the permitted hypotheses. This proves all rules. In particular no call is made on the same proof with the opposite variance of the assumption on a supplied argument.

The [literal-subject argument](2026-12-15-which-computations-need-the-argument.md#sixth-test-keep-the-literal-subject) only needs H on each assignment formation subtree. It can now use these rules to obtain that H. Every outer binder in that traversal is again sent to a variable. This gives the same historical conclusion on such proofs with their context and final sorting conditions. The rules of this test charge all arguments. They need not subsume those of test two.

## Seventh test. Use the actual returned assignment in C087

Here is a further H rule even when **both** sides of an application can reach lambdas. It works in any PTS for a dependent return B and requires no typing of the original f in R.

> Suppose f handles at Πx:A.B, a is normal, Γ ⊢R a:T and T ≡ A. If [C087](../research/claims/C087.md) gives Ready(a) or Fits(a,T), then f a handles at B[a/x].

Ready recursively excludes applying a lambda's own parameter and requires a normal annotation, continuing on the body after arbitrary supply. Fits includes any normal argument at a chain T of independent arrows with normal nonproduct domains ending in a normal nonproduct. Its extra case allows a lambda at a first arrow with a larger normal domain when its parameter is never used as a function and its remaining type is a chain. Use precisely [Ready](../formal/FrontierResearch/NormalReturnShape.lean) and [Fits](../formal/FrontierResearch/NormalReturnChain.lean) including their renaming conditions. The earlier cofinal-sorting result of C087 concerns the **codomain of a product** after supplying the argument. Here the function subject can compute. We recover an R-typed reduct of each requested reduct of the **application**, with assignment reducing from the requested dependent type.

Change the input of the product assignment to T, using only H invariance. With no lambda reduct of f use component replies. Otherwise choose a reduct λx:L.b. By [binder matching](../formal/FrontierResearch/Functions.lean#L106-L124) obtain a further λx:K.z with T ↠ K and z R-typed under x:K. It suffices to handle z[a/x] by confluence. For a requested reduct u of this term, C087's development comparison gives

    z ↠ t          u ↠ tr(t) ,

where tr substitutes a for x and immediately takes literal lambda steps at spines originally headed by x. In the Fits case T is normal, so K = T, and the typing of z supplies the ordinary hypothesis for that comparison.

Ask f again at λx:K.t, receiving λx:D.b′ with K ↠ D and t ↠ b′. Invert its R typing. The introduced body assignment E reduces to the returned codomain, which also reduces from B. Since a can take type D, translation of that R proof gives tr(b′) : tr(E). In the Fits case D is still T, and its required sorting comes from the introduced product. Use monotonicity from tr(t) to tr(b′). The translated type tr(E) reduces **from** E[a/x]. Join it with the common returned codomain instantiated at a and reduce just the assigned type. This gives the required reply.

The result extends by confluence to any argument with such a normal reduct and assignment. When only H of the original argument is given, normality ensures a chosen normal reduct has some R assignment reducing from A. In the Fits case one must still justify Fits at the assignment used. This gives a new permitted case at each H application in test six. No clause for N or U of an arbitrary function value has been assumed in this new rule.

### Lean input

The kernel check below uses [Root.Handles](../formal/FrontierResearch/Root.lean#L144-L146), with the same type and subject quantifiers as H. The two translation lemmas for Ready and Fits are [typed](../formal/FrontierResearch/NormalReturnTyping.lean#L62-L64) and [chainTyped](../formal/FrontierResearch/NormalReturnChainTyping.lean#L48-L50). Lean 4.33.1 accepted this input through `lake env lean --stdin` in `formal/`. The axiom report lists `propext`, `Classical.choice` and `Quot.sound`.

```lean
import FrontierResearch.NormalReturnCriterion
import FrontierResearch.Spines
namespace FrontierResearch.HandledOperand
open Tm Regular Root NormalReturn
open ExtraArgument.Fixed (NF)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {f a A B T : Tm S}

theorem applyNormal (gf : Handles P Γ f (pi A B))
    (x : R P Γ a A) (v : NF a) (h : Ready a ∨ Fits a A) :
    Handles P Γ (app f a) (B.inst a) := by
  by_cases w : ∃ L b, Red f (lam L b)
  · obtain ⟨L,b,fg⟩ := w
    obtain ⟨K,z,_,_,_,lk,ak,bz,_,_,gz,_,d⟩ :=
      Functions.matchBinder gf fg x (.refl (t := A))
    apply Spines.expandH (n := z.inst a) _
      (.trans (.app (fg.trans (.lam lk bz)) .refl) .beta)
    intro u req
    have cv : ∃ t, Red z t ∧ Red u (tr one (single a) t) := by
      rcases h with r|r
      · exact cover (m := z) (singleImages v r) req
      · cases r.normal.frozen ak
        exact chainCover (singleOrdinary x v r) (Subject.sound gz) req
    obtain ⟨_,zt,ut⟩ := cv
    obtain ⟨_,_,step,pr,g⟩ := gf (fg.trans (.lam lk (bz.trans zt)))
    obtain ⟨D,b',rfl,kd,tb⟩ := fromLam step
    obtain ⟨_,_,rfl,_,bc⟩ := pr.pi_inv
    obtain ⟨E,_,pe,body,prod⟩ := Repair.generation g
    obtain ⟨_,_,eq,_,ec⟩ := pe.pi_inv
    cases eq
    have ty : R P Γ (tr one (single a) b') (tr one (single a) E) := by
      rcases h with r|r
      · exact typed body (singleEnv (.reduce rfl d kd) r)
      · cases r.normal.frozen (ak.trans kd)
        obtain ⟨_, s⟩ := domain prod
        exact (chainTyped body (chainSingle x r s)).1
    obtain ⟨_,m,l⟩ := Conv.join (.trans (.symm (.red (start one (single a) E)))
      (.red (ec.sub (single a))))
    exact ⟨_,_,ut.trans (NormalReturn.reduce one (single a) tb),
      (bc.sub (single a)).trans l,.reduce rfl ty m⟩
  · have ga : Handles P Γ a A := by
      intro u g
      cases v.frozen g
      exact ⟨_,_,.refl,.refl,x⟩
    exact (Spines.neutralStep (fun {L b} s => w ⟨L,b,s⟩) gf ga).2

theorem combine (gf : Handles P Γ f (pi A B)) (x : R P Γ a T)
    (c : Conv T A) (v : NF a) (h : Ready a ∨ Fits a T) :
    Handles P Γ (app f a) (B.inst a) := by
  obtain ⟨_,l,r⟩ := c.join
  have cp : Conv (pi A B) (pi T B) := .trans (.red (.pi r .refl)) (.symm (.red (.pi l .refl)))
  intro u req
  exact applyNormal (Spines.changeH gf cp) x v h req

#print axioms combine
end FrontierResearch.HandledOperand
```

## Eighth test. Pass at every level when the inputs have no product reduct

Continue to select all domains. We can promote H to U beyond the case of types with no product reduct. For an ordinary m:T with H, start at T. Allow any finite sequence of the following moves.

* Weaken to an R-valid extension.
* Choose any ordinarily sorted product Πx:A.B convertible to the current type, and supply any ordinary a:A with H at A. Continue at B[a/x].

Suppose every **available** move supplying an argument has a domain A with no product reduct, at every position reachable this way. This does not require the number of moves to have a finite bound. Then m passes at every level at T.

Indeed prove passing by induction on the level for all these data. In clause 2 the supplied argument handles and cannot reach a lambda. It gives an allowed move. By assignment invariance the operator handles at the product in use, so C013 gives H at the application. Its reduct b[a/x] handles too since H follows every subject reduction. The path condition is inherited, hence induction gives passing at the required smaller index. One can also allow either a domain without a product reduct or an argument satisfying the normal-reduct rule of test seven. Require this for every allowed list. Since the new option concerns the argument and domain alone, passage to the contractum preserves the condition.

For instance in ★ with a declaration V:e → e, the type

    Πu:e.Πz:V u.V u

has the first property. The first domain is a sort. Then V u keeps its variable head with any supplied u and after any extension. No third input can be supplied. This is a genuinely dependent chain, and no normality is required on the inhabitant or on u. In contrast at ΠX:e.X → X one can supply e → e for X and thus obtain a domain with a product reduct. At D → e the first domain D is already a product. The obstruction in test three therefore lies outside this positive case.

### One way to use the rules on a normal telescope

At the sorted expression E:e of C089 use the traversal of test six with goal H, supplying the indicated normal R-typable images. Each handles at its ordinary declaration by normality and assignment joining. All local variables of a retained suffix can be treated as actual variables. If the traversal succeeds, E(σ) has an R-sorted reduct. In particular this works if at every traversed application, including those under retained binders and in assignment sortings, the operator or operand cannot expose a lambda after the relevant substitution, or the operand satisfies test seven there. One may use U with test eight to cover further calls. The fresh variables used by H at products and lambdas have their new R-sorted declarations. The ranges of the tests must include these contexts, even where the original declarations have been reduced. This is a condition on the actual proof and images. It does not require every use of a given domain elsewhere to have a nonproduct input.

The application q i in Q remains a problem. The normal identity i is neither Ready nor covered by Fits at D. Giving its first parameter a raw redex leaves a second lambda with a nonnormal domain, contrary to Ready. D is dependent and has no other convertible normal form. The obstruction persists with the closed probe of test five. In particular proving H at q alone, or obtaining the sort at the immediate step of q i by exact substitution, does not imply the required further replies by the results here.

## Status and next question

Independent review covered tests one through seven and read back the checked application theorem. Its input and limits are in test seven. The remaining arguments are informal. In particular none of the conditional failure constructions supplies a witness. The [two-branch problem](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation) is open. A successful tree would imply a [failure of Six in ★](2026-12-15-before-the-return-product.md#produce-f-from-p-directly), so the failure tests here would then apply. [Paired binders](2026-12-14-head-test-limit.md) still prevent assuming a display for all failures. The [printed replacement](../research/claims/C001.md) is a separate negative result.

When a is not normal, even at a normal chain assignment, its head may reach a lambda only after arbitrarily many interior reductions have been requested. Can test seven use the H replies on a, allowing the chosen representative itself to depend on the requested reductions of f a?
