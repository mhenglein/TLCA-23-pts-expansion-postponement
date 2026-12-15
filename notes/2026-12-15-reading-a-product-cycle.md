# Reading a cycle of product fields

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7740443027) · [Problem](../research/problem.md)

**Result, informal.** A return up to conversion along any nonempty sequence of product fields, with each new binder left free, is equivalent in existence to a uniform ordinary fixed point in ★. Neither existence nor nonexistence is proved. The [application to probe operands](#sixth-test-use-on-an-actual-return-and-on-a-false-one) allows different ordinary closings for the operands at different stages. Historical EP is open.

## Plan before investigation

A successful [operand of the fixed function](2026-12-15-a-certificate-for-the-shifted-arguments.md#seventh-test-one-fixed-function-for-which-a-first-product-would-suffice) would generate infinitely many applications reaching products. Consider a putative period even just up to conversion. Can such a period always be transformed into the hypothesis of [C023](../research/claims/C023.md)? The [earlier period proof](2026-12-15-typing-both-components-of-a-call.md#sixth-test-a-finite-period-of-any-length) used a particular free operation. Here try to interpret the product constructor itself. The [former product interpretation](2026-12-15-carrying-a-value-at-product-formation.md#scope-of-the-translation) checked a specified calculation. To cover arbitrary ordinary conversions, first check the raw annotations of projections, then substitution, beta reduction and the typing induction. Test paths through either field including dependent codomains, [C038](../research/claims/C038.md), and the difference between [C035](../research/claims/C035.md) and a return to the same type. Pivot within eight unsuccessful tests.

## First test. What counts as a return?

In an ordinary PTS, let T be ordinarily sorted, in any context. A step exposes a product up to beta conversion and chooses its domain in the present context or codomain under the new binder. Use sorted representatives for the exposed products. Equivalently use the first weak-head product at each step, by confluence, product projection and ordinary context conversion. Write d and c for the two choices. A **cycle** here is a nonempty finite word of these choices ending at a type convertible to T weakened past all the new binders. None of the new variables is supplied a value in this definition. All conversions are on annotated terms.

We will prove that the following are equivalent.

1. There is such a cycle in some ordinary PTS.
2. In ★ with its only sort e, e:e and the product rule, there is a closed ordinary H:e satisfying

       H ≡ E(H)       E(H) = ΠA:e.Πa:A.(A → H) → e .
3. There is a single closed ordinary Z:ΠT:e.(T → T) → T in ★ with Z T f ↠ f (Z T f) by compatible beta reduction for all raw T,f.

Indeed 2 and 3 are [C023](../research/claims/C023.md), and in 2 the path c c d c gives 1. For 1 ⇒ 2 collapse all sorts to e. This preserves ordinary typing, the equations and all chosen fields. From now on work in ★. We use D for ordinary typing, ≡ for raw beta conversion, ↠ for compatible beta reduction in zero or more steps. The product interpretation below works without a cycle.

## Second test. A projection with the right annotation

Choose a closed ordinary K:e and a closed k₀:K. Use ordinary Church pairs

    L × K = ΠR:e.(L → K → R) → R
    pair(L,t,k) = λR:e.λg:(L → K → R).g t k
    left(L,p) = p L (λx:L.λu:K.x)
    right(L,p) = p K (λx:L.λu:K.u) .

All four are raw operations too, using weakening under the indicated binders. In particular projections compute at a displayed pair by beta even if their L annotations differ. Conversion L × K ≡ M × K implies L ≡ M by product projection and removal of a weakening by raw substitution. These are ordinary nondependent pairs, never projections at a type obtained by inspecting the value of the same pair.

Translate m to an expression m′ and a label Lₘ, both only determined up to conversion. The intention for m:T is

    m′ : Lₘ × K                 Lₘ ≡ P_T m
    P_T = left(T → e,T′)         V_T = right(T → e,T′) .

The first copy of m remains literally m throughout. The difficulty is applying the first projection when the function is itself the result of an application. Raw conversion of two translated operators does not identify arbitrary projection annotations. We will calculate their labels **from syntax** before using the ordinary typing derivation.

### Raw rules

Fix an ordinary closed function Φ:K → K → K and the [ordinary closed O:ΠT:e.T](../formal/FrontierResearch/BlockedCalls/LossChain/Closed.lean#L12-L23). A raw environment has one label Lₓ in the doubled scope for each free variable x. No typing is assumed. Use fresh distinct names x and x′ for the two copies. Extend under x:A by x,x′ with label P_A x for x. Old labels weaken. All formulas below are read with congruence of the two outputs up to beta conversion.

* At x return x′ and Lₓ.
* At e return pair(e → e, λX:e.X → e, k₀) with label e → e.
* For H = Πx:A.B compute the data for A and for B in the extension. Use

      a = O A                        a′ = O ((P_A a) × K)
      U = λf:H.Πx:A.Πx′:((P_A x) × K).(P_B (f x)) × K
      H′ = pair(H → e,U,Φ V_A (V_B[a,a′/x,x′]))
      L_H = H → e .

  The V_B used here is in the extended scope. Substitution of a and a′ closes both extra names.
* For λx:A.b compute the data for A and then b in the extension. Return pair(L,λx:A.λx′:((P_A x) × K).b′,k₀) with label

      L = Πx:A.Πx′:((P_A x) × K).L_b × K .

* For f a compute the data for f and a. Require some raw D,E,Q in their appropriate scopes with

      L_f ≡ Πx:D.Πx′:E.Q × K               E[a/x] ≡ L_a × K .

  Return (left(L_f,f′) a) a′ with label Q[a,a′/x,x′].

This is a partial relation, with no decidability assertion. In particular the last requirement is a genuine comparison. There is no call for a second translation of an arbitrary expression witnessing the comparison.

**Uniqueness.** Convertible labels in the environment give the same computations up to conversion, in both directions. The outputs for a fixed expression are unique up to conversion. Induct on the expression. The extension labels in the binder cases agree by the domain calculation. All operations respect conversion, including both substitutions under the product. At application use product projection twice and the pair-type observation to get convertibility of the possible Q's. Thus the same witnesses can be used in changing the environment, and even different witnesses give convertible results. The same induction gives weakening and renaming, with both copies of each variable renamed.

## Third test. Why beta computation lifts

**Raw substitution.** Give each source variable x an image b with a computed pair of outputs b′,L_b in the target environment. Let η replace x,x′ by b,b′. Require

    Lₓ η ≡ L_b

for every source name, with the corresponding b. Then any source computation for m induces a computation for the substituted m with outputs m′η,Lₘη, up to conversion.

Induct on the given computation. The condition is exactly the lookup case. Under either binder, extend by the two fresh names. The extended condition follows from the domain induction and the projection formula for P_A. At a product the two substitutions into V_B commute by composition, since a and a′ are expressions formed from A and its calculation by fixed operations. At application substitute in both comparisons and use composition at Q. This proof does not require subject reduction in the target language.

**Raw reduction.** If m has a computation and m ↠ n then n has a computation in the same environment, with both outputs convertible to those of m. At the root of (λx:A.b) a the actual function label is

    Πx:A.Πx′:((P_A x) × K).L_b × K .

Projecting the application comparison therefore gives (P_A a) × K ≡ L_a × K. This supplies exactly the raw substitution condition for x. The result label is convertible to L_b[a,a′/x,x′] by the other projection and the translated application reduces up to conversion to b′[a,a′/x,x′]. Under a binder a changed domain gives a convertible extension label. Use the environment lemma for the unchanged part. All other compatibility cases use congruence, with the application comparisons still valid. Iterate. Consequently if two computable expressions in the same environment are convertible, their outputs are convertible. Take a common reduct and use uniqueness there. There is no backward existence assumption at an arbitrary expansion.

**Failed relaxation.** Substitution alone would be too weak for the product operation. For example a proposed extra field at K = e might return e if the body B is literally the newly bound x and e → e otherwise. Substitution of older variables cannot create that bound occurrence, but reducing Πx:e.(λz:e.z) x to Πx:e.x changes the proposed answer. This check came from independent review. The displayed operation uses beta congruence throughout.

## Fourth test. Carry the assigned type too

For an ordinary Γ form its doubled context by appending x:A and x′:((P_A x) × K) at each declaration x:A, using a typed computation of A in the doubled prefix. Thus Lₓ = P_A x. The old judgments weaken into this context. For any ordinary Γ ⊢ m:T the following are simultaneously available in the doubled scope.

* There are computations for T and m with L_T ≡ T → e and Lₘ ≡ P_T m.
* There are **typed representatives** with T′ : (T → e) × K, m′ : Lₘ × K and Lₘ:e. In particular one may give m′ the type (P_T m) × K by conversion.

These claims concern a choice of representatives. Conversion of arbitrary raw outputs need not make a term well typed. Different typed choices for a declaration give convertible doubled contexts by uniqueness and ordinary context conversion. In verifying the induction, always use representatives with the stated typings.

Prove the claims by induction on ordinary typing, carrying context validity and the declaration calculations in order. No extra universe conversion is needed in ★.

* At e:e the first field λX:e.X → e has type e → e and P_e e reduces to e → e. At extension the calculation of A:e gives A′:(A → e) × K since P_e A reduces to A → e. This forms the new declarations and types the variable x′. Weakening extends the old computations with them.
* At a product H both predicates are typed, P_A:A → e and P_B:B → e in the respective scopes. For f:H the expression P_B (f x) is a type under x,x′. Hence U:H → e. The fillings a:A and a′:(P_A a) × K have the indicated types by O. Thus the substituted V_B has type K, as does its combination with V_A. This checks H′ and its label H → e at e.
* At λx:A.b with body assignment B, the paired function in the raw rule has type L by induction. The formation premise for H = Πx:A.B supplies H′. By uniqueness it agrees up to conversion with the product calculation using the domain and body types above. Projecting the first field and applying it to the lambda gives

      P_H (λx:A.b) ≡ Πx:A.Πx′:((P_A x) × K).(P_B b) × K ≡ L .

  Thus pairing with k₀ gives the required typing. At this use of formation, domain and codomain sortings can be obtained from the formation derivation by removing final conversions and weakening into the actual context. Alternatively carry the literal product computation from its induction hypothesis, which already has the displayed raw product rule.
* At f a with function assignment H = Πx:A.B, the calculated L_f converts to

      Πx:A.Πx′:((P_A x) × K).(P_B (f x)) × K .

  Indeed the computation of the **assigned type** H must use the product rule. The argument has L_a ≡ P_A a, so both application comparisons hold. For typed representatives one needs also a typing for B′ after substitution. The computation of H′ from the function premise has that typing in the extended scope in the product case. In general H might itself be the result of earlier substitutions in an assignment. We justify the necessary typing below. With these data the first projection left(L_f,f′) can be given the displayed product type. Apply a and a′. The raw substitution lemma on B gives the assigned-type computation at B[a/x] with the expected label, and the subject label is P_B (f x) with the same substitution, as required.
* At ordinary conversion T ≡ V with V:e, the two assigned-type computations agree up to conversion by the preceding test. Their first projections applied to m agree. The new assignment and its required side types are ordinarily formed, completing this case.

### The assignment in the application rule

Here is the precise strengthening used in the induction. Carry a **whole computation tree** for each of m,T, not merely a raw pair and a typing at its root. At every node t carry an exact expression t′ built by the indicated rule, an ordinary typing of the old t in its source scope, and ordinary typings of L_t:e and t′:L_t × K in the doubled scope. At every product and lambda carry the indicated computations of the domain and the expression under the binder, with domain label convertible to A → e, and for the product also body label convertible to B → e. At any node one may relabel by a convertible ordinarily sorted label, retaining the output expression and all subtrees. This keeps the typing by conversion. There is no corresponding permission to replace the computed expression by an arbitrary convertible term. Thus at a literal product node we can always read off actual typed computations of A and B, including underneath any final label changes.

These strengthened data are closed under the following substitution. Require ordinary substitutions in the old and doubled scopes, with the doubled one mapping x,x′ to b,b′ for given whole computation trees of the images. Require the same label match as in test three. Under these conditions all outputs and labels can be substituted **literally**, with the same tree operations and with the supplied trees inserted at variables.

Indeed at a variable insert the tree for b, relabelling to Lₓη, which has a sorting by the doubled substitution. The expressions agree exactly since x′ maps to b′. At any other constructor substitute in the already supplied ordinary judgments at the node. The raw operations commute with this substitution, including identity of the actual annotations left(L_f,f′) in application. Choose the substituted witnesses D,E,Q there. At a binder the extended doubled substitution is ordinary since the domain output substitutes literally and hence so does the added declaration. Recurse on the subtrees. Label changes persist by substitution of their sortings. This is an induction on a tree already supplied, independent of the ordinary typing induction. The same reasoning transfers trees between convertible context choices, relabelling at variable leaves if needed.

In the application case of the typing induction, read the typed A,B subtrees from H, and insert the argument's tree into the B subtree. The original substitution is ordinary by the argument premise. The doubled substitution is ordinary because a′ has type (P_A a) × K by the argument label match, using uniqueness if A has different computations. The strengthened substitution just proved gives precisely a whole tree for B[a/x], with label convertible to B[a/x] → e. Hence the indicated product for the first projection and all the comparison targets are ordinarily sorted. For the application itself choose the displayed D,E,Q = A, (P_A x) × K, P_B (f x), respectively, with x′ also in scope in the last expression. Its result label converts to the required one by the literal substitution just checked. All other ordinary rules above combine existing whole trees or transfer them to convertible contexts. This completes the strengthened induction without an assumption about lifting arbitrary raw expansions.

## Fifth test. Select an arbitrary word

For a path of length n ≥ 1 use a Church tuple of n types. Take

    K = ΠR:e.(e → … → e → R) → R

with n inputs before R. Encode ⟨T₀,…,Tₙ₋₁⟩ by abstraction on R and on the displayed continuation, applying the continuation to the entries. Project πᵢ by choosing R = e and the n-argument selector of component i. These are ordinary terms in ★, and πᵢ returns the indicated entry by reduction. Use the tuple of n copies of e as k₀.

Write the chosen word as b₀…bₙ₋₁. At the two inputs u,v:K let wᵢ be u for bᵢ = d and v for bᵢ = c. Define Φ u v to be the tuple whose component i is

    πᵢ₊₁ wᵢ            if i+1 < n
    E(π₀ wᵢ)           if i+1 = n .

Here Φ is the ordinary abstraction over both inputs and E is the product expression of test one. For n = 1 just the second line is used. No inspection of source syntax or proof is involved. By tests two through four, a sorted type T now gives V_T:K. This respects conversion of sorted types in the given scope and satisfies

    V_{Πx:A.B} ≡ Φ V_A (V_B[a,a′/x,x′]) .

Follow the actual path. At a codomain step into a larger source context extend a substitution back into the initial doubled context using the **two** terms a,a′ of test two, with all earlier choices already made. The extension is ordinarily typed, since the new declarations are just A and (P_A x) × K. At a domain step no extension is needed. The computations of field types obtained on different presentations in this argument give convertible outputs by tests two and three. In particular each new product can be taken at the first head exposure, and conversions at the current node persist under the accumulated substitution.

Write Wᵢ for V of the ith path term with all preceding choices filled in this way. Then πᵢ Wᵢ ≡ πᵢ₊₁ Wᵢ₊₁ for i+1 < n, and πₙ₋₁ Wₙ₋₁ ≡ E(π₀ Wₙ). By the endpoint hypothesis Wₙ ≡ W₀. Indeed, before filling, the translation of the weakened initial type agrees with its weakening by uniqueness and renaming. Hence π₀ W₀ has ordinary sort e and converts to E(π₀ W₀). Close the remaining doubled context in order by supplying O at each already specialized declaration. This preserves the equation by raw substitution and the sorting by ordinary substitution. Test one follows.

It is important that the endpoint comparison is under the **free** new variables. No assertion that O chooses a value realizing a particular computation elsewhere is used.

## Sixth test. Use on an actual return and on a false one

Take the [fixed application and fresh probes](2026-12-15-a-certificate-for-the-shifted-arguments.md#eighth-test-a-check-on-the-operand-alone). At a stage let Fᵢ be the actual assigned type of the probe operand, taking the initial type F₀ and then the domain used by the fresh continuation at its **first** argument. Choose these types by following the type projections in the earlier construction. Each such type is closed, even though the probes themselves can have arbitrarily many old parameters. Indeed all new domain projections come from the closed template calls before any of the fresh probe binders, with only weakening under them. Each exposed type looks like

    ΠL:e.(Πw:Fᵢ₊₁.ΠB:e.Eq(e → B,f* w) → L) → L .

In particular it has an uninstantiated path c d d to the next type. The weak-head calculation for each type projection gives that path independently of the behavior of the operand. Ordinary sorting follows successively by subject reduction and generation, removing unused weakenings by ordinary substitution. The new type used in any re-reading of a successful function call agrees up to conversion, by uniqueness at the corresponding argument in ★. No comparison between different arbitrary fillings of projection annotations is required.

Consequently, **a repetition of two of the Fᵢ up to conversion suffices for the uniform fixed point**. Take the concatenated path between them, with the endpoint under the accumulated unused parameters. The same conclusion follows from a repetition up to conversion of any two probe operands at different stages, even after arbitrary separate ordinary closings of their scopes. Those terms retain the closed Fᵢ as types. By subject reduction to a common reduct and ordinary uniqueness in ★, their types must be convertible. This applies as soon as the two operands have their ordinary assignments, even if some equality probe fails.

For the actual closed two-branch observations of a successful f₀ r, follow X at each step. Write Xᵢ for that sequence starting with f₀ r. The path c d d d on the exposed product

    e → Πk:((Xᵢ₊₁ → B) → e).k (λh:Xᵢ₊₁.(I(Y) h) e)

reaches the closed next Xᵢ₊₁ up to weakening. A repetition of these applications up to conversion therefore also suffices. This use does not extend to an arbitrary occurrence of a lambda in an arbitrary product. The specific path through the declared type of k is important.

For a boundary take T = ΠX:e.X. One can obtain T again by entering the codomain and **supplying T for X**. The actual field under the free binder is X, which cannot convert to the weakened product. Under the filling of test five the source name maps to O e, which has no product head. This particular return therefore gives no such metadata equation. More generally the walks of C035 are allowed to consume actual arguments. An infinite sequence of those walks need not even return to a previously visited vertex. This theorem does not extract a cycle from those walks. Also a nonempty path in a normal type descends syntactically at every step, so cannot return up to weakening and conversion. For a weakly normalizing type use its normal form and product projection to obtain the same conclusion.

## Check of the root comparison

Here is the kernel check of the comparison used at the root beta step. The first hypothesis compares the actual translated function label with an arbitrary exposed product. The second is the application check after supplying the first argument. The outputs are the label match needed to substitute for x and the comparison of both possible returned labels after the two inputs. The box uses the ordinary Church type above. K and V need not even be closed for this test. At the intended use these are the same closed field type in different scopes. Run in formal with Lean 4.33.1 using lake env lean --stdin. The axiom report for label was propext and Quot.sound.

```lean
import FrontierResearch.Feedback
import FrontierResearch.Loop
namespace FrontierResearch.ProductReading
open Tm Regular Uniqueness
open Loop (Term s arr)
variable {A X D E L K Q V a b : Term}
def box (L K : Term) :=
  pi s (arr (arr (L.ren Nat.succ) (arr (K.ren Nat.succ) (var 0))) (var 0))
theorem unbox (p : Conv (box L K) (box Q K)) : Conv L Q := by
  have c := (piParts (piParts (piParts p).2).1).1
  have e := convSub c (single s)
  rw [← inst, inst_ren_succ, ← inst, inst_ren_succ] at e
  exact e
def dbl (a b : Term) : Nat → Term
  | 0 => b
  | 1 => a
  | i+2 => var i
theorem label
    (h : Conv (pi A (pi (box X K) (box L V))) (pi D (pi E (box Q V))))
    (g : Conv (E.inst a) (box b (K.inst a))) (u : Term) :
    Conv (X.inst a) b ∧ Conv (L.sub (dbl a u)) (Q.sub (dbl a u)) := by
  have t := piParts (piParts h).2
  have first := convSub t.1 (single a)
  have liftBox (X K a : Term) : (box X K).inst a = box (X.inst a) (K.inst a) := by
    simp only [box, arr, inst, sub, sub_ren, ren_sub, lift, ren, s, under]
  rw [← inst, liftBox] at first
  exact ⟨unbox (first.trans g),convSub (unbox t.2) _⟩
#print axioms label
end FrontierResearch.ProductReading
```

The full interpretation and cycle equivalence are informal. Independent readings checked the conditional use of C023, the raw label rules, the whole-tree substitution at assignments, and the codomain step. The earlier fixed operation j and the direct [separation criterion of C038](../research/claims/C038.md) do not give this general transformation. No priority claim is intended. The [literature notes](../sources/README.md#a-looping-family-as-a-test-for-induction) distinguish ordinary annotated fixed points from results in other calculi. We have neither established nor excluded a cycle. Historical EP is open, with the [paired binders](2026-12-14-head-test-limit.md) still restricting what head tests can detect.

**Next question.** Can a responsive operand force a return in spite of the varying presentations of its future types? In particular the growing suffix of fresh probe arguments alone cannot prevent a cycle, since those arguments can be closed separately. Distinct closed types at all depths remain possible.
