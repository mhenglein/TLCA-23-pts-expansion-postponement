# Recovering each supplied argument in a failed typing

15 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7750033350) · [Historical problem](../research/problem.md)

**Conditional result.** A failure of historical EP in any pure type system forces a path on finite code with recovery at all positions in every argument at supply. Infinitely many distinct substitutions break recovery. Infinitely many individual arguments each return to function position infinitely often. One fixed lambda with an R-sorted product can witness failures at every later use of such an argument. [The operator theorem](#fifth-test-a-passing-operator-keeps-passing) excludes three classes of replies throughout the path. Historical EP remains open.

## Plan

The [recurrence and installation results](2026-12-15-recurrent-arguments-in-a-failed-typing.md) require arguments which are used infinitely often and arguments whose installation breaks recovery. Can one force both phenomena at once? Try starting from the minimum counterexample in that note and switching the failure to any non-recovering operand before supplying it. Check whether this interferes with reading computation on the finite code, whether a single defective argument can support every failure, and whether the argument which has to be repeatedly called can instead be left open. Preserve the assigned types of the function and operand through the dependent return. Check [C018](../research/claims/C018.md), [C089](../research/claims/C089.md) and [the paired binders](2026-12-14-head-test-limit.md). Pivot within eight unsuccessful attempts.

## First test. Keep a recovery condition at all original positions

Fix any pure type system. Use H(m,T) as in the [preceding work](2026-12-15-recurrent-arguments-in-a-failed-typing.md#seventh-test-can-a-cut-lose-its-sort-if-all-the-images-pass-the-argument-tests). In a fixed R-valid context Γ every reduct of m must admit a further reduct with an R assignment below T. It is invariant under conversion of m and of T separately, by confluence, without changing Γ. It persists in R-valid extensions by weakening. Reductions of an expression weakened by unused variables can be read back in the smaller scope. Use J(a,A) from the same proof, requiring replies to pass one of the three marked argument tests. It has the same invariances, using stability of the tests under assignment reduction and renaming.

Take a finite decorated ordinary derivation as in [the first test there](2026-12-15-recurrent-arguments-in-a-failed-typing.md#first-test-start-with-a-genuine-failure). We now work with the **chosen derivations**. There is one position for each constructor of the subject and of its stored returns, with an ordinary derivation and an assignment at that position. Keep the actual rule premises. Ignore final ordinary conversions in indexing positions. They do not matter to H, including at an occurrence of a variable. An application has its two ordinary positions. A product has its domain and codomain. A lambda has its annotation, body and saved return. Its formation proof supplies the annotation and return judgments. No positions are taken in proof trees justifying final conversions.

For a derivation d of m:T in Γ define P(d) as follows. For every position with ordinary judgment

    Γ,Δ ⊢D w:W

require H(w,W) in **every** R-valid Γ,Δ′ obtained by replacing the declarations of Δ by convertible ones, keeping the names fixed. The finite telescope Δ is exactly the enclosing binders encountered to get to the position, outside Γ. For the root this just asks H(m,T) in Γ. The ordinary proof stays available in all the indicated contexts by ordinary conversion, since the old declarations have their original ordinary sortings, transported from left to right. We can have an empty range at an inner position in the definition, but we will produce the needed extensions from the tests on the declarations themselves.

Equivalently check H at the root and P recursively on the immediate children, with every R-valid convertible choice of a retained binder in the bound children. This equivalence follows by splitting the list of choices at its first declaration. P is unaffected by a final ordinary conversion or by changing a type annotation in the **proof** at a child by such a conversion, provided the other position assignments stay convertible. No change to a written term is meant.

### Weakening P requires a check

If Γ is extended by an R-valid list Ξ, a choice of Δ′ over Γ,Ξ may depend syntactically on Ξ, even if each declaration is convertible to the old one over Γ. So a direct appeal to weakening of H for each position would be incomplete.

Use the following equivalent description. For every position require that Δ and w:W [recover together](2026-12-15-recurrent-arguments-in-a-failed-typing.md#seventh-test-can-a-cut-lose-its-sort-if-all-the-images-pass-the-argument-tests) over Γ with the original chosen sort of each enclosing annotation. In one direction, given P, recover successive declarations below arbitrary requests by applying P at their respective positions, then recover w below its request. The chosen declarations are R-sorted reducts, hence allowed. In the reverse direction, given a convertible R-valid Δ′, join each pair of corresponding declarations **before** requesting joint recovery. One can request an arbitrary reduction of w at the same time. All the returned declarations then reduce from the declarations of Δ′. In Γ,Δ′ the variables have precisely the returned types by lookup and assignment reduction. Simultaneous exact R substitution by them transfers the subject reply there with its assignment unchanged. This proves P. No common rule output or functional specification is needed.

In this description weakening is immediate. All the component requests on the old syntax still use only the old variables, so take the simultaneous replies first and weaken afterwards, inserting Ξ just after Γ. R weakening under the later telescope uses the same variables, with the later declarations unchanged. In particular a stored argument passing P in its ambient context still passes on retrieval after arbitrarily many binder selections.

## Second test. Where P can first fail

At an atom H is immediate. If every child passes the recursive test at a product or lambda, the root passes. For a product recover the annotation and then the codomain under that reply, retaining their specified sorts. For a lambda choose a similar domain reply, then a body reply below its request. Request recovery of the saved return **after** reducing it to the assignment given to the body reply. Reduce the assigned type further to the sorted reply and introduce with the original rule. This works after every request on the lambda. Final ordinary conversions preserve H.

We can now dispense with the minimality assumption on the whole starting term. Any failure of P leads by finitely many selections to an application f a with H false, both operand derivations satisfying P in the current R-valid context. At each selection of a bound child choose an actual R-valid convertible declaration witnessing the failed recursive test. The code remains literally the same. In the universal problem an initial failure of P is available in Ω⁺ from [C089 Seven](../research/claims/C089.md#tests) or a permanently lost closed development from [C092](../research/claims/C092.md). These retain the arbitrary local length bound. In any failing specification one can start from the [loss at a sort](2026-12-15-recurrent-arguments-in-a-failed-typing.md#first-test-start-with-a-genuine-failure).

Write Πx:A.B and A for the two assignments at this application. If f has no lambda reduct, then H(f a,B[a]) holds by taking replies separately and joining domains. Indeed every reduct retains the application with the two component reducts. The assigned product of the first reply reduces from Πx:A.B, so only its domain needs adjustment. Applying to the second reply gives an assignment below B[a] by compatibility. Thus f has a lambda reduct. Its deterministic head computation reaches a lambda by [head factorization](2026-12-15-recurrent-arguments-in-a-failed-typing.md#second-test-read-the-whole-path-on-finite-code).

## Third test. Follow the first beta step which breaks P

Use the finite head computation of f up to a lambda, then the contraction with a. Keep ordinary derivations at all stages. During a root contraction (λx:L.b) c use the substituted derivation of b, converting c to the written L by ordinary product injectivity, and converting the obtained assignment back to the required one by ordinary formation and substitution. In an enclosing function position keep the outside derivations. There is no reduction in an enclosing operand, so the assigned returns of these applications are unchanged.

Before the final contraction, H at the whole application stays false. P at the final contractum must therefore be false. Stop earlier if P of the operator first becomes false. At that earlier step the primitive contraction is inside successive function positions. At proper application ancestors **within the operator** H persists, by conversion of the subject and preservation of its assignment. The untouched operands still satisfy P. Thus P must fail at that primitive contractum itself. At the final contraction the same conclusion holds without inspecting ancestors.

In both cases we have found a pop at a redex (λx:L.b) c with

* the lambda and c both satisfying P separately,
* failure of P in the substituted derivation of b[c/x].

This uses no hypothesis that the redex itself fails H. In the earlier case H there actually holds. Every preceding pop in this computation also uses two components satisfying P, since they occur down an application spine in the still passing operator. Call the selected pop a **breaking step**. Continue at its contractum by test two. We obtain infinitely many distinct breaking steps, with P at **every** supplied argument, on one computation with selections. No step depends on reducing an assignment in R by expansion.

## Fourth test. The argument at the breaking step itself

For this step there is no recursion through older references. Any witness of failure inside an inserted copy of c is impossible. Indeed it would give failure of P on c weakened in an R-valid extension, contrary to test one. At the root of that copy the old occurrence of x may have received an assigned type by final conversions. After substitution the actual assignment of c is convertible to it, so this case is also covered. Every other position of the contractum is exactly an instance of a position in b with its original assigned type instantiated, up to conversion. These assertions follow by induction on the substituted derivation. The only added proof nodes are final conversions. A stored return and the body are both substituted at a retained lambda.

Take the application g d selected by test two after this step. Before installation its corresponding occurrence was some w:W in b under x:L,Δ. The telescope Δ consists of the intervening binders **within b**. The operator g and operand d are the corresponding instances, with all supplies outside this step already present. The following holds.

1. In the current Γ, x:L,Δ and w:W recover together. This is P on the receiving lambda.
2. In Γ, Δ[c/x] and w[c/x]:W[c/x] do **not** recover together. The chosen changed declarations witnessing failure at g d would otherwise allow the reopening argument of test one. In particular g d is the instance of an actual application in the body or one of its stored fields. No descent into the interior of a supplied argument intervenes between the breaking step and this selection.
3. H(c,L) holds by P and ordinary conversion, so the [supply lemma and bounded call](2026-12-15-recurrent-arguments-in-a-failed-typing.md#seventh-test-can-a-cut-lose-its-sort-if-all-the-images-pass-the-argument-tests) apply. J(c,L) is false. One component of Δ or w, **before** this installation, must reveal a call of x within a bounded number of developments from every reduct. That component can depend on this step. Also H(L,p) holds for its specified sort p. Thus there are arbitrarily late R replies with the same R-sorted product for the actual and the declaration. Use the [product argument](2026-12-15-recurrent-arguments-in-a-failed-typing.md#eighth-test-find-such-a-change-behind-every-lost-return).

This rules out charging all losses to only finitely many old pop events on this path. A new one must arise after each restart. It does not yet exclude a sequence of fresh copies of the same value.

### A stronger application test at each restart

At each selected g d the **supplied operand of this application**, d, also fails J at the actual domain. Otherwise H of the application follows by the [moving argument theorem](2026-12-15-reducing-the-argument-of-a-marked-call.md#first-test-ask-both-sides-again). This need not be the operand consumed at the next breaking step, which may be internal to g. In addition, if g reaches λy:Y.t, then t[d/y] does not handle at the applied return by conversion invariance of H. This is the ordinary application problem, with both its operands satisfying all the positional conditions in P.

## Fifth test. A passing operator keeps passing

Here we need an implication in the opposite argument position to the earlier supply theorem. It gives a stronger conclusion too. In any pure type system and fixed context,

    J(f,Πx:A.B) and H(a,A) imply J(f a,B[a/x]).

The assignment returned to f need not itself have an R sort. Neither subject needs to be normal. There is no ordinary typing premise. The [kernel check](#kernel-check) below uses the actual three tests comprising J.

### One reply

If f has no lambda reduct, [neutralStep](../formal/FrontierResearch/Spines.lean#L99-L104) supplies H for f a and excludes lambda reducts of the result, so every reply passes Ready. Otherwise fix any reduction f ↠ λx:L.b and any reduction a ↠ d. Pick c:W after d from H, with A ↠ W. Apply [matchBinder](../formal/FrontierResearch/Functions.lean#L106-L124) with H for f. We only need its agreement on a domain K with L ↠ K and c:K in R.

Now ask J on f **again**, after changing the annotation to K, leaving b as it was. This gives

    K ↠ X       b ↠ z       B ↠ C
    Γ ⊢R λx:X.z : Πx:D.C       Γ ⊢R c:X .

The lambda passes one of the three tests at Πx:D.C. Inversion gives X ↠ D and z:C in R under x:X, allowing assignment reduction on the introduced body. Thus z[c] has R assignment C[c], a reduct of B[a]. More precisely we have both

    δ(z[c]) = (δz)[δc]
    z[c] has a passing R assignment at or below C[c].

Here δ is complete development. Check the alternatives.

* **Ready.** The parameter is never used in function position in z, so development commutes with supplying c. Ready recurs on z[c] without restrictions on c.
* **LastCall.Fits.** In its exceptional first case the same non-use gives commutation, with a chain as the independent result. In the other product cases the domain is a normal nonproduct. Thus c is not a lambda, so commutation holds. If the output is another chain, use the chain test. At a last dependent product C itself is a normal nonproduct, so z cannot be a lambda in the open body typing. Supplying the non-lambda c keeps z[c] a non-lambda, enough for Ready. This argument does not require C[c] to remain a nonproduct.
* **SortInputs.Fits.** Either there is again non-use at the exceptional first step or D is a sort and c is not a lambda. For the reply use [follow](../formal/FrontierResearch/SortInputsTrack.lean#L70-L84) with c:D. It returns a passing assignment below C[c]. This step permits a further shortening in the returned assignment.

### Every request

Induct on n to answer after δⁿ(b[d]), for all choices of the two reductions above. At zero move to z[c] and use the reply. At n+1 use monotonicity to reach δⁿ⁺¹(z[c]). By commutation this is δⁿ((δz)[δc]). The original f can still reach a lambda with body δz, and a reaches δc. Apply induction. Thus neither the first choice of c nor the case passed by the lambda must persist. Join an arbitrary request on f a with the contraction to b[a] and use the development bound for the path from b[a]. This proves J.

## Sixth test. Which actual values can be looked up?

At a failed application g d with P on both operands, neither operand passes J at the assignments in use. For d this was test four. For g use test five. During the head computation in test three, until the breaking step, the whole operator still fails J by conversion and still satisfies P. Each of its function prefixes fails J as well. Indeed if any passed, all its pending operands within this operator satisfy H by P, so repeated use of test five would give J for the whole operator. Apply this in the actual typing, allowing final conversions at every application. This works also when the operator is already a lambda.

Represent the computation on the finite starting code by the [closure and stack argument](2026-12-15-recurrent-arguments-in-a-failed-typing.md#third-test-repeated-visits-force-repeated-consumption). A pending operand carries its environment. A pop binds it to the receiver's parameter and enters the body. At a breaking step throw away the outside stack before selecting the next failed application. The path never needs to look inside an earlier supplied argument to **select** that application. An earlier supplied image has P, weakened in the current scope. Inside the as yet unexamined body that image is a whole copy with unchanged free variables in the ambient scope. Intervening binders cannot have captured it. If a selection ended there or entered that copy, test one and the same final-conversion check as in test four would contradict the failure. Retained binders can be given their chosen changed declarations without affecting these facts.

Thus lookups of old images occur to evaluate the head of an application with pending operands. Every such value fails J in the current use, by the prefix result. Its original assignment after supply is convertible to the one at this occurrence by the ordinary conversion at substitution. By persistence under extension, it **already failed J when supplied**. The same applies to an alias followed by another lookup. Each looked-up image retains P. These are statements about assignments at actual uses and supplies in the computation, not all possible assignments of those expressions.

### Recurrence

There are infinitely many pops and, after each breaking step, a new failed application. At any boundary start again with the finite expanded decorated expression there. Infinitely many entries into code positions are necessary, since each beta contraction enters a body. A position of least depth entered infinitely often can be entered only finitely often from above in that finite tree. Thus it must repeatedly be an operand retrieved from a binding. Its enclosing application is entered only finitely often, creating only finitely many such bindings. Some single pop is looked up infinitely often. Expanding at a later boundary removes the earlier references without changing later pops or the references to them. Thus there are infinitely many such individual pops. At each lookup evaluation must actually reach a lambda and consume an operand, because we are on a finite head computation ending in a contraction and no selections are allowed before the breaking step.

On **one path**, therefore, there are infinitely many distinct breaking steps and infinitely many distinct arguments each looked up infinitely often. Both sets of supplies satisfy P and fail J. This is stronger than having to allow arbitrary earlier supplies without even H. It leaves a specific gap. A recurrent argument may first have been supplied at a step preserving P. The proof has not made that very installation a breaking step.

## Seventh test. One fixed lambda at all the later uses

Take **any one** pop that is subsequently looked up. Let c be its actual argument, originally supplied at L in Γ. The evidence then available includes H(c,L) and H(L,p) at the specified sort of the receiving annotation, by P. J(c,L) fails in Γ. Choose a reply

    c ↠ c₀          L ↠ K
    Γ ⊢R c₀:K       Γ ⊢R K:p .

Here c₀ is a literal lambda and K a product. As in test four these replies can be taken beyond any two prior requests. **Fix this same pair once for all future lookups of the pop**, even infinitely many of them.

At one such lookup let the current context be Γ′ extending Γ. The expanded state at the head, including the entire pending stack, is

    c d₁ … dₙ        with n ≥ 1 .

Use the weakened expressions from Γ. The computation is inside the current failed application of test two or at its final contraction. Therefore the full spine **fails H** at the current requested assignment T. Every strict nonempty prefix, counting c alone, satisfies H at its own assignment. Each dᵢ satisfies P. These facts hold at the current typed terms after the earlier head steps. The stack above is the actual list of operands at this lookup, not a list existentially chosen from a type.

### Leave just this occurrence open

Write X for the assignment used at the head occurrence. We have X ≡ L. Replace this head alone by y under a new declaration y:L after Γ′. Keep every other occurrence fixed, even a copy inside a dᵢ. There is still an ordinary application derivation with the same requests. The head can receive the required first product by ordinary conversion, since the preceding head typing supplied an ordinary sorting of that product. From that point the assignments depend on the operands, which did not change.

In Γ′, **y:L and y d₁ … dₙ:T recover together**. Recover L below any requested reduction, keeping sort p by weakening. In the extension by this reply the new variable handles at X. Each operand still handles at its required assignment by weakening. Repeated neutral application gives H at the whole spine. Thus supplying c in this one position breaks recovery. This produces a failed installation for the actual recurrent value at every use. It is a new open request, not a claim that the original receiving body had to lose P on that pop.

### Keep all the terms R-typed

Use y:K instead, where K is the fixed sorted product. H(K,p) follows from H(L,p). Take **arbitrary** reducts of the dᵢ with R assignments convertible to their respective required domains in Γ′. Such choices exist arbitrarily far down by H, including when an earlier operand has changed. Indeed one may use the original domain requests independently, since instantiating a codomain at a reduct of an earlier operand gives a convertible result. Name the chosen replies rᵢ. Then

* the spine y r₁ … rₙ handles at T under y:K,
* the spine c₀ r₁ … rₙ fails H at T in Γ′,
* both spines themselves have R proofs with the same assignment below T, up to weakening.

For the first assertion use neutral application as before and conversion invariance. For the second the entire term is a reduct of the failing spine. For the last, start at the same K. On each side reduce the current assignment to a product below the product used at this application in the ordinary proof, using confluence and convertibility. Join its domain with the actual assignment of rᵢ. Reduce just that domain and the argument assignment and apply. The resulting type on both sides is identical and convertible to the original return by the substitution law. At the end join with T and use assignment reduction. This does not sort the intermediate assignments.

It follows also that the open and closed-off requests still separate after the dᵢ and the head have been replaced by these R replies. Exact R substitution of c₀:K for y gives the second R proof directly from the first. The failure is strictly about **later** reductions. The fixed pair works independently of the lengths and chosen assignment conversions in all the later contexts. We need not assert P on a newly chosen derivation of c₀.

In the terminology of [C033](../research/claims/C033.md#2-two-classes-of-arguments), every looked-up value fails the spine test even with operands admitting P. These spines use just R-valid extensions as renamings. The terms dᵢ are ordinary arguments with sorted domains by product generation. The fixed-reply conclusion uses H in place of P for their reducts.

## Eighth test. Which operand brings the old value back?

Suppose the same pop is visited again. On the stack d₁,…,dₙ of the preceding test **some operand** dⱼ is itself supplied at a new pop and subsequently looked up, carrying a reference to the old pop. This refers to the actual closures before expansion.

Indeed the current value was saved before the old pop, so it has no access to that pop on its own. Its only possible access is through one of the pending operands. A discarded operand does not supply any access. When a breaking step ends the head computation, the outside stack is discarded in full. Earlier than that a pending operand can enter the computation only through its pop. Going back for the first time to a reference carried by such an operand requires an actual lookup. In particular the selections after a breaking step cannot directly enter its image, by test six. More explicitly, trace the old reference at its next use back through copied environments. It must first come from one of the original pending closures. To enter that closure for its copy of the old reference the computation must have looked up the new binding, possibly through aliases. A saved environment may include unused entries, but an entry that is never followed cannot realize this return.

This pop of dⱼ occurs in the very context Γ′ of the lookup, before any new selection. Its receiving domain is convertible to the corresponding domain reached along c d₁ … dⱼ₋₁. This follows by the head reductions in this prefix, ordinary subject reduction, lambda generation and product injectivity. It too passes P, fails J and has the matching sorted product replies of test seven. Every return uses a new pop, since its binding is made after the preceding lookup. Thus for a recurrent value there are infinitely many different such installations, each of a value carrying it and itself admitting a failed spine test. Distinct installations need not have different erasures or types.

### Controls and remaining gap

In [C018](../research/claims/C018.md) merely following a saved assignment of an identity can yield infinite descent in the presence of an immediate R proof. Here each restart has a failed application with a specific assignment and no possible response to some reduction. Successive such failures are required. No implication from an infinite machine run to failure is used. Nor does this computation require a product with the two-branch head display, which would be vulnerable to [the paired binders](2026-12-14-head-test-limit.md).

The results here do not bound the length of the local suffix or the number of extra declarations. Unlike the earlier path passing through a saved return at each cut, the new path could have infinitely many beta steps without retaining additional binders. The two paths are not asserted identical. Even if started with the closed C092 loss there is no assertion of failure at the sixth round.

**Historical EP remains open.** We have ordinary proofs conditional on failure, and the separate kernel check of test five below. The [printed rule](../research/claims/C001.md) remains refuted. The open spine argument distinguishes a later failure after exact substitution from any inability to join domains at the initial call. Independent review checked the positional recovery and weakening, the first breaking step, the operator theorem, recurrence and the scope of the fixed reply.

Simply replacing literal copies by reducts at a fixed request cannot cure the failure of H, by conversion. Even reducing declarations to R-valid reducts cannot do so, since answers would transfer back by exact substitution of the variables. These observations do not preserve P on the operands or the sequence of selected head computations.

**Next question.** Can we use matching R replies when first installing the actuals, retaining the positional recovery of the operands and still forcing later returning lookups? A failure of P in the course of obtaining a reply might itself provide the next breaking step.

## Kernel check

The following was checked in Lean 4.33.1 from `formal/` via `lake env lean --stdin` on 445bad0. The theorem operator is the implication of test five for arbitrary specifications. Handles is H and Pass is the disjunction on replies. The reported axioms were propext, Classical.choice and Quot.sound. This check does not formalize the choice of an infinite path.

<details>
<summary>Operator theorem</summary>

```lean
import FrontierResearch.SortInputsTyping
import FrontierResearch.Spines
namespace FrontierResearch.OperatorReply
open Regular Tm Root Delay
open NormalReturn (Ready devInst notLambda)
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {f a b c d v z w T A B C E K L U W : Tm S}
def Pass (f T : Tm S) := Ready f ∨ LastCall.Fits f T ∨ SortInputs.Fits f T

def J (P : Spec S) (Γ : List (Tm S)) (f T : Tm S) :=
  ∀ {v}, Red f v → ∃ w W, Red v w ∧ Red T W ∧ R P Γ w W ∧ Pass w W

theorem J.handles (h : J P Γ f T) : Handles P Γ f T := by
  intro v r
  obtain ⟨w,W,t,p,d,_⟩ := h r
  exact ⟨w,W,t,p,d⟩

def Comm (z c : Tm S) := dev (z.inst c) = (dev z).inst (dev c)

theorem last (h : LastCall.Fits (lam K z) (pi A B))
    (v : R P Γ c A) (d : R P (K :: Γ) z B) :
    Comm z c ∧ Pass (z.inst c) (B.inst c) := by
  generalize eq : pi A B = T at h
  cases h with
  | first _ u r =>
    unfold NormalReturn.arr at eq
    cases eq
    rw [inst_ren_succ]
    exact ⟨devInst u _,.inr (.inl (.rest r))⟩
  | rest g =>
    cases g with
    | last _ p _ q =>
      cases eq
      have n : NonLam c := notLambda p (Subject.sound v)
      exact ⟨Functions.commutesAt _ (fun _ _ => n),
        .inl (.stop (LastCall.noNewLambda (notLambda q (Subject.sound d)) n))⟩
    | step _ p w =>
      unfold NormalReturn.arr at eq
      cases eq
      rw [inst_ren_succ]
      exact ⟨Functions.commutesAt _ (fun _ _ => notLambda p (Subject.sound v)),
        .inr (.inl (.rest w))⟩
    | leaf _ q => cases eq; exact (q .refl).elim

theorem consume (h : Pass (lam K z) (pi A B)) (x : R P Γ (lam K z) (pi A B))
    (v : R P Γ c K) :
    Comm z c ∧ ∃ W, Red (B.inst c) W ∧ R P Γ (z.inst c) W ∧ Pass (z.inst c) W := by
  obtain ⟨_,_,t,d,_⟩ := Repair.generation x
  obtain ⟨_,_,eq,r,s⟩ := t.pi_inv
  cases eq
  have y : R P Γ c A := .reduce rfl v r
  have j : R P (K :: Γ) z B := .reduce rfl d s
  rcases h with u | u | u
  · have q : Ready (z.inst c) := u.next c
    cases u with
    | stop g => exact (g rfl).elim
    | more _ g _ => exact ⟨devInst g _,_,.refl,instantiate j v,.inl q⟩
  · obtain ⟨p,q⟩ := last u y j
    exact ⟨p,_,.refl,instantiate j v,q⟩
  · obtain ⟨_,e,k,w⟩ := SortInputs.follow u x y
    refine ⟨?_,_,e.red,k,.inr (.inr w)⟩
    rcases u.left with n | ⟨_,_,_,_,_,eq,t,_,_⟩ | ⟨_,_,_,_,eq,_,_,g,_⟩
    · exact (n rfl).elim
    · cases t
      have n : NonLam c := notLambda (by intro _ _ r; cases r.fromSort) (Subject.sound y)
      exact Functions.commutesAt _ (fun _ _ => n)
    · cases eq
      exact devInst g _

def Answer (P : Spec S) (Γ : List (Tm S)) (v T : Tm S) :=
  ∃ w W, Red v w ∧ Red T W ∧ R P Γ w W ∧ Pass w W

theorem Answer.before (h : Answer P Γ w T) (r : Red v w) : Answer P Γ v T := by
  obtain ⟨_,_,p,q,d,t⟩ := h
  exact ⟨_,_,r.trans p,q,d,t⟩

theorem choose (g : J P Γ f (pi A B)) (h : Handles P Γ a A)
    (r : Red f (lam L b)) (s : Red a d) :
    ∃ z c, Red b z ∧ Red d c ∧ Comm z c ∧ Answer P Γ (z.inst c) (B.inst a) := by
  obtain ⟨c,_,dc,aw,y⟩ := h s
  obtain ⟨K,_,_,_,_,lk,_,_,_,_,_,_,u⟩ := Functions.matchBinder g.handles r y aw
  obtain ⟨_,_,p,q,x,t⟩ := g (r.trans (.lam lk .refl))
  obtain ⟨X,z,rfl,kx,bz⟩ := fromLam p
  obtain ⟨_,_,rfl,_,bc⟩ := q.pi_inv
  have w : R P Γ c X := .reduce rfl u kx
  obtain ⟨e,_,l,o,m⟩ := consume t x w
  exact ⟨_,_,bz,dc,e,_,_,.refl,((bc.sub (single a)).trans (Root.arg _ (s.trans dc))).trans l,o,m⟩

theorem rounds (g : J P Γ f (pi A B)) (h : Handles P Γ a A) (n : Nat)
    (r : Red f (lam L b)) (s : Red a d) :
    Answer P Γ (advance n (b.inst d)) (B.inst a) := by
  induction n generalizing b d with
  | zero =>
    obtain ⟨_,_,bz,dc,_,ok⟩ := choose g h r s
    exact ok.before ((bz.sub (single _)).trans (Root.arg _ dc))
  | succ n ih =>
    obtain ⟨z,c,bz,dc,e,_⟩ := choose g h r s
    apply Answer.before _ (Budget.mapRed _ ((bz.sub (single d)).trans (Root.arg z dc)))
    unfold Comm at e
    rw [advance,e]
    have rz := r.trans (Red.lam .refl (bz.trans (Par.id _).triangle.red))
    exact ih rz ((s.trans dc).trans (Par.id _).triangle.red)

theorem operator (g : J P Γ f (pi A B)) (h : Handles P Γ a A) :
    J P Γ (app f a) (B.inst a) := by
  intro v q
  by_cases e : ∃ L b, Red f (lam L b)
  · obtain ⟨L,b,r⟩ := e
    have t : Red (app f a) (b.inst a) := .trans (.app r .refl) .beta
    obtain ⟨z,p,l⟩ := Conv.join (.trans (.symm (.red q)) (.red t))
    obtain ⟨n,w⟩ := Parallel.count l
    exact (rounds g h n r .refl).before (p.trans (Delay.bound w))
  · have k : Spines.Stuck f := fun r => e ⟨_,_,r⟩
    obtain ⟨u,o⟩ := Spines.neutralStep k g.handles h
    obtain ⟨_,_,p,l,r⟩ := o q
    exact ⟨_,_,p,l,r,.inl (.stop (by intro _ _ eq; cases eq; exact u (q.trans p)))⟩
#print axioms operator
end FrontierResearch.OperatorReply
```

</details>
