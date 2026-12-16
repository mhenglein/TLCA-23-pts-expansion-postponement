# Recovery at the assignment actually used

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7756401329) · [Historical problem](../research/problem.md)

**Result.** In any failure, the [next missed introduction](#second-test-choose-the-next-jump-before-the-reply) can be forced from one visible lambda occurrence of the current saved return. It survives in **every** reduct. For each actual body reply one can also force [one visible origin](#fourth-test-a-single-source-in-every-assignment-of-that-body) in the body or a single declaration. It survives in **every R assignment to that body**, even if the formation choices change. There is a separate [comparison of hidden fields](#fifth-test-can-the-saved-fields-also-be-compared) keeping the visible assignment fixed. These are necessary conditions. Historical EP remains **open**.

## Plan

The [previous argument](2026-12-16-which-operator-receives-the-copy.md#fifth-test-force-an-input-which-exposes-a-lambda) locates one repeated literal operator in the source of every sufficiently late missed return. An occurrence in a saved field, or erased on the way to a body assignment, need never be visible there. Try to select a line of missed introductions with an inescapable visible source in the actual assignments. Check erasing redexes first. Compare assignments with different sorts and dependent domains. Test the invariant on the loop, the normal supply and paired binders. Seek either a well-founded origin order or a genuine failure and pivot within eight unsuccessful tests. Except for the indicated kernel check the arguments here are informal.

## First test. Which lambda can be erased?

Use [these conventions and finite paths](2026-12-16-which-operator-receives-the-copy.md#second-test-work-in-the-original-specification). In an R-valid context a loss at t:T means an ordinary typing with no reply

    t ↠ u      Γ ⊢R u:V      V ≡ T .

Equivalently require T ↠ V, by joining assignments. Failure of H asks for **some reduct** with a loss at the indicated assignment. Both a loss and failure of H persist by further subject reduction in D. [C081](../research/claims/C081.md#main-proof) supplies a loss at a sort if EP fails. No normalization or functionality is assumed.

The source syntax carries an extra field at a lambda λx:A.b⟨B⟩, with its chosen product rule, b:B and B:q under x:A. Ordinary comparisons drop the extra field at every lambda. Write |D| for dropping all such fields. In particular the domain and body outside any further extra fields are visible. Beta substitutes into every field of the retained body and discards the consumed lambda's own A and B. No rule projects a field into its parent's place. Labels on lambda constructors are passive, copied by substitution. Use [decorated subject reduction, lifting and confluence](2026-12-15-recurrent-arguments-in-a-failed-typing.md#first-test-start-with-a-genuine-failure), with the ordinary rule choices retained. Confluence holds with the labels, by the same parallel proof. No beta step takes an occurrence inside an extra field to a visible position.

Consider a jump at a surviving lambda. Its domain was repaired to A′ at its chosen sort. Work now in the R-valid extension Δ with x:A′. The body has a reply v:W in R, reduced on the assignment to give |B| ↠ W. This is a reply below the specified body request. We have

    Δ ⊢D |B|:q      Δ ⊢R v:W      |B| ↠ W
    no reduct of W has R sort q in Δ.

Otherwise reduce the assignment of v further to that sorted reduct and use the original product rule. The next source in the head argument is the **unchanged B**. The actual loss is at W. A different successful body reply would also suffice for repairing this request.

The erasure danger is real. In ★ use a saved B = (λz:(★ → ★).★) (λu:★.u) at λx:★.x. Ordinary conversion gives the body this assignment. Both visible lambdas of B disappear on the way to the R assignment ★ of x. Here there is no loss. We need the negative assertion at W to force an occurrence to survive.

## Second test. Choose the next jump before the reply

Starting at an **actual loss**, one can descend in the literal subject to a missed introduction without doing any beta steps on it. Strip final conversions. At an application both children having replies would suffice, by joining just the domain and using the actual operand reply in the return. Descend to a losing child. Try the domain at a binder first. On success extend by a sorted reply to it and transport the ordinary proofs by context conversion. If a product still fails descend to its codomain. At a lambda with a losing body descend into the body. At a lambda with a body reply we have the jump just described. Atoms cannot lose. These are the [ordinary child choices](2026-12-15-recurrent-arguments-in-a-failed-typing.md#a-loss-can-always-enter-another-saved-field). Every descent strictly shortens the subject, in a context which can grow.

Give each visible lambda of B a fresh distinct number, additional to all earlier labels. For a decorated reduct D of B let J(D) consist of the numbers that can be used as follows.

1. Reduce D further to E whose erasure is a loss at q in Δ.
2. Make just the literal descents above from E, with the transported ordinary choices, ending at a jump. Record the number of this lambda.

J(D) is nonempty. Lift |B| ↠ W from B, join the result with D, and use persistence of loss at W. Every such jump has a visible numbered ancestor, since no step exposes a saved field. The sets can only decrease on reduction. Choose a D₀ minimizing their cardinality. For any other D join D₀ and D with all the numbers retained. At the join the set is still J(D₀) by minimality. Thus

    ∅ ≠ J(D₀) ⊆ J(D)   for every decorated reduct D of B.

In particular **each** number in this minimum occurs visibly in every such D. Otherwise a later jump could not use it. This also holds for every compatible reduction of the ordinary B with the numbers, by lifting. It is a claim about descendants of individual occurrences, including when identical lambda texts occur elsewhere.

Choose one such number. Below **any** assigned W as above, along **any** lift of the specified path from B, and even after any further reduction, a further loss admits that number as the immediate next jump by literal descent. The context at the start is the same Δ. The later extensions, domain replies, positions and body replies need not coincide. No single literal lambda text is asserted to persist.

One can re-mark all visible copies of this number at any D and repeat, restricting to jumps using the original number. The sets are again nonempty by the preceding property. Thus along any prescribed infinite reduction one can follow a single line of descendants with the same continuing eligibility, by choosing a new copy after each step.

### Keeping the economical head path

This choice works simultaneously with the [consumption condition](2026-12-16-which-operator-receives-the-copy.md#third-test-require-consumption-of-pending-operands). Start with an E and a literal descent witnessing the chosen number. Use the [standard path factorization](2026-12-16-tracking-the-repeated-abstraction.md#kernel-check-of-finite-paths) from B, with passive labels. At each descent expose just the matching constructor by head steps and take the indicated child. Labels agree because factorization compares the surviving constructors themselves. Use the decorated version, [including all fields](2026-12-15-recurrent-arguments-in-a-failed-typing.md#second-test-read-the-whole-path-on-finite-code).

The current child reduces to the one used in E. Its ordinary assignment agrees up to conversion by decorated subject reduction with the retained choices and product injectivity. Domain repairs on the E side still work since the current annotation reduces to that annotation. Transport through the **same** extensions. Thus all the visited states still fail H, witnessed by the corresponding requests. At the terminal lambda the saved field reduces to the one on the E side, so has the same new failed request by composition. Keep the jump evidence and number in shortening the head segment. The shortcuts of the consumption argument discard an untouched pending operand or a computation confined to its discarded operator. They leave the final marked lambda and its evidence intact.

Repeat with fresh occurrence numbers in the new unchanged saved field. Consequently the [fixed operator and two original sites](2026-12-16-which-operator-receives-the-copy.md#two-uses-and-an-original-pair-of-binders) still exist on a trace with the new condition **at every jump after the first**, including those bypassed in the subsequence argument. Ranks still refer to the original code. Forget the temporary numbers before testing literal equality or tracking intact copies in that argument. The recurring operator and the next jumping lambda play different roles. Only the latter has so far been forced visibly into every reduct of the preceding B.

## Third test. Compute a common source without choosing an R proof

For a term v in Δ define the following partial calculation. There are no side conditions for typing. This extends the [principal calculation on a neutral spine](../formal/FrontierResearch/PrincipalSupplySpine.lean#L13-L34).

* At a variable take its declaration in this scope.
* At a sort or product write a hole for a literal sort.
* At λx:A.b write Πx:A. followed by the result on b under x:A.
* At f a compute on f. Take weak-head steps to the first product Πx:D.F and return F[a/x], with **the actual a**. Do not reduce a, even when needed in a domain comparison. The calculation is undefined if the product is never reached.

The result is either a single fixed expression or a fixed telescope of products ending in just one sort hole. In the latter case, if a product is needed the telescope must already be nonempty. Substitution changes its fields but never the hole. In the former case weak-head evaluation is deterministic. Label the written lambdas of v and of declarations distinctly and carry the labels through the calculation. Then every lambda in the result has the **same** origin for all fillings. In fact these lambdas can come only from

* written domains of lambdas and actual operands encountered while following lambda bodies and application operators from the root of v, or
* the declaration of the one head variable where this walk ends, if it is free in v.

A head variable bound along the walk uses one of those same written domains. In the hole case no free head declaration contributes. Products newly formed by the calculation introduce no lambda. The bound includes all positions inside domains and actual operands, under arbitrary binders. No conclusion of normalization is needed.

**Assignment bound.** Every D typing of v supplies a filling, if necessary, with output convertible to the assignment. Every R typing supplies one with output **reducing to** the assignment. No typing of the output itself is required. At application in D use confluence to obtain a product reduct of the computed function assignment. Expose its first product by [standardization](../formal/FrontierResearch/WeakHead.lean#L103-L115) and compare codomains by product injectivity. In R, if an assigned product reduces from the output, [head factorization](../formal/FrontierResearch/TwinStream.lean#L40-L48) puts that very product below the first exposed one. Substitute the same operand. At lambda use congruence on the result for the body. Weakening renames the calculation, including its head paths, and final changes of assignment compose. These steps are checked [below](#kernel-check-of-the-assignment-bound). The argument with labels follows by positional copying. It does not require an R proof using those labels.

This is stronger here than comparing types only up to conversion through products as in [C026](../research/claims/C026.md#why-the-test-works). The calculation gives one actual syntactic source before the reductions. Where two fillings differ, **all lambdas are in literally the same telescope domains**. Even the sort hole is unnecessary after [collapsing sort names](../formal/FrontierResearch/Collapse.lean#L9-L19).

## Fourth test. A single source in every assignment of that body

Fix the visible number j chosen in test two. Fix **any** body reply v:W as in the first test. Take any path from |B| to W, lifting to decorated syntax. Also fix any path to W from a filled output for v as in test three. Mark each lambda in this output separately, retaining also its source from v or the head declaration. Copy the output marks along the second path. At W put the two sets of marks on the same visible positions of the lifted term. There is no need for the two starting terms to agree or for their reductions to be synchronized before W.

Repeat the minimization of test two from this doubly marked term. Count only possible next jumps using number j, and record their **output marks**. Every reduct still permits such a jump after further reduction. This follows by forgetting the output marks, applying test two and lifting the resulting steps with the marks. Thus the new minimum is nonempty too. Take one output mark p in it. We obtain both conclusions below.

1. Below every further reduction from this marked W there is a literal loss with an immediate jump bearing **both** j and p. In particular one can prescribe that jump in pulling back the path to B. The output mark is read on the W side, after the indicated reductions. Only the number from B is required on the head path.
2. The very same p survives visibly in **every reduct of its filled output**. Indeed any such reduct joins the marked W on forgetting the B numbers and decorations, by confluence with the output marks. If p was missing it could not appear at the join, contradicting the first assertion by lifting the W path. Changing a terminal sort cannot alter this persistence. A product telescope reduces pointwise, with the sort untouched. Hence every R assignment of v in Δ has a copy from that very p, along every witnessing output path, and so does every reduct of each such assignment.

This locates a fixed visible position of v or one free head declaration, even under alternative reduction and formation choices. The body v is fixed **after** its reply was chosen. Varying v can vary p. The number j in B was fixed **before** v was chosen. A different terminal sort need not support a loss at q or even an ordinary comparison with W. The conclusion transferred there concerns visible descendants, with no typing assertion about a jump in that assignment.

For example, in ★ put

    T = Πk:((★ → ★) → ★).k (λu:★.u)     g:★ → T      v = g ★ .

Here T has R sort ★ and is normal. The lambda survives in every assignment of v by the calculation. It comes solely from g's declaration. Neither an argument origin nor failure follows from survival. Conversely, the conclusion for a genuine missed return rules out a proposed reply for which the lambdas of the output can each be eliminated, even by different reductions. It also requires the jump itself among the continued uses of the surviving occurrence below W.

### Comparing all the choices at once

There is a simultaneous version of the visible conclusion. For the fixed Δ, B, body and j take any family of replies v:W of this jump with specified paths from B and from their respective outputs. Choose one p per presentation so that each survives as in test four and **any finite list** can be followed to one and the same next missed introduction using all its chosen marks. The paths to the joint loss can depend on the list.

Indeed the distinct data relevant to this construction are countable. Take presentations up to the actual paths on syntax, including visible output marks, and ignore proofs of typing. Body replies are reducts of a fixed body and W is below |B|. The finite output calculation uses the fixed finite context. If a terminal sort is needed, it occurs at the end of W, since the telescope and terminal sort persist. So even an arbitrary set of sorts adds no choices here. Reductions from fixed terms have only countably many finite paths, working up to alpha.

Process these presentations in order. Maintain one decorated reduct of B with all earlier extra marks, below their respective W along chosen paths. Require that after any further reduction one can reach a loss with a single immediate jump bearing j and all the chosen p's. Initially use B with j. Join the current reduct and the next lifted presentation over B, forgetting only the extra output marks. Carry the extra marks from each side along its own path and put them together at the join. The old requirement holds by forgetting the newest marks. Minimize the possible new marks at such a joint jump, as in test four, and retain one. This maintains the requirement. Each chosen mark survives in all reducts of its own output by the same marked confluence argument, now joining through this finite stage. Stop after the largest index of a given finite list. No infinite syntax or uniform bound on how far one must go has been used.

## Fifth test. Can the saved fields also be compared?

A visibly surviving lambda could carry an arbitrary saved assignment chosen by ordinary conversion. The following comparison rules out the possibility that this choice alone supplies indispensable code with no counterpart at all on the reply side. Here **only**, map every sort to ★:★ with its one product rule. Forget source labels for equality. Keep all saved fields. Call this map painting. It preserves ordinary typing by [induction on rules](../formal/FrontierResearch/Collapse.lean#L57-L73), and the same argument works for the decorations of test one.

**Lemma.** Two valid decorations of the same visible expression in the same ordinary context can be joined after painting by reducing **inside saved fields alone**. They need not use matching ordinary formation rules or matching proofs.

To prove this, first use an auxiliary ordinary system at ★ on the fully decorated syntax. Declarations and assignments are decorated too. Conversion compares this syntax by beta, including its fields. In the lambda rule require the literal saved B to be the assignment of b and require Πx:A.B sorted. All other rules are ordinary on this syntax.

* Confluence is the same parallel proof. It gives product injectivity. Substitution acts on all fields and compositions agree by induction on syntax. The typing proof is by induction on the rules, with the same lifted substitution in b and B. Context conversion for sorted convertible declarations follows by using the variables with conversion. Generation strips conversions and weakens premises under any last added variable. Every assignment has sort ★ in this full system. Induct on the typing, using ★:★ at literal sorts, the declaration sorting at lookup and the product formation premise at a lambda. At application invert the sorting of the assigned product and substitute the argument in the resulting codomain sorting.
* Full subject reduction follows by the ordinary rule induction. At a beta root compare the assigned product of the operator to the introduced product by generation and product injectivity. Convert the operand to the written domain, substitute it throughout the body proof and convert back using the original result sorting. For a change of saved B use reduction at its sort, convert b to the new B, introduce and convert the product back. For a domain change use context conversion in both b and B. A body change retains its assignment by induction. Products use the same domain transport. At a changed operand convert the instantiated assignment back to the old sorted one. Final conversions keep their targets. These arguments concern D only.
* Full assignments in one full context are unique up to full conversion. Induct on the subject using generation. At lambda the assigned product before conversion is written in the syntax. At application use the induction on the operator, product injectivity and substitution. Sorts and products have the sole result ★ and lookup is unique.

Now compare **fully typed** terms with identical visible syntax in the same full context. Induct on that visible syntax. Join component decorations recursively. At binders first join the domains, using subject reduction for their sortings, and compare in the common extension by context conversion. At a lambda the bodies join by induction, so their two saved assignments are fully convertible by subject reduction at this common body and uniqueness. Join the assignments by arbitrary beta steps, all hidden at this lambda. This proves the hidden-only assertion for fully typed terms. In particular, fully typed terms with merely convertible erasures are fully convertible. Lift a join of the erasures from both sides, then use the result for identical erasures. Lifting holds by syntactically copying visible steps and using full subject reduction.

Finally each decoration from test one lifts after painting to a fully typed term with that very syntax, in **any** valid full decoration of its painted context. Require only that the resulting assignment erase to something convertible to the painted ordinary assignment. Induct on the [erasure-based rules](../formal/FrontierResearch/Decoration.lean#L10-L24). At atoms use lookup or ★ and ordinary generation. Product and lambda domain and formation inputs typed at sorts can be assigned ★ exactly. Indeed if a full assignment erases to a term convertible to ★, lift the reduction to ★ and use full conversion. At lambda compare the lifted body's assignment to the lifted saved field by the result for convertible erasures. Both are fully typed by correctness and the formation induction. This gives the literal assignment for introduction. At application the inferred operator assignment erases to a term convertible to a product. Lift exposure of a product by confluence, convert to it and compare its domain to the argument assignment by the same result. Apply and use product injectivity on erasures to get the required return comparison. An ordinary final conversion only composes that comparison. Valid full contexts exist by lifting the ordinary declaration sortings in order, using [existence of decorations](../research/claims/C017.md#decoration-and-its-typing). This finishes the proof without assuming a lift of ordinary conversion in advance.

### Using the calculation on the actual reply

Decorate the painted Δ and v canonically by using the calculation of test three **on decorated syntax**. In context order decorate the declarations. Decorate subterms, extending by the decorated written domain at a binder. At each lambda put the calculated body assignment in the saved field. At application expose the calculated product by full head steps and substitute the decorated actual. This construction gives full ordinary typings.

Here is the justification. Induct on ordinary generation, computing a full subject and full assignment whose erasures are the visible subject and its calculated output. Require conversion of this last output to the ordinary assignment, as in test three. Lookup and the two sort results are exact. At product formation the components can be given ★ by the lifting argument above. At a lambda the inferred full body assignment is itself sorted by full correctness. Use it as written. At application exposure terminates by the ordinary product comparison. The exposed full product is sorted by full reduction. Use the argument comparison for convertible erasures from the lemma to type the actual at that domain. All the resulting syntax is fixed by the calculation regardless of proofs.

By test three the full output erases to an expression reducing to the painted W. Lift the path to give a fully typed decoration of that W. Its erasure-based typing follows by dropping the extra fields in all comparisons. Compare with the decoration reached from B on the other side. The lemma joins them **without changing the visible W**. This works for any finite family of such presentations of the identical visible W, by repeating the lemma on the last common reduct. The full typing after each join is retained.

Every lambda in this common syntax, even in a saved assignment, descends on the calculation side from a **visible** lambda of v or of a declaration of Δ. Indeed the recursive calculation only copies domains, declarations and actuals, makes products and reduces. When decorating a lambda it uses the visible site itself. Induct over the subterms and declaration order. A declaration may itself have saved fields from earlier declarations. This is why the single-head bound of test three is asserted only on the visible part. Arbitrary hidden steps preserve ancestry. On the B side one can follow exactly the same selected steps before painting, since neither sort names nor labels affect a beta redex. Original ordinary typing at q is preserved there. There is no inverse transport of an R proof from ★.

## Sixth test. Recurrence after an arbitrary choice of reply

Here is a way to ensure the last comparison applies to repeated sites. Start at a failure with a finite decorated source, giving each lambda its own permanent site label. Allow the failing moves of [the segment argument](2026-12-16-which-operator-receives-the-copy.md#segment-ending-at-a-fresh-return-request) and also arbitrary compatible reductions anywhere in the current decoration. These preserve failure of H. No move creates new site labels in the current term, even when extending the context. At any reachable state consider the set of triples of old labels that can occur as follows after some finite continuation.

* In a fresh application of the [literal recurrence argument](2026-12-16-which-operator-receives-the-copy.md#two-uses-and-an-original-pair-of-binders), number all current binders afresh for its ranks. Use test two for the next jump choices.
* Take the old label of the fixed repeated operator and the old labels of a pair of outer and inner sites repeatedly installing its copies and entering the missed field, respectively.

This is a finite, nonempty set by that argument. It can only shrink as the start advances. Reach a minimum once and fix a triple there. It remains attainable after **every** further finite continuation, including after a jump, the reduction to any actual W of test one and any hidden comparison steps of test five on that side. In particular the three labels must all occur in the resulting decoration. Their occurrences can be chosen as ancestors of later repeated uses, since the new ranks are assigned there or after further moves involving only selected parts and copies of existing syntax. Use finiteness of the occurrences to choose a source for infinitely many uses in each role.

Thus after any such comparison, all three recurrent roles can still be realized with matching lambda positions inherited, on the calculation side, from actual v or Δ. These positions may be hidden. The roles need not appear at distinct old labels. A different continuation may supply different literal operators. This is stronger than just finding a copy in a discarded argument, and weaker than forcing the **same literal operator** visibly through every assignment. The latter does not follow by forgetting labels or sort names.

## Controls and remaining question

* **Nonfunctional choices.** Add ★:t and t:★ to the one-sort entries, with t fresh, and use the T of test four. The term λx:T.★ has R assignments Πx:T.★ and Πx:T.t by the original product rule, since both final sorts have sort ★. They are not convertible. The surviving lambda in T is inherited from a written domain in both. Comparing the assignments by ordinary conversion would be invalid.
* **Dependent domains.** In [C089 Five](../research/claims/C089.md#tests) with v = g e, the calculation uses the first product of the actual declaration of g. In the displayed specialization of [its proof](../research/claims/C089.md#proof), the output is exactly the weakened E(σ) in the case of the specified head path. The expression g e has no written lambda at all. An indispensable next jump must then be supplied by g's declaration, through its head calculation. The same reasoning works with an unbounded suffix of local variables. The claim does not turn an arbitrary conversion into the specified head path or extract failure of closed specialization alone.
* **Survival without failure.** Each [C018 frame](../research/claims/C018.md#a-loop-with-a-visible-identity) retains its displayed identity in every reduct. The initial identity of that construction has an R typing. Syntax, recurrence and persistence of visible positions alone cannot certify a missing sort.
* **Paired binders.** A next jumping lambda need not be in any prescribed product position. In particular the [dummy binder obstruction](2026-12-14-head-test-limit.md#correction-on-15-december) is unaffected. The case of a later permanent loss in [C092](../research/claims/C092.md#the-more-restrictive-test) remains the relevant one.

**Review and status.** Independent read-only checks covered the visible minimization, its pullback with passive marks, the assignment comparison, the full typing argument and recurrence after minimizing attainable triples. The reviewers suggested the refinement to single lines of copies and keeping terminal sorts separate. The simultaneous comparison is an additional informal consequence. Nothing here supplies the missing reduction-only sort or a genuine counterexample excluding both historical endings. The [printed direction](../research/claims/C001.md) remains separate.

**Next test.** At the indispensable jumping occurrence in the output, its source lambda in the actual operand, annotation or declaration has an R introduction before the output calculation. Can its body assignment be kept through the particular substitutions that expose this occurrence, allowing a compatible reduct of the open product before the first dependent supply? The proof above locates the occurrence in every alternative. It gives no such transport theorem.

## Kernel check of the assignment bound

The question for Lean is whether the result of the calculation can compare to **all** R assignments of a fixed ordinary subject, keeping sort names, with literal domains outside the terminal ambiguity. Tested with Lean 4.33.1 on base `cc51f28d728c75d4ee0f6c869f5862588401ca19` from `formal/` via `LEAN_NUM_THREADS=1 lake env lean --stdin`. The first test after collapse gave one output for all assignments. The stronger test below works in the original specification. `Ends` compares the actual calculated expressions **before** assignment reductions. `Out` does not assert typability. The axiom report for `universal` lists `propext` and `Quot.sound`. Neither the passive labels nor the jump or recurrence arguments were formalized.

```lean
import FrontierResearch.HeadFrame
namespace FrontierResearch.Readback
open Tm Regular TwinStream Uniqueness
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {v A B T U : Tm S}

inductive Out : List (Tm S) → Tm S → Tm S → Prop where
  | lookup {Γ i T : _} : Lookup Γ i T → Out Γ (var i) T
  | srt {Γ x y : _} : Out Γ (sort x) (sort y)
  | prod {Γ A B y : _} : Out Γ (pi A B) (sort y)
  | abs {Γ A b B : _} : Out (A :: Γ) b B → Out Γ (lam A b) (pi A B)
  | call {Γ f a T A B : _} : Out Γ f T → Head T (pi A B) → Out Γ (app f a) (B.inst a)

inductive Ends : Tm S → Tm S → Prop where
  | same {X : _} : Ends X X
  | last {p q : _} : Ends (sort p) (sort q)
  | more {X Y Z : _} : Ends Y Z → Ends (pi X Y) (pi X Z)

theorem Ends.sub (e : Ends T U) (σ : Nat → Tm S) : Ends (T.sub σ) (U.sub σ) := by
  induction e generalizing σ with
  | same => exact .same
  | last => exact .last
  | more _ i => exact .more (i _)

theorem Ends.expose {X Y : Tm S} (e : Ends T U)
    (p : Head T (pi A B)) (q : Head U (pi X Y)) : A = X ∧ Ends B Y := by
  cases e with
  | same => cases HeadFrame.same p q rfl rfl; exact ⟨rfl, .same⟩
  | last => cases p with | cons s _ => cases s
  | more k =>
    cases p with
    | cons s _ => cases s
    | nil =>
      cases q with
      | cons s _ => cases s
      | nil => exact ⟨rfl, k⟩

theorem agree (g : Out Γ v T) (h : Out Γ v U) : Ends T U := by
  induction g generalizing U with
  | lookup d => cases h with | lookup k => cases lookupEq d k; exact .same
  | srt | prod => cases h; exact .last
  | abs _ i => cases h with | abs k => exact .more (i k)
  | call _ p i =>
    cases h with
    | call k q => exact ((i k).expose p q).2.sub _

theorem shift (g : Out Γ v T) (ρ : Nat → Nat)
    (l : ∀ {i X}, Lookup Γ i X → Lookup Δ (ρ i) (X.ren ρ)) :
    Out Δ (v.ren ρ) (T.ren ρ) := by
  induction g generalizing Δ ρ with
  | lookup d => exact .lookup (l d)
  | srt => exact .srt
  | prod => exact .prod
  | abs _ i =>
    apply Out.abs
    apply i
    intro j X k
    have eq (X : Tm S) : (X.ren Nat.succ).ren (under ρ) = (X.ren ρ).ren Nat.succ := by
      rw [ren_ren, ren_ren]; rfl
    cases k with
    | zero => rw [eq]; exact Lookup.zero
    | succ d => rw [eq]; exact Lookup.succ (l d)
  | call _ p i => rw [ren_inst]; exact .call (i ρ l) (p.ren ρ)

def Rel (k : Mode) (T U : Tm S) :=
  match k with
  | .ordinary => Conv T U
  | .only => Red T U

theorem bound {k : Mode} (h : Has P k Γ v T) :
    ∃ U, Out Γ v U ∧ Rel k U T := by
  induction h with
  | @ax _ y _ => exact ⟨sort y, .srt, by cases k; exact Conv.red .refl; exact Red.refl⟩
  | start => exact ⟨_, .lookup .zero, by cases k; exact Conv.red .refl; exact Red.refl⟩
  | @prod _ _ _ _ _ y _ _ _ _ _ => exact ⟨sort y, .prod, by cases k; exact Conv.red .refl; exact Red.refl⟩
  | wk _ _ i _ =>
    obtain ⟨_, d, r⟩ := i
    refine ⟨_, shift d Nat.succ (fun l => .succ l), ?_⟩
    cases k
    · exact Spines.convRen r _
    · exact Red.ren r _
  | @abs _ A _ _ _ _ _ i _ =>
    obtain ⟨_, d, r⟩ := i
    refine ⟨_, .abs d, ?_⟩
    cases k
    · exact piCod A r
    · exact Red.pi .refl r
  | @app _ _ a A B _ _ i _ =>
    obtain ⟨T, d, r⟩ := i
    cases k
    · obtain ⟨_, p, q⟩ := Conv.join r
      obtain ⟨_, _, rfl, _, _⟩ := q.pi_inv
      obtain ⟨_, _, g⟩ := HeadFrame.readyOf (WeakHead.standard p)
      exact ⟨_, .call d g, convSub (piParts ((Conv.red g.red).symm.trans r)).2 (single a)⟩
    · obtain ⟨_, _, g⟩ := HeadFrame.readyOf (WeakHead.standard r)
      obtain ⟨_, _, eq, _, u⟩ := (g.factor r).pi_inv
      cases eq
      exact ⟨_, .call d g, u.sub (single a)⟩
  | conv e _ _ c i _ =>
    cases e
    obtain ⟨_, d, r⟩ := i
    exact ⟨_, d, Conv.trans r c⟩
  | reduce e _ c i =>
    cases e
    obtain ⟨_, d, r⟩ := i
    exact ⟨_, d, Red.trans r c⟩

theorem universal (d : D P Γ v T) :
    ∃ Y, Out Γ v Y ∧ Conv Y T ∧
      ∀ {V}, R P Γ v V → ∃ Z, Out Γ v Z ∧ Ends Y Z ∧ Red Z V := by
  obtain ⟨Y, y, c⟩ := bound d
  refine ⟨Y, y, c, ?_⟩
  intro V r
  obtain ⟨Z, z, p⟩ := bound r
  exact ⟨Z, z, agree y z, p⟩

#print axioms universal
end FrontierResearch.Readback
```
