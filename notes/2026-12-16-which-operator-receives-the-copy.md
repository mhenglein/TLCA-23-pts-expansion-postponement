# Which operator receives the repeated copy?

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7755840672) · [Problem](../research/problem.md)

## Plan

In the [indexed recurrence](2026-12-16-tracking-the-repeated-abstraction.md#fifth-test-where-the-copies-can-come-from) some real operator must take the repeated term inside its first input. That operator might change at every visit. Can one recover a fixed origin by following the pending arguments of the recurring call itself? Try the restriction on the auxiliary heads first, then work directly on the original syntax. Check dependent later operands that can discard all the earlier work. Require real failed return requests, not just unfolding. Check which projections of the type of the fixed caller are forced. Pivot by eight unsuccessful tests. New arguments below are informal.

## First test. Why the first argument need not be the important one

In the [indexed construction](2026-12-16-separate-sorts-for-the-auxiliary-calls.md), types with a second domain eᵢ are useful for finding what an operator does on its first actual. The [joint-sort lemma](../research/claims/C026.md#why-the-test-works) implies equality of levels for ordinary sortings of convertible expressions. Indeed the diagonal, axiom and product cases for a joint pair preserve equality of levels by the maximum rule. The actual sorts need not agree.

One can therefore look for the I,K,S abstraction producing the open body b x eₘ. This only concerns that first x. In ★, if T = λx:★.λy:★.y, then T A u consumes u by a **different** lambda. If instead it returns a computation, even the identity of the next lambda can depend on A. Extra applications matter for another reason. A path can evaluate the operator of f u for as long as it likes and then just select u. Such a computation does not explain the reuse of anything in u. Merely classifying more auxiliary heads would leave both problems intact. We change the argument to control the entire pending list.

## Second test. Work in the original specification

No extra sorts or compilation are needed from here on. Use the [ordinary decoration with a saved assignment](2026-12-15-recurrent-arguments-in-a-failed-typing.md#first-test-start-with-a-genuine-failure) derived from [C017](../research/claims/C017.md). Write λx:A.b⟨B⟩, binding x in b and in B, with a chosen ordinary typing of b:B and a formation of Πx:A.B. Each field is itself decorated. Comparisons use erasures, which omit B at this lambda. Retain source positions at binders and the axiom or product rule choices. In particular copying a lambda does not change its selected formation rule. Keep the ordinary derivations, allowing conversion back at a changed subject. The assignment class at any position is determined by lookup, the selected axiom or product result, the saved product of a lambda and product injectivity at application.

In an R-valid Γ a decorated ordinary t:T **fails** if some compatible reduction of its erasure to u admits no reply

    u ↠ u′       Γ ⊢R u′:W       W ≡ T .

A join gives the equivalent condition on replies T ↠ W. This is failure of H, invariant under conversion of either argument for fixed Γ, provided ordinary legality is kept. Call u a failed request. By [C081](../research/claims/C081.md#main-proof), failure of historical EP in the given specification supplies an initial state via a whole cone of missed sortings in an R-valid context. Conversely any failing state contradicts EP by ordinary subject reduction. No assumption on outgoing axioms, functionality or normalization has been made.

### Segment ending at a fresh return request

From each failing state there is a finite path of failing states to a jump. The argument strengthens the [finite-code traversal](2026-12-15-recurrent-arguments-in-a-failed-typing.md#second-test-read-the-whole-path-on-finite-code) by keeping failure of H at every state in the repaired contexts. Use the [kernel-checked standard path lemma](2026-12-16-tracking-the-repeated-abstraction.md#kernel-check-of-finite-paths) on erasures. At each node take one weak-head step before continuing, or compare matching constructors by paths on their fields.

* A weak-head step contracts (λx:A.b⟨B⟩) a with any trailing operands. Substitute the decorated a into b including all saved fields. Discard the consumed lambda's own A and B. Transport the ordinary proof by [decorated reduction](../research/claims/C017.md#following-ordinary-reductions). Keep the premises for the operands not used in this contraction and continue with the remaining failed path.
* At a matched application one component path must fail. Otherwise join the inferred argument assignment with the inferred product domain, reduce just that domain on the function and apply. This gives a reply at the result class by substitution. Take a failed child at its premise assignment.
* At a matched product or lambda, descend into the domain at its chosen sort if that path fails. Otherwise use a domain reply A′ at the exact sort and extend by x:A′. Here A′ is below the requested annotation and hence below A. The extension is R-valid and ordinary context conversion transports the other proofs, including the saved assignments. At a product descend to the codomain since otherwise there would be a product reply. At a lambda descend to the body if that path fails.
* The remaining case is a lambda with a body reply below the specified request. Write B:q for the chosen sorting. Take the R body assignment W reduced so that |B| ↠ W. No reduct of W can have R sort q. Otherwise reduce the body assignment to that reduct, form with the retained rule and introduce. **Jump to the unchanged B** at q in the repaired extension with this new request |B| ↠ W. No reduction under a binder is performed in the source syntax. Only the new request uses that reduction.

At a variable or sort the request cannot fail. Between jumps the size of the finite path derivation strictly decreases. A larger convertible body answer that itself works precludes the jump. Every jump adds a declaration. All previously introduced names stay in scope.

## Third test. Require consumption of pending operands

Consider finite sequences up to and including the next jump with the failing-state property. Permit selecting a failing application child even if this requires changing the failed request. At a product or lambda allow the tested field moves and jumps of test two with their witnessing requests. No contraction inside a field is added. We can arrange that

> At **each** head step, every argument already on the application spine at that step gets consumed by a head contraction before the jump.

Here consuming the argument means that its particular application node is contracted. The resulting substitution may still discard it. We make a further choice about actual use below.

Minimize first the number of head steps in a sequence to a jump, then the sum of spine lengths at these steps. Suppose some pending operand is not consumed. Consider the outermost pending operand whose application is selected rather than contracted, starting with the outermost application while an unconsumed operand remains. Until that selection, every head step works just in its operator, with no possible binder selection or change of context. If the operand is selected, select it immediately and omit the intervening steps. If the operator is selected, drop that operand immediately and make the same head steps on the shorter prefix. The original prefix fails because it reduces to the failed prefix at selection and ordinary classes agree. This also holds at all intermediate steps. The operand has been unchanged, with its own premise kept. Thus the moves and continuation are legal in the nonfunctional case as well. In the second case the head step count is unchanged but the secondary sum drops. An outermost operand contracted rather than selected would first require the consumption of every earlier pending one. These alternatives prove the assertion. The same proof permits prescribing the final jump, its evidence and the sequence of context extensions, when starting from a segment with those choices.

Make a graph of failing states, admitting each individual move that begins **some** finite segment satisfying this condition. A suffix of such a segment still satisfies the condition for all the steps it contains. In particular at any chosen head edge we may follow a full witnessing suffix to the next jump. Every failing application component gives an outgoing selection by starting a fresh segment in that component. It is important that an arbitrary concatenation of graph edges need not respect all the pending lists. We will select the continuations that do.

## Fourth test. Literal recurrence without an enlarged specification

Assign distinct positive ranks to all source binders, **products included**, in the initial decorated term. An enclosing binder has higher rank than every binder inside it, even in an annotation or a saved field. Keep these ranks on copies. The following weaker property persists.

> If a binder of rank i binds a variable occurring free relative to a nested binder subterm of rank j, then i > j.

A head step replaces a variable by a term from the ambient context. It cannot give any other surviving binder new bound occurrences in that term, by freshness. Within an inserted copy keep the old relations. A selection simply removes ancestors. Thus the property holds although the stronger original ordering by containment can fail.

Label an edge by the rank of the binder being contracted, opened or used to jump. At an application child selection the label is zero. Among states reachable from the initial term minimize the largest label attainable on any finite continuation. Call it k. This value exists, is attained, and is positive since there is always a jump ahead. Every further state has the same maximum by transitivity and minimality.

At such a state count the **distinct literal binder subterms** of rank at least k with free variables entirely in the current ambient context. Include decorations and ranks, and use alpha equivalence inside a term. Do not count an occurrence depending on a name still bound outside it in the current expression. Minimize the count as a second choice.

* A head step at rank at most k cannot change a binder subterm of rank at least k inside the body. It cannot mention the variable being replaced, by the rank property. A supplied copy already had the same subterms. None which previously depended on an enclosing local name can have become independent by losing the binding of that name, since such a binding would have rank strictly greater than k. New surrounding binders cannot capture any of its old names.
* Descending through a product or lambda cannot turn an uncounted high occurrence into a counted one. That would again need dependence on a removed binder of rank at most k. The same reasoning applies to the field retained at a jump. Application selections merely discard parts. These arguments explain both the product ranks and the ambient-name restriction in the count.

Thus at every further state the **same finite set of literal terms** remains. A binder descent or jump at k would lose its own root, which cannot have a copy as a proper subterm. Hence every edge at k contracts a lambda at the head with a nonempty list. In particular a label-k call is always reachable, and every jump is at a strictly smaller rank.

Reach such a call, follow a whole witnessing suffix through its jump, then repeat. Some exact decorated T of rank k is the operator at infinitely many chosen calls. Equivalently one can first remove any candidate that can become unreachable by taking such a continuation. Candidates never return after losing reachability. The finite list cannot be exhausted. For any remaining T we can insist on reaching a call to it in each iteration, keeping the suffix up to the jump. In either construction there are infinitely many genuine new missed returns in strictly growing R-valid contexts. The fixed T uses only the names present at the minimum. At **every** reachable jump its unchanged text must be in the selected B, including the possibility of an occurrence in a deeper saved field.

The given T itself at its designated product has H whenever it is the head here. If it failed, use application selections to reach T alone. Every segment then starts with a rank-k descent or jump, which is impossible. This statement at the product class gives no independent guarantee of recovery at each specified formation sort in a nonfunctional table.

### What the whole list does

At one of the selected calls

    T a₁ … aₙ

every other surviving occurrence of the same T must be in an operand. The head occurrence is consumed, there is no copy in its own proper subterms, and no new one is constructed by the contraction. Let j be the first operand containing a copy. All earlier prefixes T a₁ … aᵢ, 0 ≤ i < j, have H. Otherwise choose the bad prefix by application selections. No proper failing term lacking T can be selected, since the fixed set persists. Nor is T itself bad. A head step on such a prefix would remove T. Repeated application selections would terminate at one of the excluded cases.

All those arguments are consumed before the jump. For **any** position h, the exact decorated prefix T a₁ … aₕ₋₁ reduces by head steps to the lambda supplied with aₕ. Indeed, while that operand is pending, every preceding head step takes place in the earlier prefix and ignores the rest of the list. A binder selection is impossible while this application remains. Application selections dropping a pending argument, or discarding the prefix by choosing a later operand, would violate consumption. Thus a copy inside an input really is supplied to the fixed operator or a continuation of its own computation on preceding inputs. With j as above, the continuation before j is T-free if j > 1. Its input need not expose a lambda just because it was supplied.

## Fifth test. Force an input which exposes a lambda

We now make **another choice of sequence**. In particular we will not use the preceding conclusion about H at every earlier prefix for this new choice. Infinite concatenations of whole segments of test three exist, choosing each new segment at the last state of the previous one. Fix any such trace. Every head step in this trace has the consumption property until its next jump.

Keep an infinite subsequence of its states in their original order. Allow as links

* an actual next step of the trace with its old label, or
* a skip to a later state whose decorated term is literally a **proper applicative subtree** of the current one. This means going into either child of applications a positive number of times, without crossing a binder. Require an actual untouched copy. Mark that subtree at the start and demand that an intact copy becomes the whole later state. It travels through the intervening actual steps without any step inside the chosen copy. At substitution copy a mark with its term, and choose one surviving copy at a duplication. At a selection or jump keep a mark in the retained part. The subtree begins with no enclosing binder, so a later substitution around it cannot replace one of its names. Compare up to alpha and weakening of the ambient names. Fix such a witness for each skip. Give the skip label zero, even if the states were already consecutive.

The skipped steps are still present in the underlying trace. In particular all actual jump witnesses remain in that trace. A skip is just a comparison of syntax, not a new typing inference. No strengthening or replay of a derivation in an earlier context is needed.

Minimize the largest infinitely recurring link label over these subsequences. Denote the minimum by h. The set of labels is finite. Also h > 0 since a tail of label-zero moves would strictly decrease finite tree size forever. Discard a prefix to leave labels at most h. Use the rank argument of test four with threshold h on this subsequence. A skip cannot add any high binder, since it traverses no binder. The set of distinct high terms scoped in the ambient context therefore stabilizes by inclusion. Every subsequent label-h link contracts a lambda. In particular there are infinitely many such links.

Infinitely many of these head steps have the following property.

    No later retained state is a proper applicative subtree of this source.

Otherwise on a tail replace the first remaining label-h link by a skip from its source to such a later retained state. Keep the intervening lower links up to the next remaining label-h link and repeat. This greedily constructs an infinite allowed subsequence with no label h on that tail. Each skip advances to a finite index and there are unboundedly many later indices. This contradicts minimality. Hence some one literal lambda U of rank h is called at infinitely many sources having the displayed property.

### Tracking an operand until first use

At any one of these sources U a₁ … aₙ take a later retained head use of U. Trace that occurrence backwards along the subsequence to the state immediately after the first contraction. There is a syntactic predecessor at every link. For a head contraction this high occurrence is either in an unchanged part or in a literal copy of an operand, since no binder of this rank can be changed by substitution. For a selection or skip it is in the retained subterm, using the fixed witness to cross the omitted span. At the initial source it must therefore be in some operand aⱼ. It cannot come from within the consumed U.

Put a box around this whole operand, following the chosen actual copies. It initially uses only ambient names. All later substitutions outside the box leave it unchanged. The whole box cannot become a later retained state, nor can a skip or selection enter it. Indeed a skip retaining an ancestor of the box carries it unchanged. A skip entering it selects the box or a proper applicative subtree of it, which has travelled intact from the original input up to the start of the skip, then through the skip by its witness. This would itself give a forbidden direct skip from the chosen call. An immediate selection entering the box has the same problem. A selection under a binder would first have had to reach the binder as a state.

Thus the first retained intervention in the box must be a head step inside it or at its boundary, possibly the very head use we chose. At this point the **same literal aⱼ occurs as an operator prefix with a nonempty external stack**. This step in the original trace must lead to consuming the first external argument before the jump of that segment. It follows that aⱼ itself reduces by weak-head steps to a lambda. The actual application to aⱼ in the original call is also consumed by the earlier-prefix argument in test four. The two statements are different. One concerns the head of aⱼ as a term in its own right. The other concerns the lambda of the prefix which takes aⱼ as input.

No uniform bound on j or either head computation is asserted. The position j need not be the first operand containing U, and a copy in its decoration may lie in a saved field. The untouched-copy requirement is important. With mere equality of syntax the argument would locate identical terms but would not trace them through the actual supplies. With that requirement, the later U descends from the actual input, and U occurs in every jump field on the tail, **even at omitted jumps**, since each skip target containing U travels intact through the omitted steps.

### Two uses and an original pair of binders

At one of the selected sources there are only finitely many occurrences of U. At least one in an operand has infinitely many later selected calls descending from it. Follow a line of such occurrences, always retaining a child with infinitely many calls among its descendants. A skip has one predecessor per retained occurrence and uses a single marked subtree for the whole link. At a head contraction an individual occurrence can have several children only in the substituted actual. The operator occurrence itself is lost. Hence infinitely many times we must copy the tracked occurrence with at least two of the copies having later calls among their descendants. Otherwise beyond the final such split the line cannot have any more of the indicated calls among its descendants. In the actual trace fill every skip by its chosen untouched copy. We obtain **one** continuous line on the original tail, present through every jump. At every selected call to U on the tail it lies in one of the supplied operands, and the argument above applies to that operand. This last conclusion can also be seen by taking a sufficiently late selected descendant of that very occurrence.

Count the saved-field edges enclosing this line. A jump removes one. Application selection, descent through an ordinary field and weakening never add one. In a substitution the only way to add one is to pass through the supplied actual into an occurrence of the formal parameter under a saved field in the **body** of the activated lambda. Passing through the operator's body itself adds none. These statements concern the full actual sequence, including omitted moves. In particular the jumps use up infinitely many such edges.

All but finitely many of the jump edges used along the line therefore come from such substitutions. Each activation adds only finitely many edges. More precisely its parameter occurrences and the enclosing binders at those occurrences were already present in the original code at that site. There was no reduction under this lambda before activation. Inserting terms for older parameters cannot introduce a reference bound by this lambda. Thus there are finitely many pairs of original sites and one pair supplies infinitely many consumed edges. Write these sites schematically as

    λx:A. … (λy:C.b⟨B⟩) …          x occurs in the decorated B .

The occurrence may be further inside that field. The outer site is repeatedly supplied a term containing the same U, and the indicated inner site is repeatedly selected for an actual missed return. The outer rank is strictly greater than the inner rank. Neither site is asserted to be U. The inherited environment can change from use to use. This identifies the origin of assignments in need of a repair without assuming that a variable surviving in the decoration must occur in the erasure.

## Sixth test. When the product projection returns to its starting point

Let F = Πx:|A|.|B| for the fixed U with its indicated saved assignment. At the selected input position j, apply ordinary generation from F through the first j−1 actuals. At each step expose the product up to conversion and substitute the actual, with ordinary legality from the original call. The domain reached at step j must match the type of aⱼ. We know this type can expose a product, since aⱼ reaches a lambda. We do **not** know that it converts to F.

If it does convert to F, there is an additional consequence. In a fresh extension by w:F the application w a₁ … aⱼ₋₁ w is ordinary by the same conversions. The repetitions or possible exits in [C021](../research/claims/C021.md) follow. This hypothesis holds in particular when the operand reduces to the very U with the same saved assignment by decorated steps. At j = 1 one even has F ≡ |A|. Then the first domain gives a literal product-field cycle up to conversion, hence a uniform ordinary fixed point in ★ by the [cycle interpretation](2026-12-15-reading-a-product-cycle.md#first-test-what-counts-as-a-return). The same implication holds if a corresponding path returns to F with its binders left free. No such conclusion has been obtained for a lambda that merely **contains** U.

## Seventh test. Two actual receivers in the typed loop

Use [the existing loop](../formal/FrontierResearch/Loop.lean) in ★. Write L = lemmaH and R₀ = proofH, Cₙ = stepⁿ L and Hₙ = plusⁿ R₀. Then the following are all weak-head paths, in order.

    Mₙ = Cₙ delta Hₙ Cₙ₊₁
       ↠ L (plusⁿ delta) Hₙ Cₙ₊₁
       ↠ R₀ (shiftⁿ omega) Hₙ₊₁ Cₙ₊₁
       ↠ frame(Mₙ₊₁) .

The fixed L receives itself inside the **third** actual. The fixed R₀ receives itself inside the **second**. Those actuals are lambdas and are used subsequently as operators, as the next M shows. In the first case the receiver of the third argument has already changed to a continuation of R₀. The repeated sites are literal on raw syntax, with no claim of a repeated type at the indicated input domain.

This tests the suspected link between the two roles. It also explains why a proof limited to loops with a direct type cycle would miss the computational issue. There is no missed return conclusion. The seed has an [R certificate](../formal/FrontierResearch/Certify.lean#L179), and the [cofinal family](2026-12-14-product-depth.md#the-same-seed-really-does-pass-h) supplies the stronger recovery check. A passage through an identity in the frame cannot be presumed to require a new unsortable assignment.

### Kernel check of the displayed paths

The following stdin check uses [TwinStream.Head](../formal/FrontierResearch/TwinStream.lean#L11-L25), which contracts only at the head. The axiom report is propext and Quot.sound. It checks the raw sites for every n, not the recurrence theorem.

```lean
import FrontierResearch.LoopTest
import FrontierResearch.TwinStream
namespace FrontierResearch.ActualCall
open Tm Loop TwinStream
def iter (f : Term → Term) : Nat → Term → Term
  | 0, a => a
  | n+1, a => iter f n (f a)

def C : Nat → Term
  | 0 => lemmaH
  | n+1 => step (C n)
def H : Nat → Term
  | 0 => proofH
  | n+1 => plus (H n)

def M (n : Nat) := call (C n) (H n)
def Lsite (n : Nat) :=
  app (app (app lemmaH (iter plus n delta)) (H n)) (C (n+1))
def Rsite (n : Nat) :=
  app (app (app proofH (iter shift n omega)) (H (n+1))) (C (n+1))

theorem runC (n : Nat) (p : Term) :
    Head (app (C n) p) (app lemmaH (iter plus n p)) := by
  induction n generalizing p with
  | zero => exact .nil
  | succ n ih =>
    refine .cons .root ?_
    change Head (app (((C n).ren Nat.succ).inst p) (plus p)) _
    rw [inst_ren_succ]
    exact ih _

theorem runH (n : Nat) (x : Term) :
    Head (app (H n) x) (app proofH (iter shift n x)) := by
  induction n generalizing x with
  | zero => exact .nil
  | succ n ih =>
    refine .cons .root ?_
    change Head (app (((H n).ren Nat.succ).inst x) (shift x)) _
    rw [inst_ren_succ]
    exact ih _

theorem sites (n : Nat) : Head (M n) (Lsite n) ∧
    Head (Lsite n) (Rsite n) ∧ Head (Rsite n) (frame (M (n+1))) := by
  refine ⟨((runC n delta).left (H n)).left (C (n+1)), ?_, ?_⟩
  · refine .cons (.left (.left .root)) (.cons (.left .root) ?_)
    exact ((runH n omega).left (H (n+1))).left (C (n+1))
  · refine .cons (.left (.left .root)) (.cons (.left .root) (.cons .root ?_))
    change Head (app F (call (C (n+1))
      (((H (n+1)).ren Nat.succ).inst (C (n+1))))) _
    rw [inst_ren_succ]
    exact .cons .root .nil
#print axioms sites
end FrontierResearch.ActualCall
```

## Outcome

Historical EP remains **open**. Tests two through five apply in each specification separately. They require no bound on the local declarations. A failure would give the fixed recurring lambda, an operand exposing a lambda which delivers an actual copy back to a later call, and the repeated pair of binder sites producing genuine missed sorting requests. These claims are about the chosen decorated computation. They need no inference from a closed specialization to the open case, or from the syntactic display ruled out by the [paired binders](2026-12-14-head-test-limit.md). The [printed orientation](../research/claims/C001.md) has its own negative answer.

Independent readings checked the pending-list argument, inclusion of product binders and the restriction to ambient terms, and the subsequence proof including the need to carry untouched copies. The stronger test does not identify the receiving continuation with the fixed lambda. The typed loop shows why one has to analyze the actual change in the return. The next question is whether the argument carried into the repeated saved field can force loss of **all** sorted reducts of an available body assignment even when the recurrence itself admits recovery.
