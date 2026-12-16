# Tracking the repeated abstraction

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7755426358) · [Problem](../research/problem.md)

## Plan

The [indexed minimum](2026-12-16-separate-sorts-for-the-auxiliary-calls.md#fourth-test-which-ordinary-lambda-can-remain) only finds one real call. In a nonnormalizing system computation could continue without ever requesting another typing of a return. Follow a specific finite request until a new assignment sorting is actually needed. Then test whether the same abstraction can survive successive changes of context and assignment. Check the positive controls of [the index proof](2026-12-16-separate-sorts-for-the-auxiliary-calls.md#fifth-test-break-both-simplifications-in-positive-examples) and [C018](../research/claims/C018.md). Pivot after at most eight unsuccessful tests. These arguments are informal except for the stated reduction lemma.

## First test. Clean endpoints

Use the table, templates and charges of [the indexed construction](2026-12-16-separate-sorts-for-the-auxiliary-calls.md). Write ↠ for compatible beta reduction. Clean expressions omit the new sorts and old top sorts. Work with a clean R-valid context Δ, and allow a larger R-valid Γ containing Δ by weakening. Require also an exact R substitution from Γ to Δ fixing the retained names, a retraction of the weakening. Extra names in Γ can have nonclean declarations subject to this condition. They will be useful when a variable disappears from an endpoint. Use names so that old expressions are literally unchanged by weakening.

A state is an ordinary labelled applicative tree t:T in Γ, with this Δ. A request is t ↠ u with u clean and using just Δ. A reply is some u ↠ u′ with Δ ⊢R u′:W and W ≡ T in the larger scope. By a join and assignment reduction one may require T ↠ W instead. The state is **bad** if some request has no reply. Use the same terminology without requiring an applicative tree when discussing one field of a template. Badness depends only on the conversion classes of the subject and assignment for fixed Γ,Δ. Join with a clean requested endpoint on the other side. Its reduct is still clean and scoped in Δ. All ordinary typings of new states will be justified separately.

**Initial and final implications.** If universal EP fails, start with a finite old table and a whole cone missed in R at a literal sort, as in [the first test on levels](2026-12-16-separate-sorts-for-the-auxiliary-calls.md#first-test-keep-all-dummy-sorts-fresh). Compile its old proof. Take Γ = Δ initially. The original subject is a clean request with no reply by reflection.

Conversely a bad state refutes universal EP. By ordinary subject reduction the clean endpoint u is ordinarily typed at T in Γ. A historical answer gives Γ ⊢R u:W with T ↠ W. In R any assignment of a subject scoped in Δ is itself scoped there when the retained declarations use only retained names. This follows inductively by lookup, formation, introduction with the body assignment under the binder, substitution of the actual operand at application and nonincrease of free names at reduction. For weakening restrict the retained subcontext to the earlier prefix. Thus retracting the R proof to Δ keeps both u and W unchanged. This contradicts badness. We do **not** need ordinary strengthening at a specified sort. In particular we will not assume that a type recovered in a shorter context has the right formation sort merely from convertibility.

Extending both contexts at once by a clean R-sorted domain in Δ preserves the retraction. We will also extend just Γ by z:F when Γ has both an R sorting of F and an exact R inhabitant of F. Substitute that inhabitant and then retract.

## Second test. Follow a finite request to the next missing sorting

Use a finite derivation of t ↠ u which at every node either makes one weak-head beta step on the left spine before continuing or preserves the constructor and proceeds separately on all its fields. In particular both annotations are tracked when comparing two lambdas. Such a derivation always exists. The following proof uses the parallel argument of [WeakHead](../formal/FrontierResearch/WeakHead.lean), retaining both fields of products and lambdas and the exact result. A head step commutes with simultaneous substitution. Paths transport under pointwise paths between substitutions, by induction. If the operator has a path ending at a lambda and the operand also has a path, perform the operator head steps, contract the root and plug the operand path into the body path. This allows appending one parallel step, including its root beta case. Iterate from the identity.

### Kernel check of finite paths

This full stdin proof checks only the raw reduction fact. The final axiom report is propext and Quot.sound.

```lean
import FrontierResearch.WeakHead
namespace FrontierResearch.Request
open Tm WeakHead
universe u
variable {S : Type u} {A b f a m n r : Tm S}

inductive Path : Tm S → Tm S → Prop where
  | v {i} : Path (var i) (var i)
  | s {p} : Path (sort p) (sort p)
  | ap {f g a b} : Path f g → Path a b → Path (app f a) (app g b)
  | fn {A C b d} : Path A C → Path b d → Path (lam A b) (lam C d)
  | pr {A C B D} : Path A C → Path B D → Path (pi A B) (pi C D)
  | wh {x y z} : Step x y → Path y z → Path x z

theorem liftHead (p : Step m n) (σ : Nat → Tm S) :
    Step (m.sub σ) (n.sub σ) := by
  induction p with
  | root => rw [sub_inst]; exact .root
  | left _ i => exact .left i

theorem Path.rename (p : Path m n) (ρ : Nat → Nat) :
    Path (m.ren ρ) (n.ren ρ) := by
  induction p generalizing ρ with
  | v => exact .v
  | s => exact .s
  | ap _ _ i j => exact .ap (i _) (j _)
  | fn _ _ i j => exact .fn (i _) (j _)
  | pr _ _ i j => exact .pr (i _) (j _)
  | wh h _ i =>
    refine .wh ?_ (i ρ)
    rw [ren_as_sub, ren_as_sub]
    exact liftHead h _

theorem up {σ τ : Nat → Tm S} (d : ∀ i, Path (σ i) (τ i)) :
    ∀ i, Path (lift σ i) (lift τ i)
  | 0 => .v
  | i+1 => (d i).rename _

theorem Path.plug (p : Path m n) {σ τ : Nat → Tm S}
    (d : ∀ i, Path (σ i) (τ i)) : Path (m.sub σ) (n.sub τ) := by
  induction p generalizing σ τ with
  | v => exact d _
  | s => exact .s
  | ap _ _ i j => exact .ap (i d) (j d)
  | fn _ _ i j => exact .fn (i d) (j (up d))
  | pr _ _ i j => exact .pr (i d) (j (up d))
  | wh h _ i => exact .wh (liftHead h _) (i d)

theorem Path.fire (p : Path f (lam A b)) (q : Path a r) :
    Path (app f a) (b.inst r) := by
  generalize e : lam A b = w at p
  induction p with
  | @fn X Y h k _ d =>
    cases e
    refine .wh (.root (A := X)) (d.plug (σ := single a) (τ := single r) ?_)
    intro i; cases i with
    | zero => exact q
    | succ => exact .v
  | wh t _ i => exact .wh (.left t) (i e)
  | _ => cases e

theorem Path.next (p : Path m n) (q : Par n r) : Path m r := by
  induction p generalizing r with
  | v => cases q; exact .v
  | s => cases q; exact .s
  | fn _ _ i j => cases q with | lam x y => exact .fn (i x) (j y)
  | pr _ _ i j => cases q with | pi x y => exact .pr (i x) (j y)
  | ap _ _ i j =>
    cases q with
    | app x y => exact .ap (i x) (j y)
    | beta x y => exact (i (.lam (.id _) x)).fire (j y)
  | wh h _ i => exact .wh h (i q)

theorem standard (p : Red m n) : Path m n := by
  apply p.preserve (Q := Path m) (fun h q => h.next q)
  clear p
  induction m with
  | var => exact .v
  | sort => exact .s
  | app _ _ i j => exact .ap i j
  | lam _ _ i j => exact .fn i j
  | pi _ _ i j => exact .pr i j

#print axioms standard
end FrontierResearch.Request
```

### Following a failed path

Take a path with no reply. We show how to reach a **new request** at a return in finitely many transitions, passing through bad states. For now use only the following moves.

1. A step to a proper applicative subtree, with its ordinary assignment and a failed request.
2. A full head contraction I,K,S or L with its displayed arguments, keeping any trailing operands unchanged. Work on the head occurrence alone.
3. Open the component trees of a product or a surviving real lambda as specified below, allowing an extension by a repaired domain.
4. At a real lambda with replies for the domain and body, request a sorting of the recorded return below an assignment which the body reply actually gives.

To verify the choices, count the initial weak-head steps of the finite path up to the arity of the current head. With that many arguments supplied, if all the head binders of I,K,S or L have been consumed, the remaining path starts at exactly the contracted tree in 2. Its assignment class agrees by the [ordinary specialization proof](2026-12-16-reusing-a-reduct-of-a-recorded-assignment.md#second-test-a-uniform-source-of-recorded-assignments). The path derivation is strictly shorter. If fewer binders have been consumed and there is still a supplied outer argument, the path can split at an application. The final operand has not been used by any of those initial head steps. Thus there are paths on the operator tree and on the operand tree, retaining the head steps on the former. Each has fewer proof nodes. Both endpoints are clean and scoped in Δ. Two replies would give a reply, since the operator assignment reduces to a product below the prescribed one and we can join just its domain with the operand assignment by confluence. Choose a failed component. The same applies at a variable-headed spine without any initial head steps.

It remains to inspect the last constructor after consuming the available binders. Sorts, variable leaves and type leaves cannot fail. At a closed normal leaf with a clean request use its R proof in Δ. An unconsumed dummy binder has a literal fresh sort in its annotation which cannot disappear under field reductions. Thus no I,K,S prefix and no partial auxiliary projection can be the surviving lambda. P before both inputs or L before the first three inputs would still have a binder with a dummy arrow in its domain. The same literal obstruction applies. The remaining possibilities are as follows.

* At P C V after two head steps use the fields C, V y eⱼ of its product. A failed domain path suffices. Otherwise choose any domain reply C′:q below the requested domain in Δ and extend both contexts by y:C′. Two replies would form the product. Thus the return path fails if the domain path succeeds.
* A fully applied projection returns its domain or remainder and cannot take another argument. Read the field in the [prefix construction](2026-12-16-separate-sorts-for-the-auxiliary-calls.md#repeated-abstraction). At a product make exactly the preceding split, retaining its selected rule and any repaired domain. At a literal sort use the designated axiom. At an applicative field keep the remaining path on it. No lambda is introduced in those fields except inside the supplied trees. In particular a projected remainder from L after b can give Πy:C.V y eⱼ, and projections containing an unavoidable dummy arrow cannot have a clean request.
* At L C V b after three head steps the target is a lambda. Proceed as detailed next.

The fully applied P and projections have already lost at least one path step. All product splits take strict subproofs. If a fully applied projection ends at a supplied term with head steps left to perform, simply continue on that term. There is no assumption of termination on arbitrary runs of head steps.

### The precise jump

At T = L C V b, use its designated F = Πy:C.V y eⱼ and old rule (q,r,s). The surviving source lambda is λy:C.b y eₘ. Take the failed domain path if possible. Otherwise fix a reply C′:q below the requested domain. In the two contexts extended by y:C′ the body path from b y eₘ has ordinary assignment B = V y eⱼ. If the body path fails, continue on that path. Otherwise take an R body reply v:W in the smaller extended context, with B ↠ W. Ordinary context conversion justifies the original typed trees here. The body v is clean. R reflection shows that W is clean or a literal old top sort. The latter is impossible since B:r with r old would give that top sort the old sort r by ordinary subject reduction, while it has only the axiom to h. Thus **B ↠ W is a clean request**.

No reduct of W has R sort r in the smaller extended context. Such a reduct would be an allowed reduction of the assignment of v, so one could form the product using q,r,s, introduce and give the original reply. More generally **no** R body assignment in this class for a reply below this particular body request admits such a reduct, even if it was larger than a reduct of B and merely convertible to B. In particular if W itself can be kept with the right sorting, one may not take a jump here. This last observation avoids forcing a continuation just because another choice of reduct would expose an identity as in [C018](../research/claims/C018.md).

Move to the bad tree V y eⱼ:r in the extended contexts with the indicated failed request. This is the only move that needs to reset the path size. All other continuations decrease it. Thus a finite sequence up to and including a jump exists from **every** bad state. Each jump strictly extends Δ. Nothing in this proof bounds the size of a fresh failed path or identifies the sort of a genuine mixed-table body by uniqueness.

## Third test. Which applications can be changed?

Make a graph on bad states. Admit the moves in the second test whenever there is a witnessing failed request, and also a step to any bad proper subtree irrespective of which request one was following. At the beginning of any such step one may choose a fresh failed request. The statement proved above is stronger in a different respect. If we want a jump, we can insist on following the given path through to a jump.

Give moves nonnegative integer labels for comparing them with the [charge of a distinct labelled application](2026-12-16-separate-sorts-for-the-auxiliary-calls.md#third-test-a-minimum-cannot-start-with-an-auxiliary-call). These labels do not measure path lengths.

* A move to a proper subtree has label zero.
* A saturated I,K,S head move has label 2i for its final dummy index i. The prefix through the dummy has charge exactly 2i. Its operand is assigned eᵢ. The result is sorted at level strictly below i, by the choice of i for K or S and the old domain for I. Every subsequent product exposed at that result has **both** fields sorted at levels strictly below i, by ordinary subject reduction and the maximum rule. Substitution preserves the sorting of the return. Thus every application on the trailing spine has charge below 2i as well. The new internal applications at S cost less than 2i by the indexed calculation. All other affected applications disappear. We do not assert strict decrease here, since another copy of the very same full prefix might occur in a later argument.
* For T = L C V b with final body index m, the move contracting T a at the head has label 2m+1, the exact charge of T. The new calls b a and b a eₘ cost at most 2m. Every application after T on the original spine and every reattached trailing application has charge zero, by the just-given argument at the old result sorts. Similarly use 2m+1 at the opening of the **unsaturated** T for a domain, body or recorded return test, including a jump. In this case T itself is the root and is lost. The new calls have charge below 2m+1.
* Opening a P product has label 2j+1, the charge through V. For a fully used projection with a function parameter from the lists V,b or c,v,f,g, take the odd label 2d+1 for the **last** such parameter supplied, at index d. The corresponding node costs at least this much, since the supplied parameter has a type with the second binder at e_d. It cannot survive in the selected earlier parameters. There is at most the final discarded dummy after it. All new applications are strictly cheaper by the [projection calculation](2026-12-16-separate-sorts-for-the-auxiliary-calls.md#explicit-costs), including missing parameters used as variables. Projections with none of these parameters supplied and no positive cost added can use label zero.

Thus in each of these moves at label p all application nodes with charge at least p, when p is positive, come from literal unchanged subtrees. They cannot multiply as **distinct** nodes. At label zero the statement holds for all positive charges. In every positive opening at least one node of charge at least p is lost. The literal assertion uses the trailing calculation. Merely noting that the assignments on the spine are convertible would not suffice because a single copy on that spine might change while another remained unchanged elsewhere.

### Extra moves on shared copies

Include the following operations, always requiring an actual occurrence.

1. Contract all identical copies of a single saturated I,K or S prefix through its dummy, anywhere in the tree. Give this move label 2i.
2. If every occurrence of a particular T = L C V b already has an operand, contract all of them including nested uses, with label 2m+1. Use the [development of the applied copies](2026-12-16-separate-sorts-for-the-auxiliary-calls.md#fourth-test-which-ordinary-lambda-can-remain). In 1 and 2 a bad state stays bad by conversion.
3. For such a T anywhere in the tree allow a failed test on its domain C:q, or on V y eⱼ:r under y:C′ for a clean C′ in Δ with C ↠ C′ and Δ ⊢R C′:q. Extend both contexts in the latter case. These moves have label 2m+1, and lose T just as at the opening. In particular a failure for F:s on clean requests would give one of these moves, by splitting the product. A failure at T itself already allows passing to it as a subtree if needed.
4. Develop all T u and replace every bare T by the **same** fresh z, as in the [opening test](2026-12-16-separate-sorts-for-the-auxiliary-calls.md#open-the-bare-occurrences). Require ordinary legality in Γ,z:F. Allow passage to the resulting tree M(z) **only if bad**, either with both contexts extended at a clean R-sorted U below F in Δ, or with just Γ extended at F. Give the move label 2m+1. Ordinary context conversion justifies the former alternative. In the latter F is R-sorted and T has exact R type F in Γ. Indeed C and V y eⱼ have exact R sorts by the immediate applicative answer at a literal sort. For T start with the R proof for L and at each of the three applications reduce only the domain of the function assignment to join the available argument assignment. Each exposed codomain is kept as written, so the result is F. Thus z can be discharged as required.

For 1, 2 and 4 every surviving affected ancestor maps uniformly to one node of no higher charge. For 4, specialize z back to T to check the comparisons in the charge definition. In the specialized tree the new classes are convertible to the old ones. Any comparison in the open tree persists on specialization. An old variable-headed spine stays variable-headed. The inserted internal applications are below the label in all three cases. The selected prefix of charge equal to the label is removed as a source of credit, even if a different ancestor now maps to a syntactically identical node.

### Changes inside a larger shared term

Fix a positive threshold k at least as large as the label of a move. The set of distinct application nodes of charge at least k cannot increase in cardinality. For the shared moves the new nodes above the threshold are images of surviving old nodes above it. If cardinality is unchanged these images give a bijection, even if some charges have become smaller. A shared move with label k strictly decreases cardinality since it removes the specified node. So does an opening with positive label k.

In an equal-cardinality shared move of label **less** than k, an affected old node H above the threshold either stays identical or strictly decreases in the **full tree measure** of the indexed proof when considered on its own. Indeed any selected saturated auxiliary prefix meeting H internally is wholly inside H. For L, H cannot be T itself, and each occurrence of T inside H either has its immediate application there or is replaced by z. The absence of bare T globally in move 2 implies their absence inside H. Thus the same transformation restricted to H removes its selected charge, adding only cheaper nodes and mapping all other ancestors uniformly. If H changes then it contains at least one selected occurrence. This proves strict decrease for H. A node H that is merely an unchanged argument of a contraction is still available as itself. If an enclosing contraction discards all copies of H and H is unavailable, cardinality would already have fallen. This is why we keep the entire measure *inside* the surviving nodes too.

## Fourth test. A fixed abstraction recurs

Start at the compiled bad state, if one exists. Restrict to the bad states reachable by finite sequences of the preceding moves. No new function or projection label is needed. Even though sorts may range over an infinite set, only the indices of those finitely many initial templates can supply positive move labels. In particular the following maximum is finite and is attained.

For each state take the largest move label attainable from it, including the labels of moves at the state itself. Minimize this maximum, obtaining k. It is positive since there is always a finite route to a jump at a positive label. At every further reachable state the maximum is still k by transitivity and minimality. Now minimize the cardinality of the set of distinct nodes with charge at least k. Finally minimize the multiset of their individual full tree measures, compared in descending order with the cardinality fixed. All minima exist. From such a state every reachable state has the **same literal finite set** of nodes of charge at least k. Indeed no allowed move can increase the count, and when counts tie any change to one of these terms would strictly lower the last multiset by the preceding argument. The original names remain available under the successive weakenings. In particular no renaming of the finite set over time is necessary.

Some move of label k must still be reached. No opening or shared change at that label can occur. Nor can it be a single saturated auxiliary contraction at that label, as the corresponding global contraction in move 1 would then also be available. Only a genuine L call remains. In particular

    k = 2m+1 .

Every reachable state can reach a call of label k. Every such call is to a literal T in the fixed finite set. It has a bare occurrence somewhere among the operands by move 2. The term T contains no saturated I,K,S call of **any** index, since move 1 there would remove a counted node or change the interior of T. Its own opening cannot have a missed domain, body or return demand. Precisely, T:F admits replies to all clean requests in that state. Otherwise take the bad subtree T itself, if necessary. Its only clean requests end at lambdas after all three head contractions. Any failed component or fresh jump would remove the counted root. The same clean-reply property holds for F:s by move 3. This assertion about T does not quantify over arbitrary new contexts. It applies in the reachable states in which T occurs.

From the minimizing region reach a label-k call, take its actual head contraction and then follow a failed path all the way to a jump by test two. Repeat from the result. Thus there is an infinite sequence with arbitrarily long clean contexts, infinitely many genuine jumps and infinitely many label-k calls. **One identical T is called infinitely often** by finiteness. All jumps have strictly smaller labels than k. At each such jump the new missed tree V y eⱼ must still contain every member of the fixed set. Neither new application reaches k. Thus **the repeated T occurs literally inside V**, before application to the newly introduced y. In particular that T uses none of the fresh binders added after minimization. The V which carries it need not be the same between jumps. This conclusion would not follow from an infinite sequence of arbitrary head steps, or from an infinite sequence of choices of reducible representatives alone.

There is also a uniform choice if desired. Keep the current finite list of candidates for T. If some candidate can become unreachable as a label-k call by a finite continuation, take that continuation and delete the candidate. Its absence as a reachable call is permanent. At least one candidate remains by attainability of k everywhere. Each remaining candidate can now be reached from every further state. In particular the jumps and the chosen call can be alternated by choosing finite connecting sequences. These connecting sequences may themselves contain calls or jumps.

### What opening the persistent T requires

Fix the repeated T and form M(z) as in move 4 in **any** state reachable from the minimizing region, including a new return request. The call with all applied copies developed is M(T). Suppose M(z) is legal. For every request from M(T) without a reply, **every path to it must contract one of the inserted T copies against an outside operand**. To prove this, suppose a path avoids such a crossing and box just those inserted copies. Outside steps project to M(z), including moves in annotations and under binders.

* If no boxes survive, the projected endpoint is the same clean term, without z. Move 4 using just the larger context cannot lead to a bad state by minimality. Its reply is already in Δ, and the recovered assignment is in the correct class on substituting T back for z.
* Otherwise the residual box contents are reducts of T. Each is clean and scoped in Δ, since the original T cannot acquire new free names from an enclosing binder. Join all these contents and use the clean replies at T:F, obtaining a further R reply T′:W with F ↠ W. By reflection W is clean, since it is a product. Apply the clean replies for F:s to W to find an R-sorted U below W in Δ. Now extend **both** contexts at U. The projected endpoint with z is clean there. Again move 4 cannot go to a bad state. Substitute T′ assigned exactly U into the resulting reply. This gives a reply below the original request, since all residual boxes can be reduced to T′ and assigning the open tree after substitution gives the original class by conversion.

Thus ordinary uses that truly require the value, or actual crossings on every failed request, remain necessary even for the repeated fixed call. An earlier failure at a real lambda hidden in a discarded operand does not by itself meet this condition.

## Fifth test. Where the copies can come from

Take one of the infinite sequences with a recurring T. Follow occurrences of **that fixed labelled tree** in the actual sequence, now counting separately even at equal syntax. There is a further restriction involving the *first* argument of a real call.

Each surviving occurrence has one parent at the preceding step. Indeed the high-node proof rules out any reconstruction of T from an edited ancestor, and none of the new internal nodes has high enough charge. Each surviving occurrence is carried from a specific operand, or from the unchanged part of an expression. The same assertion holds in a shared operation by applying the written transformation to the unshared syntax. Equal subtrees are processed identically, but they are still distinct occurrences. In particular the operator copy at an actual head call to T is consumed, since T cannot contain itself properly.

An occurrence has at most one child except at S, which can copy its supplied x into the calls to f and g. In a full head move this includes the case with further operands. In a shared move the equal saturated prefixes are disjoint. A projected field does not duplicate any supplied operand within the single selected tree. Repeated occurrences of a still-bound variable do not copy T. The other templates, openings, ordinary subtree choices and application to a fresh variable plainly have no such duplication.

Among the finitely many initial occurrences choose one with infinitely many actual head calls to T descending from it. At each step keep a child with infinitely many such descendants. There are infinitely many splits where the other child too has a descendant consumed at such a call. Otherwise after the last such split there would be no call left among the descendants of the retained occurrence. No occurrence on this infinite line can be consumed. Thus the path crosses infinitely many S duplications in which **both** copies are used later. It also crosses every jump, within the chosen V at that jump.

### A comparison along this one line

At any one occurrence take all the positive charges on the enclosing applications on the path from that occurrence to the root, counting multiplicity. Compare their multiset from the highest charge down. This is independent of the earlier count over distinct subtrees.

* If the line goes through an argument of the trailing list of a full contraction, the enclosing trailing charges stay unchanged or drop. The old and new operand assignments there are convertible. The same comparisons cannot increase in a legal opening by specialization. An ancestor which becomes variable-headed can lose a charge.
* At a contraction of I,K,S passing the occurrence from within the consumed prefix, the charge through its dummy is on the path and is lost. All new charges below the trailing list are smaller. In particular each split at output index i removes a charge 2i and replaces it with lower charges on the chosen line.
* At a real call with body index d, passing the occurrence through b loses the charge 2d+1. At an actual jump with body index n it goes through V and loses 2n+1. The replacement charges are strictly smaller. Other component selections are nonincreasing by the same prefix calculation. Inside a shared transformation use these comparisons at every changed ancestor. For a development of nested real calls, count the changes at the inner calls first. Passing through an outer unchanged argument does not raise an already counted charge.
* The one exception is passing the occurrence from **inside the first actual** u at (L C V b) u to b u e_d. The old charge 2d+1 was on the operator, off this line. The new applications can add values up to 2d.

It follows that the exception must occur infinitely often. More precisely let i₀ be the greatest output index occurring infinitely often at the splits with two later uses, and n₀ the greatest body index occurring infinitely often at jumps. Then some index d of the exception occurs infinitely often with

    max(i₀, n₀ + 1) ≤ d ≤ m .

For the lower bound, otherwise discard a finite initial part and count only charges at least max(2i₀, 2n₀+1) along the line. No exception can add such a charge, yet the multiset would have infinitely many strict decreases. This remains so if a shared step contains several local changes, by the same comparison on the truncated multiset. The upper bound follows from the maximal move label 2m+1. Only finitely many indices occur. This places copies of T **inside genuine first arguments**, as opposed to merely somewhere in later lists. It does not assert that the operator of each such call is T itself. In particular the bound does not identify d with m.

An exception with b variable-headed adds no positive charge. Choose d greatest among the indices of infinitely recurring exceptions with b **not** variable-headed. The same inequalities hold. At this d each such exception can add at most two charges 2d. After an initial part the multiset above 2d stabilizes, since it can then only decrease. From that point each split at i = d loses two charges 2d, at the application to the supplied x and at the dummy. No other change can add charges 2d except the specified exceptions, as replacing a larger charge by lower ones would change the stabilized multiset. Therefore over every finite prefix of that tail the number of splits at i = d is at most the number of these exceptions at d plus half the initial number of charges 2d. For nested changes count the local events as above. This need not give strict descent.

## Checks and boundary

* The typed path may be stopped at an application. It is not a claim of weak-head normalization. The [paired positive controls](2026-12-16-separate-sorts-for-the-auxiliary-calls.md#fifth-test-break-both-simplifications-in-positive-examples) can keep a real closure inside an input and use it. Their normal identity replies prevent an actual missed jump. The first-argument exception in this note is real even in that example. The move through b a eᵢ adds two charges 2i on the path into a, and the split at G a eᵢ removes both on either line.
* A direct body assignment already sorted with the correct rule permits no jump for that reply. In particular the identity on the loop type of C018 has an immediate answer at its given annotation. This check concerns that request. It does not assert the same thing for every changed annotation. The [paired-binder obstruction](2026-12-14-head-test-limit.md) remains compatible with the result, which changes the representation and selects no particular first product in the old subject.
* The finite-path proof above was checked through Lean stdin. The other conclusions are informal. Independent readings checked the clean endpoints, retraction, full application and projection cases, sharing operation restricted to a surviving high term, fixed-call conclusion and occurrence argument. The distinction between clean endpoints and literally recurring **source** terms is essential. The latter contain fresh sorts and cannot be literal subterms of a clean endpoint.

## Outcome

Historical EP remains **open**. A universal failure implies the recurrence described above, including actual return requests in unbounded contexts. A bad state alone would refute universal EP, since the retraction rules out even an assignment below the ordinary one. There is no claim that combinatorial recurrence alone is sufficient. The [oppositely directed printed rule](../research/claims/C001.md) remains separately refuted.

The unresolved step is passing a retained copy inside a genuine first argument. It can supply charges lost on the way to a fresh return request. Can a fixed operator repeatedly receive such a copy, split it into two eventually used pieces and still carry a copy into the next missing return? Only the operator at the top recurring label has been fixed. The operator reintroducing charges on the selected line could be another one.
