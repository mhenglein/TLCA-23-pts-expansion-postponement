# Literal fields at a finite cut

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7738917470) · [Historical EP](../research/problem.md)

**Result.** If substitution makes every observation succeed, then in the ordinarily sorted ready source [all paths have the same outcome](#fifth-test-how-different-can-two-paths-be). Any failure is at the same depth, kind of missing constructor and free variable. This gives a [finite cut even for literal supplies](#the-finite-criterion), with a version allowing intermediate applications to become typable later. Historical expansion postponement (EP) and the general existence of an ordinarily sorted successful tree remain open.

## Plan before investigation

[The first-product bound](2026-12-15-before-the-next-identity.md) assumes that every designated call arrives as an application. A literal lambda or product in a supplied field could itself complete the required [display](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation). Allow both, in particular the identity at a computed type. Test whether one can still stop at a finite level, given that these fields come with finite syntax. Try also to postpone a conversion which requires the actual value of another argument, as in [the supply calculation](2026-12-15-delivery-of-identities.md). Look for a simultaneous cut of an arbitrary ordinary calculation, keeping the [unbounded dependent suffix](../research/claims/C089.md). Compare the finite-trial theorem, direct descent, [the paired-binder countertest](2026-12-14-head-test-limit.md), and the reduction-only typing of the actual operand and dependent return. Pivot within eight unsuccessful tests.

## First test. What repairs a mismatch?

Use terms up to bound names and the [same two-branch test](2026-12-15-before-the-next-identity.md#route-before-investigation). Ready means reaching a first product by weak-head evaluation. At that product require one of the literal forms

    Πr:A.Πk:Z.k (λh:X.h a)
    Πr:A.Πk:Z.k (λh:X.(I(Y) h) a)       I(Y) = λz:Y.z .

Continue at X and in the second case also at Y, in their actual scopes. Write P for success on every finite path. In an ordinarily sorted ready term E, every reached child is ordinarily sorted and ready. Use ordinary generation at h a, contracting a wrapper first if necessary, and at I(Y) h as in the [earlier proof](2026-12-15-before-the-next-identity.md#first-test-what-can-be-read-without-supplying-an-argument). In particular X weakened under h converts to Y. If P fails then some finite path ends in a product without the required syntax.

Substitute arbitrary raw terms for some free variables, avoiding capture. All head paths down to and including that last product are copied exactly by substitution. Earlier labels and choices persist. The last product is precisely the same one with the images substituted. Suppose the substitution **repairs** the mismatch. The original mismatching product must have one of the forms

    Πr:A.v
    Πr:A.Πk:Z.k v
    Πr:A.Πk:Z.k (λh:X.(v h) a)

for a replaced variable v. Indeed, with Πk already present its body cannot be supplied whole since it has the new k free. The call must already be there with that head. With λh already present, the same argument applies to h a or (I(Y) h) a, also to the inner I(Y) h in the latter case. A previously present λz can become an identity only if its body was z already. Thus v supplies either the whole product on k, the lambda on h or the identity on z. This uses the [earlier reflection calculation](2026-12-15-use-both-annotations.md#fourth-test-pull-a-whole-infinite-tree-back-through-a-substitution).

Call v the blocking variable for this path. At least one selected child lies strictly inside its image. Take X in the first two cases and Y in the last. My initial attempt was to continue just at that child and argue by descent on the image. This leaves X in the last case uncontrolled. It can contain new computations, and reducing X to meet Y can change the display. Independent review suggested following v through **every** reduct.

## Second test. What survives even if the identity is erased?

Let E be ordinarily sorted and ready, with P after some substitution. For each path to a mismatch in E with blocking variable v,

1. **v occurs free in every reduct of E**,
2. **no reduct of E has P**.

The substitution need not be typed. The name v is free in E, independent of all binders on the path. Reductions are finite compatible beta reductions.

Induct on the number of successful nodes before the mismatch. At the mismatch itself the displayed failing product keeps the failure and v in every reduct. For a reduct of a term reaching that product, its own first product exists and reduces from the former one by [head factorization](../research/claims/C038.md#1-the-descent-test), confluence and head standardization. Reduction cannot add free variables, giving both assertions.

At a successful node a reduct of the first product retains the X position with a reduct of X, even if the identity contracts. A path through X therefore gives both claims by induction. For a path through Y first get both claims for Y in the scope including h. Every reduct of the weakened X joins Y by conversion. The common reduct must contain v, hence so must the reduct of X. Also P at that reduct of X would give P at the common reduct by [persistence](2026-12-14-head-provenance.md), impossible. Weakening reflects the occurrence of v and preserves P. Use the retained X position and head factorization as before.

In particular, if a ready ordinarily sorted E has P after substitution and converts to **any** term with P, it already has P. Otherwise confluence and persistence contradict 2. The repair premise matters in this reasoning. A redex in place of the whole codomain product can yield a display on contraction but cannot be repaired by substitution at the root of that redex.

## Third test. A finite set even with infinitely many paths

For E as in test two put B(E) equal to the set of its blocking variables over **all** paths to a mismatch. It is finite because it is a subset of the free variables of E. It need not be computed by enumerating paths. When E is ready and ordinarily sorted and some substitution gives P, the definition does not depend on the chosen substitution. Under those assumptions B(E) is empty exactly when P holds.

Suppose E and Eσ are ordinarily sorted, E is ready, and (Eσ)τ has P. There is no typing requirement on σ or τ. Then

    B(Eσ) ⊆ ⋃ { FV(σv) | v ∈ B(E) } .

Take a path to a mismatch in Eσ. Follow the same path in E until the first old mismatch. One must occur no later than the chosen end, since substitution copies each successful observation and its children. Let v be the blocking variable there, using the composite substitution. If that node is still a mismatch in Eσ, its new blocking variable lies in σv. This follows directly from the three possible missing constructors. For instance a variable in place of the codomain can be replaced by a product with a variable in place of the identity.

If the node is repaired, a continuation inside the newly supplied product on k or lambda on h still has its blocking variable free in σv. Apply test two to the selected child, using its ordinary sorting and the substitution τ. Its blocking name is external to all the encountered binders. This covers both children in these cases. If only I(Y) was supplied, the same proof works directly for Y. On the other branch a later blocking variable is free in every reduct of X by test two. Weaken under h and join to Y by ordinary typing at the repaired node. The variable must occur free in Y, hence also in σv. This proves the inclusion.

More precisely, there is a path in the syntax of σv to the new variable with the following property **up to the newly supplied child**. If the variable blocks the same node, the path uses just the required literal constructors preceding that variable. Otherwise the path down to the chosen child within σv uses just those constructors. When σv is an identity and the actual continuation follows X, that child inside σv is Y, by the join argument. Inside a child we are asserting free occurrence only. It would be unjustified to trace all these deeper occurrences by a computation along the literal syntax.

## Fourth test. Allow literal fields in the computation

Use a fixed ordinary ambient context Γ, ordinary finite telescopes Zᵢ over Γ and an ordinarily sorted input W in Γ,Z₀. For i ≥ 0 take a typed substitution θᵢ for Zᵢ over Γ,Zᵢ₊₁ fixing Γ. Types of later outputs use earlier outputs as usual. For each level i take a finite list cᵢ of concrete finite terms over Γ indexed by the fields of Zᵢ. They can be raw terms. For each field v specify one of these instructions.

* **Active.** The concrete entry cᵢ(v) takes a positive finite number of weak-head steps to (θᵢv)[cᵢ₊₁]. This endpoint may admit further steps.
* **Literal.** The concrete entry cᵢ(v) is already exactly (θᵢv)[cᵢ₊₁]. Any constructor is allowed.

Exclude an infinite chain of consecutive literal instructions each of which simply returns a variable of the next telescope. Finite chains of these aliases can have unbounded lengths. There is no termination assumption on chains involving infinitely many active instructions. All sets of field names at different levels can be kept disjoint and distinct from Γ.

As in the [earlier test](2026-12-15-before-the-next-identity.md#third-test-a-bound-from-just-the-first-exposure) collapse sort labels to ★ if needed. In θᵢ leave literal fields unchanged and wrap each active entry t with I(D) t at its ordinary specialized declaration D. The resulting σᵢ is typed by conversion along the list. In particular a literal identity gets **no wrapper**. Put

    V₀ = W,     Vᵢ₊₁ = Vᵢ σᵢ .

All these trials are ordinarily sorted. For each finite n the component tree of Vₙ[cₙ] is exactly that of W[c₀], including mismatches. Apply the [comparison of head actions](2026-12-15-before-the-next-identity.md#comparison-before-any-typing) at the active positions. Literal instructions substitute exactly the indicated piece of syntax on both sides. Equivalently compare Vᵢ[cᵢ] with Vᵢ₊₁[cᵢ₊₁] one level at a time. The two alternatives at an active position start at applications over Γ and yield the identical term by positive head paths. They cannot themselves supply the new literal constructors at a display.

If the concrete input is ready then **some Vₕ is ready**. Follow the finite first head path, tracking designated calls. An active instruction consumes at least one concrete step and can be mimicked by a wrapper contraction. Literal instructions cost nothing. A consecutive run of such exposures on the current spine either descends through proper subterms of the finite concrete syntax or passes through aliases. It must terminate by the exclusion above. Thus finitely many instructions suffice to expose each required application and lambda, and finally the product. Copy marks with the operands when contracting and take h beyond all the levels consulted. The open path requires no further image. A ready open trial stays ready at every later cut.

The exclusion matters even at this step. With one field X:e and θᵢX just the next X, all cᵢ may equal (λz:e.e → e) e. The input X then reaches a product concretely while no open trial is ready. Even excluding infinite aliases of lambdas and products alone would miss this example.

### The finite criterion

**P(W[c₀]) if and only if P(Vₙ) for some finite n.** The reverse implication follows by substitution and the comparison above. For the forward direction take any first ready Vₕ as above. At every i ≥ h each blocker in B(Vᵢ) must be a variable v of Zᵢ with cᵢ(v) literally a product or lambda, by test one and P(Vᵢ[cᵢ]). In particular **its instruction is literal**.

By test three, each w in B(Vᵢ₊₁) occurs free in θᵢv for some such v. Thus cᵢ₊₁(w) occurs in cᵢ(v), up to weakening. Its syntax size is strictly smaller unless the instruction is just an alias to w. If all the finite B(Vᵢ) were nonempty, these links would give an infinite chain starting at h. Indeed each vertex has a chain back to h and there are only finitely many choices at each level. Take a start and successively a child with extensions of arbitrarily great length. Along that chain the sizes eventually stop decreasing, giving a forbidden infinite chain of aliases. Hence some B(Vₙ) is empty, as required.

There is even a bound independent of the number of visited paths. Starting at level h take **all** concrete lambda or product fields. Expand a field only by its literal instruction, keeping all next variables in it whose concrete values are lambdas or products. The resulting finite branching forest has finite height by the same descent. Any cut beyond its last level suffices. When there are no such fields Vₕ itself suffices. In particular, with no alias steps, the maximum syntax size of the concrete fields at h bounds the additional levels, using zero for an empty list.

This result preserves existence of the **whole** P tree at a finite stage. It does not assert that every intervening trial has the same component tree. It excludes a P witness if, for instance, arbitrarily late unwrapped open iterates have normal forms. Indeed P would persist at all later wrapped trials by substitution, then at the unwrapped ones by compatible reduction, and finally at a normal form. Every choice in the latter would be a strict subterm move.

## Fifth test. How different can two paths be?

There is a sharper invariant than B. Let E again be ordinarily sorted and ready and suppose a substitution makes P true. At each node follow **only X** until a mismatch, if any. Record the number of successful nodes and the kind of missing constructor from test one, with its blocking name v. For an infinite sequence record ∞. Use external names so that introducing fresh binders leaves the record unchanged.

**Every maximal path gives the very same record.** In particular B(E) has at most one member. Even if E has infinitely many successful nodes it cannot also have a branch ending in a mismatch under this hypothesis.

First, the record following only X is invariant under compatible reduction. The successful observations retain the X positions and permit at most the change from wrapped to direct. Use first-product factorization and induction for every finite prefix, including the unchanged terminal mismatch when present. This calculation needs the three rigid terminal possibilities on the original path. No choice of a substitution on a common reduct is necessary. At a wrapped node X and Y have ordinary sortings and readiness. Each has P after the lifted substitution. By confluence and the invariance just proved, their records agree under weakening, since X weakens to a term convertible to Y. Therefore either choice gives the same remaining record. Induction over arbitrary finite path prefixes proves the claim including ∞.

In fact this works whenever all reached nodes are ready and every mismatch is one of the three forms at a variable external to the path, provided X and Y at every wrapper are convertible in their joint scope. No **single** simultaneous substitution repairing all those occurrences was used beyond supplying these facts. One should not discard the restriction on failed observations. An application in place of Πk can be changed by reduction.

### Only a single path is necessary at an intermediate cut

Follow X in the direct display and **Y in every wrapped display**. At a mismatch stop. Call a path stalled if some requested expression does not reach a product. Success for this path alone means that it continues forever. It survives every substitution. It need not be preserved by deleting a wrapper.

Keep the operational hypotheses and alias exclusion of test four, now with raw templates, raw substitutions and arbitrary fixed annotations for the extra identity applications. At some index h let Vₕ be ordinarily sorted and ready. Require only the following additional condition for the intermediate steps.

* Whenever a literal entry in θᵢ, i ≥ h, is a whole successful codomain on k, a displayed lambda on h, or I(Y), look at the selected annotation in **that entry**, taking X for a direct call, Y for a wrapped one and Y for the identity alone. Its single path just defined does not stall. A finite mismatch is allowed. In this bullet the binder h is a fresh name unrelated to the index h.

A sufficient condition is an ordinary sorting and readiness of just those annotations, in any contexts supporting their free names. In particular the literal identity alone does not imply this condition on its written type. With a typed substitution as in test four the condition need only hold at the **actual repairs**, where it is automatic by generation. Here the uniform condition avoids deciding which entries are used.

Let N be past the last level of the finite literal forest from test four at h, or h if the forest is empty. **If W[c₀] has P, every ordinarily sorted Vₙ with n ≥ N has P.** There is no assumption that the intervening trials are typed.

Indeed the path in Vₕ does not stall. Suppose at i it ends in a mismatch with blocking variable v, which exists by concrete success. The field is literal. In Vᵢ₊₁ either the mismatch still exists with a blocking variable in θᵢv or it is repaired. In the latter case the path must continue **inside θᵢv**. For a newly supplied identity this is exactly why we chose Y. For a supplied product or lambda the same conclusion follows by inspection. Our additional condition ensures no stall, and if the new path ends at a mismatch its blocking variable occurs free in θᵢv. Head steps cannot add free variables. The same single-path argument as in test one applies to this untyped intermediate computation, since concrete success assures repair and no stall has been encountered. Thus each new blocker follows a link in the forest. If the path ever succeeds it continues to succeed in every later trial. By N it has to succeed. At the asserted ordinarily sorted trial apply the record theorem, using concrete success and readiness, to recover **both** branches everywhere. The converse from one such P trial to concrete P follows as before.

Only the initial and final typings are used. The initial assumption itself can be weakened to absence of stalling on the chosen path at Vₕ. In particular, judging one dependent application before the later parameters have even been supplied is unnecessary if the required single paths can be checked separately. A head stuck at a free variable counts as a stall just as divergence does.

## Sixth test. Finding a witness inside one literal field

In test four, take a ready Vₕ. If W[c₀] has P, then either Vₕ already has P or **one single literal entry θᵢv at i ≥ h contains a proper annotation with P before supplying its inputs**. No composition of the later substitutions is needed for that annotation. It is ordinarily sorted and ready. Moreover one can take i strictly before the first cut beyond the literal forest. This implication makes no normalizability demand on the active instructions.

Indeed use the path choosing Y when present. At h it fails if P fails, by test five. It succeeds at a finite stage by test four. Take the first transition from failure to success. The new path must pass inside the literal field repairing the old mismatch. Its remaining path is successful in the annotation there, still read with the variables of Zᵢ₊₁. The ordinary sortedness and readiness hold by generation at the repair, and the annotation has P after substitution by the next concrete list. Thus test five gives P already at this annotation. Only names from its template and internal binders occur, so this also locates the annotation as written. For the ordinary sorting one may use subterm generation at the typed entry itself, and unused external binders can be removed from the raw head paths by renaming or substitution. More generally the assertion works with the partial typing of test five if we retain ordinary sorting and readiness of Vₕ and each newly selected annotation is itself ordinarily sorted and ready.

### Direct controls

In ★ with v:e put W₀ = e → v. Given Wᵢ = e → Uᵢ put

    Uᵢ₊₁ = Πk:((Wᵢ → Uᵢ) → e).k (λh:Wᵢ.(I(Wᵢ) h) e)
    Wᵢ₊₁ = e → Uᵢ₊₁ .

Each Wᵢ is ordinarily sorted by induction. Each has exactly 2ⁱ maximal paths, all ending after i successes at a missing codomain product with variable v. No actual infinite witness is required to check the synchronization. At i ≥ 1 change just the outside identity annotation of Wᵢ₊₁ to e → I(e) Uᵢ. This preserves ordinary typing by conversion. Its Y branch now fails at once at an application in the codomain, while X still has i successes. This is outside the rigid terminal shapes of test five.

For a delayed application take L = e → e and

    X:e, v:X → e → e
    W = Πr:e.Πk:((X → e) → e).k (λh:X.(v h) e) .

At level zero supply the raw literal entries x and I(L) in the next context x:e. At level one supply x by the active computation I(e) L to the constant entry L, then use empty lists. The concrete entries at zero are I(e) L and I(L). The intermediate trial is untypable, since x cannot convert to L when checking the argument h. At the final trial it can be typed again since I(e) L converts to L. The chosen path already enters L at the intermediate cut and mismatches there, so the condition on literal entries is satisfied. Replacing I(L) by I(x) at the first transition leaves the final trial typable but now **stalls** at x until the active transition. This is precisely the risk in relying on a delayed conversion alone. Both examples have finite escape.

Finally the single path alone can be misleading even for weakly normalizing raw syntax. Put

    D = λu:e.Πr:e.Πk:((L → e) → e).k (λh:L.(I(u u) h) e) .

In D D following Y returns to D D indefinitely, but X is L. Contracting the identity in both copies before the outer step gives a normal product after that step. This is an untyped control. The open application u u already fails ordinary typing.

## Kernel check of the comparison of records

The following focused Lean test isolates the risk of erasing a wrapper in the middle of a path. Use the ordinary raw reduction and conversion from [Beta](../formal/FrontierResearch/Beta.lean) and head steps from [TwinStream](../formal/FrontierResearch/TwinStream.lean). Read permits conversion of the current term to a displayed product. A successful step uses the direct body and permits **any** next term convertible to X weakened under h. Thus scopes advance by three binders per step. For choice X keep an unused h by weakening, and for choice Y use the conversion from ordinary typing. The lemma wrapped contracts the identity and checks the step from the actual head computation.

An endpoint label gives one of the three shapes and the de Bruijn index at its hole. Equal depths and kinds give identical scope offsets. The theorem sync says that if there is one path ending at such a label, then from any convertible start all terminal records agree and **no** prefix can pass this depth. It is about raw paths with the stated comparisons supplied. It does not formalize their production from ordinary proofs or the substitution and finite-cut theorems.

Run from formal with the pinned Lean 4.33.1 using lake env lean --stdin. The final block passed. The axiom reports were propext and Quot.sound for sync, none for wrapped.

```lean
import FrontierResearch.TwinStream
namespace FrontierResearch.SyncPaths
open Tm Spines
universe u
variable {S : Type u} {m n : Tm S}
abbrev Label := Nat × Nat
abbrev Out (S : Type u) := Sum Label (Tm S)
inductive View : Tm S → Out S → Prop where
  | cod : View (pi A (var i)) (.inl (0,i))
  | arg : View (pi A (pi Z (app (var 0) (var i)))) (.inl (1,i))
  | fn : View (pi A (pi Z (app (var 0)
           (lam X (app (app (var i) (var 0)) a))))) (.inl (2,i))
  | go {X t : Tm S} : Conv (X.ren Nat.succ) t →
        View (pi A (pi Z (app (var 0) (lam X (app (var 0) a))))) (.inr t)
variable {r s : Out S}
theorem View.step (v : View m r) (p : Par m n) : View n r := by
  cases v with
  | cod => cases p with | pi _ h => cases h; exact .cod
  | arg =>
    cases p with | pi _ h =>
      cases h with | pi _ q =>
        cases q with | app f a => cases f; cases a; exact .arg
  | fn =>
    cases p with | pi _ h =>
      cases h with | pi _ q =>
        cases q with | app f a =>
          cases f
          cases a with | lam _ b =>
            cases b with | app g _ =>
              cases g with | app l w => cases l; cases w; exact .fn
  | go c =>
    cases p with | pi _ h =>
      cases h with | pi _ q =>
        cases q with | app f a =>
          cases f
          cases a with | lam l b =>
            cases b with | app g _ =>
              cases g
              exact .go (.trans (.symm (.red (l.ren Nat.succ).red)) c)
theorem View.keep (v : View m r) (p : Red m n) : View n r :=
  p.preserve (Q := fun t => View t r) (fun h g => h.step g) v
def Agree : Out S → Out S → Prop
  | .inl k, .inl l => k = l
  | .inr a, .inr b => Conv a b
  | _, _ => False
theorem unique (a : View m r) (b : View n s) (e : Conv m n) : Agree r s := by
  obtain ⟨_,p,q⟩ := e.join
  have h := a.keep p
  have g := b.keep q
  cases h <;> cases g
  all_goals try rfl
  rename_i h _ g
  exact Conv.trans h.symm g

def Read (m : Tm S) (r : Out S) := ∃ t, Conv m t ∧ View t r
theorem same (e : Conv m n) (a : Read m r) (b : Read n s) : Agree r s := by
  obtain ⟨_,p,h⟩ := a
  obtain ⟨_,q,g⟩ := b
  exact unique h g (p.symm.trans (e.trans q))

inductive Path : Tm S → Nat → Option Label → Prop where
  | wait {m : Tm S} : Path m 0 none
  | stop {m : Tm S} : Read m (.inl k) → Path m 0 (some k)
  | next {m t : Tm S} : Read m (.inr t) → Path t d k → Path m (d+1) k

def Match (d : Nat) (k : Label) (g : Nat) : Option Label → Prop
  | none => g ≤ d
  | some l => d = g ∧ k = l

theorem sync {d g k l} (a : Path m d (some k)) (b : Path n g l)
    (e : Conv m n) : Match d k g l := by
  generalize eq : some k = o at a
  induction a generalizing n g l with
  | wait => cases eq
  | stop h =>
    cases eq
    cases b with
    | wait => exact Nat.le_refl _
    | stop z => exact ⟨rfl, same e h z⟩
    | next z _ => exact False.elim (same e h z)
  | next h _ ih =>
    cases b with
    | wait => exact Nat.zero_le _
    | stop z => exact False.elim (same e h z)
    | next z f =>
      have u := ih f (same e h z) eq
      cases l with
      | none => exact Nat.succ_le_succ u
      | some => exact ⟨congrArg Nat.succ u.1,u.2⟩
theorem wrapped {A Z X Y a t : Tm S}
    (p : TwinStream.Head m (pi A (pi Z (app (var 0)
        (lam X (app (app (lam Y (var 0)) (var 0)) a))))))
    (q : Conv (X.ren Nat.succ) t) : Read m (.inr t) := by
  have h : Red (app (lam Y (var 0)) (var 0)) (var 0) :=
    .beta (b:=var 0)
  exact ⟨_,.red (p.red.trans (.pi .refl (.pi .refl
    (.app .refl (.lam .refl (.app h .refl)))))), .go q⟩

#print axioms sync
#print axioms wrapped
end FrontierResearch.SyncPaths
```

## Review and boundary

The arguments outside the code block are ordinary proofs. Independent review found the missing sibling in the first descent attempt and supplied the free-variable argument and the alias check. A separate reading checked the synchronization, the partial typing criterion, the last extraction, the examples and the scope of the Lean statements. The earlier result with [only active calls](2026-12-15-before-the-next-identity.md) still has a stronger conclusion on all observations including failures. [C040](../research/claims/C040.md) already rules out an infinite string of direct choices. [C038](../research/claims/C038.md) gives the directed factorization used here. The equality calculation in [C039](../research/claims/C039.md) does not turn the stalled x of test six into an open product.

Neither reducing the witness to one template nor choosing a path proves that this template cannot already have P. In an arbitrary ordinary application the argument becomes admissible at a specialized domain, and the selected identity annotation may still be unready before specialization. There is no supply of a reduction-only (R) sorting for its dependent return here. The [paired binders](2026-12-14-head-test-limit.md) still prevent treating this shape test as a necessary observation inside every failure. Nothing changes the [refutation of the printed rule](../research/claims/C001.md).

**Next question.** Can the delayed application of test six with an unready identity annotation be iterated indefinitely by a typed program? The hard case is to pass the type into the annotated identity and also supply a dependent argument justifying its use before the next observation. The same issue arises for the R assignment through a general dependent codomain over an unbounded local suffix.
