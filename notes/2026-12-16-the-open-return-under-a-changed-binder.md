# What the two versions of a return do before any arguments arrive

16 December 2026 · [Route B](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7753898390) · [Historical EP](../research/problem.md)

**Historical EP is open.** In the [changed declaration](2026-12-15-sorting-a-return-before-its-arguments.md#second-test-three-compatible-steps) one can keep *every constructor*, changing the index of one variable from 0 to 1. All weak-head steps of the two declarations synchronize, even through dependent application and renewed observation in the result. Transport of the R sorting between them would settle EP. The difference that can matter is which proof of an assigned type to use at an introduction. This note gives ordinary arguments and one kernel check on raw terms.

## Plan

Try descending on the proof of the open return before projecting its product and plugging in the actuals. Check the image supplied to a surviving lambda, the two choices at a [head display](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation), the [paired-binder obstruction](2026-12-14-head-test-limit.md) and [C089](../research/claims/C089.md) with all its local declarations. If descent fails, try to force an observable difference between two versions of the same return. Seek either a nonterminating forced demand or a reason the demand can be stopped. Pivot within eight unsuccessful tests.

## First test. How often can the same proof be needed?

Use ordinary typing D and reduction-only typing R. In ★ with sole sort e put

    W = ΠX:e.Πx:X.(X → e) → e         d = λX:e.λx:X.λk:X → e.k x
    L₀ = λz:W.e                       Lₙ₊₁ = λz:W.Πr:e.z W z Lₙ
    g : ΠF:W.F W F Lₙ₊₁ .

These are normal. All formation and introduction premises work in R without any assignment changes. Indeed W:e, d:W, Lₙ:W → e and the two uses of z in the body fit because z W has type W → (W → e) → e. Assign g d its open return with d supplied. For each next argument e use

    d W d Lₙ₊₁   ⇝   Πr:e.d W d Lₙ ,

where ⇝ denotes deterministic weak-head reduction. Thus the same original proof at d is available again as both operator and operand, without a smaller image derivation. Only the continuation gets smaller here. This control does not remove the possibility of descent using *both* pieces. Conversely, the [principal-assignment example](2026-12-15-sorting-the-principal-assignment.md#second-test-force-four-successive-requests) can repeat both jobs indefinitely when one demands a sorting **before** reducing an erasable part of the assignment. The actual proof can stop.

In a nonfunctional table even the choice of sort on an open application may have to change at a reduct. The [control at the end of test one](2026-12-15-sorting-a-return-before-its-arguments.md#first-test-termination-of-a-particular-assignment-check) gives the exact rules. In d:2 the body x d under x:Πw:2.Y computes to assignment Y with Y = (λz:0.0) 0. Its only sort is 0. The introduction can instead use the reduct 0 at sort 1. We will not assume either functionality or an R subject-reduction theorem.

## Second test. Can supplying the images force the two-branch display?

For raw syntax write P(t) for the following condition at every finite depth. Expose a first product of t by finitely many weak-head steps. Its codomain must be

    Πk:Z.k (λh:X.h c)                 or          Πk:Z.k (λh:X.(I(Y) h) c)

with I(Y) = λz:Y.z. Repeat at X on the left, at **both** X and Y on the right, in their own scopes. A divergence is not a success. An ordinarily sorted example would refute EP by the [trace argument](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation). A general loss has no known converse. In particular the [paired translation](2026-12-14-head-test-limit.md) rules out relying on subterms of reducts alone, conditionally on a loss and the cited reflection.

Use the specific [fourth test](2026-12-15-sorting-a-return-before-its-arguments.md#fourth-test-a-single-lambda-with-a-variable-for-its-body) with

    H = ΠX:e.X → X          i = λX:e.λx:X.x             G = H → e
    f = λq:G.λp:H.(q i) → m(p)                       a = b Y i I
    m(p) = Πy:A(p).B(p,y) .

Here b is a fixed ambient variable and B starts with three products. The open source uses F:G → G and z:U(F). For **every raw term** O with these free names, keeping ambient names fixed and avoiding capture,

    P(O[f,a])   iff   P(O) .
    Some reduct of O[f,a] satisfies P   iff   some reduct of O does.

In fact any successful finite depth reflects with the same choices of direct and wrapped calls. No readiness or ordinary typing is needed. Compare [reflection at an already exposed product](2026-12-15-use-both-annotations.md#fourth-test-pull-a-whole-infinite-tree-back-through-a-substitution).

**Proof.** Mark entire images. Pair the running expression with an open expression. Initially each marked region corresponds to the respective variable. At a step outside marks reproduce it on the open side, including copying or deleting marked regions and substituting in their open counterparts under the usual liftings. Ignore a step wholly inside a mark. At a beta step with a marked lambda and an external operand, absorb the operand into the mark, keeping the open application with its original counterpart as operand. The open expression does not step in this case. The possible marks are as follows.

* The neutral stays headed by b. The alternative image g in the linked test works in the same way.
* At zero, one and two absorbed arguments f gives a double lambda, a lambda with product body and a product starting with at least three products, respectively. These descriptions persist under internal reductions and substitutions into the arguments. Further external operands on a product cannot cause another boundary contraction.

No mark can be the exposed product of a successful test, its required codomain, the receiving lambda, the identity, or one of the required applications or variables with a freshly bound head. For the application starting with I(Y), the neutral b is again impossible. Hence all inspected constructors of a success are unmarked. The head steps outside marks project to head steps, and the selected annotations have the same pairing in their extended scopes. Induct on the requested depth. For an initial compatible reduction use the projection first, then apply the depth argument at that one projected endpoint for all depths. The converses follow by substitution, also into the initial compatible reduction.

Consequently an ordinarily sorted open observer succeeding by just plugging in these two images already gives a witness openly. This does not apply to compiling the derivation, inspecting its declarations, or choosing f arbitrarily. For example take f = λq:G.q, D = λx:e.Πr:e.Πk:e.k (λh:x x.h e) and O = F (D D). Only its instance has P. This is a raw countertest, with no ordinary typing asserted for D D.

## Third test. A single change of binding

Here is a positive control in which **even the enclosing product and every argument stay the same**, except for one variable occurrence inside one declaration. Use Ω⁺ with the new e to test universal historical EP, or ★ with e its only sort to test EP there. Fix any strict lower bound on the length of Γ.

Recall the [open calculation](2026-12-15-which-head-steps-need-an-open-domain.md#third-test-arrange-the-refusal-in-a-fixed-normal-domain). To avoid overloading the name P use Box for the type of the last continuation. Take any normal R telescope Z, normal E of R sort e in Z and normal actuals σ having R assignments convertible to the specialized declarations in R-valid Γ. Write Q = Eσ. The actuals need not be closed. In formulas using u:ΠX:e.X set

    L = ΠZ.e             b = λZ.E              a = u (ΠZ.E) σ
    R₀ = b σ             Box(V,v) = Πj:((e → V) → e).j (λd:e.v)
    T = Πf:L.Πw:f σ.e
    U = ΠX:e.(X → e) → X → e
    r = λX:e.λF:(X → e).λw:X.F w
    t = λz₀:U.λz₁:U.z₀ T (λv:T.v b a)
           (λf:L.λw:f σ.z₁ (f σ) (λx:f σ.e → Box(f σ,x)) w)
    J(v) = Πt′:(U → U → e).t′ r v                J₀ = J(r)
    K = Πq:H.Πf:L.Πw:f σ.((e → Box(f σ,q (f σ) w)) → e)
    B(i,y) = Πu:(ΠX:e.X).Πs:J₀.Πl:K.l i b a (λd:e.y s t e) .

Use the previous i,H. In this test b,a are the above **inner** operands, independent of the outer neutral in test two. In the scope X:e,F:X → e,w:X consider four replacements for w at the argument of F in r. Use rⱼ for the resulting abstraction, Aⱼ = J₀ → J(rⱼ) and Mⱼ = Πy:Aⱼ.B(i,y).

    *   (λv:X.(λx:X.v) v) w
    +   (λx:X.x) w
    −   (λx:X.w) w
    0   w

Thus A₀ is D₀ of the preceding note. All four Aⱼ are **fixed closed** types of R sort e. The body B(i,y) is normal. The only difference between M₊ and M₋ is index 0 versus 1 for the body of λx. Each has one redex, in its declaration. From M* the inner contraction gives M₊, the outer gives M₋. Each then contracts to the same M₀.

**Pointwise assertion.** M* and M₊ have R sort e. The following are equivalent.

1. Q has a reduct with some R sort in Γ.
2. M₀ has R sort e in Γ.
3. M₋ has R sort e in Γ.
4. M₋ has any R typing in Γ.

The same equivalence holds for the corresponding body judgments under y at the indicated declarations. For 4 on a body use any R typing there.

**Proof.** For + use the sorting of the [intermediate declaration A₁](2026-12-15-sorting-a-return-before-its-arguments.md#second-test-three-compatible-steps). More explicitly, it gives R sort e to M₊ after supplying i and contracting i X under the local binders, steps at closed normal annotations H and e. For * reduce the assignment at lookup of y to A₊. Exact R substitution in the body proof suffices, using the new variable at the old type.

For 1 ⇒ 2, if Q ↠ Q′ with Q′ R-sorted, use a:Q′ and introduce λd:e.a at e → Q′. Indeed a has type Q by [C088](../research/claims/C088.md#1-a-normal-call), and R₀:e with R₀ ↠ Q. Thus Box(R₀,a) has R sort e by reducing the domain at j. The return computed from t r r is e → Box(R₀,a). Use y s t e at Box(R₀,a) and introduce. In the domain expected by l i b a reduce i R₀ a to a. The open typings of t,K,l i b a are those in the [checking application](2026-12-15-which-head-steps-need-an-open-domain.md#fourth-test-keep-p-free-in-the-checking-application). For 2 ⇒ 3 give y its type A₀ by reduction and substitute as for *. The implication 3 ⇒ 4 is immediate.

For 4 ⇒ 1, start with the body sorting from formation inversion or with the given body typing. The change A₋ ↠ A₀ deletes an unused binder, so [exact transport](2026-12-15-which-comparisons-can-force-a-head-display.md#first-test-exact-transport-of-the-subject) gives a typing of B(i,y) under y:A₀. Use j₀ = λs:J₀.s at **exactly** A₀. Now [equation (4)](2026-12-15-which-head-steps-need-an-open-domain.md#fourth-test-keep-p-free-in-the-checking-application) gives 1.

There is also a direct check of 4 ⇒ 1. The type of y s t starts at t r r₋. Its first product, with no reduction inside the return, is

    e → Box(R₀,(λx:R₀.a) a) .

Indeed the outer r first supplies b,a. In r₋ the operand of F is now the constant call at these substitutions. The last application to e forces the product. Every R assignment at y s t e reduces from its codomain by lookup, inversion through the three applications and [head factorization](../formal/FrontierResearch/TwinStream.lean). The lambda checked by l requires an R sorting of one such assignment in its body scope. In every reduct of the Box the inner lambda persists under j. Its body is either a or (λx:R′.a) a with R₀ ↠ R′, since a is normal. Every R assignment of **either** reduces from Q. For the constant call invert introduction at its operator. The assignment of a under x must reduce from the weakened Q by C088. Reductions of the product and instantiation with a preserve this bound. Thus introduction at the inner lambda requires a sorting of a reduct of Q. Strengthen away all the new declarations using [R thinning](../formal/FrontierResearch/Thin.lean). There is no use of functionality or R subject reduction here.

### Global implication

Transfer from + to − of just the existence of a typing of B(i,y), or of Mⱼ, is equivalent to the corresponding historical EP. For sufficiency take the [Seven](../research/claims/C089.md#tests) inputs. They have the older closed normal supply and the entire unchanged local suffix, ending in g,k. The target is arbitrarily long. In a failure Q = k (λd:e.g e) is **normal and has no R typing** in Γ. Thus 4 would fail. Conversely ordinary substitution sorts Q at e. EP at a literal sort gives that exact R sort and the pointwise assertion applies. This also explains why no final historical expansion could rescue a negative instance at M₋, whose ordinary sort is e.

Unlike the [earlier diamond](2026-12-15-definitions-before-their-uses.md#a-closed-diamond), this test does not presuppose that both sides are sorted. The minus side itself forces the bottom. It suffices to change the binder chosen at one leaf even when all the terms outside a single fixed closed declaration are normal.

More generally, for a pure type system with EP, replacing (λx:X.x) w by (λx:X.w) w at a single occurrence in any R-sorted subject preserves its sort, with x fresh for w. At that site ordinary generation gives w:X and an introduction product Πx:X.C with C convertible to X under x. Weaken w and convert it to C using the given formation. Reuse the same application. The redexes are convertible. Replay the enclosing ordinary rules using ordinary context conversion at changed binder domains and conversion of the results of dependent applications. In detail, changing the operand changes B[w/z] to a convertible type, and the old one has a sorting by formation inversion and ordinary substitution. Changing a lambda domain transports the body and the formation proof to the new declaration and permits conversion back to the old product. Products keep their result sorts. This gives the unchanged ordinary sort at the root, then EP gives it in R. By the restricted test above, requiring this operation in every system would already suffice for universal EP.

## Fourth test. Observe the declarations through arbitrary later computations

There are two different statements here.

**Whole declarations and the literal display.** In an arbitrary raw expression place any number of A₊ on the left and A₋ on the right at corresponding holes. Arbitrary compatible reductions are possible at precisely the same addresses as long as one follows the same choices on both sides. At each pair of endpoints all finite-depth P tests and hence P itself agree. This includes the possibility of P at some reduct. Indeed either an entire closed declaration is still there, with its one internal redex at the same address, or contraction there gives A₀ on both sides. Exterior steps copy, discard or retain whole declarations. None is a lambda, so no exterior step can apply a declaration as a lambda. None can supply the product or its codomain for a successful display, since t′ in J receives two arguments. Nor can it supply any of the other inspected constructors. Head paths and the inspected children outside the copies therefore match as in test two. This applies jointly to Mⱼ and all the declarations of Γ. It concerns holes filled by **whole** Aⱼ, not an operation returning raw subterms.

**Inspection after head evaluation.** Now allow observing product fields, instantiating codomains at arbitrary arguments, and continuing at the results. Require a weak-head normal form before inspecting constructors. A weak-head step is a root contraction or such a step in function position only. Count each step. At a final head read the head constructor, variable or sort, and the number of operands. One may take any operand, any field of a head product or lambda including its annotation, retain the binder when needed, and continue. One may use any previously obtained expressions in arbitrary raw contexts and simultaneous substitutions, respecting scopes. The operation on both sides must be the same. These observations agree at A₊ and A₋, even in the number of steps to each answer. This includes all successive first products of the assignment of y s t e and the operations computing their two returns.

For proof take the least relation Sync with equal atoms, congruence for every constructor and the rule

    b[x/v] Sync c[y/w]
    ───────────────────────────────────────────
    (λv:A.b) x Sync (λw:B.c) y .

It is reflexive, symmetric and closed under related substitutions. It relates the two redexes at issue, which have identical contracta. Every weak-head step on one side has a matching single step to related expressions on the other. In the extra rule both steps contract the root. Under application, a lambda operator can only have been related by congruence and we use substitution in the two bodies. The other case steps in the operator. At a final head there is no use of the extra rule along the exposed spine. Thus the observed fields and operands are related by congruence inversion. This proves the claim by iteration, including divergence by step matching and determinism.

The restriction to head evaluation matters. Looking directly inside the operator of a pending redex can distinguish the two uses of x. Likewise independent reductions in two copies of a nonnormal operand need not synchronize. There is no assertion of a general congruence of P under Sync. The first assertion above used the closed declarations.

### Kernel check of the step and substitution claims

Lean 4.33.1 checked this block with `lake env lean --stdin` in `formal/`. The imported [step rule](../formal/FrontierResearch/WeakHead.lean#L11-L13) contracts only in the stated positions. The reported axioms were propext and Quot.sound for flip and Sync.step, none for Sync.sym. This check covers the raw relation and its simulation. It does not formalize the typing equivalence.

```lean
import FrontierResearch.WeakHead
namespace FrontierResearch.SyncTest
open Tm WeakHead
universe u
variable {S : Type u} {a b c d m n t : Tm S}
inductive Sync : Tm S → Tm S → Prop where
  | v {i} : Sync (var i) (var i)
  | s {i} : Sync (sort i) (sort i)
  | p {A B C D} : Sync A C → Sync B D → Sync (pi A B) (pi C D)
  | l {A B C D} : Sync A C → Sync B D → Sync (lam A B) (lam C D)
  | a {f g x y} : Sync f g → Sync x y → Sync (app f x) (app g y)
  | r {A B b c x y} : Sync (b.inst x) (c.inst y) →
      Sync (app (lam A b) x) (app (lam B c) y)

theorem Sync.same (t : Tm S) : Sync t t := by
  induction t <;> constructor <;> assumption

theorem flip (A x : Tm S) :
    Sync (app (lam A (var 0)) x) (app (lam A (x.ren Nat.succ)) x) := by
  apply Sync.r
  rw [inst_ren_succ]
  exact Sync.same _

theorem Sync.sym (h : Sync a b) : Sync b a := by
  induction h with
  | r _ i => exact .r i
  | _ => constructor <;> assumption

theorem Sync.rename (h : Sync a b) (ρ : Nat → Nat) : Sync (a.ren ρ) (b.ren ρ) := by
  induction h generalizing ρ with
  | v => exact .v
  | s => exact .s
  | p _ _ i j => exact .p (i _) (j _)
  | l _ _ i j => exact .l (i _) (j _)
  | a _ _ i j => exact .a (i _) (j _)
  | r _ i => specialize i ρ; rw [ren_inst, ren_inst] at i; exact .r i

theorem Sync.maps (h : Sync a b) {σ τ : Nat → Tm S} (f : ∀ i, Sync (σ i) (τ i)) :
    Sync (a.sub σ) (b.sub τ) := by
  have up {σ τ : Nat → Tm S} (g : ∀ i, Sync (σ i) (τ i)) :
      ∀ i, Sync (lift σ i) (lift τ i)
    | 0 => .v
    | i+1 => (g i).rename _
  induction h generalizing σ τ with
  | v => exact f _
  | s => exact .s
  | p _ _ i j => exact .p (i f) (j (up f))
  | l _ _ i j => exact .l (i f) (j (up f))
  | a _ _ i j => exact .a (i f) (j f)
  | r _ i => specialize i f; rw [sub_inst, sub_inst] at i; exact .r i

theorem Sync.plug (h : Sync a b) (g : Sync c d) :
    Sync (a.inst c) (b.inst d) := by
  apply h.maps (σ := single c) (τ := single d)
  intro i
  cases i with
  | zero => exact g
  | succ => exact .v

theorem Sync.step (h : Sync a b) (g : Step a t) :
    ∃ u, Step b u ∧ Sync t u := by
  induction h generalizing t with
  | r e _ =>
    cases g with
    | root => exact ⟨_, .root, e⟩
    | left w => cases w
  | a f x i _ =>
    cases g with
    | root => cases f with | l _ z => exact ⟨_, .root, z.plug x⟩
    | left w =>
      obtain ⟨_,p,q⟩ := i w
      exact ⟨_, .left p, .a q x⟩
  | _ => cases g
#print axioms flip
#print axioms Sync.step
#print axioms Sync.sym
end FrontierResearch.SyncTest
```

## Fifth test. Which reuses of an open assignment can continue indefinitely?

Here is a descent that does work, allowing variable heads **outside** the current lambda block. The cost is having to restart the argument when a head has actually been supplied. The next test relates this to arbitrary specifications.

Use the [principal assignment](2026-12-15-sorting-the-principal-assignment.md#first-test-which-assignments-would-suffice) in ★, denoted by N here. Compute N(x) by lookup, N of a product or a sort as e, N(λx:A.b) as Πx:A.N(b), and N(f a) as D[a/x] where N(f) ⇝ Πx:C.D. These operations are defined at ordinary judgments. The **check** descends to any immediate syntax child and at λx:A.b may instead go to N(b) in the body scope. At the next request it uses that term as it stands, without reducing the subject first.

Mark every application and every lambda in the initial subject and the declarations. Define a partial variable ρ by

    ρ(v) = v              ρ(sort) = ρ(product) = absent
    ρ(f a) = ρ(f)         ρ(λx:A.b) = ρ(b) unless that is x, then absent.

Use fresh names, so ρ is absent or free. On substitution for x drop each old mark whose node had ρ equal to that x. Insert copies of the operand with their own marks. A genuine substitution by another variable still drops marks. Ordinary lifting or renaming does not. Compute N with these conventions, including the substitution into D. Newly constructed products require no marks. In exposing an assigned type use a stack. Push the operand at an application, forgetting the application mark. At a lambda with pending operand substitute it into the body. At an earlier lookup use the marked declaration weakened to the current site. This last instruction concerns the computation of N at a variable. Head evaluation itself never unfolds a variable.

**Descent.** An infinite check from an ordinary judgment must eventually ask for N(b) with b itself an unmarked application or lambda. Restart with all marks at that request, including in its ordinary context. The same event must recur arbitrarily often. In particular each interval requires an earlier substitution for the free ρ of an application or abstraction **on the computation leading to that request**, not merely in some other operand of the original term. It need not involve a different site of the initial program each time.

For proof use finite records on marked terms. Require records on all immediate children, extending the context at a binder. At a variable, marked application or marked lambda also require a record at N of that node. The calculation must exist, and the child is the precise marked output. No extra child is required for an unmarked application or lambda. These are syntactic records over a context, without typing premises.

1. Records weaken, by induction. They survive substitution in a context Γ,x:A,Δ by a recorded term over Γ, substituting also in Δ. The critical commutation is that if ρ(t) is not x, a defined N(t) specializes to the exact marked N of the specialized t. Use induction down the operator and lambda body. Under a lambda the fresh variable is fixed. Lookup other than x commutes by the change of context. At application the first product computation commutes **to its endpoint** and then so does the last substitution into its codomain.
2. To justify the commutations, for fresh z outside u interchanging the substitutions in b[v/z][u/x] and b[u/x][v[u/x]/z] gives identical marks. An old node above leaf occurrences loses its mark on either side precisely if its old ρ was z or x. A node coming from v is treated by the substitution for x, and a copy of u cannot be affected by z. This proves the stack simulation of a path to a product. The same pushes and pops are possible and at the end there are no pending operands. Do **not** rebuild decorated applications on the way. For example in ((λz:A.z) x) w the outer mark survives substituting for x first. Stepping to x w first and then substituting drops that mark. This defeats a one-step proof on reassembled expressions.
3. Induct on the record for substitution. A substituted variable takes the operand's whole record. At all other nodes the child records transport by induction. For a retained extra requirement the commutation just proved transports its extra child as well. A mark which would have needed commutation at ρ = x was dropped. Consequently a first product reached from a recorded assignment is recorded. Carry the records of the focused term and pending operands, using substitution at each pop and taking subrecords at pushes. This gives no claim for partially rebuilt applications.
4. Construct records for an ordinary subject with all marks, starting with the declarations in order. At a variable take the weakened record of its declaration. Products and sorts need no extra, and e has a record. At a lambda build the product from the annotation and the recorded N of the body. At an application expose the recorded N of the operator to its product, use the codomain record and substitute the recorded actual. Ordinary typing, uniqueness and head standardization give the raw path. This is induction on the ordinary syntax with the records already obtained in its prefix. The resulting assignment records may include dropped marks.
5. Between restarts the check strictly descends the resulting finite record. For a move to N(b) take the body child and its extra child. If b is a product or a sort, N(b) is a sort where the check stops. A missing mark at the body root is precisely the stated exception. Erasing all marks does not change the ordinary subjects or their principal calculations. Thus one can start the construction again at any exception.

This extends the [direct-call method](../research/claims/C040.md) to calls of arbitrary arity with hidden dependent assignments. In particular, returning to the same variable through differently instantiated codomains cannot sustain the check without an application or lambda losing its recorded assignment in the sense above. It does not assert that every lost mark prevents a typing. Even in a fully typable example an unneeded sorting requested by the check can cause infinitely many restarts.

### Comparing the actual assignments as well

A lost mark alone need not trigger a restart. Make a second version of the record with **all** the extra fields for variables, applications and lambdas present, but allow an old value in the field. Initially at every written node install the exact N result. Its record is constructed by the same procedure as in step 4. During a pop or a codomain substitution replace a variable by the entire operand record, otherwise act structurally on all fields including the extra ones. Do not recompute an installed assignment. The first product is reached on the ordinary syntax ignoring fields. Thus the construction is finite by the same stack argument. In particular it requires no computation of the assignments of new redexes made by substitution. Only the *written* children of the node currently being built are used at their exact N results.

At a check jump compare the recorded extra at b with the actual N(b), ignoring the fields of the two expressions compared. If equal, take the strict recorded child and continue, whether or not some previous mark has been lost. Otherwise rebuild at N(b) as above. An infinite check requires infinitely many such inequalities. One can keep the marks too, dropping at an affected node exactly as above. An extra field at a still marked root is correct by the commutation in steps 1–3, so these inequalities occur only where a mark is missing. Literal equality matters. As review pointed out, even an alias can fail this test. In y:Y with Y = (λz:e.e) e replace x:e by y in λh:e.x. The stored assignment e → e differs from the new e → Y. All computations may be performed on demand. The [erasable control](2026-12-15-sorting-the-principal-assignment.md#third-test-a-closed-normal-term-with-a-normal-r-assignment) prevents inferring a loss from the inequalities alone.

## Sixth test. What else could go wrong outside ★?

In arbitrary specifications it would be unsound to require literal principal assignments. This test separates the preceding infinite check from a second possibility involving **products** in nonfunctional systems. It gives a necessary condition on a strategy started at an actual loss. It does not turn every infinite run of that strategy into a loss.

Use | | for erasing all sorts to e in ★ without changing anything else. A [product path](2026-12-15-restoring-sort-names-along-products.md#first-test-a-projection-square) stops, computes by weak-head steps to a sort, or computes by weak-head steps to the first product and takes product paths in each field. Paths are finite, compose and persist under substitution. Give a path cost one for each **nonempty** head computation exposing a product, summed over the tree. Steps exposing sorts cost zero.

### An inference procedure

A request in an R-valid context is an ordinary judgment m:T. A finite reply will give an R assignment U convertible to T. Use ordinary generation at each request and any valid choices in the following rules. Recursively obtain a reply at each indicated premise. This is a relation on finite trees, not a decision algorithm.

* Use lookup and the ordinary axiom choice. At a product take replies on both ordinary component sortings with their indicated sorts and form by the ordinary rule. In general a reply at a literal sort request allows reduction of the returned assignment exactly to that sort. Use this also for extending contexts.
* At application use replies on the two ordinary premises. Take the **first product** of the reply assignment of the operator. This exists by conversion to the ordinary product, confluence and head standardization. Join only its domain with the operand's reply assignment. Give the raw instantiated codomain as the reply, with no subsequent reduction.
* At λx:A.b let the ordinary introduction use A:p, b:B, B:q and a rule (p,q,r). Take replies at A:p and b:B. Let E be the assignment returned for b. If E has **any ordinary sort** s with some rule (p,s,r′), choose such an s, put C = E and require a reply to C:s. Otherwise choose a product path E ↝ C with C:q ordinarily and require a reply to C:q. Minimize its cost among all endpoints admitting that ordinary sorting. In either case reduce the assignment of b to C and introduce at Πx:A.C.

In the last alternative E cannot be a bare sort, since B ↠ E would already give E:q by ordinary subject reduction. It has an ordinary sort by correctness and R soundness. The [ordinary recovery theorem](2026-12-15-computing-products-with-closed-heads.md#fourth-test-recover-the-prescribed-ordinary-sort-on-a-product-path) gives the required path from E ≡ B. Thus the minimum is defined even for infinite tables. The branch is a genuine missing rule at the given first input p, as in [C026](../research/claims/C026.md). No ordinary conversion is used as an R rule. The indicated choices give an R typing by induction, with the required comparison by product injectivity and congruence.

A positive minimum requires a more specific discrepancy. Some application on the path has to expose a product and reach a product with an ordinary sort unavailable at the application. Its very first product need not have the new sort. Indeed take a deepest positive-cost node, with source V an application and target a product. Use the sort at that target from the chosen final ordinary typing. If V had that sort one could stop there. When restoring an earlier domain, carry later ordinary typings back to the convertible declaration by ordinary context conversion. Above this node all product formations can keep their output sorts. This contradicts minimality. The sort of V from the initial ordinary sorting is available by head subject reduction and generation at the ancestor products, with context conversion for the other fields.

### Erased calculation

For each reply U, |U| is reached from N(|m|) by a product path. At application, the path for the operator either stopped at the starting assignment or already exposed its first product. In both cases the return after supplying the operand follows the codomain path with that substitution. At introduction compose the path for the body with the chosen path to |C| and put it under the unchanged domain. The other cases are literal. Thus for computing the output path of a reply one need follow only the operator at applications and the body together with the chosen path at lambdas. In particular if **no positive-cost choice** occurs along this line then |U| is obtained from N(|m|) just by replacing expressions reaching e by e. A nonempty head computation to a sort may involve arbitrarily many steps.

Call any structural replacement of that last kind a pruning. Work in ★. Pruning preserves convertibility and commutes with substitution in the sense that related terms and related operands give related instances. At an entire replacement, head steps to e persist under substitution. Otherwise use structural induction. If the original term exposes a first product, so does its pruning with corresponding fields pruned. Along the original head path no replaced expression can be demanded as an operator or as the final product. Indeed it would produce a sort with a pending stack or in place of the product. Simulate on focused terms with their stacks, using the substitution property at each pop.

Consequently pruning a term and its declarations prunes its principal assignment, assuming ordinary typings on both sides. In the structural cases use induction, with product exposure and substitution at application. If the entire term is replaced by e, its original assignment reaches e by subject reduction, e:e, ordinary uniqueness and head standardization. This also proves that an infinite principal check with extra pruning allowed **at the jumps** lifts to an ordinary infinite principal check without those prunings. Start at the same unpruned request. A child choice lifts since a replaced sort has no children. At a jump use the assignment property and compose the prunings. All unpruned new requests are ordinarily typed by the principal calculation. The scope grows identically on both sides.

### Consequence of a genuine failure

Historical EP failure supplies an ordinarily sorted request in an R-valid context with no R reply at the required sort, by [C081](../research/claims/C081.md#main-proof). The procedure cannot have a finite reply at that request.

Descend through unanswered requests. At an application or product there is an unanswered premise. At a lambda try the domain, then the body. When both have replies, fix them, make the indicated choice and go to the unanswered request at C. This last transition is an assignment jump. Infinitely many jumps are necessary because other moves strictly reduce subject size. Either

1. infinitely many jumps involve a positive-cost formation choice, at the jump itself or on the output line of its **finite body reply**, or
2. from some point on, every jump erases to a principal check jump followed only by pruning.

In case 2 the infinite erased tail lifts as above. The fifth test then forces infinitely many changes of recorded assignment on the lifted check. In a functional specification case 1 cannot occur. Even outside that class, merely having to reduce a type to a bare sort, as in the first control, cannot by itself account for a new infinite branch. The starting request is a real failure. Later unanswered requests refer to this procedure only and may have other R proofs.

The [two-branch display](2026-12-14-head-provenance.md#a-check-using-only-head-evaluation), if ever realized with an ordinary sort, also gives case 2 **somewhere in ★**. Erase the sorts of the ordinary proof and of the input. Both literal branches and all head paths persist. At its exposed product the trace argument rules out any R typing. If the context is not R-valid, use its first declaration whose ordinary sorting fails in R. Start the procedure in ★ at that loss or at the exposed product. This does not make the two paths coincide.

## Checks and next obstruction

Independent review supplied the first control, checked reflection and the countertest with a different f, checked both directions at the changed binder, and found the one-step marking error in test five. Review of the last inference suggested separating product exposures from sort-only changes. The comparisons with C089, the ordinary sort recovery theorem and the paired translation use their stated results. No new axioms or formal library files are used.

The following separate raw check uses Python 3.12.4 at 7149072, the earlier [positive instance](2026-12-15-sorting-a-return-before-its-arguments.md#fifth-test-independent-raw-reduction-count) with empty Z and E = e (file SHA-256 `d6b4ba9bb62e243b96f204ead57aac6c6093df918064130be65a489fd10bb4ab`) and the same [C041 reducer](../experiments/pair-witness/probe.py) (`f77571f45c86d9bb90bf21471c447a4c48113193bd76b96c65955f40b26911b4`). From the checkout root run with `python3.12`. It reads just the existing definitions. The compatible graph has four vertices and four edges, and the first products for the three variants of t r rⱼ match the specified formulas. Neither the 5000-state limit nor the 100-instruction limit on a head computation was reached. This checks raw substitutions and positions only.

```python
from pathlib import Path
base = Path("notes/2026-12-15-sorting-a-return-before-its-arguments.md").read_text()
exec(base.split("```python\n")[1].split("m = P(")[0])
def M(v): return raw(P("y",arr(J0,J(v)),B(i,"y")))
def call(x,y): return a(L("x","X",x),y)
star = a(L("v","X",call("v","v")),"w")
plus,minus = (call(d,"w") for d in ("x","w"))
p,q = M(plus),M(minus)
assert p != q and set(step(M(star))) == {p,q}
assert list(step(p)) == list(step(q)) == [M("w")]
assert not list(step(M("w")))
assert len(closure(M(star))) == 4
def wh(t):
    contract = r["beta"]
    stack = []
    for _ in range(100):
        if t[0] == "@": stack.append(t[2]); t = t[1]
        elif t[0] == "lam" and stack: t = contract(t[2],stack.pop())
        else:
            assert not stack and t[0] == "pi"
            return t
    raise OverflowError
for v,h in [(plus,"x"),(minus,z),("w",None)]:
    actual = wh(raw(a(t,op("w"),op(v)),("u",)))
    term = z if h is None else a(L("x",e,h),z)
    assert actual == raw(arr(e,tag(e,term)),("u",))
print("4 vertices, 4 edges, 3 first products")
```

The first infrastructure check parsed an indexed Python function call as a Markdown link. Giving the function a separate name removes the ambiguity.

The main obstruction remains in the change from x to w in test three. At the open call both have type X. After supplying the arguments, x can be used at R₀ by lookup while the actual a may have only the assignments below Q. The synchronized head computations give no inference between these assignments. Can one keep a *sorted* return at each surviving lambda through the changes of recorded assignment, choosing a reduct where necessary before restarting? Any use of test six to obtain a counterexample must still exclude all other R choices. Historical EP is open. The [printed rule](../research/claims/C001.md) remains separately refuted.
