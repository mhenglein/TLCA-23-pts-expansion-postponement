import SoleRedex
import ShortContext

namespace FrontierResearch.SoleRedex.Fixed
open Tm Regular
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules Tel Supply Blocks prod feed closeProd dummy dummySort)
open ContextStep (sh)
open SortArgument (five call)
open HeadCall (CanType)
open ClosedReturn (H identity)
open SingleChange (SomeSort tag)
universe u
variable {S : Type u} {P : Spec S} {e : S} {W B E T X Y m J : Tm S}
  {Z : List (Tm S)} {σ : Nat → Tm S}

/-- B lives under x:H. The only free variable of the test subject
    is g:W. Its two-argument body does not depend on B or W. -/
def checkBody (e : S) (B : Tm S) := tag e (sh B) (call e)
def scope (e : S) (B : Tm S) := [dummy e B, H e]
def args (e : S) := Tm.lift (Tm.single (identity e))
def start (e : S) (B : Tm S) :=
  prod (scope e B) (copy (dummy e B) (checkBody e B))
def finish (e : S) (B : Tm S) := prod (scope e B) (checkBody e B)
def spine (e : S) := app (app (var 0) (identity e)) (var 1)

structure Input (P : Spec S) (e : S) (B W : Tm S) : Prop where
  normal : NF B
  typed : R P [H e] B (sort e)
  domain : R P [] W (sort e)
  agrees : Conv W (dummy e (B.inst (identity e)))

theorem Input.src (v : Input P e B W) (r : Rules P e) : Tel P (scope e B) :=
  .cons (.cons .nil (ClosedReturn.fixed r).1 (ClosedReturn.fixed r).2.2.1)
    (.pi .sort (v.normal.ren _)) (dummySort r v.typed)

theorem Input.supply (v : Input P e B W) (r : Rules P e) :
    Supply P (scope e B) [W] (args e) := by
  have d : Supply P [H e] [] (Tm.single (identity e)) := by
    have i := ClosedReturn.fixed r
    refine ⟨Tel.nil.valid, fun _ _ => SupplyReturn.singleNF i.2.1 _, ?_⟩
    intro _ _ l
    cases l with
    | zero => rw [← inst, inst_ren_succ]; exact ⟨_, i.2.2.2, .red .refl⟩
    | succ l => cases l
  have k : Blocks P (scope e B) [W] (args e) := by
    apply Blocks.more (.base d) v.domain
    unfold dummy
    rw [NormalTelescope.arrSub]
    exact v.agrees
  exact k.supply

theorem Input.tagged (v : Input P e B W) (r : Rules P e) :
    R P (scope e B) (checkBody e B) (sort e) := by
  have a := dummySort r v.typed
  exact SingleChange.oldTag r (.wk v.typed a) (NormalTelescope.dummyApply (.start a) r)

theorem tagNF (e : S) (n : NF B) : NF (checkBody e B) := by
  have h : NF (call e) := .app .var .sort (by intro _ _ eq; cases eq)
  exact .pi (NormalTelescope.checkNF e (n.ren _))
    (.app .var ((NF.lam NF.sort (h.ren _)).ren _) (by intro _ _ eq; cases eq))

theorem spineEq (e : S) (B : Tm S) : body (scope e B) (args e) = spine e := rfl

theorem Input.step (v : Input P e B W) (r : Rules P e) :
    Step P e (start e B) (finish e B) (spine e) := by
  have z := v.src r
  have t := v.tagged r
  have n := tagNF e v.normal
  have i := (ClosedReturn.fixed r).2.1
  exact ⟨closeProd r z (copySorted r (dummySort r v.typed) t), closeProd r z t,
    packCut z (copyCut (.pi .sort (v.normal.ren _)) n), z.normalProd n,
    .app (.app .var i (by intro _ _ eq; cases eq)) .var (by intro _ _ eq; cases eq)⟩

/-- The first parameter is supplied at its exact type. The second
    can therefore enter via a join before the sole contraction. -/
theorem Input.initial (v : Input P e B W) (r : Rules P e) :
    R P [W] ((copy (dummy e B) (checkBody e B)).sub (args e)) (sort e) := by
  have w := v.domain
  have t := v.tagged r
  have a := dummySort r v.typed
  have f := Has.abs t (Has.prod a ((valid t).sorts r.ax) (r.rule _))
  have u := instantiate f (ClosedReturn.fixed r).2.2.2
  unfold inst at u
  rw [sub, sub, dummy, NormalTelescope.arrSub] at u
  have c := Spines.convRen v.agrees Nat.succ
  have b := Has.wk u w
  rw [ren] at b
  have j := NormalTelescope.applyConv (B := sort e) b (.start w) c
  unfold copy args sh
  rw [sub, sub_ren_succ, sub, sub, dummy, NormalTelescope.arrSub]
  exact j

theorem Input.source (v : Input P e B W) (r : Rules P e) :
    ∃ T, R P [W] (lam (start e B) (spine e)) T ∧ R P [W] T (sort e) :=
  write r (v.step r).left (v.supply r) ⟨_, _, .refl, v.initial r⟩

theorem Input.project (v : Input P e B W) (r : Rules P e)
    (h : CanType P [W] (lam (finish e B) (spine e))) : CanType P [W] (five e) := by
  have u := read (Z := scope e B) (E := checkBody e B) (σ := args e)
    (v.step r).right (valid (Has.start v.domain)) h
  rw [checkBody, ActualIdentity.tagSub] at u
  obtain ⟨_, k, t⟩ := ActualIdentity.exposeTag (valid (Has.start v.domain)) u
  have n : NF (five e) := .lam .sort (.app .var .sort (by intro _ _ eq; cases eq))
  cases n.frozen k
  exact t


/-- A fixed occurrence of x, applied to three closed normal arguments.
    This works even for an empty inner telescope. -/
def code (e : S) (Z : List (Tm S)) (E : Tm S) (σ : Nat → Tm S) :=
  let L := prod Z (sort e)
  ClosedReturn.body e L (lam L (ClosedReturn.run Z σ)) (NormalTelescope.abs Z E)

theorem codeFacts (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e)) (n : NF E)
    (d : Supply P Z [] σ) :
    NF (code e Z E σ) ∧ R P [H e] (code e Z E σ) (sort e) ∧
    Red ((code e Z E σ).inst (identity e)) (E.sub σ) := by
  obtain ⟨f, u⟩ := ClosedReturn.runTyped r z d
  have t : ClosedReturn.Data P e (prod Z (sort e)) (ClosedReturn.run Z σ)
      (NormalTelescope.abs Z E) :=
    ⟨closeProd r z (z.valid.sorts r.ax), f, NormalTelescope.closeAbs r z x (z.valid.sorts r.ax),
      u, z.normalAbs n⟩
  have j := (ClosedReturn.toFixed r t).parts
  refine ⟨j.2.1, j.2.2, ?_⟩
  unfold code
  rw [ClosedReturn.expose]
  exact .trans (.app (.app .beta .refl) .refl)
    (.trans (.app .beta .refl) (ClosedReturn.runRed r z x σ))

/-- W and the closed instance have a specified common return.
    No cofinal sorting assumption occurs in this input. -/
structure Request (P : Spec S) (e : S) (Z : List (Tm S)) (E : Tm S) (σ : Nat → Tm S)
    (W J : Tm S) : Prop where
  tel : Tel P Z
  typed : R P Z E (sort e)
  normal : NF E
  supply : Supply P Z [] σ
  domain : R P [] W (sort e)
  expose : Red W (dummy e J)
  target : Red (E.sub σ) J

theorem Request.input (v : Request P e Z E σ W J) (r : Rules P e) :
    Input P e (code e Z E σ) W := by
  obtain ⟨n, x, k⟩ := codeFacts r v.tel v.typed v.normal v.supply
  exact ⟨n, x, v.domain, .trans (.red v.expose)
    (.symm (.red (PairWitness.boxRed e (k.trans v.target))))⟩

/-- Test only the contractum. Typability of the initial term is automatic. -/
def Test (P : Spec S) (e : S) :=
  ∀ ⦃Z E σ W J⦄, Request P e Z E σ W J →
    CanType P [W] (lam (finish e (code e Z E σ)) (spine e))

def Five (P : Spec S) (e : S) :=
  ∀ ⦃Z E σ W J⦄, Request P e Z E σ W J → CanType P [W] (five e)

theorem necessary (r : Rules P e) (p : EP P) : Test P e := by
  intro Z E σ W J y
  have v := y.input r
  obtain ⟨_, w, u⟩ := v.source r
  exact SoleRedex.necessary p (v.step r) w u

theorem project (r : Rules P e) (h : Test P e) : Five P e := by
  intro Z E σ W J y
  exact (y.input r).project r (h y)

/-- With W exposing exactly the closed instance at its first product,
    every assignment to g e reduces from that instance. -/
theorem closed (r : Rules P e) (h : Five P e) : NormalTelescope.ClosedSpecializes P e := by
  intro Z E σ z x n d
  obtain ⟨W, w, q⟩ := NormalTelescope.expose r z (dummySort r x) d
  unfold dummy at q
  rw [NormalTelescope.arrSub] at q
  have u : Request P e Z E σ W (E.sub σ) := ⟨z, x, n, d, w, q.red, .refl⟩
  obtain ⟨_, _, _, l, a, b⟩ := ContextForce.sortedBody (m := call e) r.ax ⟨_, .refl, h u⟩
  obtain ⟨_, rfl, j⟩ := ContextForce.spine l
  cases j.fromSort
  have f := SortArgument.principal q a
  rw [inst_ren_succ] at f
  obtain ⟨_, t, p⟩ := NormalTelescope.strip d.valid f b
  exact ⟨_, _, t, p⟩

/-- Use the closed criterion just proved to represent the precursor,
    not the potentially untypable result of its contraction. -/
theorem small (r : Rules P e) (h : Five P e) : SortArgument.Small P e := by
  apply Classical.byContradiction
  intro f
  obtain ⟨W, I, J, u⟩ := ShortContext.closedFailure r.toRules f
  obtain ⟨Z, E, σ, z, x, n, d, k⟩ := NormalTelescope.factor r (closed r h) u.precursor
  exact u.bad (h (Z := Z) (E := E) (σ := σ) (W := W) (J := J)
    ⟨z, x, n, d, u.domain, u.expose, k.trans u.result.red⟩)

open NormalTelescope (system rules starRules)

theorem universalFive : (∀ (I : Type u) (Q : Spec I), EP Q) ↔ Five system none :=
  ⟨fun h => project rules (necessary rules (NormalTelescope.systemEP h)),
   fun h => HeadCall.universal.mpr (NormalTelescope.pullBack
     (SortArgument.calls rules.toRules (small rules h)))⟩

theorem singleFive : EP Delay.P ↔ Five Delay.P () :=
  ⟨fun h => project starRules (necessary starRules h),
   fun h => SortArgument.singleSmall.mpr (small starRules h)⟩

theorem universal : (∀ (I : Type u) (Q : Spec I), EP Q) ↔ Test system none :=
  ⟨fun h => necessary rules (NormalTelescope.systemEP h),
   fun h => universalFive.mpr (project rules h)⟩

theorem single : EP Delay.P ↔ Test Delay.P () :=
  ⟨necessary starRules, fun h => singleFive.mpr (project starRules h)⟩

end FrontierResearch.SoleRedex.Fixed
