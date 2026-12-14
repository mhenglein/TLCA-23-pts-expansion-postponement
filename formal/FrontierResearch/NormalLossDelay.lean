import FrontierResearch.NormalLossCriterion

namespace FrontierResearch.NormalLoss
open Tm Regular
open NormalTelescope (Rules Tel closedRen closed anywhere)
open TwoActual (Seed top Six)
open ClosedReturn (H identity)
open Delay (advance)
open DependentDomain (fixed)
universe u
variable {S : Type u} {P : Spec S} {e t : S} {B T b a d m n : Tm S} {σ : Nat → Tm S}
  {i j k l lo : Nat}

def twice (e : S) (m : Tm S) :=
  m.inst (app (app (var 0) (H e)) (identity e))

theorem twiceSeed (v : Seed P e m) : Seed P e (twice e m) := by
  obtain ⟨n, a, y, b⟩ := ClosedReturn.fixed v.rules
  have w := Tel.nil.valid.extend y
  have x := ClosedReturn.applyId (w.vars (SingleChange.firstVar y []))
    (anywhere y w) (anywhere b w)
  refine ⟨v.rules, v.norm.inst
    (.app (.app .var n (by intro _ _ h; cases h)) a (by intro _ _ h; cases h))
    (by intro _ _ h; cases h), ?_⟩
  refine transport v.typed (σ := Tm.single (app (app (var 0) (H e)) (identity e)))
    ⟨w, ?_⟩
  intro i T l
  cases l with
  | zero => rw [closedRen y, closed y]; exact x
  | succ j => cases j

theorem replace (v : Seed P e m) :
    (twice e m).inst (identity e) =
      m.inst (app (app (identity e) (H e)) (identity e)) := by
  rw [twice, inst, inst, sub_sub]
  apply NormalTelescope.scope v.typed
  intro i h
  have t : i = 0 := by simpa using h
  subst i
  obtain ⟨_, _, y, b⟩ := ClosedReturn.fixed v.rules
  rw [Tm.single, sub, sub, closed y, closed b]
  rfl

theorem twiceDev (v : Seed P e m) :
    advance 3 (top e (twice e m)) = dev (top e m) := by
  obtain ⟨n, a, _, _⟩ := ClosedReturn.fixed v.rules
  have t : dev (app (app (identity e) (H e)) (identity e)) =
      app (ActualIdentity.ident (H e)) (identity e) := by
    change app (ActualIdentity.ident (dev (H e))) (dev (identity e)) = _
    rw [fixed n, fixed a]
  rw [advance, top, dev, fixed (twiceSeed v).norm, fixed a, replace v, advance,
    Functions.commutesAt _ (by intro _ _ eq; cases eq), t, fixed v.norm,
    advance, Functions.commutesAt _ (by intro _ _ eq; cases eq), fixed v.norm, advance,
    top, dev, fixed v.norm, fixed a]
  change m.inst (dev (identity e)) = _
  rw [fixed a]

theorem offset (v : Seed P e m) (k : Nat) :
    advance (k+3) (top e (twice e m)) = advance (k+1) (top e m) := by
  rw [Nat.add_comm k 3, Budget.compose, twiceDev v, advance]

theorem plusTwo (v : Seed P e m) (h : Edge P e k m) :
    Edge P e (k+2) (twice e m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i l
    by_cases j : i ≤ 2
    · exact startTwo (twiceSeed v) _ j
    rw [show i = i-3+3 by omega, offset v]
    exact h.1 _ (by omega)
  · rw [offset v k]
    exact h.2.1
  · rw [offset v k]
    exact h.2.2

theorem prescribed (r : Rules P e) (lo j : Nat) :
    (¬ Six P e lo) ↔ ∃ m, Seed P e m ∧ Edge P e (2+j) m := by
  constructor
  · intro h
    let B (k : Nat) := ∃ m, Seed P e m ∧ Edge P e k m
    suffices B (2+j) ∧ B (2+j+1) from this.1
    induction j with
    | zero => exact ⟨(threeTest r lo).mp h, (fourTest r lo).mp h⟩
    | succ j i =>
      obtain ⟨⟨m, v, w⟩, y⟩ := i
      exact ⟨y, _, twiceSeed v, plusTwo v w⟩
  · rintro ⟨_, v, _, n, d⟩
    exact impossible v _ n d lo

end FrontierResearch.NormalLoss
