import FrontierResearch.TwoActualGap

namespace FrontierResearch.TwoActual
open Tm Regular
open NormalTelescope (Rules system)
open ClosedReturn (Lost)
open SingleChange (SomeSort)
open Delay (advance)
universe u
variable {S : Type u} {P : Spec S} {Z : List (Tm S)} {e t : S} {I E g a d n z w : Tm S}
  {σ : Nat → Tm S} {k l lo : Nat}

/-- Only two outer arguments. The telescope inside the two
    declarations and the local suffix have no prescribed bound. -/
def Six (P : Spec S) (e : S) (lo : Nat) :=
  ∀ {Z E σ}, Input P e Z E σ → eligible P e lo Z E σ →
    R P [] (advance 6 (sample e lo Z E σ)) (sort e)

def All (P : Spec S) (e : S) (lo : Nat) :=
  ∀ {Z E σ}, Input P e Z E σ → eligible P e lo Z E σ →
    ∀ k, 6 ≤ k → SomeSort P [] (advance k (sample e lo Z E σ))

def Failure (P : Spec S) (e : S) (lo : Nat) :=
  ∃ Z E σ, Input P e Z E σ ∧ eligible P e lo Z E σ ∧
    (Lost P [] (advance 6 (sample e lo Z E σ)) ∨
      ((∀ k, k ≤ 8 → R P [] (advance k (sample e lo Z E σ)) (sort e)) ∧
        ∃ k, 9 ≤ k ∧ Lost P [] (advance k (sample e lo Z E σ))))

theorem sixth (r : Rules P e) (lo : Nat) :
    NormalTelescope.ClosedSpecializes P e ↔ Six P e lo := by
  constructor
  · intro h Z E σ v _
    exact (v.atSix lo).mpr (h v.tel v.typed v.normal v.args)
  · intro h Z E σ z x n a
    have v : Input P e Z E σ := ⟨r, z, x, n, a⟩
    apply Classical.byContradiction
    intro k
    have g := v.narrow (fun d => k (d .refl)) lo
    exact k ((v.atSix lo).mp (h v g))

theorem fails (r : Rules P e) (lo : Nat) :
    (¬ ClosedReturn.Closed P e) ↔ Failure P e lo := by
  refine ⟨fun h => Classical.byContradiction fun k => h ?_, ?_⟩
  · intro Z E σ z x n a
    have v : Input P e Z E σ := ⟨r, z, x, n, a⟩
    exact Classical.byContradiction fun d => k ⟨_, _, _, v, v.narrow d lo, (v.split lo).mp d⟩
  · rintro ⟨_, _, _, v, _, w⟩ h
    exact (v.split lo).mpr w (h v.tel v.typed v.normal v.args)

theorem all (r : Rules P e) (lo : Nat) : ClosedReturn.Closed P e ↔ All P e lo := by
  constructor
  · intro h Z E σ v _ k _
    have y := v.push (h v.tel v.typed v.normal v.args) lo
    exact y (Budget.later (Nat.zero_le k) _)
  · intro h
    apply Classical.byContradiction
    intro n
    obtain ⟨_, _, _, v, g, t⟩ := (fails r lo).mp n
    rcases t with d | ⟨_, k, l, d⟩
    · exact (noSort.mp d) (h v g 6 (Nat.le_refl _))
    exact (noSort.mp d) (h v g k (by omega))

theorem universal (lo : Nat) :
    (∀ (I : Type u) (Q : Spec I), EP Q) ↔ All system none lo :=
  ClosedReturn.universal.trans (all NormalTelescope.rules lo)

theorem single (lo : Nat) :
    EP Delay.P ↔ All Delay.P () lo :=
  ClosedReturn.single.trans (all NormalTelescope.starRules lo)

theorem universalFailure (lo : Nat) :
    (¬ ∀ (I : Type u) (Q : Spec I), EP Q) ↔ Failure system none lo :=
  (not_congr ClosedReturn.universal).trans (fails NormalTelescope.rules lo)

theorem singleFailure (lo : Nat) :
    (¬ EP Delay.P) ↔ Failure Delay.P () lo :=
  (not_congr ClosedReturn.single).trans (fails NormalTelescope.starRules lo)

end FrontierResearch.TwoActual
