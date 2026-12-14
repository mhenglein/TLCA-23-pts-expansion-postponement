import FrontierResearch.TwoActualWrite

namespace FrontierResearch.TwoActual
open Tm Regular
open NormalTelescope (prod feed)
open SingleChange (SomeSort)
open Delay (advance)
universe u
variable {S : Type u} {P : Spec S} {Z : List (Tm S)} {e p t : S} {E g n : Tm S}
  {σ : Nat → Tm S} {k l lo : Nat}

open DependentDomain (fixed)

/-- All rounds after six have the same two independent tests. -/
theorem Input.shift (v : Input P e Z E σ) (lo k : Nat) :
    advance (6+k) (sample e lo Z E σ) =
      box e lo (prod Z E) (advance k (stage e Z E σ)) (advance k (call Z E σ)) := by
  induction k with
  | zero => exact v.six lo
  | succ k h =>
    rw [← Nat.add_assoc, Budget.compose, h, Budget.compose k 1, Budget.compose k 1]
    exact boxDev v.rules (v.tel.normalProd v.normal) _ _ _

theorem Input.round (v : Input P e Z E σ) (lo k : Nat) :
    R P [] (advance (6+k) (sample e lo Z E σ)) (sort e) ↔
    (∃ p, R P [] (advance k (stage e Z E σ)) (sort p)) ∧ SomeSort P [] (E.sub σ) := by
  rw [v.shift]
  exact v.exact (Budget.later (Nat.zero_le k) _) (Budget.later (Nat.zero_le k) _)

theorem Input.later (v : Input P e Z E σ) (lo k : Nat) :
    SomeSort P [] (advance (6+k) (sample e lo Z E σ)) ↔
    SomeSort P [] (advance k (stage e Z E σ)) ∧ SomeSort P [] (E.sub σ) := by
  rw [v.shift]
  exact v.further (Budget.later (Nat.zero_le k) _) (Budget.later (Nat.zero_le k) _)

def core (Z : List (Tm S)) (E : Tm S) (σ : Nat → Tm S) :=
  feed Z σ (NormalTelescope.abs Z E)

theorem Input.seven (v : Input P e Z E σ) :
    dev (stage e Z E σ) = core Z E σ := by
  rw [stage, feedDev v.args (by intro _ _ eq; cases eq)]
  change feed Z σ (dev (NormalTelescope.abs Z E)) = _
  rw [fixed (v.tel.normalAbs v.normal)]
  rfl

theorem Input.coreTyped (v : Input P e Z E σ) :
    R P [] (core Z E σ) (sort e) ∧ R P [] (dev (core Z E σ)) (sort e) := by
  obtain ⟨g, n⟩ := ClosedReturn.runTyped v.rules v.tel v.args
  have t : ClosedReturn.Data P e (prod Z (sort e)) (ClosedReturn.run Z σ)
      (NormalTelescope.abs Z E) := ⟨v.base, g, v.fn, n, v.tel.normalAbs v.normal⟩
  have h := t.twice
  rw [ClosedReturn.runInst] at h
  exact h

theorem Input.three (v : Input P e Z E σ) (lo k : Nat) (l : k ≤ 2) :
    R P [] (advance (6+k) (sample e lo Z E σ)) (sort e) ↔ SomeSort P [] (E.sub σ) := by
  rw [v.round]
  apply and_iff_right
  have t : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases t with rfl|rfl|rfl
  · exact ⟨_, v.initial⟩
  · rw [advance, v.seven]; exact ⟨_, v.coreTyped.1⟩
  · rw [advance, v.seven]; exact ⟨_, v.coreTyped.2⟩

end FrontierResearch.TwoActual
