import FrontierResearch.NormalLossSuffix

namespace FrontierResearch.NormalLoss
open Tm Regular
open NormalTelescope (Rules system)
open TwoActual (Seed top sample eligible Six Early)
open ClosedReturn (H identity Lost Long)
open PrincipalSupply (WN)
open Delay (advance)
open LambdaInput (Cofinal)
universe u
variable {S : Type u} {P : Spec S} {e s : S} {I g c a d m n : Tm S} {j k l lo : Nat}

theorem eleven (r : Rules P e) (lo j : Nat) :
    (¬ Six P e lo) ↔ Restricted P e lo (10+7*j) := by
  constructor
  · intro h
    obtain ⟨_, v, g⟩ := (fourTest r lo).mp h
    rw [show 10+7*j = 7+(7*j+3) by omega]
    exact restricted v g lo j
  · rintro ⟨_, v, _, _, _, n, d⟩
    exact impossible (v.again lo) _ n d lo

theorem ten (r : Rules P e) (lo j : Nat) : (¬ Six P e lo) ↔ Restricted P e lo (9+7*j) := by
  constructor
  · intro h
    obtain ⟨_, v, g⟩ := (threeTest r lo).mp h
    rw [show 9+7*j = 7+(7*j+2) by omega]
    exact restricted v g lo j
  · rintro ⟨_, v, _, _, _, n, d⟩
    exact impossible (v.again lo) _ n d lo

theorem exactRound (r : Rules P e) (lo j : Nat) :
    (¬ Six P e lo) ↔ Restricted P e lo (9+j) := by
  constructor
  · intro h
    obtain ⟨_, v, g⟩ := (prescribed r lo j).mp h
    rw [show 9+j = 7+(7*0+(2+j)) by omega]
    exact restricted v g lo 0
  · rintro ⟨_, v, _, _, _, n, d⟩
    exact impossible (v.again lo) _ n d lo

/-- The existence statements quantify over the *same* sample
    for the success bound, lack of normalization and permanent loss. -/
def Remaining (P : Spec S) (e : S) (lo n : Nat) :=
  ∃ m, Seed P e m ∧
    Long P e lo (TwoActual.domain e [H e] m) (TwoActual.run e [H e] m)
      (TwoActual.fn e lo [H e] m (Tm.single (identity e))) ∧
    eligible P e lo [H e] m (Tm.single (identity e)) ∧
    Early P e n (TwoActual.next e lo m) ∧
    ¬ WN (top e (TwoActual.next e lo m)) ∧
    ∃ k, n < k ∧ Lost P [] (advance k (top e (TwoActual.next e lo m)))

theorem remaining (r : Rules P e) (s : Six P e lo) (n : Nat) :
    (¬ ClosedReturn.One P e) ↔ Remaining P e lo n := by
  rw [TwoActual.late r lo n]
  constructor
  · rintro ⟨_, v, w, g, a, k, l, d⟩
    exact ⟨_, v, w, g, a, longNonNormal r s w d, _, l, d⟩
  · rintro ⟨_, v, w, g, a, _, d⟩
    exact ⟨_, v, w, g, a, d⟩

theorem split (r : Rules P e) (lo j n : Nat) :
    (¬ ClosedReturn.One P e) ↔
    Restricted P e lo (9+j) ∨ (Six P e lo ∧ Remaining P e lo n) := by
  constructor
  · intro h
    by_cases s : Six P e lo
    · exact .inr ⟨s, (remaining r s n).mp h⟩
    exact .inl ((exactRound r lo j).mp s)
  · rintro (⟨_, v, _, _, _, _, l⟩ | ⟨s, g⟩)
    · intro h
      have y := v.again lo
      have c : Cofinal P [] (top e (TwoActual.next e lo _)) := h y.norm y.typed
      exact TwoActual.noSort.mp l (c (Budget.later (Nat.zero_le _) _))
    · exact (remaining r s n).mpr g

theorem universal (lo j n : Nat) :
    (¬ ∀ (I : Type u) (Q : Spec I), EP Q) ↔
    Restricted system none lo (9+j) ∨ (Six system none lo ∧ Remaining system none lo n) :=
  (not_congr ClosedReturn.universalOne).trans (split NormalTelescope.rules lo j n)

theorem single (lo j n : Nat) :
    (¬ EP Delay.P) ↔ Restricted Delay.P () lo (9+j) ∨
      (Six Delay.P () lo ∧ Remaining Delay.P () lo n) :=
  (not_congr ClosedReturn.singleOne).trans (split NormalTelescope.starRules lo j n)

end FrontierResearch.NormalLoss
