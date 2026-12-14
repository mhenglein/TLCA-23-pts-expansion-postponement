import FrontierResearch.DependentReadLoss

namespace FrontierResearch.DependentRead
open Tm Regular
open FreshApplied (Fresh)
open SingleChange (SomeSort)
universe u
variable {S : Type u} {P : Spec S} {e t : S} {I : Tm S} {u v a b g h m n w x : Tm S}
  {i j k l lo : Nat}

open TwoActual (top next Late Seed Early)
open ClosedReturn (H identity Long)
open NormalTelescope (system)

def LateCuts (P : Spec S) (e : S) (lo n : Nat) :=
  ∃ m, Seed P e m ∧
    Long P e lo (TwoActual.domain e [H e] m) (TwoActual.run e [H e] m)
      (TwoActual.fn e lo [H e] m (Tm.single (identity e))) ∧
    TwoActual.eligible P e lo [H e] m (Tm.single (identity e)) ∧
    ∃ i j, n ≤ i ∧ i ≤ j ∧
      First P e (fun x => R P [] x (sort e)) (top e (next e lo m)) i ∧
      First P e (SomeSort P []) (top e (next e lo m)) j

theorem late (w : Fresh P e) (lo n : Nat) : Late P e lo n ↔ LateCuts P e lo n := by
  constructor
  · rintro ⟨m, v, t, u, g, _, _, h⟩
    obtain ⟨i, j, l, _, a, b⟩ := twoLosses w (g 0 (Nat.zero_le _)) h
    refine ⟨m, v, t, u, i, j, ?_, l, a, b⟩
    exact Nat.le_of_not_gt fun k => a.2.1 (g _ k)
  · rintro ⟨m, v, t, u, i, j, h, l, a, b⟩
    exact ⟨m, v, t, u, fun _ k => a.1 _ (Nat.le_trans k h), j+1, by omega, TwoActual.noSort.mpr b.2.1⟩

theorem universal (lo n : Nat) :
    (¬ ∀ (I : Type u) (Q : Spec I), EP Q) ↔ LateCuts system none lo n :=
  (TwoActual.universalLate lo n).trans (late FreshApplied.omega lo n)

theorem single (lo n : Nat) : (¬ EP Delay.P) ↔ LateCuts Delay.P () lo n :=
  (TwoActual.singleLate lo n).trans (late FreshApplied.star lo n)

end FrontierResearch.DependentRead
