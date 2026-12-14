import FrontierResearch.ResidualCallLoss

namespace FrontierResearch.ResidualCall
open Tm Regular
open FreshApplied (Fresh)
open SingleChange (SomeSort)
open DependentRead (Allows)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p t : S} {I M : Tm S}
  {u v a b c f g h m n r w x z : Tm S} {i j k l lo : Nat}

open TwoActual (top next Late Seed Early)
open ClosedReturn (H identity Long)
open NormalTelescope (system)

def LateFailures (P : Spec S) (e : S) (lo n : Nat) :=
  ∃ m, Seed P e m ∧
    Long P e lo (TwoActual.domain e [H e] m) (TwoActual.run e [H e] m)
      (TwoActual.fn e lo [H e] m (Tm.single (identity e))) ∧
    TwoActual.eligible P e lo [H e] m (Tm.single (identity e)) ∧
    ∃ i j, n ≤ i ∧ i ≤ j ∧
      First P [] (fun x => R P [] x (sort e)) (top e (next e lo m)) i ∧
      First P [] (SomeSort P []) (top e (next e lo m)) j

theorem late (P : Spec S) (e : S) (lo n : Nat) : Late P e lo n ↔ LateFailures P e lo n := by
  constructor
  · rintro ⟨m, v, t, u, g, _, _, h⟩
    obtain ⟨i, j, l, _, a, b⟩ := twoLosses (g 0 (Nat.zero_le _)) h
    refine ⟨m, v, t, u, i, j, ?_, l, a, b⟩
    exact Nat.le_of_not_gt fun k => a.2.1 (g _ k)
  · rintro ⟨m, v, t, u, i, j, h, l, a, b⟩
    exact ⟨m, v, t, u, fun _ k => a.1 _ (Nat.le_trans k h), j+1, by omega, TwoActual.noSort.mpr b.2.1⟩

theorem universal (lo n : Nat) :
    (¬ ∀ (I : Type u) (Q : Spec I), EP Q) ↔ LateFailures system none lo n :=
  (TwoActual.universalLate lo n).trans (late system none lo n)

theorem single (lo n : Nat) : (¬ EP Delay.P) ↔ LateFailures Delay.P () lo n :=
  (TwoActual.singleLate lo n).trans (late Delay.P () lo n)

theorem previous (w : Fresh P e) {Q : Tm S → Prop} (x : First P Γ Q M i) :
    DependentRead.First P e Q M i := by
  obtain ⟨a, b, H, _, _, _, t, g, r, u, l, j, _, _, f, _⟩ := x
  have z : ¬ Allows P e (dev H.ann) := f.forbidden w
  have k : ¬ Allows P e H.ann := fun p => z (p.red (Par.id _).triangle.red)
  exact ⟨a, b, _, _, _, _, t.event, g, r.event, u, l, j, z, k,
    fun _ c v m => k (DependentRead.familyAllows w c v m)⟩

end FrontierResearch.ResidualCall
