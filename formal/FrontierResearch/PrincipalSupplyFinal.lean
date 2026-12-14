import FrontierResearch.PrincipalSupplySpine

namespace FrontierResearch.PrincipalSupply
open Tm Regular
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules Tel ClosedSpecializes closeAbs closeProd)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e q s t : S}
  {A L T V W E f g b a d n z : Tm S} {σ : Nat → Tm S} {j k l lo : Nat}

open NormalTelescope (Blocks seven)
open TwoActual (Six)
open HeadCall (CanType)
open ClosedReturn (Lost)
open Delay (advance)

theorem sevenFixed (r : Rules P e) (test : ClosedSpecializes P e)
    (z : Tel P Z) (d : Blocks P Z (V :: W :: Γ) σ)
    (n : Weak (V :: W :: Γ)) (x : R P Z (seven e) (sort e)) :
    R P (V :: W :: Γ) (seven e) (sort e) := by
  have h := transport (Subject.sound x) (d.supply.ordinary z)
  rw [NormalTelescope.sevenFixed d] at h
  exact (weak r test d.supply.valid n (NormalTelescope.sevenNF e) h).sort

theorem fiveFixed (r : Rules P e) (test : ClosedSpecializes P e)
    (z : Tel P Z) (d : Blocks P Z (W :: Γ) σ)
    (n : Weak (W :: Γ)) (x : CanType P Z (SortArgument.five e)) :
    CanType P (W :: Γ) (SortArgument.five e) := by
  obtain ⟨_, y⟩ := x
  have h := transport (Subject.sound y) (d.supply.ordinary z)
  rw [NormalTelescope.fiveFixed d] at h
  have v : NF (SortArgument.five e) := .lam .sort (.app .var .sort (by intro _ _ q; cases q))
  obtain ⟨_, t, _⟩ := (weak r test d.supply.valid n v h).matched
  exact ⟨_, t⟩

theorem closedCofinal (r : Rules P e) (test : ClosedSpecializes P e)
    (d : D P [] T (sort s)) (w : WN T) : LambdaInput.Cofinal P [] T := by
  intro V k
  obtain ⟨_, j, _, x⟩ := persistent r test Tel.nil.valid (by intro _ _ l; cases l) w d k
  exact ⟨_, _, j, x⟩

/-- A single missed sorted reduct on a weakly normalizing input
    gives failure at six, possibly for a different C100 pair. -/
theorem moveToSix (r : Rules P e) (d : D P [] T (sort s))
    (w : WN T) (l : Red T V) (h : Lost P [] V) (lo : Nat) :
    ∃ Z E σ, TwoActual.Input P e Z E σ ∧ TwoActual.eligible P e lo Z E σ ∧
      Lost P [] (advance 6 (TwoActual.sample e lo Z E σ)) := by
  apply Classical.byContradiction
  intro no
  have test : ClosedSpecializes P e := by
    intro Z E σ z x n a
    have u : TwoActual.Input P e Z E σ := ⟨r, z, x, n, a⟩
    apply Classical.byContradiction
    intro k
    exact no ⟨_, _, _, u, u.narrow (fun b => k (b .refl)) lo,
      (u.sixLoss lo).mpr (TwoActual.noSort.mpr k)⟩
  exact TwoActual.noSort.mp h (closedCofinal r test d w l)

theorem restricted (r : Rules P e) (w : ClosedReturn.Long P e lo L b a)
    (j : Nat) (h : Lost P [] (advance j (ClosedReturn.test e L (lam L b) a)))
    (v : WN (ClosedReturn.test e L (lam L b) a)) :
    ∃ Z E σ, TwoActual.Input P e Z E σ ∧ TwoActual.eligible P e lo Z E σ ∧
      Lost P [] (advance 6 (TwoActual.sample e lo Z E σ)) := by
  have g : ClosedReturn.Data P e L b a := by
    obtain ⟨_, _, _, _, z, t, x, n, rfl, rfl, rfl⟩ := w.shape
    obtain ⟨f, u⟩ := ClosedReturn.runTyped r z t
    exact ⟨closeProd r z (z.valid.sorts r.ax), f, closeAbs r z x (z.valid.sorts r.ax),
      u, z.normalAbs n⟩
  have d := ClosedReturn.firstFive r g 0 (Nat.zero_le _)
  exact moveToSix r (Subject.sound d) v (Budget.later (Nat.zero_le j) _) h lo

end FrontierResearch.PrincipalSupply
