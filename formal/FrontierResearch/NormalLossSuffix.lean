import FrontierResearch.NormalLossShift

namespace FrontierResearch.NormalLoss
open Tm Regular
open NormalTelescope (Rules Tel Supply lifted prod)
open TwoActual (Six)
open ClosedReturn (Lost Long)
open PrincipalSupply (WN)
open Delay (advance)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e s t : S}
  {A B L X b c a d n z : Tm S} {σ : Nat → Tm S} {j k l lo : Nat}

open NormalTelescope (seven sevenNF)

def Divergent (Δ : List (Tm S)) (σ : Nat → Tm S) :=
  ∃ Ξ A Γ, Δ = Ξ ++ A :: Γ ∧ ¬ WN (A.sub (lifted Γ σ))

theorem suffixNormal (h : ¬ Divergent Δ σ) (b : WN (B.sub (lifted Δ σ))) :
    WN ((prod Δ B).sub σ) := by
  induction Δ generalizing B with
  | nil => exact b
  | cons A Δ j =>
    have u : WN (A.sub (lifted Δ σ)) :=
      Classical.byContradiction fun d => h ⟨[], _, _, rfl, d⟩
    have v : ¬ Divergent Δ σ := by
      rintro ⟨Ξ, X, Γ, rfl, d⟩
      exact h ⟨A :: Ξ, X, Γ, rfl, d⟩
    rw [prod]
    apply j v
    obtain ⟨_, k, n⟩ := u
    obtain ⟨_, l, w⟩ := b
    rw [sub]
    exact ⟨_, .pi k l, .pi n w⟩

theorem suffix (r : Rules P e) (s : Six P e lo) (z : Tel P Z)
    (v : Supply P Z [] σ) (l : 2 ≤ Δ.length)
    (t : R P Z (prod Δ (seven e)) (sort e))
    (j : Lost P [] (advance k (ClosedReturn.test e (prod Z (sort e))
      (lam (prod Z (sort e)) (ClosedReturn.run Z σ))
      (NormalTelescope.abs Z (prod Δ (seven e)))))) : Divergent Δ σ := by
  apply Classical.byContradiction
  intro h
  have n : (seven e).sub (lifted Δ σ) = seven e := by
    match Δ with
    | [] | [_] => simp at l
    | _ :: _ :: _ => rfl
  have u := suffixNormal h (B := seven e) (by rw [n]; exact ⟨_, .refl, sevenNF e⟩)
  have c := PrincipalSupply.closedCofinal r ((TwoActual.sixth r lo).mpr s)
    (transport (Subject.sound t) (v.ordinary z)) u
  have y := (c.back (ClosedReturn.runRed r z t σ)).back
    (ClosedReturn.reveal e (prod Z (sort e)) _ _)
  exact TwoActual.noSort.mp j (y (Budget.later (Nat.zero_le k) _))

theorem longNonNormal (r : Rules P e) (s : Six P e lo) (w : Long P e lo L b a)
    (h : Lost P [] (advance k (ClosedReturn.test e L (lam L b) a))) :
    ¬ WN (ClosedReturn.test e L (lam L b) a) := by
  intro n
  obtain ⟨_, _, _, x, u, j⟩ := PrincipalSupply.restricted r w k h n
  exact j .refl e (s x u)

end FrontierResearch.NormalLoss
