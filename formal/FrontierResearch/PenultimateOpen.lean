import FrontierResearch.PenultimateFixed

namespace FrontierResearch.Penultimate
open Tm Regular
open NormalTelescope (tail seven skip)
open HeadCall (Recover)
open ActualIdentity (body)
open InteriorSupply (stage ann inner residual before Survives NoPrefix)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e t : S} {A L Y W E : Tm S}
  {u v a b c g h n x y : Tm S} {σ : Nat → Tm S} {j k : Nat}

/-- The reverse substitution test even applies to unsorted assignments.
    In that case the extended context may be invalid. -/
theorem absent (x : R P Γ a W) (h : ¬ Recover P Γ (b.inst a)) :
    ¬ Recover P (W :: Γ) b := by
  rintro ⟨_, k, _, y⟩
  exact h ⟨_, k.sub (single a), _, instantiate y x⟩

theorem allAssignments (h : NoPrefix P Γ Δ σ (residual Δ σ E))
    (v : R P Γ (σ Δ.length) W) (g : Red (inner Δ σ E) c) :
    ¬ Recover P (W :: Γ) c := by
  apply absent v
  rintro ⟨_, t, y⟩
  have j := g.sub (single (σ Δ.length))
  rw [← inst, InteriorSupply.contractum] at j
  exact h.bare ⟨_, j.trans t, y⟩

/-- Every annotation and body in the previous stage that retain
    a typing must still support a failure. Here neither is changed. -/
def Exact (P : Spec S) (e : S) (Γ : List (Tm S)) (σ : Nat → Tm S) (Y A : Tm S) :=
  let L := ann [Y] σ A
  let c := inner [Y] σ (seven e)
  R P Γ (stage [Y,A] σ (seven e)) (sort e) ∧
  Survives P Γ [Y] σ (seven e) A L c ∧
  (∀ {W c'}, R P Γ (σ 1) W → Red c c' → ¬ Recover P (W :: Γ) c')

theorem exactAt (b : R P Γ (stage [Y,A] σ (seven e)) (sort e))
    (h : NoPrefix P Γ [Y] σ (residual [Y] σ (seven e))) :
    Exact P e Γ σ Y A := by
  have a := b
  change R P Γ (stage ([Y] ++ [A]) σ (seven e)) _ at a
  rw [before] at a
  obtain ⟨_, _, u, _⟩ := Pair.appInv a
  have n : NoPrefix P Γ [Y] σ ((inner [Y] σ (seven e)).inst (σ [Y].length)) := by
    rw [InteriorSupply.contractum]
    exact h
  exact ⟨b, ⟨.refl, .refl, ⟨_, a⟩, InteriorSupply.miss
    (σ := tail (skip [Y] σ)) .refl ⟨_, u⟩ n.bare, n⟩, fun v g => allAssignments h v g⟩

end FrontierResearch.Penultimate
