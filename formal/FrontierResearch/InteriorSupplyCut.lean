import FrontierResearch.InteriorSupplyStage

namespace FrontierResearch.InteriorSupply
open Tm Regular
open NormalTelescope (Tel prod feed abs)
open ExtraArgument.Fixed (NF)
open ActualIdentity (Cut)
universe u
variable {S : Type u} {P : Spec S} {Δ Z Ξ : List (Tm S)} {A B E : Tm S}
  {v a b f g h m n w z : Tm S} {σ : Nat → Tm S} {i j : Nat}

theorem nfAt (z : Tel P (Δ ++ A :: Ξ)) (v : NF E) :
    NF A ∧ NF (abs Δ E) := by
  induction Δ generalizing E with
  | nil => cases z with | cons _ w _ => exact ⟨w, v⟩
  | cons _ _ i => cases z with | cons h w _ => exact i h (.lam w v)

theorem spineCut (Δ : List (Tm S)) (h : Cut f g) (v : ∀ i, NF (σ i)) :
    Cut (feed Δ σ f) (feed Δ σ g) := by
  induction Δ generalizing σ with
  | nil => exact h
  | cons _ _ i => exact .left (i (fun j => v (j+1))) (v 0)

theorem atSlot (z : Tel P (Δ ++ A :: Ξ)) (v : NF E) :
    Cut (stage (Δ ++ [A]) var E) (stage Δ var E) := by
  obtain ⟨a, b⟩ := nfAt z v
  rw [before, after]
  refine spineCut Δ (.root ?_ ?_) (fun _ => .var)
  · exact NormalTelescope.passiveAt a (fun _ => .var) (by intro _ _ _ _ h; cases h)
  · apply NormalTelescope.passiveAt b
    · rintro (_ | i) <;> exact .var
    · rintro (_ | i) _ _ _ h <;> cases h

theorem packCut (z : Tel P Z) (h : Cut m n) :
    Cut (prod Z m) (prod Z n) := by
  induction z generalizing m n with
  | nil => exact h
  | cons _ a _ i => exact i (.right a h)

theorem sideCut (z : Tel P Z) (v : NF E) (h : Cut m n) :
    Cut (side Z E m) (side Z E n) :=
  .right (z.normalProd v) ((packCut z h).ren _)

theorem splitList (Δ : List (Tm S)) :
    Δ = [] ∨ ∃ Ξ A, Δ = Ξ ++ [A] := by
  induction Δ with
  | nil => exact .inl rfl
  | cons A Δ h =>
    right
    rcases h with rfl | ⟨Ξ, B, rfl⟩
    · exact ⟨[], A, rfl⟩
    · exact ⟨A :: Ξ, B, rfl⟩

end FrontierResearch.InteriorSupply
