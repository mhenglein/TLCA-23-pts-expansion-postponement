import FrontierResearch.PenultimateCall

namespace FrontierResearch.Penultimate
open Tm Regular
open NormalTelescope (Rules Tel prod feed abs seven skip dummy)
open NormalReturn (arr)
open ExtraArgument.Fixed (NF)
open ActualIdentity (Cut copy old)
open InteriorSupply (stage before side)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e : S} {A Y U W E : Tm S}
  {u v c f g r w x z : Tm S} {σ τ : Nat → Tm S} {i : Nat}

theorem enteredAt (r : Rules P e) (u : R P Γ (U.sub τ) (sort e))
    (w : R P Γ W (sort e)) (c : Conv W (dummy e (U.sub τ))) :
    R P (endWith Γ W (U.sub τ) e)
      (stage ([binder e U] ++ [dummy e U]) (lift (lift τ)) (seven e)) (sort e) := by
  rw [before, annEq, innerEq]
  exact entered r u w c

theorem feedMore (Δ Ξ : List (Tm S)) (σ : Nat → Tm S) (f : Tm S) :
    feed (Δ ++ Ξ) σ f = feed Δ σ (feed Ξ (skip Δ σ) f) := by
  induction Δ generalizing σ with
  | nil => rfl
  | cons _ _ ih => rw [List.cons_append, feed, ih]; rfl

theorem absMore (Δ Ξ : List (Tm S)) (E : Tm S) :
    abs (Δ ++ Ξ) E = abs Ξ (abs Δ E) := by
  induction Δ generalizing E with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem reach (r : Rules P e) (z : Tel P (Δ ++ Ξ))
    (x : R P (Δ ++ Ξ) E (sort e)) :
    Red (copy (Δ ++ Ξ) E) (stage Δ var E) := by
  rw [← InteriorSupply.start r z x, stage, stage, feedMore, absMore]
  apply NormalTelescope.feedRed
  have g : skip (Δ ++ Ξ) (var : Nat → Tm S) = skip Ξ (skip Δ var) := by
    funext i
    simp only [skip, List.length_append]
    congr 1
    omega
  rw [g]
  exact NormalTelescope.beta _ _ _

theorem sideReach (r : Rules P e) (z : Tel P (Δ ++ Ξ))
    (x : R P (Δ ++ Ξ) E (sort e)) :
    Red (old (Δ ++ Ξ) E) (side (Δ ++ Ξ) E (stage Δ var E)) :=
  .pi .refl ((SingleChange.packRed _ (reach r z x)).ren _)

theorem lastStep (z : Tel P (Y :: Z)) (v : NF E) :
    Cut (side (Y :: Z) E (stage [Y] var E)) (arr (prod (Y :: Z) E) (prod (Y :: Z) E)) := by
  have u := InteriorSupply.atSlot (Δ := []) (A := Y) (Ξ := Z) z v
  rw [InteriorSupply.done] at u
  exact InteriorSupply.sideCut z v u

end FrontierResearch.Penultimate
