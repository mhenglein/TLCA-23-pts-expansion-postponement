import FrontierResearch.PenultimateCross

namespace FrontierResearch.Penultimate
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Rules Tel prod seven sevenNF Blocks)
open HeadCall (CanType)
open ActualIdentity (Crossing Cut copy body hvar)
open ClosedReturn (Lost)
open InteriorSupply (stage side)
open SortArgument (five)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e t : S} {A Y : Tm S}
  {b d g h r x y z : Tm S} {σ : Nat → Tm S} {k : Nat}

def pre (Y A : Tm S) (Z : List (Tm S)) (e : S) :=
  side (Y :: A :: Z) (seven e) (stage [Y,A] var (seven e))
def post (Y A : Tm S) (Z : List (Tm S)) (e : S) :=
  side (Y :: A :: Z) (seven e) (stage [Y] var (seven e))

theorem atPre (r : Rules P e) (z : Tel P (Y :: A :: Z))
    (x : R P (Y :: A :: Z) (seven e) (sort e)) :
    Red (copy (Y :: A :: Z) (seven e)) (stage ([Y] ++ [A]) var (seven e)) :=
  reach (Δ := [Y,A]) (Ξ := Z) r z x

theorem atPost (z : Tel P (Y :: A :: Z)) :
    Cut (pre Y A Z e) (post Y A Z e) :=
  InteriorSupply.sideCut z (sevenNF e)
    (InteriorSupply.atSlot (Δ := [Y]) (A := A) (Ξ := Z) z (sevenNF e))

theorem fixedCross (r : Rules P e) (z : Tel P (Y :: A :: Z))
    (x : R P (Y :: A :: Z) (seven e) (sort e)) (d : Blocks P (Y :: A :: Z) Γ σ)
    (g : 2 ≤ Γ.length) (k : ¬ CanType P Γ (seven e))
    (b : R P Γ (stage [Y,A] σ (seven e)) (sort e)) :
    Crossing P e (prod (Y :: A :: Z) (seven e))
      (body e (Y :: A :: Z) Γ σ (seven e) (hvar Γ)) (pre Y A Z e) (post Y A Z e) := by
  have t : Lost P Γ ((seven e).sub σ) := by
    have eq : (seven e).sub σ = seven e := by
      simp only [seven, five, sh, sub, ren, lift, Tm.under, d.fixed g, d.fixed (show 0 < Γ.length by omega)]
    rw [eq]
    intro _ h _ y
    cases (sevenNF e).frozen h
    exact k ⟨_, y⟩
  exact cross r z d.supply x (sevenNF e) t
    (atSide (Δ := [Y,A]) (Ξ := Z) r z x (sevenNF e))
    (atSide (Δ := [Y]) (Ξ := A :: Z) r z x (sevenNF e)) (atPost z) (lastStep z (sevenNF e))
    ((keepSide (Δ := [Y,A]) (Ξ := Z) r z d.supply x (sevenNF e)).mpr ⟨_, _, .refl, b⟩)
    (loseSide (Δ := [Y]) (Ξ := A :: Z) r z d.supply x (sevenNF e) (lostFinal z d g k))

end FrontierResearch.Penultimate
