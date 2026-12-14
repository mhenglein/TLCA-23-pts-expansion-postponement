import FrontierResearch.PenultimateOpen

namespace FrontierResearch.Penultimate
open Tm Regular
open NormalTelescope (Tel prod seven sevenNF Blocks)
open NormalReturn (arr)
open HeadCall (CanType)
open FreshApplied (Fresh)
open SingleChange (SomeSort)
open ActualIdentity (Crossing Cut old body hvar)
open ClosedReturn (Lost)
open InteriorSupply (Frontier stage residual before NoPrefix)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p q s t o : S}
  {A C X Y T U V E : Tm S} {u v a b d f g h w x z : Tm S} {σ : Nat → Tm S} {i j k l : Nat}

def Fixed (P : Spec S) (e : S) (Γ Z : List (Tm S)) (σ : Nat → Tm S) (Y A : Tm S) :=
  let U := Y :: A :: Z
  let E := seven e
  let X := pre Y A Z e
  let V := post Y A Z e
  let T := prod U E
  let C := body e U Γ σ E (hvar Γ)
  Tel P U ∧ Blocks P U Γ σ ∧ R P U E (sort e) ∧
    Red (old U E) X ∧ Crossing P e T C X V ∧ Cut V (arr T T) ∧
    Frontier P e Γ [Y] Z σ A X V ∧ Exact P e Γ σ Y A ∧
    ¬ CanType P Γ E

theorem fixed (w : Fresh P e) (z : Tel P (Y :: A :: Z))
    (x : R P (Y :: A :: Z) (seven e) (sort e)) (d : Blocks P (Y :: A :: Z) Γ σ)
    (g : 2 ≤ Γ.length) (k : ¬ CanType P Γ (seven e))
    (b : R P Γ (stage [Y,A] σ (seven e)) (sort e)) :
    Fixed P e Γ Z σ Y A := by
  have v := fixedCross w.base z x d g k b
  have l := atPre w.base z x
  have u : SomeSort P Γ (stage ([Y] ++ [A]) σ (seven e)) := ⟨_, _, .refl, b⟩
  have t : Lost P Γ (stage [Y] σ (seven e)) := lostFinal z d g k
  have q : NoPrefix P Γ [Y] σ (residual [Y] σ (seven e)) :=
    InteriorSupply.permanent (Δ := [Y]) (Ξ := A :: Z) w.base z d.supply x t
  have ex := exactAt b q
  obtain ⟨T, p, a⟩ := InteriorSupply.position [Y] A (seven e) Z σ id
  have o := InteriorSupply.obstruct ex.2.1
  rw [← a] at o
  obtain ⟨i, f⟩ := VisibleArgument.indices z d g p o
  have j := InteriorSupply.younger (Δ := [Y]) (Ξ := A :: Z) d.supply
  have s := d.supply.nf [Y].length (by simp)
  refine ⟨z, d, x, sideReach (Δ := [Y,A]) (Ξ := Z) w.base z x, v,
    lastStep z (sevenNF e), ?_, ex, k⟩
  refine ⟨rfl, rfl, InteriorSupply.same w z x l v, ⟨_, p, a, i, f⟩, u, t, q, ?_,
    fun h a => InteriorSupply.survives j s h a q,
    InteriorSupply.bareRetained (Δ := [Y]) (A := A) (Ξ := Z) w z x d.supply q⟩
  refine ⟨_, _, ex.2.1, ?_⟩
  change R P Γ (stage ([Y] ++ [A]) σ (seven e)) _ at b
  rw [before] at b
  exact b

end FrontierResearch.Penultimate
