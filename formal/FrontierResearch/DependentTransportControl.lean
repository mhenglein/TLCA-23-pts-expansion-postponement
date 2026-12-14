import FrontierResearch.DependentTransportFixed

namespace FrontierResearch.DependentTransport
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalTelescope (Tel Supply Blocks Rules tail)
open SupplyReturn (layer layerDev layerPlug layerMono Reaches Allowed)

open SupplyReturn.Control (declarations images givePoly poly result)
open NormalTelescope (dummy)
open SortArgument (five)
open HeadCall (CanType)

/-- The C090 example made every old test fire. Both uses of F here
    take passive arguments, even though F itself fails Allowed. -/
theorem control :
    SupplyReturn.Residual Delay.P declarations [result] images ∧
    Clear Delay.P [result] declarations images ∧
    (¬ First Delay.P [result] declarations images) ∧
    CanType Delay.P [result] (five ()) := by
  obtain ⟨z, d, r, x, _⟩ := SupplyReturn.Control.remains
  have g : Clear Delay.P [result] declarations images := by
    refine .cons (.cons .nil (Gentle.clear ?_)) (Gentle.clear ?_)
    · exact ⟨trivial, trivial, trivial⟩
    · refine ⟨trivial, ⟨trivial, trivial, ?_⟩, ⟨trivial, trivial, trivial⟩, ?_⟩
      · intro v l _
        cases l.fromSort
        exact .stop (by intro _ _ e; cases e)
      · intro v l _
        obtain ⟨_, _, rfl, _, _⟩ := l.pi_inv
        exact .stop (by intro _ _ e; cases e)
  exact ⟨r, g, fun h => h.notClear g, fiveComplete z d (complete z d.supply g) x⟩


end FrontierResearch.DependentTransport
