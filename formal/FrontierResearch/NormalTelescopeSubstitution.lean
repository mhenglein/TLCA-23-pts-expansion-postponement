import FrontierResearch.NormalTelescopeChange

namespace FrontierResearch.NormalTelescope
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j : Nat}
open NormalReturn (arr arrRen)

theorem systemEP (h : ∀ (I : Type u) (H : Spec I), EP H) : EP system :=
  HeadCall.universal.{0}.mpr (HeadCall.universal.{u}.mp h) _ system

theorem sufficient (h : Change system none 0) : ∀ (I : Type u) (H : Spec I), EP H :=
  HeadCall.universal.mpr (pullBack (changeCalls rules h))

theorem starSufficient (h : Change Delay.P () 0) : EP Delay.P :=
  HeadCall.single.mpr (changeCalls starRules h)

/-- A normal sorting is transported to some sorted reduct. -/
theorem universalSpecializes :
    (∀ (I : Type u) (H : Spec I), EP H) ↔ Specializes system none :=
  ⟨fun h => ordinaryInstance (systemEP h),
    fun h => sufficient (changeSeven rules (keepSeven h 0))⟩

theorem singleSpecializes : EP Delay.P ↔ Specializes Delay.P () :=
  ⟨ordinaryInstance, fun h => starSufficient (changeSeven starRules (keepSeven h 0))⟩

/-- Only the fixed seven-node subject with unchanged variables is required. -/
theorem universalSeven (lo : Nat) :
    (∀ (I : Type u) (H : Spec I), EP H) ↔ Seven system none lo :=
  ⟨fun h => keepSeven (ordinaryInstance (systemEP h)) lo,
    fun h => sufficient (anyLength rules (changeSeven rules h))⟩

theorem singleSeven (lo : Nat) : EP Delay.P ↔ Seven Delay.P () lo :=
  ⟨fun h => keepSeven (ordinaryInstance h) lo,
    fun h => starSufficient (anyLength starRules (changeSeven starRules h))⟩

/-- Asking for any R assignment on both sides removes the checker. -/
theorem universalFive (lo : Nat) :
    (∀ (I : Type u) (H : Spec I), EP H) ↔ Five system none lo :=
  ⟨fun h => keepFive (systemEP h) lo,
    fun h => sufficient (anyLength rules (changeFive rules h))⟩

theorem singleFive (lo : Nat) : EP Delay.P ↔ Five Delay.P () lo :=
  ⟨fun h => keepFive h lo,
    fun h => starSufficient (anyLength starRules (changeFive starRules h))⟩
end FrontierResearch.NormalTelescope
