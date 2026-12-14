import FrontierResearch.SupplyReturnReduction

namespace FrontierResearch.SupplyReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalReturn (one)
open NormalTelescope (Tel Supply Blocks)

open NormalTelescope (system Specializes sevenNF sevenFixed)

/-- A sorted-reduct test with unbounded locals. No additional
    condition on the body beyond normality and the source sort. -/
def HardSorted (P : Spec S) (e : S) (lo : Nat) :=
  ∀ {Z Γ σ E}, Tel P Z → Blocks P Z Γ σ → lo < Γ.length →
    Residual P Z Γ σ → R P Z E (sort e) → NF E →
    ∃ U s, Red (E.sub σ) U ∧ R P Γ U (sort s)

theorem restrictSorted {lo : Nat} (h : Specializes P e) : HardSorted P e lo :=
  fun z d _ _ y n => h z y n d.supply

theorem useSorted {lo : Nat} (h : HardSorted P e lo) : HardSeven P e lo := by
  intro Z Γ σ W V z d l t x
  obtain ⟨_, _, g, a⟩ := h z d l t x (sevenNF _)
  rw [sevenFixed d] at g
  cases (sevenNF e).frozen g
  exact ⟨_, a⟩

theorem universalSorted (lo : Nat) :
    (∀ (I : Type u) (H : Spec I), EP H) ↔ HardSorted system none lo :=
  ⟨fun h => restrictSorted (NormalTelescope.universalSpecializes.mp h),
    fun h => (universalSeven lo).mpr (useSorted h)⟩

theorem singleSorted (lo : Nat) : EP Delay.P ↔ HardSorted Delay.P () lo :=
  ⟨fun h => restrictSorted (NormalTelescope.singleSpecializes.mp h),
    fun h => (singleSeven lo).mpr (useSorted h)⟩

/-- The one-round test also suffices at the local representation
    step, without requiring sortedness of the raw substituted declaration. -/
theorem instanceAfter (z : Tel P Z) (d : Supply P Z Γ σ)
    (x : R P Z E (sort s)) (n : NF E) :
    Late P Z Γ σ ∨ R P Γ (dev (E.sub σ)) (sort s) := by
  by_cases h : Aligned P Z Γ σ
  · exact .inr (sortedAfterOne z d h x n)
  · exact .inl (late z d h)

end FrontierResearch.SupplyReturn
