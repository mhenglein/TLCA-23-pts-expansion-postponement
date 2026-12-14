import FrontierResearch.DependentTransportControl
import FrontierResearch.DependentTransportTrace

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

open HeadCall (CanType)
open SortArgument (five)
open NormalTelescope (seven sevenFixed sevenNF system fiveFixed)
open SupplyReturn (Residual HardFive HardSeven HardSorted)

/-- Add to C090 the first declaration with no sorted normal
    representative and a failed call inside that declaration. -/
def Five (P : Spec S) (e : S) (lo : Nat) :=
  ∀ {Z Γ σ W}, Tel P Z → Blocks P Z (W :: Γ) σ → lo < (W :: Γ).length →
    Residual P Z (W :: Γ) σ → First P (W :: Γ) Z σ →
    CanType P Z (five e) → CanType P (W :: Γ) (five e)

def Seven (P : Spec S) (e : S) (lo : Nat) :=
  ∀ {Z Γ σ W V}, Tel P Z → Blocks P Z (V :: W :: Γ) σ → lo < (V :: W :: Γ).length →
    Residual P Z (V :: W :: Γ) σ → First P (V :: W :: Γ) Z σ →
    R P Z (seven e) (sort e) → CanType P (V :: W :: Γ) (seven e)

def Sorted (P : Spec S) (e : S) (lo : Nat) :=
  ∀ {Z Γ σ E}, Tel P Z → Blocks P Z Γ σ → lo < Γ.length →
    Residual P Z Γ σ → First P Γ Z σ → R P Z E (sort e) → NF E →
    ∃ U s, Red (E.sub σ) U ∧ R P Γ U (sort s)

theorem fiveTest {lo : Nat} : HardFive P e lo ↔ Five P e lo := by
  constructor
  · intro h; exact fun z d l r _ => h z d l r
  intro h Z Γ σ W z d l r x
  by_cases q : Complete P Z (W :: Γ) σ
  · exact fiveComplete z d q x
  · exact h z d l r (first z d.supply q) x

theorem sevenTest {lo : Nat} : HardSeven P e lo ↔ Seven P e lo := by
  constructor
  · intro h; exact fun z d l r _ => h z d l r
  intro h Z Γ σ W V z d l r x
  by_cases q : Complete P Z (V :: W :: Γ) σ
  · exact ⟨_, sevenComplete z d q x⟩
  · exact h z d l r (first z d.supply q) x

theorem restrictSorted {lo : Nat} (h : HardSorted P e lo) : Sorted P e lo :=
  fun z d l r _ => h z d l r

theorem useSorted {lo : Nat} (h : Sorted P e lo) : Seven P e lo := by
  intro Z Γ σ W V z d l r g x
  obtain ⟨_, _, w, u⟩ := h z d l r g x (sevenNF _)
  rw [sevenFixed d] at w
  cases (sevenNF e).frozen w
  exact ⟨_, u⟩

theorem universalFive (lo : Nat) :
    (∀ (I : Type u) (H : Spec I), EP H) ↔ Five system none lo :=
  (SupplyReturn.universalFive lo).trans fiveTest

theorem singleFive (lo : Nat) : EP Delay.P ↔ Five Delay.P () lo :=
  (SupplyReturn.singleFive lo).trans fiveTest

theorem universalSeven (lo : Nat) :
    (∀ (I : Type u) (H : Spec I), EP H) ↔ Seven system none lo :=
  (SupplyReturn.universalSeven lo).trans sevenTest

theorem singleSeven (lo : Nat) : EP Delay.P ↔ Seven Delay.P () lo :=
  (SupplyReturn.singleSeven lo).trans sevenTest

theorem universalSorted (lo : Nat) :
    (∀ (I : Type u) (H : Spec I), EP H) ↔ Sorted system none lo :=
  ⟨fun h => restrictSorted ((SupplyReturn.universalSorted lo).mp h),
    fun h => (universalSeven lo).mpr (useSorted h)⟩

theorem singleSorted (lo : Nat) : EP Delay.P ↔ Sorted Delay.P () lo :=
  ⟨fun h => restrictSorted ((SupplyReturn.singleSorted lo).mp h),
    fun h => (singleSeven lo).mpr (useSorted h)⟩

/-- A path may concern another term in an extended context. -/
def Paths (P : Spec S) (e : S) (lo : Nat) :=
  ∀ {Z Γ σ W}, Tel P Z → Blocks P Z (W :: Γ) σ → lo < (W :: Γ).length →
    Residual P Z (W :: Γ) σ → First P (W :: Γ) Z σ →
    CanType P Z (five e) → ¬ Obstacle P Z (W :: Γ) σ

theorem paths {lo : Nat} (h : EP P) : Paths P e lo :=
  fun _ _ _ _ _ _ k => Blocked.refutes k h

theorem usePaths {lo : Nat} (h : Paths P e lo) : Five P e lo := by
  intro Z Γ σ W z d l r g x
  obtain ⟨_, y⟩ := x
  have n : NF (five e) := .lam .sort (.app .var .sort (by intro _ _ j; cases j))
  obtain ⟨_, t, _⟩ := transport z d.supply y n (h z d l r g ⟨_, y⟩)
  rw [fiveFixed d, n.frozen (Par.id _).triangle.red] at t
  exact ⟨_, t⟩

theorem universalPaths (lo : Nat) :
    (∀ (I : Type u) (H : Spec I), EP H) ↔ Paths system none lo :=
  ⟨fun h => paths (NormalTelescope.systemEP h), fun h => (universalFive lo).mpr (usePaths h)⟩

theorem singlePaths (lo : Nat) : EP Delay.P ↔ Paths Delay.P () lo :=
  ⟨paths, fun h => (singleFive lo).mpr (usePaths h)⟩

end FrontierResearch.DependentTransport
