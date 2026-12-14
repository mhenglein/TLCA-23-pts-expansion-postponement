import FrontierResearch.SupplyReturnCriterion

namespace FrontierResearch.SupplyReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}

open HeadCall (CanType)
open SortArgument (five)
open NormalTelescope (fiveFixed seven sevenFixed Seven Five system)

/-- The target, its lower bound and the full supply function all
    stay fixed. Only the length of the normal source decreases. -/
theorem fiveTest : Five P e lo ↔ HardFive P e lo := by
  constructor
  · intro h Z Γ σ W z d l _; exact h z d l
  intro h Z Γ σ W z d l x
  suffices ∀ q, Z.length ≤ q → CanType P (W :: Γ) (five e) from this _ (Nat.le_refl _)
  intro q
  induction q generalizing Z with
  | zero =>
    intro b
    obtain ⟨_, y⟩ := x
    have t := NormalTelescope.closedShort z (Nat.le.step b) d.supply y
    rw [fiveFixed d] at t
    exact ⟨_, t⟩
  | succ q j =>
    intro b
    obtain ⟨T, y⟩ := x
    by_cases v : Covered P Z (W :: Γ) σ
    · have n : NF (five e) := .lam .sort (.app .var .sort (by intro _ _ h; cases h))
      obtain ⟨_, a, _⟩ := mixedAfterOne z d.supply v y n
      rw [fiveFixed d, n.frozen (Par.id _).triangle.red] at a
      exact ⟨_, a⟩
    have o := gap z d.supply v
    obtain ⟨_, _, _, i, w, _⟩ := NormalTelescope.closedParameter d (o.late z d.supply).obstacle
    have u := Nat.lt_of_le_of_lt i w
    have shorter (mode : Mode) (t : CanStart mode Z σ) : CanType P (W :: Γ) (five e) := by
      obtain ⟨_, _, p, g⟩ := peel z d u t
      rw [← p.size] at b
      exact j p.tel g (p.five (by simp at u; omega) ⟨_, y⟩) (Nat.le_of_succ_le_succ b)
    rcases firstOrCritical z d with t | t
    · exact shorter .hereditary t
    by_cases pass : Quick Z σ
    · exact shorter .once pass
    exact h z d l ⟨t, pass, o⟩ ⟨_, y⟩

theorem sevenTest : Seven P e lo ↔ HardSeven P e lo := by
  constructor
  · intro h Z Γ σ W V z d l _; exact h z d l
  intro h Z Γ σ W V z d l x
  suffices ∀ q, Z.length ≤ q → CanType P (V :: W :: Γ) (seven e) from this _ (Nat.le_refl _)
  intro q
  induction q generalizing Z with
  | zero =>
    intro b
    have t := NormalTelescope.closedShort z (Nat.le.step b) d.supply x
    rw [sevenFixed d] at t
    exact ⟨_, t⟩
  | succ q j =>
    intro b
    by_cases v : Covered P Z (V :: W :: Γ) σ
    · have n := NormalTelescope.sevenNF e
      have a := mixedSorted z d.supply v x n
      rw [sevenFixed d, n.frozen (Par.id _).triangle.red] at a
      exact ⟨_, a⟩
    have o := gap z d.supply v
    obtain ⟨_, _, _, i, w, _⟩ := NormalTelescope.closedParameter d (o.late z d.supply).obstacle
    have u := Nat.lt_of_le_of_lt i w
    have shorter (mode : Mode) (t : CanStart mode Z σ) : CanType P (V :: W :: Γ) (seven e) := by
      obtain ⟨_, _, p, g⟩ := peel z d u t
      rw [← p.size] at b
      exact j p.tel g (p.seven (by simp at u; omega) x) (Nat.le_of_succ_le_succ b)
    rcases firstOrCritical z d with t | t
    · exact shorter .hereditary t
    by_cases pass : Quick Z σ
    · exact shorter .once pass
    exact h z d l ⟨t, pass, o⟩ x

theorem universalFive (lo : Nat) :
    (∀ (I : Type u) (H : Spec I), EP H) ↔ HardFive system none lo :=
  (NormalTelescope.universalFive lo).trans fiveTest

theorem singleFive (lo : Nat) : EP Delay.P ↔ HardFive Delay.P () lo :=
  (NormalTelescope.singleFive lo).trans fiveTest

theorem universalSeven (lo : Nat) :
    (∀ (I : Type u) (H : Spec I), EP H) ↔ HardSeven system none lo :=
  (NormalTelescope.universalSeven lo).trans sevenTest

theorem singleSeven (lo : Nat) : EP Delay.P ↔ HardSeven Delay.P () lo :=
  (NormalTelescope.singleSeven lo).trans sevenTest

end FrontierResearch.SupplyReturn
