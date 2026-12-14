import FrontierResearch.ClosedReturnExact

namespace FrontierResearch.ClosedReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalTelescope (Tel Supply Blocks Rules tail)
open LambdaInput (Cofinal)
open NormalTelescope (prod feed skip dummy system)
open NormalReturn (arr)

open Delay (advance)
open SupplyReturn (layerTyped layerDev LayerMap singleNF Allowed Dependent)
open DependentTransport (Hit)

/-- Two complete developments, at the original sort, with no
    general R subject-reduction hypothesis. -/
theorem Data.twice (h : Data P e L b a) :
    R P [] (b.inst a) (sort e) ∧ R P [] (dev (b.inst a)) (sort e) := by
  have n := singleNF h.right
  have v : LayerMap P [L] [] (Tm.single a) := by
    refine ⟨valid h.input, n, ?_⟩
    intro i U y
    cases y with
    | zero =>
      rw [layerDev n (h.parts.1.ren _), ← inst, inst_ren_succ,
        h.parts.1.frozen (Par.id _).triangle.red]
      exact h.input
    | succ g => cases g
  have u := layerTyped h.parts.2.2 v
  rw [layerDev n h.parts.2.1] at u
  exact ⟨instantiate h.parts.2.2 h.input, u⟩

theorem Data.first (h : Data P e L b a) :
    dev (app (lam L b) a) = b.inst a := by
  change (dev b).inst (dev a) = _
  rw [h.parts.2.1.frozen (Par.id _).triangle.red, h.right.frozen (Par.id _).triangle.red]

theorem Data.early (h : Data P e L b a) (k : Nat) (l : k ≤ 2) :
    R P [] (advance k (app (lam L b) a)) (sort e) := by
  have t : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases t with rfl | rfl | rfl
  · exact h.invoke
  · rw [advance, h.first]; exact h.twice.1
  · rw [advance, h.first]; exact h.twice.2

def Lost (P : Spec S) (Γ : List (Tm S)) (T : Tm S) :=
  ∀ {V}, Red T V → ∀ s, ¬ R P Γ V (sort s)

theorem escape (h : ¬ Cofinal P Γ T) : ∃ k, Lost P Γ (advance k T) := by
  apply Classical.byContradiction
  intro n
  apply h
  intro V d
  obtain ⟨k, p⟩ := Parallel.count d
  exact Classical.byContradiction fun b => n ⟨k, fun r _ y =>
    b ⟨_, _, (Delay.bound p).trans r, y⟩⟩

theorem Data.late (h : Data P e L b a) (x : ¬ Cofinal P [] (app (lam L b) a)) :
    ∃ k, 3 ≤ k ∧ Lost P [] (advance k (app (lam L b) a)) := by
  obtain ⟨k, p⟩ := escape x
  exact ⟨k, Nat.lt_of_not_ge (fun s => p .refl _ (h.early k s)), p⟩


end FrontierResearch.ClosedReturn
