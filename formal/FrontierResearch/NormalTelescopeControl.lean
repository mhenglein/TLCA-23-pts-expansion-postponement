import FrontierResearch.NormalTelescopeObstacle

namespace FrontierResearch.NormalTelescope
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j : Nat}
open NormalReturn (arr arrRen)

open SortArgument (five)
open HeadCall (CanType)

/-- Even the fixed-term test can be limited to genuine failed
    lookups, one of whose older parameters was called. -/
def RestrictedFive (P : Spec S) (e : S) (lo : Nat) :=
  ∀ {Z Γ σ W}, Tel P Z → Blocks P Z (W :: Γ) σ → lo < (W :: Γ).length →
    Obstacle P Z (W :: Γ) σ → CanType P Z (five e) → CanType P (W :: Γ) (five e)

theorem restrictFive (P : Spec S) (e : S) (lo : Nat) :
    Five P e lo ↔ RestrictedFive P e lo := by
  constructor
  · intro h Z Γ σ W z d l _; exact h z d l
  rintro h Z Γ σ W z d l ⟨T, x⟩
  by_cases y : R P (W :: Γ) ((five e).sub σ) (T.sub σ)
  · rw [fiveFixed d] at y; exact ⟨_, y⟩
  · exact h z d l (obstacle z d.supply x y) ⟨_, x⟩

theorem closedShort (z : Tel P Z) (l : Z.length ≤ 1) (d : Supply P Z Γ σ)
    (x : R P Z m T) : R P Γ (m.sub σ) (T.sub σ) := by
  apply Classical.byContradiction
  intro loss
  obtain ⟨_, _, _, _, _, _, _, a, b, _⟩ := obstacle z d x loss
  omega

end FrontierResearch.NormalTelescope

namespace FrontierResearch.NormalTelescope.Control
open Tm Regular
open ExtraArgument.Fixed (NF)
open ContextStep (sh)
open HeadCall (CanType)
open SortArgument (five)
open Delay (star P)

def D := pi star star
def idArg := lam star (var 0)
def out := app (var 0) star
def src := [dummy () out, D]
def arg := lift (fun _ => idArg)

/-- The new declaration already reduces past the expected one.
    The exact variable judgment is impossible. The fixed lambda
    still has R typings on both sides. -/
theorem success : Tel P src ∧ Blocks P src [D] arg ∧ Obstacle P src [D] arg ∧
    CanType P src (five ()) ∧ CanType P [D] (five ()) := by
  have x : R P [] star star := .ax trivial
  have y : R P [] D star := .prod x (.wk x x) trivial
  have q : R P [] idArg D := .abs (.start x) y
  have u : R P [D] out star := .app (.start y) (.wk x y)
  have n : NF D := .pi .sort .sort
  have h : NF out := .app .var .sort (by intro _ _ g; cases g)
  have d : Supply P [D] [] (fun _ => idArg) := by
    refine ⟨valid q, fun _ _ => .lam .sort .var, ?_⟩
    intro i U g
    cases g with
    | zero => exact ⟨_, q, .red .refl⟩
    | succ w => cases w
  have t : Tel P src :=
    .cons (.cons .nil n y) (.pi .sort (h.ren _)) (dummySort starRules u)
  have b : Blocks P src [D] arg :=
    .more (.base d) y (.symm (.red (.pi .refl .beta)))
  refine ⟨t, b, ?_, ⟨_, genericFive starRules u⟩, ⟨_, genericFive starRules x⟩⟩
  refine ⟨0, sh (dummy () out), 1, star, var 0, .zero, ?_, by decide, by decide,
    .inr (.inl rfl), rfl⟩
  intro w
  have r : Red D _ := Pair.varInv w .zero
  cases n.frozen r

end FrontierResearch.NormalTelescope.Control
