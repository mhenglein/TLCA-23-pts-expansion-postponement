import FrontierResearch.NormalReturnChainCofinal
import FrontierResearch.LambdaInputCriterion

namespace FrontierResearch.NormalReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {A B T L b m n f g a c : Tm S} {s : S}
  {k l : Nat → Bool} {σ τ δ ε : Nat → Tm S} {ρ ψ : Nat → Nat}
open SortWitness (NoPi)
open Demand (Uses)

open LambdaInput

/-- A convertible assignment suffices in either argument test. -/
theorem recover (x : R P Γ a T) (z : Conv T A) (v : NF a)
    (h : Ready a ∨ Fits a T) (c : Cofinal P Γ (pi A B)) :
    Cofinal P Γ (B.inst a) := by
  obtain ⟨_, l, r⟩ := z.join
  cases h with
  | inl y => exact cofinal (.reduce rfl x l) v y (c.red (.pi r .refl))
  | inr y =>
    cases y.normal.frozen l
    exact chainCofinal x v y (c.red (.pi r .refl))

/-- The argument cannot pass either test, even at another convertible
    R assignment. This also excludes the literal identities of C086. -/
def Remaining (P : Spec S) (lo : Nat) :=
  ∃ Γ f L u A B s N, lo < (Γ : List (Tm S)).length ∧ NF (app f (lam L u)) ∧
    R P Γ f (pi A B) ∧ R P Γ (lam L u) A ∧ R P Γ (pi A B) (sort s) ∧
    Cofinal P Γ (pi A B) ∧ Red (B.inst (lam L u)) N ∧ NF N ∧
    (∀ t, ¬ R P Γ N (sort t)) ∧ ¬ Ready (lam L u) ∧
    (∀ T, R P Γ (lam L u) T → Conv T A → ¬ Fits (lam L u) T) ∧
    (u = var 0 → ¬ Chain L)

theorem restrict (P : Spec S) (lo : Nat) : AtLambda P lo ↔ Remaining P lo := by
  constructor
  · rintro ⟨Γ, f, L, u, A, B, s, N, hi, vf, x, y, z, c, r, h, no⟩
    have v : NF (lam L u) := by cases vf; assumption
    have miss : ¬ Cofinal P Γ (B.inst (lam L u)) := by
      intro g
      obtain ⟨_, _, t, d⟩ := g r
      cases h.frozen t
      exact no _ d
    refine ⟨Γ, f, L, u, A, B, s, N, hi, vf, x, y, z, c, r, h, no, ?_, ?_, ?_⟩
    · exact fun t => miss (cofinal y v t c)
    · exact fun _ d w t => miss (recover d w v (.inr t) c)
    · rintro rfl t
      exact miss (identity t y c)
  · rintro ⟨_, _, _, _, _, _, _, _, hi, vf, x, y, z, c, r, h, no, _⟩
    exact ⟨_, _, _, _, _, _, _, _, hi, vf, x, y, z, c, r, h, no⟩

theorem criterion (P : Spec S) (lo : Nat) :
    ¬ EP P ↔ Conflict P lo ∨ Gone P lo ∨ Remaining P lo := by
  rw [LambdaInput.criterion P lo, restrict P lo]

theorem functional (h : Uniqueness.Functional P) (lo : Nat) :
    ¬ EP P ↔ Gone P lo ∨ Remaining P lo := by
  rw [LambdaInput.functional h lo, restrict P lo]

end FrontierResearch.NormalReturn
