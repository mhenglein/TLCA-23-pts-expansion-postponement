import FrontierResearch.LiteralIdentityCofinal

namespace FrontierResearch.LiteralIdentity
open Tm Regular Uniqueness
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e p q : S}
  {a m n f g A B T U b v : Tm S} {i : Nat}

open LambdaInput

/-- The original normal-form question also has a precursor at which
    the final result is literally the erasure, under one weakening. -/
theorem source (w : R P Γ (pi (F e) B) (sort p)) (r : Red (B.inst (I e)) n)
    (h : NF n) : ∃ M, Red B M ∧ NF M ∧ erase e singleMark M = n.ren Nat.succ := by
  obtain ⟨_, u⟩ := codomain w
  obtain ⟨_, z, y⟩ := (initial e B).liftRed (singleTyped e Γ) (Subject.sound u) (r.ren _)
  exact ⟨_, z, y.normal (h.ren _)⟩

/-- The normal application of Appendix E, excluding only literal
    identities whose annotations are sorts. -/
def Other (P : Spec S) (lo : Nat) :=
  ∃ Γ f L u A B s N, lo < (Γ : List (Tm S)).length ∧ NF (app f (lam L u)) ∧
    R P Γ f (pi A B) ∧ R P Γ (lam L u) A ∧ R P Γ (pi A B) (sort s) ∧
    Cofinal P Γ (pi A B) ∧ Red (B.inst (lam L u)) N ∧ NF N ∧
    (∀ t, ¬ R P Γ N (sort t)) ∧ ∀ e, lam L u ≠ I e

theorem restrict (P : Spec S) (lo : Nat) : AtLambda P lo ↔ Other P lo := by
  constructor
  · rintro ⟨Γ, f, L, u, A, B, s, N, hi, vf, x, y, z, c, r, h, no⟩
    refine ⟨Γ, f, L, u, A, B, s, N, hi, vf, x, y, z, c, r, h, no, ?_⟩
    intro e eq
    rw [eq] at y r
    obtain ⟨_, s'⟩ := normal y c r h
    exact no _ s'
  · rintro ⟨_, _, _, _, _, _, _, _, hi, vf, x, y, z, c, r, h, no, _⟩
    exact ⟨_, _, _, _, _, _, _, _, hi, vf, x, y, z, c, r, h, no⟩

theorem criterion (P : Spec S) (lo : Nat) :
    ¬ EP P ↔ Conflict P lo ∨ Gone P lo ∨ Other P lo := by
  rw [LambdaInput.criterion P lo, restrict P lo]

theorem functional (h : Functional P) (lo : Nat) :
    ¬ EP P ↔ Gone P lo ∨ Other P lo := by
  rw [LambdaInput.functional h lo, restrict P lo]

end FrontierResearch.LiteralIdentity
