import FrontierResearch.DependentTransport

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

/-- If the expected product has a sorted normal representative, the call
    has a sorted assignment even when the term supplied is nonnormal. -/
theorem returnTyped (h : Matchable P Γ f (pi A B)) (v : Matchable P Γ a A)
    (d : Reaches P Γ (pi A B)) :
    ∃ D C p t, Red A D ∧ Red B C ∧ NF D ∧ NF C ∧ R P Γ D (sort p) ∧
      R P (D :: Γ) C (sort t) ∧ R P Γ f (pi D C) ∧ R P Γ a D ∧
      R P Γ (app f a) (C.inst a) ∧ R P Γ (C.inst a) (sort t) := by
  obtain ⟨_, _, r, n, w⟩ := d
  obtain ⟨_, _, rfl, l, b⟩ := r.pi_inv
  have z := (h.project (.pi l b)).normal n
  cases n with
  | pi u k =>
    obtain ⟨_, _, x, y, _⟩ := Pair.form w
    have m := (v.project l).normal u
    exact ⟨_, _, _, _, l, b, u, k, x, y, z, m, .app z m, instantiate y m⟩

/-- Normalization of the return is needed only in order to continue.
    A dependent codomain can be traversed with any allowed normal input. -/
theorem continueCall (h : Matchable P Γ f (pi A B)) (v : Matchable P Γ a A)
    (d : Reaches P Γ (pi A B)) (n : NF a) (u : Allowed a A) :
    Reaches P Γ (B.inst a) := by
  obtain ⟨_, _, _, _, l, r, p, q, x, y, _, b, _⟩ := returnTyped h v d
  obtain ⟨_, g, t⟩ := u
  obtain ⟨_, w, k, z⟩ := SupplyReturn.normalize p x y q n b (.red .refl)
    ⟨_, (Conv.red l).symm.trans g, t⟩
  exact ⟨_, _, (r.sub (single a)).trans w, k, z⟩

/-- Even arbitrary inputs work when the result ignores the binder. -/
theorem ignored (h : Matchable P Γ f (pi A B)) (v : Matchable P Γ a A)
    (d : Reaches P Γ (pi A B)) (k : ∃ C, B = sh C) :
    Reaches P Γ (B.inst a) := by
  obtain ⟨_, C, p, _, _, r, _, q, _, _, _, _, _, y⟩ := returnTyped h v d
  refine ⟨_, _, r.sub (single a), ?_, y⟩
  obtain ⟨X, rfl⟩ := k
  obtain ⟨Y, rfl⟩ : ∃ Y, C = ren Nat.succ Y := by
    refine r.preserve (Q := fun U => ∃ Y, U = ren Nat.succ Y) ?_ ⟨_, rfl⟩
    rintro _ _ ⟨_, rfl⟩ u
    obtain ⟨_, _, e⟩ := Subject.pull _ _ u
    exact ⟨_, e⟩
  rw [← inst, inst_ren_succ]
  have n := q.ren Nat.pred
  rwa [Thin.lower] at n

end FrontierResearch.DependentTransport
