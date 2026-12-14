import LiftCofinal

namespace FrontierResearch.SortLift
open Tm Regular Uniqueness SortPaths LambdaInput
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)}
  {m n T U A B E X Y a : Tm S} {p q s t i j k l : S} {σ τ : Nat → Tm S}

/-- The codomain is tested over each R-sorted reduct of the domain.
    Its sort need not equal the stable domain sort. -/
def Under (P : Spec S) (Γ : List (Tm S)) (A B : Tm S) (j : S) :=
  ∀ ⦃X s⦄, Red A X → R P Γ X (sort s) → Stays P (X :: Γ) B j

theorem assemble (r : P.rule i j p) (x : Stays P Γ A i) (b : Under P Γ A B j) :
    Stays P Γ (pi A B) p := by
  intro V e
  obtain ⟨_, _, rfl, u, v⟩ := e.pi_inv
  obtain ⟨_, d, h⟩ := x u
  obtain ⟨_, f, g⟩ := b (u.trans d) h v
  exact ⟨_, .pi d f, .prod h g r⟩

private def Uses (P : Spec S) (Γ : List (Tm S)) (p : S) (z : S × S) (m : Tm S) :=
  ∃ A B, m = pi A B ∧ R P Γ A (sort z.1) ∧ R P (A :: Γ) B (sort z.2) ∧ P.rule z.1 z.2 p

private theorem extract (u : Often (pi A B) (Uses P Γ p (i,j))) :
    P.rule i j p ∧ Stays P Γ A i ∧ Under P Γ A B j := by
  have step : ∀ ⦃X Y⦄, Red A X → Red B Y →
      ∃ C D, Red X C ∧ Red Y D ∧ R P Γ C (sort i) ∧ R P (C :: Γ) D (sort j) ∧
        P.rule i j p := by
    intro X Y x y
    obtain ⟨_, d, _, _, rfl, a, b, r⟩ := u (.pi x y)
    obtain ⟨_, _, h, x', y'⟩ := d.pi_inv
    cases h
    exact ⟨_, _, x', y', a, b, r⟩
  obtain ⟨_, _, _, _, _, _, r⟩ := step .refl .refl
  refine ⟨r, ?_, ?_⟩
  · intro X x
    obtain ⟨_, _, d, _, h, _⟩ := step x .refl
    exact ⟨_, d, h⟩
  · intro X s x g Y y
    obtain ⟨_, _, d, c, _, h, _⟩ := step x y
    exact ⟨_, c, ContextForce.backStep g d h⟩

theorem decompose (fin : FiniteInputs P) (x : Stays P Γ (pi A B) p) :
    ∃ i j, P.rule i j p ∧ Stays P Γ A i ∧ Under P Γ A B j := by
  obtain ⟨L, mem⟩ := fin p
  have h : Often (pi A B) (fun t => ∃ z ∈ L, Uses P Γ p z t) := by
    intro V d
    obtain ⟨_, w, y⟩ := x d
    obtain ⟨_, _, rfl, _⟩ := (d.trans w).pi_inv
    obtain ⟨i, j, a, b, r⟩ := Pair.form y
    exact ⟨_, w, (i, j), mem r, _, _, rfl, a, b, r⟩
  obtain ⟨⟨i,j⟩, _, b⟩ := Often.pick (Uses P Γ p) L h
  exact ⟨i, j, extract b⟩

theorem product (fin : FiniteInputs P) :
    Stays P Γ (pi A B) p ↔ ∃ i j, P.rule i j p ∧ Stays P Γ A i ∧ Under P Γ A B j := by
  refine ⟨decompose fin, ?_⟩
  rintro ⟨_, _, r, x, b⟩
  exact assemble r x b

end FrontierResearch.SortLift
