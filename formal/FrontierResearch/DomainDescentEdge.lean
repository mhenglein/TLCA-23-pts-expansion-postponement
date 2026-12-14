import FrontierResearch.DomainDescentStep

namespace FrontierResearch.DomainDescent
open Tm Regular
open ResidualCall (Source From Failure Fits Answer)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {s t o : S} {A X Y V W : Tm S}
  {u v a b c d g h n r x y z : Tm S} {i k : Nat} {H H₁ H₂ : Source S}

/-- The new site lies on the reduction from the instantiated
    declaration to the assigned type of this actual. -/
def Edge (P : Spec S) (H₁ H₂ : Source S) :=
  ∃ Γ A b a V H, From P H₁ Γ A b a ∧ (∃ s, R P Γ A (sort s)) ∧
    R P Γ a V ∧ Red A V ∧ ¬ Answer P Γ a A ∧ Switch P Γ A V a H ∧ H₂ = H.over Γ

theorem next (k : Failure P H₁) : ∃ H₂, Edge P H₁ H₂ ∧ Failure P H₂ := by
  obtain ⟨_, _, _, _, _, _, _, _, g, u, _, y, t, _, _, _, _, n, _⟩ := k
  obtain ⟨_, x⟩ := domain u
  obtain ⟨_, v⟩ := switch x t y n
  refine ⟨_, ⟨_, _, _, _, _, _, g, ⟨_, x⟩, y, t, n, v, rfl⟩, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, o⟩ := v
  exact o

def ChainFrom (P : Spec S) (H : Source S) :=
  ∃ c : Nat → Source S, c 0 = H ∧ ∀ i, Failure P (c i) ∧ Edge P (c i) (c (i+1))

theorem infinite (k : Failure P H) : ChainFrom P H := by
  let W := {h : Source S // Failure P h}
  have d : ∀ x : W, ∃ y : W, Edge P x.val y.val := by
    intro x
    obtain ⟨y, t, g⟩ := next x.property
    exact ⟨⟨y, g⟩, t⟩
  let c : Nat → W := Nat.rec ⟨H, k⟩ (fun _ x => Classical.choose (d x))
  exact ⟨fun i => (c i).val, rfl, fun i => ⟨(c i).property, Classical.choose_spec (d (c i))⟩⟩

theorem chainCriterion (P : Spec S) : ¬ EP P ↔ ∃ H, ChainFrom P H := by
  rw [ResidualCall.redex]
  constructor
  · rintro ⟨_, v⟩
    exact ⟨_, infinite v⟩
  · rintro ⟨_, _, _, z⟩
    exact ⟨_, (z 0).1⟩

theorem oneCriterion (P : Spec S) : EP P ↔
    ∀ {Γ X Y s}, D P Γ X (sort s) → Erasing.One X Y → Fits P Γ X Y := by
  constructor
  · intro h Γ X Y s _ t
    exact ResidualCall.complete h (.red t.red)
  · intro h
    apply (ResidualCall.criterion P).mpr
    intro Γ A V a s x r y
    apply Classical.byContradiction
    intro k
    obtain ⟨_, _, _, _, _, t, _, d, _, _, _, b, _⟩ := switch x r y k
    exact (h d t.event.one).win b

end FrontierResearch.DomainDescent
