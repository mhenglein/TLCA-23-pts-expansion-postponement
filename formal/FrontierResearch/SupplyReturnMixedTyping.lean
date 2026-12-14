import FrontierResearch.SupplyReturnMixed

namespace FrontierResearch.SupplyReturn
open Tm Regular
open ExtraArgument.Fixed (NF)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalTelescope (Tel Supply prod tail)

variable {F : Tm S → Prop}

theorem contractDirect (v : ∀ i, NF (σ i)) (x : R P Γ (app (layer σ f) a) T) :
    R P Γ (NormalReturn.call (direct f) (layer σ f) a) T := by
  obtain ⟨_, _, u, y, r⟩ := Pair.appInv x
  exact .reduce rfl (layerCall v u y) r

theorem adjustedSort (a : ∃ U, Adjust F (sort s) U ∧ R P Γ m U) : R P Γ m (sort s) := by
  obtain ⟨_, h, x⟩ := a
  exact .reduce rfl x (NF.sort.down h.conv.symm)

/-- Different variables may use different alternative assignments.
    A chain of applications follows only the current function's changes. -/
theorem mixedTyped (x : R P Z m T) (h : Mixed P Z Γ F σ) :
    ∃ U, Adjust F (layer σ T) U ∧ R P Γ (layer σ m) U := by
  induction x generalizing Γ F σ with
  | ax g => exact ⟨_, .inl rfl, h.valid.sorts g⟩
  | start => exact h.vars .zero
  | wk _ _ i _ => rw [layerTail, layerTail]; exact i h.tail
  | prod _ _ r i j =>
    have a := adjustedSort (i h)
    exact ⟨_, .inl rfl, .prod a (adjustedSort (j (h.extend a))) r⟩
  | @abs _ A _ B _ _ _ i j =>
    have y : R P Γ (pi (layer σ A) (layer (lift σ) B)) _ := adjustedSort (j h)
    obtain ⟨_, _, g, b, rule⟩ := Pair.form y
    have k := h.extend g
    obtain ⟨_, l, t⟩ := i k
    exact ⟨_, l.cod _, .abs t (.prod g (l.sorted k.targets b) rule)⟩
  | @app _ f a A B _ _ i j =>
    obtain ⟨_, l, u⟩ := i h
    obtain ⟨_, r, y⟩ := j h
    obtain ⟨_, p, w⟩ := l.apply h.targets u y r.conv.symm
    obtain ⟨_, k, t⟩ := p.project (layerPlug σ B a)
    exact ⟨_, k, .reduce rfl (contractDirect h.nf w) t⟩
  | reduce _ _ r j =>
    obtain ⟨_, l, u⟩ := j h
    obtain ⟨_, k, t⟩ := l.project (layerMono σ r)
    exact ⟨_, k, .reduce rfl u t⟩
  | conv bad => cases bad

def Alternative (P : Spec S) (Γ : List (Tm S)) (a T : Tm S) :=
  ∃ X s, Conv T X ∧ Right X ∧ R P Γ X (sort s) ∧ R P Γ a X

def Covered (P : Spec S) (Z Γ : List (Tm S)) (σ : Nat → Tm S) :=
  ∀ {i T}, Lookup Z i T → R P Γ (σ i) (dev (T.sub σ)) ∨ Alternative P Γ (σ i) (T.sub σ)

theorem mixedAfterOne (z : Tel P Z) (d : Supply P Z Γ σ) (h : Covered P Z Γ σ)
    (x : R P Z m T) (n : NF m) : ∃ U, R P Γ (dev (m.sub σ)) U ∧ (∀ s, T = sort s → U = sort s) := by
  let τ := fun j => if j < Z.length then σ j else var j
  let F := fun X => Right X ∧ ∃ s, R P Γ X (sort s)
  have same : ∀ i, i < Z.length → σ i = τ i := by intro i l; simp only [τ, if_pos l]
  have v : ∀ j, NF (τ j) := by
    intro j
    unfold τ
    split
    · exact d.nf _ ‹_›
    · exact .var
  have g : Mixed P Z Γ F τ := by
    refine ⟨d.valid, v, fun t => t, ?_⟩
    intro i U l
    obtain ⟨_, y⟩ := FailedReturn.assigned z.valid l
    rw [← same i (RequestSupport.lookup l (Nat.le_refl _)).1, layerDev v (z.normalLookup l),
      ← NormalTelescope.scope y _ _ same]
    rcases h l with u | ⟨X, _, c, w, a, p⟩
    · exact ⟨_, .inl rfl, u⟩
    · have q : Conv (dev (U.sub σ)) X := (Conv.red (Par.id _).triangle.red).symm.trans c
      exact ⟨_, .inr ⟨X, ⟨w, _, a⟩, .atEnd .self q⟩, p⟩
  rw [NormalTelescope.scope x _ _ same, ← layerDev v n]
  obtain ⟨U, c, k⟩ := mixedTyped x g
  by_cases l : ∃ s, T = sort s
  · obtain ⟨s, rfl⟩ := l
    have u : R P Γ (layer τ m) (sort s) := adjustedSort (F := F) ⟨_, c, k⟩
    exact ⟨_, u, by intro _ e; exact e⟩
  · exact ⟨_, k, by intro _ e; exact (l ⟨_, e⟩).elim⟩

theorem mixedSorted (z : Tel P Z) (d : Supply P Z Γ σ) (h : Covered P Z Γ σ)
    (x : R P Z m (sort s)) (n : NF m) : R P Γ (dev (m.sub σ)) (sort s) := by
  obtain ⟨_, y, l⟩ := mixedAfterOne z d h x n
  rwa [l _ rfl] at y

end FrontierResearch.SupplyReturn
