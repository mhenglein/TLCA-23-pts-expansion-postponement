import FrontierResearch.DependentTransportTyping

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

def Obstacle (P : Spec S) (Z Γ : List (Tm S)) (σ : Nat → Tm S) :=
  Blocked P Γ (Seed P Z Γ σ)

/-- Either the one-development proof works, or a path from an actual
    changed lookup runs into a failed product formation. -/
theorem transport (z : Tel P Z) (d : Supply P Z Γ σ) (x : R P Z m T) (n : NF m)
    (u : ¬ Obstacle P Z Γ σ) :
    Matchable P Γ (dev (m.sub σ)) (dev (T.sub σ)) := by
  let τ := fun j => if j < Z.length then σ j else var j
  have same : ∀ i, i < Z.length → σ i = τ i := by intro i l; simp only [τ, if_pos l]
  have v : ∀ j, NF (τ j) := by
    intro j
    unfold τ
    split
    · exact d.nf _ ‹_›
    · exact .var
  have g : Env P (Seed P Z Γ σ) Z Γ τ := by
    refine ⟨d.valid, v, ?_⟩
    intro i U l
    obtain ⟨_, y⟩ := FailedReturn.assigned z.valid l
    rw [← same i (RequestSupport.lookup l (Nat.le_refl _)).1, layerDev v (z.normalLookup l),
      ← NormalTelescope.scope y _ _ same]
    obtain ⟨_, h, c⟩ := d.get l
    exact ⟨⟨_, h, c.trans (.red (Par.id _).triangle.red)⟩, .inr (.first l)⟩
  rw [NormalTelescope.scope x _ _ same, ← layerDev v n]
  have q := follow x g (fun a b => .up a b) ⟨[], rfl⟩ u
  obtain ⟨U, y, c⟩ := q.matchable
  have r : Red (T.sub σ) (layer τ T) := by
    rcases regular (Subject.sound x) with ⟨_, rfl⟩ | ⟨_, w⟩
    · exact .refl
    · rw [NormalTelescope.scope w _ _ same]
      exact SupplyReturn.layerRed _ _
  exact ⟨_, y, c.trans ((Conv.red r).symm.trans (.red (Par.id _).triangle.red))⟩

theorem sorted (z : Tel P Z) (d : Supply P Z Γ σ) (x : R P Z m (sort s)) (n : NF m)
    (u : ¬ Obstacle P Z Γ σ) : R P Γ (dev (m.sub σ)) (sort s) :=
  (transport z d x n u).normal .sort


end FrontierResearch.DependentTransport
