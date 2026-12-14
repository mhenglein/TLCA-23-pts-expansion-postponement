import FrontierResearch.SupplyReturnLayerTyping

namespace FrontierResearch.SupplyReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalTelescope (Tel Supply)

def Aligned (P : Spec S) (Z Γ : List (Tm S)) (σ : Nat → Tm S) :=
  ∀ {i T}, Lookup Z i T → R P Γ (σ i) (dev (T.sub σ))

/-- The map need only be normal on the source telescope. -/
theorem afterOne (z : Tel P Z) (d : Supply P Z Γ σ) (h : Aligned P Z Γ σ)
    (x : R P Z m T) (n : NF m) : ∃ U, R P Γ (dev (m.sub σ)) U ∧ (∀ s, T = sort s → U = sort s) := by
  let τ := fun j => if j < Z.length then σ j else var j
  have same : ∀ i, i < Z.length → σ i = τ i := by intro i l; simp only [τ, if_pos l]
  have v : ∀ j, NF (τ j) := by
    intro j
    unfold τ
    split
    · exact d.nf _ ‹_›
    · exact .var
  have g : LayerMap P Z Γ τ := by
    refine ⟨d.valid, v, ?_⟩
    intro i U l
    obtain ⟨_, y⟩ := FailedReturn.assigned z.valid l
    rw [← same i (RequestSupport.lookup l (Nat.le_refl _)).1, layerDev v (z.normalLookup l),
      ← NormalTelescope.scope y _ _ same]
    exact h l
  rw [NormalTelescope.scope x _ _ same, ← layerDev v n]
  exact ⟨_, layerTyped x g, by rintro _ rfl; rfl⟩

theorem sortedAfterOne (z : Tel P Z) (d : Supply P Z Γ σ) (h : Aligned P Z Γ σ)
    (x : R P Z m (sort s)) (n : NF m) : R P Γ (dev (m.sub σ)) (sort s) := by
  obtain ⟨_, y, l⟩ := afterOne z d h x n
  rwa [l _ rfl] at y

theorem shortDevelopment (z : Tel P Z) (d : Supply P Z Γ σ)
    (v : ∀ {i T}, Lookup Z i T → NF (dev (T.sub σ)))
    (x : R P Z m (sort s)) (n : NF m) : R P Γ (dev (m.sub σ)) (sort s) := by
  apply sortedAfterOne z d _ x n
  intro i T l
  obtain ⟨_, u, c⟩ := d.get l
  exact .reduce rfl u ((v l).down (c.trans (.red (Par.id _).triangle.red)))

/-- A single later declaration fails both lookup tests and is still
    reducible after a complete development. -/
def Late (P : Spec S) (Z Γ : List (Tm S)) (σ : Nat → Tm S) :=
  ∃ i A j L b, Lookup Z i A ∧ (¬ R P Γ (σ i) (A.sub σ)) ∧
    i < j ∧ j < Z.length ∧ Demand.Uses j A ∧ σ j = lam L b ∧
    (¬ R P Γ (σ i) (dev (A.sub σ))) ∧ ¬ NF (dev (A.sub σ))

theorem missed (z : Tel P Z) (d : Supply P Z Γ σ) (g : Lookup Z i A)
    (loss : ¬ R P Γ (σ i) (dev (A.sub σ))) :
    (¬ R P Γ (σ i) (A.sub σ)) ∧ ¬ NF (dev (A.sub σ)) ∧
      ∃ j L b, i < j ∧ j < Z.length ∧ Demand.Uses j A ∧ σ j = lam L b := by
  have r : Red (A.sub σ) (dev (A.sub σ)) := (Par.id _).triangle.red
  have raw : ¬ R P Γ (σ i) (A.sub σ) := fun u => loss (.reduce rfl u r)
  obtain ⟨_, x, c⟩ := d.get g
  have bad : ¬ NF (dev (A.sub σ)) := fun v =>
    loss (.reduce rfl x (v.down (c.trans (.red r))))
  refine ⟨raw, bad, ?_⟩
  apply Classical.byContradiction
  intro no
  let τ := fun j => if j < Z.length then σ j else var j
  obtain ⟨_, y⟩ := FailedReturn.assigned z.valid g
  apply raw
  refine .reduce rfl x (NF.down ?_ c)
  rw [NormalTelescope.scope y σ τ (by intro j hj; simp only [τ, if_pos hj])]
  apply NormalTelescope.passiveAt (z.normalLookup g)
  · intro j
    unfold τ
    split
    · exact d.nf _ ‹_›
    · exact .var
  · intro j use L b eq
    unfold τ at eq
    split at eq
    · exact no ⟨_, _, _, NormalTelescope.olderUse g use, ‹_›, use, eq⟩
    · cases eq

theorem late (z : Tel P Z) (d : Supply P Z Γ σ) (h : ¬ Aligned P Z Γ σ) :
    Late P Z Γ σ := by
  apply Classical.byContradiction
  intro no
  apply h
  intro i A g
  apply Classical.byContradiction
  intro loss
  obtain ⟨raw, bad, _, _, _, p, w, u, e⟩ := missed z d g loss
  exact no ⟨_, _, _, _, _, g, raw, p, w, u, e, loss, bad⟩

theorem Late.obstacle (h : Late P Z Γ σ) : NormalTelescope.Obstacle P Z Γ σ := by
  obtain ⟨_, _, _, _, _, l, a, b, c, u, e, _⟩ := h
  exact ⟨_, _, _, _, _, l, a, b, c, u, e⟩

end FrontierResearch.SupplyReturn
