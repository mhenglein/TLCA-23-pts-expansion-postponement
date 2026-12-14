import FrontierResearch.RigidPrefixGrowth

namespace FrontierResearch.RigidPrefix
open Tm Regular
open NormalTelescope (Supply applyConv)
open HeadCall (CanType)
open InteriorSupply (redex ann inner residual Survives)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)} {e p : S} {A L T V E : Tm S}
  {u v a b c d g h m n r w x y z : Tm S} {σ : Nat → Tm S} {i j k : Nat}

def Descent (P : Spec S) (Γ : List (Tm S)) (L a : Tm S) :=
  ∃ V, Refusal P 0 Γ L a V ∧
    ∃ c : Nat → Node S, c 0 = ⟨0, Γ, L, a, V⟩ ∧
      (∀ i, (c i).bad P ∧ Edge P (c i) (c (i+1))) ∧
      ∀ j, ∃ i, j ≤ i ∧ Needs P (c i) (c (i+1))

theorem Refusal.descent (h : Refusal P 0 Γ L a V) : Descent P Γ L a :=
  ⟨V, h, persistent (v := ⟨0, Γ, L, a, V⟩) h⟩

theorem recovers (x : R P Γ (app (lam L c) a) T) (g : ¬ Descent P Γ L a) :
    CanType P Γ (c.inst a) := by
  apply Classical.byContradiction
  intro n
  obtain ⟨_, y⟩ := badCall x n
  exact g y.descent

theorem retained (h : Survives P Γ Δ σ E A L c) :
    Descent P Γ L (σ Δ.length) ∧ Inside P 0 (ann Δ σ A) ∧ ¬ Prepared P 0 L := by
  obtain ⟨r, _, _, ⟨_, _, _, _, _, _, _, x, k, _⟩, _⟩ := h
  obtain ⟨_, y⟩ := badCall x (fun v => k ⟨_, .refl, v⟩)
  exact ⟨y.descent, y.earlier r, y.unprepared⟩

/-- At the literal declaration, before choosing any reduct of the
    domain or the body. The chosen assignment may be a join. -/
def Literal (P : Spec S) (Γ Δ : List (Tm S)) (σ : Nat → Tm S) (A E : Tm S) :=
  let L := ann Δ σ A
  let c := inner Δ σ E
  let a := σ Δ.length
  CanType P Γ (redex L c a) ∧ ¬ CanType P Γ (c.inst a) ∧ Descent P Γ L a

theorem literal (z : Supply P (Δ ++ A :: Ξ) Γ σ)
    (x : CanType P Γ (residual (Δ ++ [A]) σ E)) (h : ¬ CanType P Γ (residual Δ σ E)) :
    Literal P Γ Δ σ A E := by
  unfold residual at x
  rw [DomainDescent.absOuter, InteriorSupply.older, sub] at x
  obtain ⟨_, y⟩ := x
  obtain ⟨_, _, _, b, p⟩ := Repair.generation y
  obtain ⟨_, j, e⟩ := InteriorSupply.position Δ A E Ξ σ id
  obtain ⟨_, m, w⟩ := z.get j.lookup
  rw [e] at w
  have d := applyConv (.abs b p) m w
  rw [← InteriorSupply.contractum] at h
  obtain ⟨_, u⟩ := badCall d h
  exact ⟨⟨_, d⟩, h, u.descent⟩

end FrontierResearch.RigidPrefix
