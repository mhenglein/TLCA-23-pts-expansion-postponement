import FrontierResearch.InteriorSupplyFrontier

namespace FrontierResearch.InteriorSupply
open Tm Regular
open NormalTelescope (Tel Supply prod seven sevenNF Blocks)
open HeadCall (CanType Recover)
open FreshApplied (Fresh)
open ActualIdentity (Crossing old)
open ClosedReturn (Lost)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p q s t o : S}
  {A C L X T V : Tm S} {u v a b c d f g h m n w x y z : Tm S} {σ : Nat → Tm S} {i j k l : Nat}

theorem cross (w : Fresh P e) (z : Tel P Z)
    (x : R P Z (seven e) (sort e)) (d : Blocks P Z Γ σ) (g : 2 ≤ Γ.length)
    (k : Red (old Z (seven e)) X) (v : Crossing P e (prod Z (seven e)) C X V)
    (y : CanType P (Γ ++ [prod Z (seven e), X]) (probe e Z Γ σ))
    (h : ¬ Recover P (Γ ++ [prod Z (seven e), V]) (probe e Z Γ σ)) :
    ∃ Δ A Ξ, Z = Δ ++ A :: Ξ ∧ Frontier P e Γ Δ Ξ σ A X V := by
  obtain ⟨Δ, A, Ξ, rfl, rfl, rfl, l, m⟩ := index w.base z x (sevenNF e) k v.step
  have u := (boundary w.base z x (sevenNF e) d.supply l).mp ⟨_, .refl, y⟩
  have b : Lost P Γ (stage Δ σ (seven e)) := SingleChange.lost (fun t => h ((boundary w.base z x (sevenNF e) d.supply m).mpr t))
  have q : NoPrefix P Γ Δ σ (residual Δ σ (seven e)) := permanent w.base z d.supply x b
  obtain ⟨L, c, s, t⟩ := present w z x d.supply q u
  obtain ⟨T, p, a⟩ := position Δ A (seven e) Ξ σ id
  have o := obstruct s
  rw [← a] at o
  obtain ⟨i, f⟩ := VisibleArgument.indices z d g p o
  exact ⟨Δ, A, Ξ, rfl, rfl, rfl, same w z x l v, ⟨_, p, a, i, f⟩,
    u, b, q, ⟨L, c, s, t⟩,
    fun j n => survives (younger d.supply) (d.supply.nf _ (by simp)) j n q,
    bareRetained w z x d.supply q⟩

theorem Frontier.critical (h : Frontier P e Γ Δ Ξ σ A X V)
    (d : Supply P (Δ ++ A :: Ξ) Γ σ) :
    VisibleArgument.Critical P Γ (Δ ++ A :: Ξ) σ (seven e) id := by
  obtain ⟨_, p, eq, _⟩ := h.seen
  obtain ⟨_, _, y, _⟩ := h.present
  refine ⟨_, _, _, _, p, suffix (younger d) .nil, ?_, ?_, ?_⟩
  · rw [eq, ← InteriorSupply.before]; exact h.before
  · rw [← InteriorSupply.after]; exact h.after
  · rw [eq]; exact obstruct y

end FrontierResearch.InteriorSupply
