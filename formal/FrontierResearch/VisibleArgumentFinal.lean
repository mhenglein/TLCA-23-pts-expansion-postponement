import FrontierResearch.VisibleArgumentControl

namespace FrontierResearch.VisibleArgument
open Tm Regular
open ExtraArgument.Fixed (NF)
open ContextStep (sh)
open HeadCall (CanType)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e p t : S} {T m n A g X a b L : Tm S}
  {σ : Nat → Tm S} {i j k l : Nat} {d : Tm S} {F : Nat → Tm S → Tm S → Prop}

open NormalTelescope (seven)
variable {L' : Tm S → Tm S}

/-- When the last parameter is used only to accept an argument
    independent of it, the residual call always retypes. -/
theorem last (x : R P Γ a X) (w : Red A X)
    (u : R P (A :: Γ) (app (var 0) (sh b)) T) :
    CanType P Γ ((app (var 0) (sh b)).inst a) := by
  obtain ⟨_, _, p, q, _⟩ := Pair.appInv u
  have l := Thin.drop (valid x) q (m := b) .refl
  rw [Thin.lower] at l
  have k := (Pair.varInv p .zero).ren Nat.pred
  rw [Thin.lower, ren] at k
  obtain ⟨_, i, j⟩ := ((Conv.red w).symm.trans (.red k)).join
  obtain ⟨_, _, rfl, h, _⟩ := j.pi_inv
  rw [inst, sub, sub, sh, ← inst, inst_ren_succ]
  exact ⟨_, .app (.reduce rfl x i) (.reduce rfl l h)⟩

theorem earlier (d : σ 1 = var 1)
    (p : Position Z σ (seven e) id i T b L')
    (h : Obstruction P Γ (σ i) (T.sub σ) b) : 0 < i := by
  cases p with
  | older => exact Nat.zero_lt_succ _
  | @here A _ Z σ =>
    obtain ⟨_, _, _, _, _, _, k, w, y, _, u, v⟩ := h
    let F := lam (sort e) (app (var 2) (sort e))
    have t : (seven e).sub (lift (NormalTelescope.tail σ)) = app (var 0) (sh F) := by
      simp only [seven, sh, SortArgument.five, sub, ren, lift, Tm.under, NormalTelescope.tail, d]
      rfl
    have n : NF (app (var 0) (sh F)) :=
      .app .var (.lam .sort (.app .var .sort (by intro _ _ e; cases e))) (by intro _ _ e; cases e)
    rw [t] at k
    cases n.frozen k
    exact (v ⟨_, .refl, last y w u⟩).elim

/-- The supplier causing a redex inside the failed declaration
    comes from the closed prefix. The failed actual is not the final k. -/
theorem indices (z : NormalTelescope.Tel P Z) (d : NormalTelescope.Blocks P Z Γ σ)
    (g : 2 ≤ Γ.length) (p : Position Z σ (seven e) id i T b L')
    (h : Obstruction P Γ (σ i) (T.sub σ) b) :
    0 < i ∧ (∃ j L m, i < j ∧ Γ.length ≤ j ∧ j < Z.length ∧
      Demand.Uses j T ∧ σ j = lam L m) :=
  ⟨earlier (d.fixed g) p h, h.older z d p.lookup⟩

end FrontierResearch.VisibleArgument
