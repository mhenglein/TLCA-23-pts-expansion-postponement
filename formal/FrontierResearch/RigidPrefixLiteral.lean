import FrontierResearch.RigidPrefixBoundary

namespace FrontierResearch.RigidPrefix
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Rules Tel Supply closed tail anywhere abs skip closeAbs seven)
open HeadCall (CanType)
open ExtraArgument.Fixed (NF)
open InteriorSupply (ann inner residual)
open Penultimate (Seed)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e t : S} {A U W F : Tm S}
  {u v a b f h n r w x y z : Tm S} {σ : Nat → Tm S} {i j : Nat}

/-- Traverse from the last stage backwards. Stop when the full
    remaining abstraction first has a typing again. -/
theorem adjacent (Q : List (Tm S) → Prop) (x : Q (Δ ++ Ξ)) (y : ¬ Q Δ) :
    ∃ U A W, Δ ++ Ξ = U ++ A :: W ∧ Q (U ++ [A]) ∧ ¬ Q U := by
  induction Ξ generalizing Δ with
  | nil => exact (y (by simpa using x)).elim
  | cons A Ξ i =>
    by_cases t : Q (Δ ++ [A])
    · exact ⟨_, _, _, rfl, t, y⟩
    rw [← List.singleton_append, ← List.append_assoc] at x ⊢
    exact i x t

theorem select (r : Rules P e) (h : Seed P e Z Γ σ) :
    ∃ Δ A Ξ, Z = Δ ++ A :: Ξ ∧ Literal P Γ Δ σ A (seven e) := by
  let Q := fun Δ => CanType P Γ (residual Δ σ (seven e))
  have x : Q ([] ++ Z) := by
    have j := closeAbs r h.tel h.sorted (h.tel.valid.sorts r.ax)
    change CanType P Γ ((abs Z (seven e)).sub (skip Z σ))
    rw [closed j]
    exact ⟨_, anywhere j h.blocks.supply.valid⟩
  have y : ¬ Q [] := by
    change ¬ CanType P Γ ((seven e).sub σ)
    rw [h.same]
    exact h.lost
  obtain ⟨Δ, A, Ξ, eq, u, v⟩ := adjacent Q x y
  change Z = _ at eq
  exact ⟨_, _, _, eq, literal (eq ▸ h.blocks.supply : Supply P (Δ ++ A :: Ξ) Γ σ) u v⟩

theorem positive (h : Literal P Γ Δ σ A (seven e)) (x : σ 1 = var 1) : 0 < Δ.length := by
  cases Δ with
  | cons => exact Nat.zero_lt_succ _
  | nil =>
    obtain ⟨⟨_, u⟩, n, _⟩ := h
    let F := lam (sort e) (app (var 2) (sort e))
    have t : inner [] σ (seven e) = app (var 0) (sh F) := by
      change (seven e).sub (lift (tail σ)) = _
      simp only [seven, sh, SortArgument.five, sub, ren, lift, Tm.under, NormalTelescope.tail, x]
      rfl
    rw [t] at u n
    obtain ⟨_, _, f, a, _⟩ := Pair.appInv u
    obtain ⟨_, _, r, b, _⟩ := Repair.generation f
    obtain ⟨_, _, eq, v, _⟩ := r.pi_inv
    cases eq
    exact (n (VisibleArgument.last a v b)).elim

theorem older (h : Literal P Γ Δ σ A (seven e)) (z : Tel P (Δ ++ A :: Ξ)) : Ξ ≠ [] := by
  rintro rfl
  obtain ⟨_, _, ⟨_, r, _⟩⟩ := h
  have n : NF (ann Δ σ A) := by
    obtain ⟨_, _, v⟩ := DomainDescent.earlier z
    have w := (InteriorSupply.nfAt z (NormalTelescope.sevenNF e)).1
    unfold ann
    rw [closed v]
    exact w
  exact r.block ((n.frozen r.path) ▸ Fits.same)

end FrontierResearch.RigidPrefix
