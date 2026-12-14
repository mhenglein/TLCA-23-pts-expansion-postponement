import FrontierResearch.ClosedReturnCriterion

namespace FrontierResearch.ClosedReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalTelescope (Tel Supply Blocks Rules tail)
open LambdaInput (Cofinal)
open NormalTelescope (prod feed skip dummy system)
open NormalReturn (arr)

open NormalTelescope (seven sevenNF sevenFixed Seven)
variable {lo : Nat}

/-- All the local declarations appear as product domains.
    The final body has exactly seven nodes and cannot reduce. -/
def ClosedSeven (P : Spec S) (e : S) (lo : Nat) :=
  ∀ {Z Δ σ}, lo < (Δ : List (Tm S)).length → 2 ≤ Δ.length →
    Tel P Z → Tel P (Δ ++ Z) → R P (Δ ++ Z) (seven e) (sort e) →
    R P Z (prod Δ (seven e)) (sort e) → NF (prod Δ (seven e)) →
    Supply P Z [] σ → Cofinal P [] ((prod Δ (seven e)).sub σ)

theorem appendLast (Δ : List (Tm S)) (X m : Tm S) :
    prod (Δ ++ [X]) m = pi X (prod Δ m) := by
  induction Δ generalizing m with
  | nil => rfl
  | cons _ _ i => exact i _

theorem sealAll (r : Rules P e) (h : ClosedSeven P e lo) (z : Tel P Z)
    (b : Blocks P Z Γ σ) (w : Tel P (Δ ++ Z)) (m : R P (Δ ++ Z) (seven e) (sort e))
    (x : R P Z (prod Δ (seven e)) (sort e))
    (n : NF (prod Δ (seven e))) (l : lo < Γ.length + Δ.length) (k : 2 ≤ Γ.length + Δ.length) :
    Cofinal P Γ ((prod Δ (seven e)).sub σ) := by
  induction b generalizing Δ with
  | base d => exact h (by simpa using l) (by simpa using k) z w m x n d
  | @more _ _ _ X _ _ _ y c j =>
    cases z with
    | cons z a u =>
      have t := j (Δ := Δ ++ [X]) z
      rw [appendLast, List.append_assoc, List.singleton_append] at t
      exact reopen (t w m (.prod u x (r.rule _)) (.pi a n)
        (by simp only [List.length_cons, List.length_append, List.length_nil] at *; omega)
        (by simp only [List.length_cons, List.length_append, List.length_nil] at *; omega)) y c

theorem openSeven (r : Rules P e) (h : ClosedSeven P e lo) : Seven P e lo := by
  intro Z Γ σ W V z d l x
  have w := sealAll r h z d (Δ := []) z x x (sevenNF e) l (Nat.succ_le_succ (Nat.succ_pos _))
  obtain ⟨_, _, t, y⟩ := w .refl
  rw [prod, sevenFixed d] at t
  cases (sevenNF e).frozen t
  exact ⟨_, y⟩

theorem fromClosed (h : Closed P e) : ClosedSeven P e lo :=
  fun _ _ z _ _ x n d => h z x n d

theorem universalSeven (lo : Nat) :
    (∀ (I : Type u) (Q : Spec I), EP Q) ↔ ClosedSeven system none lo :=
  ⟨fun p => fromClosed (universal.mp p), fun h => (NormalTelescope.universalSeven lo).mpr
    (openSeven NormalTelescope.rules h)⟩

theorem singleSeven (lo : Nat) : EP Delay.P ↔ ClosedSeven Delay.P () lo :=
  ⟨fun p => fromClosed (single.mp p), fun h => (NormalTelescope.singleSeven lo).mpr
    (openSeven NormalTelescope.starRules h)⟩


end FrontierResearch.ClosedReturn
