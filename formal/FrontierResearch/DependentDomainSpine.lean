import FrontierResearch.DependentDomainTwice

namespace FrontierResearch.DependentDomain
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
open SupplyReturn (Raised Suffix Right layer LayerMap)
open SortWitness (NoPi NoSort)
variable {F G : Tm S → Prop} {o h : Nat}

open DependentTransport (Matchable)
open NormalTelescope (abs)

/-- In declaration order only the second actual can cause a
    mismatch on the second development of a normal spine. -/
def Second (P : Spec S) (Z : List (Tm S)) (σ : Nat → Tm S) (f : Tm S) :=
  2 ≤ Z.length → ∀ {A b}, dev (app f (σ (Z.length - 1))) = lam A b →
    Fit P [] (σ (Z.length - 2)) (dev A)

theorem Second.older (u : Second P (A :: Z) σ f) : Second P Z (tail σ) f := by
  intro l B b k
  have d := u (by simp; omega) (A := B) (b := b)
  simp only [List.length_cons] at d
  unfold NormalTelescope.tail at *
  rw [show Z.length - 1 + 1 = Z.length + 1 - 1 by omega] at k
  rw [show Z.length - 2 + 1 = Z.length + 1 - 2 by omega]
  exact d k

theorem twice (v : NF f) (d : Supply P Z [] σ) (h : Second P Z σ f)
    (x : R P [] (feed Z σ f) T) : Matchable P [] (dev (dev (feed Z σ f))) T := by
  induction Z generalizing σ T with
  | nil =>
    rw [feed, fixed v, fixed v]
    exact .exact x
  | cons A Z i =>
    cases Z with
    | nil => exact firstCall v (d.nf 0 (Nat.zero_lt_succ _)) x
    | cons B Z =>
      rw [feed] at x ⊢
      refine laterCall (d.nf 0 (Nat.zero_lt_succ _)) (by intro _ _ e; cases e) x
        (fun y => i d.older (Second.older h) y) ?_
      intro D b e
      cases Z with
      | nil => exact h (Nat.le_refl 2) e
      | cons => cases e

theorem twoLambdas (l : 2 ≤ Z.length) (E : Tm S) :
    ∃ A B b, abs Z E = lam A (lam B b) := by
  induction Z generalizing E with
  | nil => simp at l
  | cons A Z i =>
    cases Z with
    | nil => simp at l
    | cons B Z =>
      cases Z with
      | nil => exact ⟨_, _, _, rfl⟩
      | cons => exact i (Nat.succ_le_succ (Nat.succ_pos _)) _

theorem secondAbs (n : NF (abs Z E)) (d : Supply P Z [] σ)
    (h : 2 ≤ Z.length → ∀ {A B b}, abs Z E = lam A (lam B b) →
      Fit P [] (σ (Z.length - 2)) (dev (B.inst (σ (Z.length - 1))))) :
    Second P Z σ (abs Z E) := by
  intro l X m q
  obtain ⟨A, B, b, e⟩ := twoLambdas l E
  have y := h l e
  rw [e] at q n
  cases n with
  | lam _ v =>
    change (dev (lam B b)).inst (dev (σ (Z.length - 1))) = lam X m at q
    rw [fixed v, fixed (d.nf _ (by omega))] at q
    cases q
    exact y


end FrontierResearch.DependentDomain
