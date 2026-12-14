import FrontierResearch.NormalReturnCriterion
import FrontierResearch.SortArgumentTest

namespace FrontierResearch.NormalTelescope
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j : Nat}

structure Rules (P : Spec S) (e : S) : Prop extends ContextInput.Rules P e where
  left : ∀ s, P.rule e s e

/-- Each declaration is normal and R-sorted in its own prefix. -/
inductive Tel (P : Spec S) : List (Tm S) → Prop where
  | nil : Tel P []
  | cons {Γ : List (Tm S)} {A : Tm S} {s : S} :
      Tel P Γ → NF A → R P Γ A (sort s) → Tel P (A :: Γ)

theorem Tel.valid (h : Tel P Γ) : Valid P .only Γ := by
  induction h with
  | nil => exact ⟨fun x => .ax x, fun x => by cases x⟩
  | cons _ _ d i => exact i.extend d

/-- Agreement on all valid indices suffices. Generalizes the
    single-sort scope argument of TypeEquation. -/
theorem scope {k} (h : Has P k Γ m T) (σ τ : Nat → Tm S)
    (e : ∀ i, i < Γ.length → σ i = τ i) : m.sub σ = m.sub τ := by
  have up {Γ : List (Tm S)} {σ τ : Nat → Tm S} (e : ∀ i, i < Γ.length → σ i = τ i)
      (X : Tm S) : ∀ i, i < (X :: Γ).length → lift σ i = lift τ i := by
    intro i h
    cases i with
    | zero => rfl
    | succ i => rw [lift, lift, e i (Nat.lt_of_succ_lt_succ h)]
  induction h generalizing σ τ with
  | ax => rfl
  | start => exact e 0 (Nat.zero_lt_succ _)
  | wk _ _ ih _ =>
    rw [sub_ren, sub_ren]
    exact ih _ _ (fun i h => e _ (Nat.succ_lt_succ h))
  | prod _ _ _ i j => rw [sub, sub, i σ τ e, j _ _ (up e _)]
  | abs _ _ i j =>
    have g := j σ τ e
    rw [sub, sub] at g
    rw [sub, sub, (Tm.pi.inj g).1, i _ _ (up e _)]
  | app _ _ i j => rw [sub, sub, i σ τ e, j σ τ e]
  | conv _ _ _ _ i _ | reduce _ _ _ i => exact i _ _ e

theorem closed (h : R P [] m T) (σ : Nat → Tm S) : m.sub σ = m :=
  (scope h σ var (by intro i g; cases g)).trans (sub_id m)

theorem closedRen (h : R P [] m T) (ρ : Nat → Nat) : m.ren ρ = m := by
  rw [ren_as_sub, closed h]

theorem anywhere (h : R P [] m T) (v : Valid P .only Γ) : R P Γ m T := by
  have g := transport h (σ := var) (Δ := Γ) ⟨v, fun l => by cases l⟩
  rwa [sub_id, sub_id] at g

def prod : List (Tm S) → Tm S → Tm S
  | [], m => m
  | A :: Z, m => prod Z (pi A m)

def abs : List (Tm S) → Tm S → Tm S
  | [], m => m
  | A :: Z, m => abs Z (lam A m)

def tail (σ : Nat → Tm S) (i : Nat) := σ (i+1)
def skip (Z : List (Tm S)) (σ : Nat → Tm S) (i : Nat) := σ (i+Z.length)

/-- The newest parameter (index zero) is consumed last. -/
def feed : List (Tm S) → (Nat → Tm S) → Tm S → Tm S
  | [], _, f => f
  | _ :: Z, σ, f => app (feed Z (tail σ) f) (σ 0)

theorem finish (B : Tm S) (σ : Nat → Tm S) :
    (B.sub (lift (tail σ))).inst (σ 0) = B.sub σ := by
  rw [inst, sub_sub]
  apply congrArg (fun f => B.sub f)
  funext i
  cases i with
  | zero => rfl
  | succ i => exact inst_ren_succ _ _

theorem feedRen (Z : List (Tm S)) (σ : Nat → Tm S) (f : Tm S) (ρ : Nat → Nat) :
    (feed Z σ f).ren ρ = feed Z (fun i => (σ i).ren ρ) (f.ren ρ) := by
  induction Z generalizing σ with
  | nil => rfl
  | cons _ _ i => rw [feed, ren, i]; rfl

theorem feedSub (Z : List (Tm S)) (σ : Nat → Tm S) (f : Tm S) (τ : Nat → Tm S) :
    (feed Z σ f).sub τ = feed Z (fun i => (σ i).sub τ) (f.sub τ) := by
  induction Z generalizing σ with
  | nil => rfl
  | cons _ _ i => rw [feed, sub, i]; rfl

theorem feedRed (Z : List (Tm S)) (σ : Nat → Tm S) (r : Red f g) :
    Red (feed Z σ f) (feed Z σ g) := by
  induction Z generalizing σ with
  | nil => exact r
  | cons _ _ i => exact .app (i _) .refl

theorem beta (Z : List (Tm S)) (σ : Nat → Tm S) (m : Tm S) :
    Red (feed Z σ ((abs Z m).sub (skip Z σ))) (m.sub σ) := by
  induction Z generalizing σ m with
  | nil => exact .refl
  | cons A Z i =>
    have h := i (tail σ) (lam A m)
    rw [sub] at h
    exact ((Red.app h .refl).trans .beta).trans (by rw [finish]; exact .refl)

theorem Tel.normalProd (z : Tel P Z) (v : NF T) : NF (prod Z T) := by
  induction z generalizing T with
  | nil => exact v
  | cons _ x _ i => exact i (.pi x v)

theorem Tel.normalAbs (z : Tel P Z) (v : NF m) : NF (abs Z m) := by
  induction z generalizing m with
  | nil => exact v
  | cons _ x _ i => exact i (.lam x v)

theorem closeProd (r : Rules P e) (z : Tel P Z) (g : R P Z T (sort e)) :
    R P [] (prod Z T) (sort e) := by
  induction z generalizing T with
  | nil => exact g
  | cons _ _ x i => exact i (.prod x g (r.rule _))

theorem closeAbs (r : Rules P e) (z : Tel P Z) (d : R P Z m T) (g : R P Z T (sort e)) :
    R P [] (abs Z m) (prod Z T) := by
  induction z generalizing m T with
  | nil => exact d
  | cons _ _ x i =>
    have y := Has.prod x g (r.rule _)
    exact i (.abs d y) y

end FrontierResearch.NormalTelescope
