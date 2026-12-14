import FrontierResearch.LastCallFinal

namespace FrontierResearch.SortInputs
open Tm Regular
open ExtraArgument.Fixed (NonLam)
open ContextStep (sh)
open NormalReturn (up notLambda)
open SortWitness (NoPi)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {p s : S}
  {A B T U f g b c a m n w : Tm S} {σ : Nat → Tm S} {ρ : Nat → Nat} {i j : Nat}
  {k l : Nat → Bool}

/-- At most i syntactically leading lambdas. -/
inductive Bound : Nat → Tm S → Prop where
  | stop {i m : _} : NonLam m → Bound i m
  | more {i A b : _} : Bound i b → Bound (i+1) (lam A b)

theorem Bound.ren (h : Bound i m) (ρ : Nat → Nat) : Bound i (m.ren ρ) := by
  induction h generalizing ρ with
  | stop n => exact .stop (NonLam.ren n _)
  | more _ j => exact .more (j _)

theorem Bound.sub (h : Bound i m) (v : ∀ j, NonLam (σ j)) : Bound i (m.sub σ) := by
  induction h generalizing σ with
  | @stop i m n =>
    cases m with
    | var => exact .stop (v _)
    | lam => exact (n rfl).elim
    | _ => exact .stop (by intro _ _ w; cases w)
  | more _ g =>
    apply Bound.more
    apply g
    rintro (_|j)
    · intro _ _ w; cases w
    · exact NonLam.ren (v j) _

theorem Bound.inst (h : Bound i b) (v : NonLam a) : Bound i (b.inst a) := by
  apply h.sub
  rintro (_|j)
  · exact v
  · intro _ _ w; cases w

/-- At least i literal domains, with an unrestricted dependent result. -/
inductive Row : Nat → Tm S → Prop where
  | done {T : Tm S} : Row 0 T
  | step {i B s : _} : Row i B → Row (i+1) (pi (sort s) B)

theorem Row.red (h : Row i T) (r : Red T U) : Row i U := by
  induction h generalizing U with
  | done => exact .done
  | step _ j =>
    obtain ⟨_, _, rfl, k, l⟩ := r.pi_inv
    cases k.fromSort
    exact .step (j l)

theorem Row.sub (h : Row i T) (σ : Nat → Tm S) : Row i (T.sub σ) := by
  induction h generalizing σ with
  | done => exact .done
  | step _ j => exact .step (j _)

theorem Row.ren (h : Row i T) (ρ : Nat → Nat) : Row i (T.ren ρ) := by
  rw [ren_as_sub]
  exact h.sub _

/-- Exactly i leading products even up to conversion. -/
inductive Whole : Nat → Tm S → Prop where
  | last {T : Tm S} : NoPi T → Whole 0 T
  | step {i B s : _} : Whole i B → Whole (i+1) (pi (sort s) B)

theorem Whole.row (h : Whole i T) : Row i T := by
  induction h with
  | last => exact .done
  | step _ j => exact .step j

theorem Whole.red (h : Whole i T) (r : Red T U) : Whole i U := by
  induction h generalizing U with
  | last n => exact .last fun w => n (r.trans w)
  | step _ j =>
    obtain ⟨_, _, rfl, k, l⟩ := r.pi_inv
    cases k.fromSort
    exact .step (j l)

theorem Whole.up (h : Whole i T) : Whole i (sh T) := by
  have a (f g : Nat → Nat) (l : ∀ j, g (f j) = j) : Whole i (T.ren f) := by
    induction h generalizing f g with
    | last p =>
      apply Whole.last
      intro A B r
      have k := r.ren g
      rw [ren_ren, show (fun i => g (f i)) = id from funext l, Spines.renId] at k
      exact p k
    | step _ j =>
      apply Whole.step
      apply j _ (under g)
      rintro (_|k)
      · rfl
      · rw [under, under, l]
  exact a Nat.succ Nat.pred fun _ => rfl

theorem Whole.bound (h : Whole i T) (x : D P Γ m U) (c : Conv U T) : Bound i m := by
  induction h generalizing Γ m U with
  | last n => exact .stop (notLambda (SortWitness.transferPi n c.symm) x)
  | step _ j =>
    cases m with
    | lam =>
      cases Uniqueness.view x with
      | abs y _ g => exact .more (j y (Uniqueness.piParts (g.trans c)).2)
    | _ => exact .stop (by intro _ _ w; cases w)

end FrontierResearch.SortInputs
