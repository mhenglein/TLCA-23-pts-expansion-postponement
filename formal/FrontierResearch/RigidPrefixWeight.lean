import FrontierResearch.RigidPrefixRepair

namespace FrontierResearch.RigidPrefix
open Tm Regular
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {e t : S} {A B X : Tm S} {u v a b f g h m w x y z : Tm S}
  {σ τ : Nat → Tm S} {i j k l : Nat}

/-- Count rejected lambda annotations on a path into domains.
    A visit to the body does not charge its binder. -/
noncomputable def charge (P : Spec S) (k : Nat) (A : Tm S) : Nat := by
  classical
  exact if Accept P k A then 0 else 1

theorem free (h : Accept P k A) : charge P k A = 0 := by
  classical
  unfold charge; split
  · rfl
  · contradiction

theorem paid (h : ¬ Accept P k A) : charge P k A = 1 := by
  classical
  exact if_neg h

theorem lower (f : Accept P k A → Accept P l X) : charge P l X ≤ charge P k A := by
  by_cases y : Accept P k A
  · rw [free y, free (f y)]; decide
  rw [paid y]
  by_cases z : Accept P l X
  · rw [free z]; decide
  rw [paid z]; decide

noncomputable def weight (P : Spec S) : Nat → Tm S → Nat
  | _, var _ | _, sort _ => 0
  | k, app f a => max (weight P k f) (weight P k a)
  | k, pi A B => max (weight P k A) (weight P (k+1) B)
  | k, lam A b => max (weight P k A + charge P k A) (weight P (k+1) b)

theorem zero (P : Spec S) (m : Tm S) (k : Nat) : weight P k m = 0 ↔ Covered P k m := by
  induction m generalizing k with
  | var => exact ⟨fun _ => .var, fun _ => rfl⟩
  | sort => exact ⟨fun _ => .sort, fun _ => rfl⟩
  | app f a i j =>
    rw [weight]
    constructor
    · intro t; exact .app ((i _).mp (by omega)) ((j _).mp (by omega))
    · intro h; cases h with
      | app y z => rw [(i _).mpr y, (j _).mpr z]; rfl
  | pi A B i j =>
    rw [weight]
    constructor
    · intro t; exact .pi ((i _).mp (by omega)) ((j _).mp (by omega))
    · intro h; cases h with
      | pi y z => rw [(i _).mpr y, (j _).mpr z]; rfl
  | lam A b i j =>
    rw [weight]
    constructor
    · intro t
      refine .lam ?_ ((i _).mp (by omega)) ((j _).mp (by omega))
      apply Classical.byContradiction
      intro h
      rw [paid h] at t
      omega
    · intro h; cases h with
      | lam x y z => rw [free x, (i _).mpr y, (j _).mpr z]; rfl

theorem both {x y z w : Nat} (u : x ≤ y) (v : z ≤ w) : max x z ≤ max y w := by omega

theorem renamed (P : Spec S) (f : Fixes k l σ) (g : ∀ i, ∃ j, σ i = var j) (m : Tm S) :
    weight P l (m.sub σ) ≤ weight P k m := by
  have up : ∀ {σ : Nat → Tm S}, (∀ i, ∃ j, σ i = var j) → ∀ i, ∃ j, lift σ i = var j := by
    intro τ x i
    cases i with
    | zero => exact ⟨_, rfl⟩
    | succ i =>
      obtain ⟨_, e⟩ := x i
      rw [lift, e]
      exact ⟨_, rfl⟩
  induction m generalizing k l σ with
  | var i => rw [sub, (g i).choose_spec]; exact Nat.le_refl _
  | sort => exact Nat.le_refl _
  | app _ _ i j => exact both (i f g) (j f g)
  | pi _ _ i j => exact both (i f g) (j f.up (up g))
  | lam A _ i j =>
    have h : charge P l (A.sub σ) ≤ charge P k A := lower fun w => w.move f
    exact both (Nat.add_le_add (i f g) h) (j f.up (up g))

theorem shift (P : Spec S) (k : Nat) (m : Tm S) :
    weight P (k+1) (sh m) ≤ weight P k m := by
  rw [sh, ren_as_sub]
  exact renamed P .wk (fun _ => ⟨_, rfl⟩) m

end FrontierResearch.RigidPrefix
