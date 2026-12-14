import FrontierResearch.PendingDomainTower

namespace FrontierResearch.PendingDomain
open Tm Regular
open ContextStep (sh)
open InteriorSupply (ann)
open RigidPrefix (Fixes Covered charge weight lower paid free)
universe u
variable {S : Type u} {P : Spec S} {e t : S} {A B : Tm S} {u a b f g h m w x : Tm S}
  {σ τ : Nat → Tm S} {i j k l : Nat} {Q : Nat → Tm S → Prop}

/-- Count all rejected lambda annotations. This distinguishes copying
    from increasing the weight of a single path. -/
noncomputable def count (P : Spec S) : Nat → Tm S → Nat
  | _, var _ | _, sort _ => 0
  | k, app f a => count P k f + count P k a
  | k, pi A B => count P k A + count P (k+1) B
  | k, lam A b => count P k A + charge P k A + count P (k+1) b

theorem none (h : Covered P k m) : count P k m = 0 := by
  induction h with
  | var | sort => rfl
  | app _ _ i j | pi _ _ i j => rw [count, i, j]
  | lam a _ _ i j => rw [count, i, j, free a]

theorem upper (P : Spec S) (k : Nat) (m : Tm S) : weight P k m ≤ count P k m := by
  induction m generalizing k with
  | var | sort => exact Nat.le_refl _
  | app _ _ i j => rw [weight, count]; have := i k; have := j k; omega
  | pi _ _ i j | lam _ _ i j => rw [weight, count]; have := i k; have := j (k+1); omega

theorem along (h : Find Q k m) (t : ∀ {i A}, Q i A → j < weight P i A + charge P i A) :
    j < weight P k m := by
  induction h with
  | root u => rw [weight, weight]; have := t u; omega
  | fn _ i | arg _ i | ann _ i | body _ i | dom _ i | cod _ i => rw [weight]; omega

theorem tall (h : Pending P i k m) : i ≤ weight P k m := by
  induction i generalizing k m with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    change i < weight P k m
    rw [Pending] at h
    apply along h
    rintro l D ⟨_, u, x⟩
    rw [paid u]
    exact Nat.succ_le_succ (ih x)

/-- Count all occurrences, including uses in types and under binders. -/
def uses : Nat → Tm S → Nat
  | i, var j => if j = i then 1 else 0
  | _, sort _ => 0
  | i, app f a => uses i f + uses i a
  | i, pi A B | i, lam A B => uses i A + uses (i+1) B

theorem renamed (P : Spec S) (f : Fixes k l σ) (g : ∀ i, ∃ j, σ i = var j) (m : Tm S) :
    count P l (m.sub σ) ≤ count P k m := by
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
  | app _ _ i j => exact Nat.add_le_add (i f g) (j f g)
  | pi _ _ i j => exact Nat.add_le_add (i f g) (j f.up (up g))
  | lam A _ i j =>
    have h : charge P l (A.sub σ) ≤ charge P k A := lower fun w => w.move f
    exact Nat.add_le_add (Nat.add_le_add (i f g) h) (j f.up (up g))

theorem shift (P : Spec S) (k : Nat) (m : Tm S) :
    count P (k+1) (sh m) ≤ count P k m := by
  rw [sh, ren_as_sub]
  exact renamed P .wk (fun _ => ⟨_, rfl⟩) m

end FrontierResearch.PendingDomain
