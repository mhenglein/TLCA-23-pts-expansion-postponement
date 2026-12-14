import FrontierResearch.RigidPrefixWeight

namespace FrontierResearch.RigidPrefix
open Tm Regular
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {e t : S} {A B : Tm S} {u a b d f g h m n r w x y : Tm S}
  {σ : Nat → Tm S} {i j k l : Nat}

/-- An occurrence of i in the source, counting only charges still
    present on its path after the substitution. -/
inductive Visit (P : Spec S) : Nat → (Nat → Tm S) → Nat → Tm S → Nat → Prop
  | var {l σ i : _} : Visit P l σ i (var i) 0
  | fn {l σ i f a j : _} : Visit P l σ i f j → Visit P l σ i (app f a) j
  | arg {l σ i f a j : _} : Visit P l σ i a j → Visit P l σ i (app f a) j
  | dom {l σ i A B j : _} : Visit P l σ i A j → Visit P l σ i (pi A B) j
  | cod {l σ i A B j : _} : Visit P (l+1) (lift σ) (i+1) B j → Visit P l σ i (pi A B) j
  | ann {l σ i A b j : _} : Visit P l σ i A j →
      Visit P l σ i (lam A b) (j + charge P l (A.sub σ))
  | body {l σ i A b j : _} : Visit P (l+1) (lift σ) (i+1) b j → Visit P l σ i (lam A b) j

def Gain (P : Spec S) (l : Nat) (σ : Nat → Tm S) (m : Tm S) (n : Nat) :=
  ∃ i j, Visit P l σ i m j ∧ 0 < weight P l (σ i) ∧ n ≤ weight P l (σ i) + j

theorem Gain.down (h : Gain P (l+1) (lift σ) m i) :
    ∃ r j, Visit P (l+1) (lift σ) (r+1) m j ∧ 0 < weight P l (σ r) ∧
      i ≤ weight P l (σ r) + j := by
  obtain ⟨r, j, g, e, h⟩ := h
  cases r with
  | zero => cases e
  | succ r =>
    have w := shift P l (σ r)
    change 0 < weight P (l+1) (sh (σ r)) at e
    change i ≤ weight P (l+1) (sh (σ r)) + j at h
    exact ⟨_, _, g, by omega, by omega⟩

theorem rising (g : Fixes k l σ) (h : weight P k m < weight P l (m.sub σ)) :
    Gain P l σ m (weight P l (m.sub σ)) := by
  induction m generalizing k l σ with
  | var i => exact ⟨_, _, .var, h, Nat.le_refl _⟩
  | sort => exact (Nat.lt_irrefl _ h).elim
  | app f a i j =>
    rw [sub, weight] at h ⊢
    rw [weight] at h
    by_cases d : weight P l (a.sub σ) ≤ weight P l (f.sub σ)
    · obtain ⟨_, _, u, x, y⟩ := i g (by omega)
      exact ⟨_, _, .fn u, x, by omega⟩
    obtain ⟨_, _, u, x, y⟩ := j g (by omega)
    exact ⟨_, _, .arg u, x, by omega⟩
  | pi A B i j =>
    rw [sub, weight] at h ⊢
    rw [weight] at h
    by_cases d : weight P (l+1) (B.sub (lift σ)) ≤ weight P l (A.sub σ)
    · obtain ⟨_, _, u, x, y⟩ := i g (by omega)
      exact ⟨_, _, .dom u, x, by omega⟩
    obtain ⟨_, _, u, x, y⟩ := (j g.up (by omega)).down
    exact ⟨_, _, .cod u, x, by omega⟩
  | lam A b i j =>
    rw [sub, weight] at h ⊢
    rw [weight] at h
    by_cases d : weight P (l+1) (b.sub (lift σ)) ≤ weight P l (A.sub σ) + charge P l (A.sub σ)
    · have t : charge P l (A.sub σ) ≤ charge P k A := lower fun w => w.move g
      obtain ⟨_, _, u, x, y⟩ := i g (by omega)
      exact ⟨_, _, .ann u, x, by omega⟩
    obtain ⟨_, _, u, x, y⟩ := (j g.up (by omega)).down
    exact ⟨_, _, .body u, x, by omega⟩

end FrontierResearch.RigidPrefix
