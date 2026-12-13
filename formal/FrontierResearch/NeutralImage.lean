import FrontierResearch.GapTerm

namespace FrontierResearch.NeutralImage
open Tm Regular Spines
universe u
variable {S : Type u} {m A b B : Tm S} {σ : Nat → Tm S}

/-- No image can ever expose a lambda. Products are allowed. -/
def SafeMap (σ : Nat → Tm S) := ∀ i, Stuck (σ i)

private def NoLam (σ : Nat → Tm S) := ∀ i A b, σ i ≠ lam A b

private theorem underBinder (h : NoLam σ) : NoLam (lift σ) := by
  rintro (_ | i) A b e
  · cases e
  · simp only [lift] at e
    cases w : σ i with
    | lam => exact h _ _ _ w
    | _ => rw [w] at e; cases e

/-- Only a bare variable in function position can give an extra
    redex. For a single development we need only a syntactic check. -/
private theorem commute (m : Tm S) (h : NoLam σ) :
    dev (m.sub σ) = (dev m).sub (fun i => dev (σ i)) := by
  have up (τ : Nat → Tm S) : lift (fun i => dev (τ i)) = fun i => dev (lift τ i) := by
    funext i
    cases i with
    | zero => rfl
    | succ => exact (Development.renames _ _).symm
  induction m generalizing σ with
  | var | sort => rfl
  | pi _ _ i j | lam _ _ i j =>
    simp only [dev, sub, i h, j (underBinder h), up]
  | app f a i j =>
    cases f with
    | lam L b =>
      have hb : dev (b.sub (lift σ)) = (dev b).sub (lift (fun n => dev (σ n))) :=
        (Tm.lam.inj (i h)).2
      simp only [dev, sub, hb, j h, sub_inst]
    | var k =>
      change dev (app (σ k) _) = app (dev (σ k)) _
      cases e : σ k with
      | lam => exact (h _ _ _ e).elim
      | _ => simp only [dev, j h]
    | _ => specialize i h; simp only [sub, dev] at i ⊢; simp only [i, j h]

theorem rounds (h : SafeMap σ) (k : Nat) (m : Tm S) :
    Delay.advance k (m.sub σ) = (Delay.advance k m).sub (fun i => Delay.advance k (σ i)) := by
  induction k generalizing m σ with
  | zero => rfl
  | succ _ ih =>
    have n : NoLam σ := by
      intro i A b e
      exact h i (e ▸ Red.refl : Red (σ i) (lam A b))
    have v : SafeMap (fun i => dev (σ i)) :=
      fun i _ _ p => h i ((Par.id _).triangle.red.trans p)
    rw [Delay.advance, commute m n, ih v]
    rfl

theorem reflect (h : SafeMap σ) (p : Red (m.sub σ) (lam A b)) :
    ∃ L c, Red m (lam L c) := by
  obtain ⟨k, q⟩ := Parallel.count p
  obtain ⟨_, _, e, _, _⟩ := Root.fromLam (Delay.bound q)
  rw [rounds h] at e
  have r : Red m (Delay.advance k m) := Budget.later (Nat.zero_le k) m
  cases w : Delay.advance k m with
  | lam => rw [w] at r; exact ⟨_, _, r⟩
  | var i =>
    rw [w, sub] at e
    have s : Red (σ i) (Delay.advance k (σ i)) := Budget.later (Nat.zero_le k) _
    rw [e] at s
    exact (h i s).elim
  | _ => rw [w] at e; cases e

def ToPi (m : Tm S) := ∃ A B, Red m (pi A B)

/-- A product may come from an image, but then the original term
    itself must reach the corresponding variable. -/
theorem product (h : SafeMap σ) (p : ToPi (m.sub σ)) :
    ToPi m ∨ ∃ i, Red m (var i) ∧ ToPi (σ i) := by
  obtain ⟨_, _, p⟩ := p
  obtain ⟨k, q⟩ := Parallel.count p
  obtain ⟨_, _, e, _, _⟩ := (Delay.bound q).pi_inv
  rw [rounds h] at e
  have r : Red m (Delay.advance k m) := Budget.later (Nat.zero_le k) m
  cases w : Delay.advance k m with
  | pi => rw [w] at r; exact .inl ⟨_, _, r⟩
  | var i =>
    rw [w, sub] at e
    have s : Red (σ i) (Delay.advance k (σ i)) := Budget.later (Nat.zero_le k) _
    rw [e] at s
    rw [w] at r
    exact .inr ⟨i, r, _, _, s⟩
  | _ => rw [w] at e; cases e

end FrontierResearch.NeutralImage
