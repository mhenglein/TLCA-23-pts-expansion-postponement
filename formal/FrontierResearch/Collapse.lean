import FrontierResearch.Ranks

namespace FrontierResearch.Collapse
open Tm Regular
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {m n T : Tm S} {v w : Tm Unit} {k : Mode}

/-- Keep all constructors and binding information. Forget only sort names. -/
def erase : Tm S → Tm Unit
  | var i => var i
  | sort _ => sort ()
  | pi A B => pi (erase A) (erase B)
  | lam A b => lam (erase A) (erase b)
  | app f a => app (erase f) (erase a)

def Reflects (P : Spec S) : Prop :=
  ∀ {Γ m T U}, D P Γ m T → R Delay.P (Γ.map erase) (erase m) U →
    ∃ V, R P Γ m V ∧ Conv V T ∧ erase V = U

theorem renames (m : Tm S) (ρ : Nat → Nat) :
    erase (m.ren ρ) = (erase m).ren ρ := by
  induction m generalizing ρ <;> simp only [ren, erase, *]

theorem substitutes (m : Tm S) (σ : Nat → Tm S) :
    erase (m.sub σ) = (erase m).sub (fun i => erase (σ i)) := by
  have e (σ : Nat → Tm S) :
      (fun i => erase (lift σ i)) = lift (fun i => erase (σ i)) := by
    funext i; cases i with
    | zero => rfl
    | succ => exact renames _ _
  induction m generalizing σ <;> simp only [sub, erase, *]

theorem instanceEq (b a : Tm S) : erase (b.inst a) = (erase b).inst (erase a) := by
  have e : (fun i => erase (single a i)) = single (erase a) := by
    funext i; cases i <;> rfl
  rw [inst, substitutes, e]; rfl

theorem reduces (r : Red m n) : Red (erase m) (erase n) := by
  induction r with
  | refl => exact .refl
  | trans _ _ i j => exact .trans i j
  | beta => rw [instanceEq]; exact .beta
  | pi _ _ i j => exact .pi i j
  | lam _ _ i j => exact .lam i j
  | app _ _ i j => exact .app i j

theorem converts (r : Conv m n) : Conv (erase m) (erase n) := by
  obtain ⟨_, p, q⟩ := r.join
  exact .trans (.red (reduces p)) (.symm (.red (reduces q)))

theorem typing (h : Has P k Γ m T) :
    Has Delay.P k (Γ.map erase) (erase m) (erase T) := by
  induction h with
  | ax => exact .ax trivial
  | start _ i => rw [renames]; exact .start i
  | wk _ _ i j => rw [renames, renames]; exact .wk i j
  | prod _ _ _ i j => exact .prod i j trivial
  | abs _ _ i j => exact .abs i j
  | app _ _ i j => rw [instanceEq]; exact .app i j
  | conv e _ _ c i j => exact .conv e i j (converts c)
  | reduce e _ r i => exact .reduce e i (reduces r)

theorem pull (r : Red v w) (e : erase m = v) :
    ∃ n, Red m n ∧ erase n = w := by
  induction r generalizing m with
  | refl => exact ⟨_, .refl, e⟩
  | trans _ _ i j =>
    obtain ⟨_, p, g⟩ := i e
    obtain ⟨_, q, k⟩ := j g
    exact ⟨_, p.trans q, k⟩
  | beta =>
    cases m with
    | app f a =>
      change app (erase f) (erase a) = _ at e
      obtain ⟨h, z⟩ := Tm.app.inj e
      cases f with
      | lam A b =>
        change lam _ _ = _ at h
        exact ⟨_, .beta, by rw [instanceEq, (Tm.lam.inj h).2, z]⟩
      | _ => cases h
    | _ => cases e
  | pi _ _ i j =>
    cases m with
    | pi A B =>
      change pi _ _ = _ at e
      obtain ⟨_, p, g⟩ := i (Tm.pi.inj e).1
      obtain ⟨_, q, k⟩ := j (Tm.pi.inj e).2
      exact ⟨_, .pi p q, by rw [erase, g, k]⟩
    | _ => cases e
  | lam _ _ i j =>
    cases m with
    | lam A b =>
      change lam _ _ = _ at e
      obtain ⟨_, p, g⟩ := i (Tm.lam.inj e).1
      obtain ⟨_, q, k⟩ := j (Tm.lam.inj e).2
      exact ⟨_, .lam p q, by rw [erase, g, k]⟩
    | _ => cases e
  | app _ _ i j =>
    cases m with
    | app f a =>
      change app _ _ = _ at e
      obtain ⟨_, p, g⟩ := i (Tm.app.inj e).1
      obtain ⟨_, q, k⟩ := j (Tm.app.inj e).2
      exact ⟨_, .app p q, by rw [erase, g, k]⟩
    | _ => cases e

theorem transfer (h : Reflects P) (ep : EP Delay.P) : EP P := by
  apply Repair.finish
  intro Γ m T g
  obtain ⟨_, _, d⟩ := Repair.drop (ep _ _ _ (typing g))
  obtain ⟨_, k, c, _⟩ := h g d
  obtain ⟨_, p, q⟩ := c.join
  exact ⟨_, q, .reduce rfl k p⟩

end FrontierResearch.Collapse
