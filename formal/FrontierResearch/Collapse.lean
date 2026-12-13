import FrontierResearch.Ranks

namespace FrontierResearch.Collapse
open Tm Regular
universe u z
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {m n T : Tm S} {v w : Tm Unit} {k : Mode}

/-- Keep all constructors and binding information. Forget only sort names. -/
def paint {Z : Type z} (a : Z) : Tm S → Tm Z
  | var i => var i
  | sort _ => sort a
  | pi A B => pi (paint a A) (paint a B)
  | lam A b => lam (paint a A) (paint a b)
  | app f arg => app (paint a f) (paint a arg)

abbrev erase : Tm S → Tm Unit := paint ()

def Reflects (P : Spec S) : Prop :=
  ∀ {Γ m T U}, D P Γ m T → R Delay.P (Γ.map erase) (erase m) U →
    ∃ V, R P Γ m V ∧ Conv V T ∧ erase V = U

section
variable {Z : Type z} (o : Z)

theorem renames (m : Tm S) (ρ : Nat → Nat) :
    paint o (m.ren ρ) = (paint o m).ren ρ := by
  induction m generalizing ρ <;> simp only [ren, paint, *]

theorem substitutes (m : Tm S) (σ : Nat → Tm S) :
    paint o (m.sub σ) = (paint o m).sub (fun i => paint o (σ i)) := by
  have e (σ : Nat → Tm S) :
      (fun i => paint o (lift σ i)) = lift (fun i => paint o (σ i)) := by
    funext i; cases i with
    | zero => rfl
    | succ => exact renames o _ _
  induction m generalizing σ <;> simp only [sub, paint, *]

theorem instanceEq (b a : Tm S) : paint o (b.inst a) = (paint o b).inst (paint o a) := by
  have e : (fun i => paint o (single a i)) = single (paint o a) := by
    funext i; cases i <;> rfl
  rw [inst, substitutes, e]; rfl

theorem reduces (r : Red m n) : Red (paint o m) (paint o n) := by
  induction r with
  | refl => exact .refl
  | trans _ _ i j => exact .trans i j
  | beta => rw [instanceEq]; exact .beta
  | pi _ _ i j => exact .pi i j
  | lam _ _ i j => exact .lam i j
  | app _ _ i j => exact .app i j

theorem converts (r : Conv m n) : Conv (paint o m) (paint o n) := by
  obtain ⟨_, p, q⟩ := r.join
  exact .trans (.red (reduces o p)) (.symm (.red (reduces o q)))

theorem intoSort {Q : Spec Z} (ax : Q.ax o o) (ru : Q.rule o o o) (h : Has P k Γ m T) :
    Has Q k (Γ.map (paint o)) (paint o m) (paint o T) := by
  induction h with
  | ax => exact .ax ax
  | start _ i => rw [renames]; exact .start i
  | wk _ _ i j => rw [renames, renames]; exact .wk i j
  | prod _ _ _ i j => exact .prod i j ru
  | abs _ _ i j => exact .abs i j
  | app _ _ i j => rw [instanceEq]; exact .app i j
  | conv e _ _ c i j => exact .conv e i j (converts o c)
  | reduce e _ r i => exact .reduce e i (reduces o r)

end

theorem typing (h : Has P k Γ m T) :
    Has Delay.P k (Γ.map erase) (erase m) (erase T) :=
  intoSort () trivial trivial h

private theorem recover (o : S) (m : Tm Unit) : erase (paint o m) = m := by
  induction m <;> simp only [erase, paint, *] <;> rfl

/-- A self-typed sort with its diagonal rule contains the one-sort problem,
    even if the larger system uses extra sorts in its derivations. -/
theorem contains {o : S} (ax : P.ax o o) (ru : P.rule o o o) (ep : EP P) : EP Delay.P := by
  apply Repair.finish
  intro Γ m T d
  obtain ⟨V, p, k⟩ := Repair.drop (ep _ _ _ (intoSort o ax ru d))
  have eq : (Γ.map (paint o)).map erase = Γ := by
    rw [List.map_map, show (erase ∘ paint o : Tm Unit → Tm Unit) = id from
      funext (recover o), List.map_id]
  have r := reduces () p
  have h := typing k
  rw [eq, recover] at h
  change Red (erase (paint o T)) _ at r
  rw [recover] at r
  exact ⟨_, r, h⟩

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
        exact ⟨_, .beta, by simp only [erase] at *; rw [instanceEq, (Tm.lam.inj h).2, z]⟩
      | _ => cases h
    | _ => cases e
  | pi _ _ i j =>
    cases m with
    | pi A B =>
      change pi _ _ = _ at e
      obtain ⟨_, p, g⟩ := i (Tm.pi.inj e).1
      obtain ⟨_, q, k⟩ := j (Tm.pi.inj e).2
      exact ⟨_, .pi p q, by simp only [erase] at *; rw [paint, g, k]⟩
    | _ => cases e
  | lam _ _ i j =>
    cases m with
    | lam A b =>
      change lam _ _ = _ at e
      obtain ⟨_, p, g⟩ := i (Tm.lam.inj e).1
      obtain ⟨_, q, k⟩ := j (Tm.lam.inj e).2
      exact ⟨_, .lam p q, by simp only [erase] at *; rw [paint, g, k]⟩
    | _ => cases e
  | app _ _ i j =>
    cases m with
    | app f a =>
      change app _ _ = _ at e
      obtain ⟨_, p, g⟩ := i (Tm.app.inj e).1
      obtain ⟨_, q, k⟩ := j (Tm.app.inj e).2
      exact ⟨_, .app p q, by simp only [erase] at *; rw [paint, g, k]⟩
    | _ => cases e

theorem transfer (h : Reflects P) (ep : EP Delay.P) : EP P := by
  apply Repair.finish
  intro Γ m T g
  obtain ⟨_, _, d⟩ := Repair.drop (ep _ _ _ (typing g))
  obtain ⟨_, k, c, _⟩ := h g d
  obtain ⟨_, p, q⟩ := c.join
  exact ⟨_, q, .reduce rfl k p⟩

end FrontierResearch.Collapse
