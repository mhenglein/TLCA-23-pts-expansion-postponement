import FrontierResearch.PendingDomainFind

namespace FrontierResearch.PendingDomain
open Tm Regular
open InteriorSupply (redex ann)
open ResidualCall (Source Site)
open RigidPrefix (Mark)
open Erasing (One)
universe u
variable {S : Type u} {P : Spec S} {s t : S} {A X V : Tm S} {u v a b f g h m n w x y z : Tm S}
  {i k l : Nat} {H : Source S} {Q G₀ : Nat → Tm S → Prop}

theorem surround {f : Tm S → Tm S}
    (u : ∀ {a b}, One a b → One (f a) (f b))
    (v : ∀ {a b}, Mark P k a b → Mark P l (f a) (f b))
    (h : Walk P k m n) : Walk P l (f m) (f n) := by
  induction h with
  | id => exact .id
  | step _ x y i => exact .step i (u x) (v y)

/-- Keep this redex, modifying its domain only. The new property
    at the domain may also report a redex strictly inside it. -/
theorem enter (s : Site H m n) (w : Walk P (k+H.ctx.length) H.ann V)
    (z : ∀ {i D b a}, G₀ i D → Find Q i (app (lam D b) a))
    (g : G₀ (k+H.ctx.length) V) :
    ∃ X, Walk P k m X ∧ Find Q k X := by
  induction s generalizing k with
  | @root A b a =>
    exact ⟨_, surround (f := fun v => app (lam v b) a)
      (fun t => .funPos (.ann t)) (fun t => .app (.lam t (.id _)) (.id _)) w, z g⟩
  | @fn _ _ _ a _ i =>
    obtain ⟨_, y, u⟩ := i w g
    exact ⟨_, surround (f := fun v => app v a) (.funPos ·) (fun t => .app t (.id _)) y, .fn u⟩
  | @arg _ f _ _ _ i =>
    obtain ⟨_, y, u⟩ := i w g
    exact ⟨_, surround (f := app f) (.arg ·) (fun t => .app (.id _) t) y, .arg u⟩
  | @ann _ _ _ b _ i =>
    obtain ⟨_, y, u⟩ := i w g
    exact ⟨_, surround (f := fun v => lam v b) (.ann ·) (fun t => .lam t (.id _)) y, .ann u⟩
  | @dom _ _ _ b _ i =>
    obtain ⟨_, y, u⟩ := i w g
    exact ⟨_, surround (f := fun v => pi v b) (.dom ·) (fun t => .pi t (.id _)) y, .dom u⟩
  | @body _ A _ _ _ i =>
    simp only [Source.over, List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at w g
    rw [← Nat.add_assoc, Nat.add_right_comm] at w g
    obtain ⟨_, y, u⟩ := i w g
    exact ⟨_, surround (f := lam A) (.body ·) (fun t => .lam (.id _) t) y, .body u⟩
  | @cod _ A _ _ _ i =>
    simp only [Source.over, List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at w g
    rw [← Nat.add_assoc, Nat.add_right_comm] at w g
    obtain ⟨_, y, u⟩ := i w g
    exact ⟨_, surround (f := pi A) (.cod ·) (fun t => .pi (.id _) t) y, .cod u⟩

theorem root (s : Site H m n) (w : Walk P (k+H.ctx.length) H.ann V)
    (g : Q (k+H.ctx.length) V) : ∃ X, Walk P k m X ∧ Find Q k X :=
  enter s w (fun x => .root x) g

theorem innerSite (s : Site H m n) (w : Walk P (k+H.ctx.length) H.ann V)
    (g : Find Q (k+H.ctx.length) V) : ∃ X, Walk P k m X ∧ Find Q k X :=
  enter s w (fun x => .fn (.ann x)) g

end FrontierResearch.PendingDomain
