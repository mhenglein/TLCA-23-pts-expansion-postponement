import FrontierResearch.Companion

namespace FrontierResearch.Guard
open Tm
universe u v
variable {S : Type u} {Z : Type v} {P : Spec S} {Γ : List (Tm S)} {q : S}
  {m n T : Tm S}

/-- Exactly one fresh sort. Every new rule has at least one fresh input. -/
def extendBy (P : Spec S) (left right : S → Prop) : Spec (Option S) where
  ax
    | some a, some b => P.ax a b
    | none, none => True
    | _, _ => False
  rule
    | some a, some b, some c => P.rule a b c
    | none, none, none => True
    | none, some b, none => left b
    | some a, none, none => right a
    | _, _, _ => False

def spec (P : Spec S) (q : S) : Spec (Option S) :=
  extendBy P (· = q) (· = q)

def changeSort (f : S → Z) : Tm S → Tm Z
  | var i => var i
  | sort s => sort (f s)
  | pi A B => pi (changeSort f A) (changeSort f B)
  | lam A b => lam (changeSort f A) (changeSort f b)
  | app g a => app (changeSort f g) (changeSort f a)

section
variable (f : S → Z)
theorem renames (m : Tm S) (ρ : Nat → Nat) :
    changeSort f (m.ren ρ) = (changeSort f m).ren ρ := by
  induction m generalizing ρ <;> simp only [ren, changeSort, *]

theorem substitutes (m : Tm S) (σ : Nat → Tm S) :
    changeSort f (m.sub σ) = (changeSort f m).sub (fun i => changeSort f (σ i)) := by
  have e (σ : Nat → Tm S) :
      (fun i => changeSort f (lift σ i)) = lift (fun i => changeSort f (σ i)) := by
    funext i; cases i with
    | zero => rfl
    | succ => exact renames f _ _
  induction m generalizing σ <;> simp only [sub, changeSort, *]

theorem instanceEq (b a : Tm S) :
    changeSort f (b.inst a) = (changeSort f b).inst (changeSort f a) := by
  have e : (fun i => changeSort f (single a i)) = single (changeSort f a) := by
    funext i; cases i <;> rfl
  rw [inst, substitutes, e]; rfl

theorem reduces (r : Red m n) : Red (changeSort f m) (changeSort f n) := by
  induction r with
  | refl => exact .refl
  | trans _ _ i j => exact .trans i j
  | beta => rw [instanceEq]; exact .beta
  | pi _ _ i j => exact .pi i j
  | lam _ _ i j => exact .lam i j
  | app _ _ i j => exact .app i j

theorem converts (r : Conv m n) : Conv (changeSort f m) (changeSort f n) := by
  obtain ⟨_, p, t⟩ := r.join
  exact .trans (.red (reduces f p)) (.symm (.red (reduces f t)))
end

abbrev up := changeSort (@some S)
abbrev back (q : S) := changeSort (fun t : Option S => t.getD q)

theorem embed (q : S) (h : R P Γ m T) : R (spec P q) (Γ.map up) (up m) (up T) := by
  unfold up
  induction h with
  | ax a => exact .ax a
  | start _ i => rw [renames]; exact .start i
  | wk _ _ i j => rw [renames, renames]; exact .wk i j
  | prod _ _ r i j => exact .prod i j r
  | abs _ _ i j => exact .abs i j
  | app _ _ i j => rw [instanceEq]; exact .app i j
  | conv e => cases e
  | reduce e _ r i => exact .reduce e i (reduces some r)

variable {x y V : Tm (Option S)} {Δ : List (Tm (Option S))}

def Clean : Tm (Option S) → Prop
  | var _ => True
  | sort t => t ≠ none
  | pi a b | lam a b | app a b => Clean a ∧ Clean b

theorem cleanUp (m : Tm S) : Clean (up m) := by
  induction m <;> simp [Clean, up, changeSort, *] at *

theorem backUp (q : S) (m : Tm S) : back q (up m) = m := by
  induction m <;> simp only [back, up, changeSort, *] at * <;> rfl

theorem cleanRen (x : Tm (Option S)) (ρ : Nat → Nat) : Clean (x.ren ρ) ↔ Clean x := by
  induction x generalizing ρ <;> simp only [Clean, ren, *]

theorem cleanInst (h : Clean x) (g : Clean y) : Clean (x.inst y) := by
  suffices ∀ σ : Nat → Tm (Option S), (∀ i, Clean (σ i)) → Clean (x.sub σ) by
    apply this (single y)
    intro i
    cases i
    · exact g
    · trivial
  have hl {σ : Nat → Tm (Option S)} (k : ∀ i, Clean (σ i)) : ∀ i, Clean (lift σ i) := by
    intro i; cases i with
    | zero => trivial
    | succ i => exact (cleanRen _ _).mpr (k i)
  induction x with
  | sort => exact fun _ _ => h
  | var i => exact fun _ k => k i
  | pi _ _ i j | lam _ _ i j => exact fun _ k => ⟨i h.1 _ k, j h.2 _ (hl k)⟩
  | app _ _ i j => exact fun _ k => ⟨i h.1 _ k, j h.2 _ k⟩

theorem cleanRed (r : Red x y) (h : Clean x) : Clean y := by
  induction r with
  | refl => exact h
  | trans _ _ i j => exact j (i h)
  | beta => exact cleanInst h.1.2 h.2
  | pi _ _ i j | lam _ _ i j | app _ _ i j => exact ⟨i h.1, j h.2⟩

def Old (Δ : List (Tm (Option S))) := ∀ x ∈ Δ, Clean x

theorem cons : Old (x :: Δ) ↔ Clean x ∧ Old Δ := by simp [Old]

/-- A fresh sort cannot leak into the assigned type of an old subject.
    This induction uses the absence of expansion inside R. -/
theorem reflectExtension (q : S) {left right : S → Prop}
    (h : R (extendBy P left right) Δ x V) (g : Old Δ) (c : Clean x) :
    Clean V ∧ R P (Δ.map (back q)) (back q x) (back q V) := by
  induction h with
  | @ax s t a =>
    cases s with
    | none => exact False.elim (c rfl)
    | some s =>
      cases t with
      | none => exact False.elim a
      | some t => exact ⟨by simp [Clean], .ax a⟩
  | start _ i =>
    obtain ⟨z, w⟩ := cons.mp g
    refine ⟨(cleanRen _ _).mpr z, ?_⟩
    unfold back
    rw [renames]
    exact .start (i w z).2
  | wk _ _ i j =>
    obtain ⟨z, w⟩ := cons.mp g
    obtain ⟨d, k⟩ := i w ((cleanRen _ _).mp c)
    refine ⟨(cleanRen _ _).mpr d, ?_⟩
    unfold back
    rw [renames, renames]
    exact .wk k (j w z).2
  | @prod _ _ _ s t u _ _ r i j =>
    obtain ⟨l, a⟩ := i g c.1
    obtain ⟨b, k⟩ := j (cons.mpr ⟨c.1, g⟩) c.2
    cases s with
    | none => exact False.elim (l rfl)
    | some s =>
      cases t with
      | none => exact False.elim (b rfl)
      | some t =>
        cases u with
        | none => exact False.elim r
        | some u => exact ⟨by simp [Clean], .prod a k r⟩
  | abs _ _ i j =>
    obtain ⟨b, k⟩ := i (cons.mpr ⟨c.1, g⟩) c.2
    exact ⟨⟨c.1, b⟩, .abs k (j g ⟨c.1, b⟩).2⟩
  | app _ _ i j =>
    obtain ⟨b, k⟩ := i g c.1
    refine ⟨cleanInst b.2 c.2, ?_⟩
    unfold back
    rw [instanceEq]
    exact .app k (j g c.2).2
  | conv bad => cases bad
  | reduce _ _ r i =>
    obtain ⟨z, w⟩ := i g c
    exact ⟨cleanRed r z, .reduce rfl w (reduces _ r)⟩

theorem reflect (h : R (spec P q) Δ x V) (g : Old Δ) (c : Clean x) :
    Clean V ∧ R P (Δ.map (back q)) (back q x) (back q V) :=
  reflectExtension q h g c

theorem recover {r : Option S} (d : Red (up m) y)
    (h : R (spec P q) (Γ.map up) y (sort r)) :
    r ≠ none ∧ Red m (back q y) ∧ R P Γ (back q y) (sort (r.getD q)) := by
  have g : Old (Γ.map up) := by
    intro x hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    exact cleanUp _
  obtain ⟨c, w⟩ := reflect h g (cleanRed d (cleanUp _))
  have e : back q ∘ up = id := funext (backUp q)
  rw [List.map_map, e, List.map_id] at w
  have p : Red (back q (up m)) (back q y) := reduces _ d
  rw [backUp] at p
  exact ⟨c, p, w⟩

end FrontierResearch.Guard
