import FrontierResearch.Uniqueness

namespace FrontierResearch.SortPaths
open Tm Regular Uniqueness
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {m n T U A B X Y : Tm S} {p q : S}

/-- An upper bound from the signature. Only finite trees count.
    Diagonal pairs need not even be inhabited. -/
inductive Joint (P : Spec S) : S → S → Prop
  | diag (p : S) : Joint P p p
  | ax {a p q : S} : P.ax a p → P.ax a q → Joint P p q
  | prod {a b c d p q : S} : P.rule a b p → P.rule c d q →
      Joint P a c → Joint P b d → Joint P p q

private theorem separate (h : Conv (pi A B) (sort p)) : False := by
  obtain ⟨_, r, t⟩ := h.join
  obtain ⟨_, _, rfl, _⟩ := r.pi_inv
  cases t.fromSort

/-- The two types agree up to conversion or have matching product
    domains and end in jointly possible sorts. -/
private inductive Shape (P : Spec S) : Tm S → Tm S → Prop
  | equal {T U : Tm S} : Conv T U → Shape P T U
  | last {T U : Tm S} {p q : S} : Joint P p q → Conv (sort p) T → Conv (sort q) U → Shape P T U
  | more {T U A B X Y : Tm S} : Shape P B Y → Conv A X →
      Conv (pi A B) T → Conv (pi X Y) U → Shape P T U

private theorem Shape.change (h : Shape P A B) (l : Conv A T) (r : Conv B U) :
    Shape P T U := by
  cases h with
  | equal e => exact .equal (l.symm.trans (e.trans r))
  | last j a b => exact .last j (a.trans l) (b.trans r)
  | more i c a b => exact .more i c (a.trans l) (b.trans r)

private theorem Shape.sub (h : Shape P T U) (σ : Nat → Tm S) :
    Shape P (T.sub σ) (U.sub σ) := by
  induction h generalizing σ with
  | equal e => exact .equal (convSub e σ)
  | last j a b => exact .last j (convSub a σ) (convSub b σ)
  | more _ c a b i =>
    exact .more (i (lift σ)) (convSub c σ) (convSub a σ) (convSub b σ)

private theorem Shape.cod (h : Shape P (pi A B) (pi X Y)) : Shape P B Y := by
  cases h with
  | equal e => exact .equal (piParts e).2
  | last _ c _ => exact False.elim (separate c.symm)
  | more i _ a b => exact i.change (piParts a).2 (piParts b).2

private theorem Shape.ends (h : Shape P (sort p) (sort q)) : Joint P p q := by
  cases h with
  | equal e => cases sortEq e; exact .diag _
  | last j a b => cases sortEq a; cases sortEq b; exact j
  | more _ _ a _ => exact False.elim (separate a)

private theorem shape (g : D P Γ m T) (h : D P Γ m U) : Shape P T U := by
  induction m generalizing Γ T U with
  | var =>
    cases view g with
    | varAt a x =>
      cases view h with
      | varAt b y =>
        cases lookupEq a b
        exact .equal (x.symm.trans y)
  | sort =>
    cases view g with
    | ax a x =>
      cases view h with
      | ax b y => exact .last (.ax a b) x y
  | pi A B i j =>
    cases view g with
    | prod a b r x =>
      cases view h with
      | prod d e t y => exact .last (.prod r t (i a d).ends (j b e).ends) x y
  | lam A b _ j =>
    cases view g with
    | abs d _ x =>
      cases view h with
      | abs e _ y => exact .more (j d e) (.red .refl) x y
  | app f a i _ =>
    cases view g with
    | app d _ x =>
      cases view h with
      | app e _ y => exact ((i d e).cod.sub (single a)).change x y

/-- Two typings need not give convertible codomains. If one is a
    function typing, every other assigned type exposes the same
    domain up to conversion. No rule functionality is assumed. -/
theorem commonDomain (g : D P Γ m (pi A B)) (h : D P Γ m U) :
    ∃ X Y, Red U (pi X Y) ∧ Red A X := by
  suffices ∃ X Y, Conv X A ∧ Conv (pi X Y) U by
    obtain ⟨_, _, c, u⟩ := this
    obtain ⟨_, r, t⟩ := u.join
    obtain ⟨_, _, rfl, d, _⟩ := r.pi_inv
    obtain ⟨_, l, k⟩ := (c.symm.trans (.red d)).join
    exact ⟨_, _, t.trans (.pi k .refl), l⟩
  cases shape g h with
  | equal e => exact ⟨_, _, .red .refl, e⟩
  | last _ a _ => exact False.elim (separate a.symm)
  | more _ c a b => exact ⟨_, _, c.symm.trans (piParts a).1, b⟩

theorem joint (g : D P Γ m (sort p)) (h : D P Γ n (sort q)) (c : Conv m n) :
    Joint P p q := by
  obtain ⟨_, r, t⟩ := c.join
  exact (shape (Subject.reduction g r) (Subject.reduction h t)).ends

theorem noLambda (g : D P Γ (lam A B) (sort p)) : False := by
  cases view g with
  | abs _ _ e => exact separate e

/-- Sort p is allowed as an application result only if some axiom
    p : b leads to the second input of a product rule. -/
def Active (P : Spec S) (p : S) := ∃ a b c, P.ax p b ∧ P.rule a b c

theorem active (g : D P Γ (app m n) (sort p)) : Active P p := by
  cases view g with
  | app f x e =>
    rcases regular f with ⟨_, bad⟩ | ⟨_, w⟩
    · cases bad
    cases view w with
    | prod _ cod r _ =>
      obtain ⟨_, l, k⟩ := e.join
      rw [k.fromSort] at l
      cases view (Subject.reduction (instantiate cod x) l) with
      | ax a y =>
        cases sortEq y
        exact ⟨_, _, _, a, r⟩

/-- A demand for the very same two distinct sorts in every codomain
    cannot supply its own first witness. Other pairs are unrestricted. -/
theorem noCycle (ne : p ≠ q) (ax : ∀ {x}, P.ax x p → P.ax x q → False)
    (loop : ∀ {a b c d}, P.rule a b p → P.rule c d q → b = p ∧ d = q) :
    ¬ Joint P p q := by
  suffices ∀ {s t}, Joint P s t → s = p → t = q → False from fun j => this j rfl rfl
  intro s t j
  induction j with
  | diag => intro h k; exact ne (h.symm.trans k)
  | ax l r => intro h k; exact ax (h ▸ l) (k ▸ r)
  | prod l r _ _ _ i =>
    intro h k
    have z := loop (h ▸ l) (k ▸ r)
    exact i z.1 z.2

end FrontierResearch.SortPaths
