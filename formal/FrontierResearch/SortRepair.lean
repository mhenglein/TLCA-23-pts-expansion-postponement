import FrontierResearch.MoveBinder
import FrontierResearch.Companion
import FrontierResearch.SortPaths

namespace FrontierResearch.SortRepair
open Tm Regular Uniqueness
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {A B X Y U V T : Tm S} {p q : S}

/-- Keep the same prefix and allow convertible, separately R-sorted
    declarations in the two suffixes. The sorts need not agree. -/
inductive Along (P : Spec S) : List (Tm S) → List (Tm S) → Prop
  | same {Ξ} : Along P Ξ Ξ
  | step {Ξ Ψ L M a b} : Along P Ξ Ψ → R P Ξ L (sort a) → R P Ψ M (sort b) →
      Conv L M → Along P (L :: Ξ) (M :: Ψ)

private theorem Along.env (l : Along P Γ Δ) (v : Valid P .ordinary Δ) :
    MapTo P .ordinary Δ Γ var := by
  induction l with
  | same =>
    refine ⟨v, ?_⟩
    intro i U k
    rw [sub_id]; exact v.vars k
  | step _ a b c i =>
    have h := Subject.sound a
    have d := Subject.sound b
    have old := i (valid d)
    have g := transport d old
    rw [sub_id] at g
    refine ⟨(valid h).extend h, ?_⟩
    intro j U k
    rw [sub_id]
    cases k with
    | zero => exact .conv rfl (.start h) (.wk g h) (Spines.convRen c _)
    | succ t =>
      have u := old.vars t
      rw [sub_id] at u
      exact .wk u h

theorem Along.back (l : Along P Γ Δ) (d : R P Δ V T) : D P Γ V T := by
  have h := Subject.sound d
  simpa only [sub_id] using transport h (l.env (valid h))

def Reach (P : Spec S) (Γ : List (Tm S)) (U : Tm S) (q : S) :=
  ∃ E, Red U E ∧ R P Γ E (sort q)

/-- No variable, sort, lambda, or pair of explicit products needs testing. -/
inductive Cases : Tm S → Tm S → Prop
  | calls {f a g b} : Cases (app f a) (app g b)
  | left {f a L M} : Cases (app f a) (pi L M)
  | right {f a L M} : Cases (pi L M) (app f a)

def Across (P : Spec S) :=
  ∀ {Γ Δ U V p q}, Along P Γ Δ → R P Γ U (sort p) → R P Δ V (sort q) →
    Conv U V → p ≠ q → Cases U V → Reach P Γ U q

def Mixed (P : Spec S) :=
  ∀ {Γ U V p q}, R P Γ U (sort p) → D P Γ V (sort q) →
    Conv U V → p ≠ q → Cases U V → Reach P Γ U q

theorem mixed (ep : EP P) : Mixed P := by
  intro Γ U V p q _ h c _ _
  obtain ⟨E, l, r⟩ := c.join
  exact ⟨E, l, Repair.exactSort (Repair.drop (ep _ _ _ (Subject.reduction h r)))⟩

theorem across (h : Mixed P) : Across P := by
  intro Γ Δ U V p q l d e
  exact h d (l.back e)

private theorem varRed {i} (r : Red (var i) U) : U = var i :=
  r.preserve (Q := fun m => m = var i) (by rintro _ _ rfl s; cases s; rfl) rfl

private theorem uniqueVar {i} (a : D P Γ (var i) (sort p)) (b : D P Γ (var i) (sort q)) :
    p = q := by
  cases view a with
  | varAt l c =>
    cases view b with
    | varAt k d =>
      cases lookupEq l k
      exact sortEq (c.symm.trans d)

private theorem atVar {i} (ne : p ≠ q) (a : D P Γ (var i) (sort p))
    (b : D P Γ V (sort q)) (c : Conv (var i) V) : False := by
  obtain ⟨_, l, r⟩ := c.join
  rw [varRed l] at r
  exact ne (uniqueVar a (Subject.reduction b r))

private theorem leftSort {i} (g : R P Γ (sort i) (sort p)) (h : D P Γ V (sort q))
    (c : Conv (sort i) V) : Reach P Γ (sort i) q :=
  ⟨_, .refl, Companion.sortAt (valid g) h c.symm⟩

private theorem rightSort {i} (g : R P Γ U (sort p)) (h : D P Γ (sort i) (sort q))
    (c : Conv U (sort i)) : Reach P Γ U q := by
  obtain ⟨_, l, r⟩ := c.join
  rw [r.fromSort] at l
  exact ⟨_, l, Companion.sortAt (valid g) h (.red .refl)⟩

/-- Induct on the right term V only. The left codomain can become larger
    while it is being moved under a new domain declaration. -/
theorem repair (test : Pair.Test P) (cross : Across P) (l : Along P Γ Δ)
    (g : R P Γ U (sort p)) (h : R P Δ V (sort q)) (c : Conv U V) : Reach P Γ U q := by
  induction V generalizing Γ Δ U p q with
  | var i =>
    by_cases eq : q = p
    · subst q; exact ⟨_, .refl, g⟩
    exact False.elim (atVar eq (l.back h) (Subject.sound g) c.symm)
  | sort => exact rightSort g (l.back h) c
  | lam => exact False.elim (SortPaths.noLambda (l.back h))
  | app =>
    by_cases eq : p = q
    · subst q; exact ⟨_, .refl, g⟩
    cases U with
    | var => exact False.elim (atVar eq (Subject.sound g) (l.back h) c)
    | sort => exact leftSort g (l.back h) c
    | lam => exact False.elim (SortPaths.noLambda (Subject.sound g))
    | app => exact cross l g h c eq .calls
    | pi => exact cross l g h c eq .right
  | pi X Y i j =>
    by_cases eq : p = q
    · subst q; exact ⟨_, .refl, g⟩
    cases U with
    | var => exact False.elim (atVar eq (Subject.sound g) (l.back h) c)
    | sort => exact leftSort g (l.back h) c
    | lam => exact False.elim (SortPaths.noLambda (Subject.sound g))
    | app => exact cross l g h c eq .left
    | pi A B =>
      obtain ⟨_, a⟩ := domain g
      obtain ⟨_, _, x, y, rule⟩ := Pair.form h
      obtain ⟨u, v⟩ := piParts c
      obtain ⟨L, r, d⟩ := i l a x u
      obtain ⟨C, _, t, f⟩ := MoveBinder.change test g d (.red r)
      have m := Along.step l d x ((Conv.red r).symm.trans u)
      obtain ⟨E, k, e⟩ := j m f y ((Conv.red t).symm.trans v)
      exact ⟨_, .pi r (t.trans k), .prod d e rule⟩

theorem sufficient (test : Pair.Test P) (cross : Across P) : EP P := by
  apply Companion.sufficient test
  intro Γ b U V p q s t _ w d c rule
  obtain ⟨_, r, h⟩ := repair test cross .same w d c.symm
  exact ⟨_, _, _, r, h, rule⟩

theorem criterion : EP P ↔ Pair.Test P ∧ Across P :=
  ⟨fun ep => ⟨Pair.necessary ep, across (mixed ep)⟩, fun h => sufficient h.1 h.2⟩

theorem mixedCriterion : EP P ↔ Pair.Test P ∧ Mixed P :=
  ⟨fun ep => ⟨Pair.necessary ep, mixed ep⟩, fun h => sufficient h.1 (across h.2)⟩

end FrontierResearch.SortRepair
