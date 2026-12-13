import FrontierResearch.Reflection

namespace FrontierResearch.ManySorts

open Tm Regular Collapse Uniqueness

def P : Spec Nat where
  ax s t := (s = 0 ∧ t = 0) ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 2)
  rule s t u := (s = 0 ∧ t = 0 ∧ u = 3) ∨ (s = 2 ∧ t = 1 ∧ u = 3)

def z : Tm Nat := .sort 0
def one : Tm Nat := .sort 1
def Y : Tm Nat := .app (.lam z z) z
def subject : Tm Nat := .lam one (.var 1)
def target : Tm Nat := .pi one z

def star : Tm Unit := .sort ()
def erasedY : Tm Unit := .app (.lam star star) star
def erasedSubject : Tm Unit := .lam star (.var 1)
def witnessType : Tm Unit := .pi star erasedY

private theorem ax00 : P.ax 0 0 := Or.inl ⟨rfl, rfl⟩
private theorem ax01 : P.ax 0 1 := Or.inr (Or.inl ⟨rfl, rfl⟩)
private theorem ax12 : P.ax 1 2 := Or.inr (Or.inr ⟨rfl, rfl⟩)
private theorem rule00 : P.rule 0 0 3 := Or.inl ⟨rfl, rfl, rfl⟩
private theorem rule21 : P.rule 2 1 3 := Or.inr ⟨rfl, rfl, rfl⟩

/-- The specification itself admits postponement. -/
theorem ep : EP P := by
  apply Ranks.postponement (r := id)
  intro s t u h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact ⟨by decide, by decide⟩

/-- Use the reduced codomain to form the product. -/
theorem setup : R P [Y] subject target := by
  have h : R P [] z z := .ax ax00
  have p : R P [] (pi z z) (sort 3) := .prod h (.wk h h) rule00
  have d : R P [] Y z := .app (B := z) (.abs (.wk h h) p) h
  have a : R P [Y] one (sort 2) := .wk (.ax ax12) d
  have b : R P [one,Y] z one := .wk (.wk (.ax ax01) d) a
  have v : R P [one,Y] (var 1) Y := .wk (.start d) a
  exact .abs (.reduce rfl v (show Red Y z from .beta)) (.prod a b rule21)

/-- After collapsing sorts, even the unreduced codomain works. -/
theorem image : R Delay.P [erasedY] erasedSubject witnessType := by
  have h : R Delay.P [] star star := .ax trivial
  have p : R Delay.P [] (pi star star) star := .prod h (.wk h h) trivial
  have d : R Delay.P [] erasedY star := .app (B := star) (.abs (.wk h h) p) h
  have a : R Delay.P [erasedY] star star := .wk h d
  have b : R Delay.P [star,erasedY] erasedY star := .wk (.wk d d) a
  have v : R Delay.P [star,erasedY] (var 1) erasedY := .wk (.start d) a
  exact .abs v (.prod (u := ()) a b trivial)

private theorem axSort {Γ : List (Tm Nat)} {i t : Nat}
    (h : D P Γ (sort i) (sort t)) : P.ax i t := by
  cases view h with | ax a c => cases sortEq c; exact a

/-- Even arbitrary ordinary conversions cannot sort Y at 1.
    The head product forces its codomain to have sort 0. -/
private theorem impossible {Γ : List (Tm Nat)} (h : D P Γ Y one) : False := by
  cases view (m := app (lam z z) z) h with
  | app f _ c =>
    cases view f with
    | abs _ dp p =>
      cases view dp with
      | prod a b r _ =>
        have ax := axSort a
        rcases r with ⟨_, eq, _⟩ | ⟨eq, _, _⟩
        · rw [eq] at b
          have arg0 : D P Γ z z := (valid a).sorts ax00
          have k := instantiate b arg0
          obtain ⟨_, e, q⟩ := Conv.join ((convSub (piParts p).2 (single z)).trans c)
          rw [q.fromSort] at e
          have bad : P.ax 1 0 := axSort (Subject.reduction k e)
          simp [P] at bad
        · rw [eq] at ax
          simp [P] at ax

private theorem noProd {t : Nat} (h : R P [Y] (pi one Y) (sort t)) : False := by
  cases view (Subject.sound h) with
  | prod a b r _ =>
    have ax := axSort a
    rcases r with ⟨eq, _, _⟩ | ⟨_, eq, _⟩
    · rw [eq] at ax; simp [P] at ax
    · rw [eq] at b; exact impossible b

private theorem yRed {T} (h : Red Y T) : T = Y ∨ T = z := by
  obtain ⟨f, a, hf, ha, k⟩ := Root.fromApp (f := lam z z) (a := z) h
  obtain ⟨A, b, rfl, hA, hb⟩ := Root.fromLam hf
  rw [hA.fromSort, hb.fromSort, ha.fromSort] at k
  rcases k with e | ⟨_, _, e, p⟩
  · exact .inl e
  · cases e; exact .inr (Red.fromSort (s := 0) p)

private theorem variablePath {Γ : List (Tm Nat)} {i T}
    (h : R P Γ (var i) T) : ∃ X, Lookup Γ i X ∧ Red X T := by
  generalize e : var i = m at h
  induction h generalizing i with
  | start => cases e; exact ⟨_, .zero, .refl⟩
  | @wk _ m _ _ _ _ _ ih _ =>
    cases m with
    | var j =>
      change var _ = var _ at e
      cases e
      obtain ⟨_, l, p⟩ := ih rfl
      exact ⟨_, .succ l, p.ren _⟩
    | _ => cases e
  | reduce _ _ r j => obtain ⟨_, l, p⟩ := j e; exact ⟨_, l, p.trans r⟩
  | conv bad => cases bad
  | _ => cases e

/-- In fact there is no source R type with this image, even if the
    agreement with the original ordinary type is dropped. -/
theorem noImage {V} (g : R P [Y] subject V) (eq : erase V = witnessType) : False := by
  obtain ⟨E, _, r, hb, hp⟩ := Repair.generation (A := one) (b := var 1) g
  obtain ⟨X, l, q⟩ := variablePath hb
  have k : Lookup [one,Y] 1 Y := .succ .zero
  cases lookupEq k l
  rcases yRed q with rfl | rfl
  · exact noProd hp
  · obtain ⟨_, _, rfl, _, rb⟩ := r.pi_inv
    rw [rb.fromSort] at eq
    have bad : star = erasedY := (Tm.pi.inj (show pi (erase _) star = pi star erasedY from eq)).2
    cases bad

theorem notReflects : ¬ Reflects P := by
  intro ref
  obtain ⟨_, g, _, eq⟩ := ref (U := witnessType) (Subject.sound setup) image
  exact noImage g eq

theorem result : EP P ∧ ¬ Reflects P := ⟨ep, notReflects⟩

end FrontierResearch.ManySorts
