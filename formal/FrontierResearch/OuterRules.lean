import FrontierResearch.SingletonTest

/-! Classify the possible outer formations of two products of sorts a,b.
    No purity hypothesis on the terms or context is imposed. -/
namespace FrontierResearch.OneEntry.Outer
open Tm Regular ExtraArgument.Fixed Label SortPaths

def Old : Label → Prop
  | old _ => True
  | _ => False

def Later (Γ : List Term) (X : Term) (p : Label) :=
  ∃ Y, Red X Y ∧ R P Γ Y (sort p)

variable {Γ : List Term} {A B C W X Y : Term} {i j : S} {p s t : Label}

private theorem ax (h : P.ax s t) : Old s ↔ Old t := by
  cases h <;> rfl

private theorem prod (h : P.rule s t p) : Old p ↔ Old s ∧ Old t := by
  cases h <;> simp [Old]

theorem same (h : Joint P s t) : Old s ↔ Old t := by
  induction h with
  | diag => rfl
  | ax a b => exact (ax a).symm.trans (ax b)
  | prod a b _ _ i j => exact (prod a).trans ((and_congr i j).trans (prod b).symm)

theorem compare (u : R P Γ X (sort s)) (v : R P Γ Y (sort t)) (c : Conv X Y) :
    Old s ↔ Old t := same (joint (Subject.sound u) (Subject.sound v) c)

/-- Even if a successful reduct changed the original domain, its body
    can be read under the original declaration with exactly the same sort. -/
theorem oldDomain (x : R P Γ A (sort (old i))) :
    Later Γ (pi A B) b ↔ Later (A :: Γ) B b := by
  constructor
  · rintro ⟨_,l,h⟩
    obtain ⟨_,_,rfl,d,f⟩ := l.pi_inv
    obtain ⟨_,_,u,v,j⟩ := Pair.form h
    have o := (compare x u (.red d)).mp trivial
    cases j with
    | right => exact ⟨_,f,restore x d v⟩
    | strict | inner => exact (show False from o).elim
  · rintro ⟨_,l,h⟩
    exact ⟨_,.pi .refl l,.prod x h Rule.right⟩

theorem newDomain (x : R P Γ A (sort a)) (y : R P (A :: Γ) B (sort (old e))) :
    Later Γ (pi A B) b ↔ Later (A :: Γ) B (old q) := by
  constructor
  · rintro ⟨_,l,h⟩
    obtain ⟨_,_,rfl,d,f⟩ := l.pi_inv
    obtain ⟨_,_,u,v,j⟩ := Pair.form h
    have z := restore x d v
    cases j with
    | right => exact ((compare x u (.red d)).mpr trivial : False).elim
    | strict => exact ⟨_,f,z⟩
    | inner => exact ((compare y z (.red f)).mp trivial : False).elim
  · rintro ⟨_,l,h⟩
    exact ⟨_,.pi .refl l,.prod x h Rule.strict⟩

/-- Only the bodies need be convertible. Reduce in the old context
    in the first two cases. The third succeeds on the given subject. -/
theorem split (f : R P Γ (pi A B) (sort a)) (g : R P Γ (pi A C) (sort b))
    (d : Conv B C) :
    (∃ i, R P Γ A (sort (old i)) ∧ R P (A :: Γ) B (sort a) ∧
      R P (A :: Γ) C (sort b) ∧ (Later Γ (pi A B) b ↔ Later (A :: Γ) B b)) ∨
    (R P Γ A (sort a) ∧ R P (A :: Γ) B (sort (old e)) ∧
      R P (A :: Γ) C (sort (old q)) ∧ (Later Γ (pi A B) b ↔ Later (A :: Γ) B (old q))) ∨
    (R P Γ A (sort a) ∧ R P Γ A (sort b) ∧ R P (A :: Γ) B (sort b) ∧
      R P (A :: Γ) C (sort b) ∧ R P Γ (pi A B) (sort b)) := by
  obtain ⟨_,_,x,y,k⟩ := Pair.form f
  obtain ⟨_,_,u,v,l⟩ := Pair.form g
  have hd := compare x u (.red .refl)
  have hb := compare y v d
  cases k <;> cases l <;> simp [Old] at hd hb
  · exact .inl ⟨_,x,y,v,oldDomain x⟩
  · exact .inr (.inl ⟨x,y,v,newDomain x y⟩)
  · exact .inr (.inr ⟨x,u,y,v,.prod u y Rule.inner⟩)

end FrontierResearch.OneEntry.Outer
