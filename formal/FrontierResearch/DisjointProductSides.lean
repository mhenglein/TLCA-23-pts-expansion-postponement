import FrontierResearch.DisjointProductPoint

namespace FrontierResearch.DisjointProduct
open Tm Regular ContextStep Erasing Universal SortPaths

variable {Γ : List Term} {A b a G : Term} {s : Code}

private theorem forced {p q r : Code} (x : R Ω Γ e (sort p)) (j : Ω.rule p q r) :
    q = none := by
  cases Uniqueness.view (Subject.sound x) with
  | ax h c =>
    cases Uniqueness.sortEq c
    cases p with
    | none => cases q <;> cases r <;> simp_all [Ω]
    | some => cases h

/-- The actual assignment being checked under the extra binder
    forces the old application to retain the distinguished sort. -/
theorem readSaved (t : R Ω (G :: Γ) (body A b a) (sort s)) :
    R Ω Γ (TypedDiamond.right A b a) e := by
  obtain ⟨_,k⟩ := domain t
  obtain ⟨_,d⟩ := domain k
  obtain ⟨_,_,x,y,j⟩ := Pair.form d
  cases forced x j
  have h : R Ω (G :: Γ) (sh (TypedDiamond.right A b a)) e := by
    have v := instantiate y ((valid t).sorts ContextForce.rules.ax)
    rwa [inst_ren_succ] at v
  obtain ⟨_,z⟩ := ProductHead.previous t
  have v := Thin.drop (valid z) h (Red.refl (t := sh (TypedDiamond.right A b a)))
  rwa [Thin.lower] at v

private theorem afterSort (t : R Ω Γ (after A b) (sort s))
    (i : R Ω Γ (TypedDiamond.right A b a) e)
    {L} (y : R Ω Γ a L) (l : Red A L) : R Ω Γ (after A b) e := by
  obtain ⟨_,_,x,u,j⟩ := Pair.form t
  have v := instantiate (Subject.sound u)
    (.conv rfl (Subject.sound y) (Subject.sound x) (.symm (.red l)))
  have eq : (tagged (var 0) b).inst a = TypedDiamond.bottom b a := by
    change app (app ((sh (var 0)).inst a) a) (b.inst a) = _
    rw [inst_ren_succ]
    rfl
  rw [eq] at v
  have m := joint (Subject.sound i) v (.red (TypedDiamond.raw A b a).second.red)
  cases (ruleFresh j).mp ((same m).mp rfl)
  exact t

/-- No assumption on the application or its argument is needed.
    Only the two closed side typings are used. -/
theorem exactOnSides (x : R Ω [] (bind Γ (first (before A b) (after A b) (body A b a))) e)
    (y : R Ω [] (bind Γ (second (before A b) (body A b a))) e) :
    Match Γ (before A b) (after A b) (body A b a) ↔
      R Ω [] (bind Γ (bottom (after A b) (body A b a))) e := by
  obtain ⟨_,u⟩ := openBind (Γ := Γ) (T := first (before A b) (after A b) (body A b a)) x
  obtain ⟨_,v⟩ := openBind (Γ := Γ) (T := second (before A b) (body A b a)) y
  obtain ⟨_,j⟩ := domain u
  obtain ⟨_,t⟩ := codomain v
  have i := readSaved t
  obtain ⟨_,_,_,w,_⟩ := Pair.appInv i
  obtain ⟨_,_,f,z,_⟩ := Pair.appInv w
  obtain ⟨_,_,r,_,_⟩ := Repair.generation f
  obtain ⟨_,_,eq,l,_⟩ := r.pi_inv
  cases eq
  exact pointwise (afterSort j i z l) i z l

end FrontierResearch.DisjointProduct
