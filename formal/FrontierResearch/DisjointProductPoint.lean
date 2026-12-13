import FrontierResearch.DisjointProductTest
namespace FrontierResearch.DisjointProduct
open Universal SortPaths Tm Erasing Regular ContextStep
open HeadCall (Recover)
private theorem axFresh {a b : Code} (h : Ω.ax a b) : (a = none ↔ b = none) := by
  cases a <;> cases b <;> simp_all [Ω]
theorem ruleFresh {a b c : Code} (h : Ω.rule a b c) : (b = none ↔ c = none) := by
  cases b <;> cases c <;> cases a <;> simp_all [Ω]
theorem same {s t : Code} (j : Joint Ω s t) : (s = none ↔ t = none) := by
  induction j with
  | diag => rfl
  | ax h k => exact (axFresh h).symm.trans (axFresh k)
  | prod h k _ _ _ i => exact (ruleFresh h).symm.trans (i.trans (ruleFresh k))

theorem upgrade {Γ : List Term} {M X T : Term} (x : R Ω Γ X e)
    (h : R Ω Γ M T) (c : Red X M) : R Ω Γ M e := by
  have d := Subject.reduction (Subject.sound x) c
  obtain ⟨s,v⟩ := ProductHead.someSort h d
  cases (same (joint (Subject.sound v) (Subject.sound x) (Conv.red c).symm)).mpr rfl
  exact v

variable {Γ : List Term} {A b a L U m V : Term}

private theorem watchChange (v : R Ω Γ m V) (u : R Ω Γ U e) (l : Red U V) :
    R Ω Γ (watch U m) e := by
  have s := ((valid u).extend u).sorts ContextForce.rules.ax
  have k : R Ω Γ (pi U e) e := .prod u s trivial
  exact .prod k (.app (B := e) (.reduce rfl (.start k) (.pi (l.ren Nat.succ) .refl))
    (.wk v k)) trivial

theorem visible (j : R Ω Γ (after A b) e)
    (w : Match Γ (before A b) (after A b) (body A b a)) :
    Recover Ω Γ (TypedDiamond.bottom b a) := by
  have r := recover j (one A b) w
  have v := watchDrop ((valid j).extend j) r
  obtain ⟨_,_,_,l,y,z⟩ := ContextForce.sortedBody ContextForce.rules.ax v
  obtain ⟨_,rfl,h⟩ := ContextForce.spine l
  exact ContextForce.drop (valid j) ⟨_,ContextForce.result h y,_,z⟩

/-- Keep the entire original body. Only assignments change.
    The fresh variable k can reduce its assigned domain to accept
    the lambda at the recovered result. -/
theorem rebuild (j : R Ω Γ (after A b) e)
    (i : R Ω Γ (TypedDiamond.right A b a) e)
    (y : R Ω Γ a L) (l : Red A L)
    (h : Recover Ω Γ (TypedDiamond.bottom b a)) :
    R Ω (after A b :: Γ) (body A b a) e := by
  obtain ⟨Z,r,_,v⟩ := h
  have u := (TypedDiamond.raw A b a).second.red.trans r
  have z := upgrade i v u
  have m := ContextInput.useAfter j y l
  have s : R Ω (after A b :: Γ) e e := (valid m).sorts ContextForce.rules.ax
  have f : R Ω (after A b :: Γ) (subject none a) (pi e (sh (sh Z))) :=
    .abs (.wk (.reduce rfl m (r.ren Nat.succ)) s)
      (.prod s (.wk (.wk z j) s) (ContextForce.rules.rule _))
  have d : R Ω (after A b :: Γ) (saved A b a) e :=
    .prod s (.wk (.wk i j) s) trivial
  exact watchChange f d (.pi .refl ((u.ren Nat.succ).ren Nat.succ))

theorem pointwise (j : R Ω Γ (after A b) e)
    (i : R Ω Γ (TypedDiamond.right A b a) e)
    (y : R Ω Γ a L) (l : Red A L) :
    Match Γ (before A b) (after A b) (body A b a) ↔
      R Ω [] (bind Γ (bottom (after A b) (body A b a))) e := by
  constructor
  · exact fun w => Erasing.close (T := pi (after A b) (body A b a))
      (.prod j (rebuild j i y l (visible j w)) trivial)
  · intro d
    have p := TypedDiamond.close (square (one A b) (body A b a)) Γ
    exact ⟨_,p.first.red,p.second.red,_,d⟩

end FrontierResearch.DisjointProduct
