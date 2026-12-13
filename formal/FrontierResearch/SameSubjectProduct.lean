import FrontierResearch.SameSubject

namespace FrontierResearch.OneEntry.Same
open Tm Label Regular Uniqueness SortPaths ExtraArgument.Fixed
open Identity (Q Rules)
open Outer (Old Main)

variable {Γ : List Term} {A B X Y M T U V : Term} {s t u p : Label}

private theorem oldAx (h : Q.ax s t) : Old s ↔ Old t := by
  cases h <;> rfl

private theorem oldRule (h : Q.rule s t u) : Old u ↔ Old s ∧ Old t := by
  cases h with
  | self => simp [Old]
  | keep w => cases w <;> simp [Old]

private theorem original (h : Q.rule s t u) (g : Old u) : P.rule s t u := by
  cases h with
  | self => exact (show False from g).elim
  | keep k => exact k

theorem classes (h : Joint Q s t) : (Old s ↔ Old t) ∧ (Old s → Joint P s t) := by
  induction h with
  | diag => exact ⟨Iff.rfl, fun _ => .diag _⟩
  | ax i j => exact ⟨(oldAx i).symm.trans (oldAx j),fun _ => .ax i j⟩
  | prod x y _ _ i j =>
    have w := (oldRule x).trans ((and_congr i.1 j.1).trans (oldRule y).symm)
    refine ⟨w,fun k => ?_⟩
    obtain ⟨g,v⟩ := (oldRule x).mp k
    exact .prod (original x k) (original y (w.mp k)) (i.2 g) (j.2 v)

theorem kinds (x : R Q Γ X (sort s)) (y : D Q Γ X (sort t)) : Old s ↔ Old t :=
  (classes (joint (Subject.sound x) y (.red .refl))).1

private theorem terminal (h : Q.ax (old q) s) : False := by
  cases h with | keep x => exact gate.terminal x

private theorem varType {i} (d : D Q Γ (var i) X) : ∃ s, D Q Γ X (sort s) := by
  generalize eq : var i = x at d
  induction d generalizing i with
  | start x => exact ⟨_, .wk x x⟩
  | @wk _ x _ _ _ _ a h _ =>
    cases x with
    | var =>
      obtain ⟨_, k⟩ := h rfl
      exact ⟨_, .wk k a⟩
    | _ => cases eq
  | conv _ _ a _ => exact ⟨_, a⟩
  | reduce bad => cases bad
  | _ => cases eq

theorem literal (d : D Q Γ X (sort (old q))) : ∃ A B, X = pi A B := by
  cases X with
  | sort =>
    cases view d with
    | ax a c =>
      cases sortEq c
      cases a with
      | @keep i _ k => rcases i with _ | (_ | _) <;> cases k
  | var =>
    obtain ⟨_,k⟩ := varType d
    cases view k with | ax a _ => exact (terminal a).elim
  | pi => exact ⟨_,_,rfl⟩
  | lam => exact (noLambda d).elim
  | app =>
    obtain ⟨_,_,_,k,_⟩ := SortPaths.active d
    exact (terminal k).elim

private theorem args (h : Q.rule s t (old q)) : s = old e ∧ t = old e := by
  cases original h trivial with
  | keep k =>
    obtain ⟨rfl,rfl⟩ := inputs k
    exact ⟨rfl,rfl⟩

theorem atE (v : R Q Γ X (sort s)) (d : D Q Γ X (sort (old e))) :
    R Q Γ X (sort (old e)) := by
  have k := classes (joint (Subject.sound v) d (.red .refl))
  have w := (Outer.sameMain (k.2 (k.1.mpr trivial))).mpr (.inl rfl)
  rcases w with rfl | rfl
  · exact v
  obtain ⟨_,_,rfl⟩ := literal (Subject.sound v)
  obtain ⟨_,_,x,y,i⟩ := Pair.form v
  obtain ⟨rfl,rfl⟩ := args i
  exact .prod x y (Rules.keep (Rule.keep gate.self))

theorem atQ (v : R Q Γ X (sort s)) (d : D Q Γ X (sort (old q))) :
    R Q Γ X (sort (old q)) := by
  obtain ⟨_,_,rfl⟩ := literal d
  obtain ⟨_,_,x,y,_⟩ := Pair.form v
  cases view d with
  | prod i j h c =>
    cases sortEq c
    obtain ⟨rfl,rfl⟩ := args h
    exact .prod (atE x i) (atE y j) (Rules.keep (Rule.keep gate.other))

/-- This implication is needed separately at both product inputs. -/
def Up (Γ : List Term) (M : Term) :=
  R Q Γ M (sort a) → D Q Γ M (sort b) → R Q Γ M (sort b)

theorem form (l : Up Γ A) (r : Up (A :: Γ) B) : Up Γ (pi A B) := by
  intro f g
  obtain ⟨_,_,x,y,i⟩ := Pair.form f
  cases view g with
  | prod d e j w =>
    cases sortEq w
    have h := kinds x d
    have k := kinds y e
    cases j
    rename_i j
    cases i with
    | self =>
      cases j <;> simp [Old] at h k
      exact .prod (l x d) (r y e) (Rules.keep Rule.inner)
    | keep i =>
      cases i <;> cases j <;> simp [Old] at h k
      · exact .prod x (r y e) (Rules.keep Rule.right)
      · exact .prod x (atQ y e) (Rules.keep Rule.strict)
      · exact .prod (l x d) y (Rules.keep Rule.inner)

end FrontierResearch.OneEntry.Same
