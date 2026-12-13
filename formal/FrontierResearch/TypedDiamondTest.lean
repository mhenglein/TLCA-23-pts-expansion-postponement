import FrontierResearch.TypedDiamond

namespace FrontierResearch.TypedDiamond
open Tm Regular ContextStep ContextInput
open Erasing (One Term bind e)
open Universal (Ω Code)
open HeadCall (Recover CanType)
universe u

/-- Only the fourth R typing is missing. -/
structure Three (Γ : List Term) (S X Y : Term) : Prop where
  source : R Ω Γ S e
  first : R Ω Γ X e
  second : R Ω Γ Y e

def Meet (X Y : Term) := ∃ Z, Red X Z ∧ Red Y Z ∧ CanType Ω [] Z

def Peak := ∀ {S X Y}, Three [] S X Y → One S X → One S Y → Meet X Y

def Test := ∀ {S X Y W}, Three [] S X Y → Diamond S X Y W → Meet X Y

def Strict := ∀ {S X Y W}, Three [] S X Y → Diamond S X Y W →
  (¬ Red X Y) → (¬ Red Y X) → Meet X Y

def Exact := ∀ {S X Y W}, Three [] S X Y → Diamond S X Y W → R Ω [] W e

variable {Γ : List Term} {S X Y W A B a b L T : Term} {p : Code}

theorem meet (d : Diamond S X Y W) : Meet X Y ↔ Recover Ω [] W := by
  constructor
  · rintro ⟨_,l,r,h⟩
    exact ⟨_,d.least l r,h⟩
  · rintro ⟨_,l,h⟩
    exact ⟨_,d.first.red.trans l,d.second.red.trans l,h⟩

theorem three (k : R Ω Γ (var 0) (checker none A B))
    (d : R Ω (A :: Γ) b B) (w : R Ω Γ (pi A B) (sort p))
    (y : R Ω Γ a L) (l : Red A L) :
    Three Γ (top A b a) (left A b a) (right A b a) := by
  obtain ⟨_,x⟩ := domain w
  have u := ContextForce.rules
  have f := Has.abs d w
  have h : R Ω (A :: Γ) (app (sh (var 0)) (var 0)) (pi B e) := fresh x k
  have r := (formations u x k f d).1
  have call : ∀ {m}, R Ω (A :: Γ) m e → R Ω Γ (app (lam A m) a) e := by
    intro m j
    have s : R Ω (A :: Γ) e e := (valid d).sorts u.ax
    have v := Has.abs j (.prod x s (u.rule _))
    exact .app (B := e) (.reduce rfl v (.pi l .refl)) y
  exact ⟨call (.app (B := e) h (fresh x f)),call (.app (B := e) h d),
    (useBefore k f r y l).2⟩

theorem extract (t : Test) (v : Three Γ (top A b a) (left A b a) (right A b a)) :
    Recover Ω Γ (b.inst a) := by
  have z : Three [] (bind Γ (top A b a)) (bind Γ (left A b a)) (bind Γ (right A b a)) :=
    ⟨Erasing.close v.source,Erasing.close v.first,Erasing.close v.second⟩
  have s := close (raw A b a) Γ
  obtain ⟨_,l,_,g⟩ := reopen (W := bottom b a) (valid v.source) ((meet s).mp (t z s))
  obtain ⟨_,_,rfl,_,q⟩ := ContextForce.rigid l
  obtain ⟨_,_,_,j,_⟩ := Pair.appInv g
  exact ⟨_,q,_,j⟩

theorem calls (t : Test) : HeadCall.Test Ω := by
  intro Γ A b a T d
  obtain ⟨_,_,f,y,_⟩ := Pair.appInv d
  obtain ⟨B,_,r,x,w⟩ := Repair.generation f
  obtain ⟨_,_,eq,l,_⟩ := r.pi_inv
  cases eq
  have v := prepare ContextForce.rules w
  have k : R Ω (checker none A B :: Γ) (var 0) (checker none (sh A) (underOne B)) :=
    .start v
  have h := extract t (three k (Regular.below x v) (.wk w v) (.wk y v) (l.ren Nat.succ))
  unfold underOne at h
  rw [← ren_inst] at h
  exact ContextForce.drop (valid w) h

theorem restrict (t : Peak) : Test := fun v s => t v s.left s.right

theorem necessary (ep : EP Ω) : Peak := by
  intro S X Y h l r
  obtain ⟨_,p,q⟩ := ((Conv.red l.red).symm.trans (.red r.red)).join
  obtain ⟨_,_,d⟩ := Repair.drop (ep _ _ _ (Subject.reduction (Subject.sound h.first) p))
  exact ⟨_,p,q,_,d⟩

theorem criterion : (∀ (I : Type u) (H : Spec I), EP H) ↔ Test :=
  HeadCall.universal.trans ⟨fun h => restrict (necessary (HeadCall.fixed.mpr h)),calls⟩

theorem peakCriterion : (∀ (I : Type u) (H : Spec I), EP H) ↔ Peak :=
  HeadCall.universal.trans ⟨fun h => necessary (HeadCall.fixed.mpr h),fun t => calls (restrict t)⟩

theorem strictCriterion : (∀ (I : Type u) (H : Spec I), EP H) ↔ Strict := by
  rw [criterion]
  refine ⟨fun t {_ _ _ _} h d _ _ => t h d,fun t => ?_⟩
  intro S X Y W h d
  by_cases l : Red X Y
  · exact ⟨_,l,.refl,_,h.second⟩
  by_cases r : Red Y X
  · exact ⟨_,.refl,r,_,h.first⟩
  exact t h d l r

theorem exactCriterion : (∀ (I : Type u) (H : Spec I), EP H) ↔ Exact := by
  refine ⟨fun ep => ?_,fun t => criterion.mpr ?_⟩
  · intro S X Y W h d
    have u := HeadCall.fixed.mpr (HeadCall.universal.mp ep)
    exact Repair.exactSort (Repair.drop (u _ _ _
      (Subject.reduction (Subject.sound h.first) d.first.red)))
  · intro S X Y W h d
    exact ⟨_,d.first.red,d.second.red,_,t h d⟩

end FrontierResearch.TypedDiamond
