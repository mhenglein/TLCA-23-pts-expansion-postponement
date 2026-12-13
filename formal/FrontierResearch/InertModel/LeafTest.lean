import FrontierResearch.InertModel.Example

namespace FrontierResearch.InertModel.LeafTest
open Tm Regular RuleRoute SortPaths

inductive Level
  | star | box | a | o | b
open Level

inductive Ax : Level → Level → Prop
  | lower : Ax star box
  | upper : Ax a o

inductive Ru : Level → Level → Level → Prop
  | arrow : Ru star star star
  | poly : Ru box star star
  | use : Ru a star star
  | redex : Ru o o b

def P : Spec Level := ⟨Ax,Ru⟩
def T : Tm Level := app (lam (sort a) (var 0)) (var 0)

/-- Only a is active and no rule returns a. -/
theorem safe (s : Level) : Safe P s := by
  rintro t _ ⟨_,_,_,ax,rule⟩ ⟨_,_,out⟩
  cases ax
  · cases rule
  · cases out

/-- The earlier hypothesis fails at the odd return through star. -/
theorem separation : Obstruction P ∧ ¬ OutputObstruction P ∧ EP P := by
  refine ⟨⟨star,a,.dom .nil Ru.arrow,⟨_,.dom .nil Ru.use⟩,_,_,_,Ax.upper,Ru.redex⟩,?_,
    postponementSafe (fun s _ => safe s)⟩
  rintro ⟨s,_,_,r,u,v⟩
  exact safe s r u v

theorem typed : R P [sort a] T (sort a) := by
  have g : R P [] (sort a) (sort o) := .ax Ax.upper
  have l : R P [sort a] (sort a) (sort o) := .wk g g
  have f : R P [sort a] (lam (sort a) (var 0)) (pi (sort a) (sort a)) :=
    .abs (.start l) (.prod l (.wk l l) Ru.redex)
  exact .app (B := sort a) f (.start g)

/-- Two distinct representatives. Normality or uniqueness would be false. -/
theorem distinct : SafeRep P [sort a] T T ∧ SafeRep P [sort a] T (var 0) ∧
    Red T (var 0) ∧ T ≠ var 0 := by
  have y : R P [sort a] (var 0) (sort a) := .start (.ax Ax.upper)
  exact ⟨⟨.red .refl,a,Subject.sound typed,safe a⟩,
    ⟨.red .beta,a,Subject.sound y,safe a⟩,.beta,by intro e; cases e⟩

theorem strict : D P [var 0,sort a] (var 0) (T.ren Nat.succ) ∧
    Final P [var 0,sort a] (var 0) (T.ren Nat.succ) ∧
    ¬ R P [var 0,sort a] (var 0) (T.ren Nat.succ) := by
  have y : R P [sort a] (var 0) (sort a) := .start (.ax Ax.upper)
  have g : D P [var 0,sort a] (var 0) (T.ren Nat.succ) :=
    .conv rfl (Subject.sound (.start y)) (Subject.sound (.wk typed y))
      (.symm (.red (distinct.2.2.1.ren _)))
  refine ⟨g,separation.2.2 _ _ _ g,?_⟩
  intro h
  have r : Red (var 1) (T.ren Nat.succ) := Pair.varInv h .zero
  cases FreshSpine.variableOnly r

/-- This is only a failure of the hypothesis. -/
theorem diagonal : OutputObstruction Delay.P := by
  have h : Delay.P.rule () () () := trivial
  exact ⟨(),(),.dom .nil h,Reach.refl _ _,⟨_,_,_,trivial,h⟩,_,_,h⟩

end FrontierResearch.InertModel.LeafTest
