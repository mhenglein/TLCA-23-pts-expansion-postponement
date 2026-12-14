import FrontierResearch.PredicateUseScope

namespace FrontierResearch.PredicateUse
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Rules Tel abs closeProd)
open TwoActual (Input)
open PredicateBinder (base applyTo)
universe u
variable {S : Type u} {P : Spec S} {Z : List (Tm S)} {e : S} {A E f b c a d m z : Tm S}
  {σ : Nat → Tm S} {j : Nat} {r h u : Tm S}

open PredicateBinder (family familyTy inner packed bundled runner packedTy)

theorem shifted (r : Rules P e) (x : R P Z A (sort e)) (c : R P (A :: Z) E (sort e)) :
    count (Z.length + 1) (sh A) = 0 ∧ count (Z.length + 1) (sh (family e A E)) = 0 := by
  have f := familyTy r x c
  exact ⟨outside (Has.wk x x) (Nat.le_refl _), outside (Has.wk f x) (Nat.le_refl _)⟩

theorem innerCount (r : Rules P e) (x : R P Z A (sort e)) (c : R P (A :: Z) E (sort e)) :
    count (A :: Z).length (inner e Z A E) = 1 := by
  obtain ⟨u, v⟩ := shifted r x c
  simp [inner, applyTo, count, u, v]

theorem packedCount (v : Input P e (A :: Z) E σ) (x : R P Z A (sort e)) :
    uses (packed e Z A E σ) = 2 := by
  have d := closeProd v.rules v.tel (v.tel.valid.sorts v.rules.ax)
  have f := (ClosedReturn.runTyped v.rules v.tel v.args).1
  rw [packed, countPredicate, closedCount d, runner, closedCount f, bundled, countAbs v.tel,
    innerCount v.rules x v.typed]

theorem coverAbs (z : Tel P Z) (h : Covered e Z.length m) : Covered e 0 (abs Z m) := by
  induction z generalizing m with
  | nil => exact h
  | cons _ _ x j => exact j (.lam (absent (outside x (Nat.le_refl _)) _) h)

theorem coverPacked (v : Input P e (A :: Z) E σ) (x : R P Z A (sort e))
    (h : GoodType e (Z.length+1) (sh A)) :
    ∃ b, packed e Z A E σ = lam (base e) b ∧ Covered e 0 b := by
  have d := closeProd v.rules v.tel (v.tel.valid.sorts v.rules.ax)
  have f := (ClosedReturn.runTyped v.rules v.tel v.args).1
  have a : Covered e (A :: Z).length (inner e Z A E) :=
    .app (.app (.enter h) (absent (shifted v.rules x v.typed).2 _)) (.var (Nat.zero_ne_add_one _))
  exact ⟨_, rfl, .app (.app (.enter (GoodType.closed e d (v.tel.normalProd .sort)))
    (absent (closedCount f) _)) (coverAbs v.tel a)⟩

end FrontierResearch.PredicateUse
