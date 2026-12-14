import FrontierResearch.FixedPredicateShort

namespace FrontierResearch.FixedPredicate
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Rules Tel wrap closedRen closed anywhere)
open SingleChange (SomeSort)
open HeadCall (Recover)
universe u
variable {S : Type u} {P : Spec S} {e : S} {A C Y a : Tm S}

theorem afterNew (r : Rules P e) (v : Frame P e A Y C)
    (h : Recover P [new e] (subject e A Y C (var 2))) : SomeSort P [Y] C := by
  have u := atNew r
  have y := anywhere (v.section r) (Tel.nil.valid.extend u)
  exact read r v ((valid y).extend y) (openLam y h)
    (trackNew (thirdVar u _ _) _ _ _) (still.app (still.app (still.app (varStill _) _) _) _)

theorem afterActual (r : Rules P e) (v : Frame P e A Y C)
    (h : Recover P [] (subject e A Y C (actual e))) : SomeSort P [Y] C := by
  have y := v.section r
  exact read r v ((valid y).extend y) (openLam y h)
    (trackThird e (variableAt (secondVar y _))) (still.ofHead (third _ _ _ _) (varStill _))

theorem plug (r : Rules P e) (v : Frame P e A Y C) (a : Tm S) :
    (subject e A Y C (var 2)).inst a = subject e A Y C (sh (sh a)) := by
  simp only [subject, inner, wrap, finish, useAt, twoArgs, inst, sub, sh, sub_ren_succ,
    closed (v.section r), closed v.right, closed v.left, closed (v.pred r)]
  rfl

theorem plugFixed (r : Rules P e) (v : Frame P e A Y C) :
    (subject e A Y C (var 2)).inst (actual e) = subject e A Y C (actual e) := by
  rw [plug r v, sh, sh, closedRen (typed r), closedRen (typed r)]

end FrontierResearch.FixedPredicate
