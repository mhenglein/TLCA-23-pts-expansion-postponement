import FrontierResearch.FixedPredicateTest

namespace FrontierResearch.FixedPredicate
open Tm Regular
open NormalTelescope (Rules Tel anywhere)
open SingleChange (SomeSort)
open HeadCall (Recover)
universe u
variable {S : Type u} {P : Spec S} {e t : S} {A B C Y T f d : Tm S}

def shortForm (e : S) (A Y C : Tm S) :=
  inner e Y (twoArgs (var 1) A (family e A C))

theorem secondVar (d : R P [] T (sort e)) (A : Tm S) :
    Lookup [A, T] 1 T := SingleChange.entry d [] A

theorem thirdVar (d : R P [] T (sort e)) (A B : Tm S) :
    Lookup [A, B, T] 2 T := SingleChange.entry d [A] B

theorem beforeShort (r : Rules P e) (v : Frame P e A Y C) :
    R P [simpleOld e] (shortForm e A Y C) (result e A Y C) := by
  have u := (fixed r).2.2.2.2
  have w := v.validAt (Tel.nil.valid.extend u)
  exact build r v (startSimple (w.vars (secondVar u _))
    (anywhere v.left w) (anywhere (v.pred r) w))

theorem afterShort (r : Rules P e) (v : Frame P e A Y C)
    (h : Recover P [simple e] (shortForm e A Y C)) : SomeSort P [Y] C := by
  have u := (fixed r).2.2.2.1
  exact read r v (Tel.nil.valid.extend u) h
    (trackSimple (secondVar u _) _ _) (still.app (still.app (varStill _) _) _)

def subject (e : S) (A Y C f : Tm S) :=
  lam (sectionTy e A C) (inner e Y (useAt f A (family e A C) (var 1)))

def assignment (e : S) (A Y C : Tm S) :=
  pi (sectionTy e A C) (result e A Y C)

theorem assignmentTy (r : Rules P e) (v : Frame P e A Y C) :
    R P [] (assignment e A Y C) (sort e) :=
  .prod (v.section r) (anywhere (resultTy r v) (Tel.nil.valid.extend (v.section r))) (r.rule _)

theorem before (r : Rules P e) (v : Frame P e A Y C) :
    R P [old e] (subject e A Y C (var 2)) (assignment e A Y C) := by
  have u := atOld r
  have t := Tel.nil.valid.extend u
  have w := v.validAt (t.extend (anywhere (v.section r) t))
  have d := startOld (w.vars (thirdVar u _ _)) (anywhere v.left w) (anywhere (v.pred r) w)
  have y := Has.app d (w.vars (SingleChange.includeVars (secondVar (v.section r) _) [old e]))
  rw [inst_ren_succ] at y
  exact .abs (build r v y) (anywhere (assignmentTy r v) t)

end FrontierResearch.FixedPredicate
