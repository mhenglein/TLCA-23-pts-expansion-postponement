import FrontierResearch.FixedPredicateCriterion

namespace FrontierResearch.FixedPredicate
open Tm Regular
open ExtraArgument.Fixed (NF)
open ContextStep (sh)
open NormalTelescope (Rules Tel wrap closed anywhere)
open NormalReturn (arr)
open SingleChange (arrow)
open ActualIdentity (ident)
universe u
variable {S : Type u} {P : Spec S} {e p q s t : S} {A C Y b n : Tm S} {j : Nat}

def requestTy (e : S) := arr (simple e) (simpleOld e)
def fixedTy (e : S) := arr (simple e) (simple e)
def fixedArg (e : S) := ident (simple e)
def once (e : S) (A Y C h : Tm S) :=
  lam (simple e) (inner e Y (twoArgs (app h (var 1)) A (family e A C)))
def onceTy (e : S) (A Y C : Tm S) := pi (simple e) (result e A Y C)

theorem mono (r : Rules P e) :
    R P [] (requestTy e) (sort e) ∧ R P [] (fixedTy e) (sort e) ∧
    R P [] (fixedArg e) (fixedTy e) ∧ NF (fixedArg e) ∧ NF (fixedTy e) := by
  obtain ⟨p, q⟩ := (fixed r).2.2.2
  have n := (normal e).2.2
  exact ⟨arrow r p q, arrow r p p, idTy r p, .lam n .var, .pi n (n.ren _)⟩

theorem monoStep (e : S) : Erasing.One (requestTy e) (fixedTy e) :=
  .cod (.cod (.cod (.cod (.arg (.beta (b := var 0))))))

theorem onceSorted (r : Rules P e) (v : Frame P e A Y C) :
    R P [] (onceTy e A Y C) (sort e) := by
  have s := (fixed r).2.2.2.1
  exact .prod s (anywhere (resultTy r v) (Tel.nil.valid.extend s)) (r.rule _)

theorem oldOnce (r : Rules P e) (v : Frame P e A Y C) :
    R P [requestTy e] (once e A Y C (var 2)) (onceTy e A Y C) := by
  have s := (fixed r).2.2.2.1
  have t := (mono r).1
  have y := Tel.nil.valid.extend t
  have w := v.validAt (y.extend (anywhere s y))
  have j := Has.app (w.vars (thirdVar t _ _))
    (w.vars (SingleChange.includeVars (secondVar s _) [requestTy e]))
  rw [inst_ren_succ] at j
  exact .abs (build r v (startSimple j (anywhere v.left w) (anywhere (v.pred r) w)))
    (anywhere (onceSorted r v) y)

theorem oncePlug (r : Rules P e) (v : Frame P e A Y C) :
    (once e A Y C (var 2)).inst (fixedArg e) = once e A Y C (fixedArg e) := by
  simp only [once, inner, wrap, finish, twoArgs, inst, sub, sh, sub_ren_succ,
    closed (fixed r).2.2.2.1, closed v.right, closed v.left, closed (v.pred r)]
  rfl

end FrontierResearch.FixedPredicate
