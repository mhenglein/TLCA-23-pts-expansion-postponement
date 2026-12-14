import FrontierResearch.ThreeInputsHead

namespace FrontierResearch.ThreeInputs
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Rules closed closedRen anywhere)
open NormalReturn (arr arrRen)
open ExtraArgument.Fixed (NF)
open TwinStream (Head)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p t : S} {B L : Tm S}
  {u v b f g n r x y : Tm S} {k l : Nat}

open PredicateBinder (base testTy)

/-- One open lambda carries the three normal inputs of an evaluator.
    The argument type and the evaluator are closed constants. -/
def pack (e : S) (L f b : Tm S) :=
  lam (base e) (spine (var 0) (sh L) (sh f) (sh b))

def evalArg (e : S) :=
  lam (testTy e) (app (var 0) (sh (PredicateBinder.after e)))

theorem evaluator (r : Rules P e) :
    R P [] (evalArg e) (arr (testTy e) (sort e)) ∧ NF (evalArg e) := by
  have t := PredicateBinder.testSort r
  have x := Has.start t
  rw [closedRen t] at x
  have v := Has.wk (PredicateBinder.both r).2 t
  rw [closedRen (PredicateBinder.baseSort r)] at v
  obtain ⟨_, n, p, _⟩ := PredicateBinder.normal e
  exact ⟨.abs (.app (B := sort e) x v) (sortArrow r t),
    .lam p (.app .var (n.ren _) (by intro _ _ g; cases g))⟩

theorem packNF (e : S) (l : NF L) (y : NF f) (t : NF b) : NF (pack e L f b) :=
  .lam (PredicateBinder.normal e).1
    (normalSpine .var (by intro _ _ g; cases g) (l.ren _) (y.ren _) (t.ren _))

theorem packTy (r : Rules P e) (l : R P Γ L (sort e))
    (y : R P Γ f (arr L (sort e))) (t : R P Γ b L) :
    R P Γ (pack e L f b) (testTy e) := by
  have x := anywhere (PredicateBinder.baseSort r) (valid l)
  have k := Has.start x
  rw [closedRen (PredicateBinder.baseSort r)] at k
  have u := Has.wk y x
  rw [arrRen] at u
  exact .abs (PredicateBinder.use k (.wk l x) u (.wk t x) (.red .refl)) (sortArrow r x)

theorem plain (e : S) (L f b : Tm S) :
    Head (app (pack e L f b) (PredicateBinder.after e)) (app f b) := by
  refine .cons .root ?_
  change Head (spine (PredicateBinder.after e) ((sh L).inst _) ((sh f).inst _) ((sh b).inst _)) _
  unfold sh
  rw [inst_ren_succ, inst_ren_succ, inst_ren_succ]
  exact PredicateBinder.immediate _ _ _ _

theorem encoded (e : S) (L f b : Tm S) :
    Head (app (evalArg e) (pack e L f b)) (app f b) := by
  refine .cons .root ?_
  change Head (app (pack e L f b) ((sh (PredicateBinder.after e)).inst _)) _
  rw [sh, inst_ren_succ]
  exact plain _ _ _ _

end FrontierResearch.ThreeInputs
