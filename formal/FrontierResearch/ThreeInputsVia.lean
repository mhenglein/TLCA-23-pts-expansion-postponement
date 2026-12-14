import FrontierResearch.ThreeInputsCall

namespace FrontierResearch.ThreeInputs
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Rules closedRen anywhere)
open ClosedReturn (H identity body applyId)
open PredicateBinder (testTy)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e q t : S} {B L : Tm S}
  {u v a b d f g h m n r x y z : Tm S} {i k : Nat}

def Via (P : Spec S) (e : S) (Γ : List (Tm S)) (m : Tm S) :=
  let L := testTy e
  let f := evalArg e
  Call P e (headType e :: Γ) (spine (var 0) L f (sh m)) (H e)
    (body e L f (sh m)) (identity e)

theorem resultTy (r : Rules P e) (x : R P Γ m (testTy e)) :
    R P Γ (result e m) (sort e) := by
  have v := valid x
  have i := anywhere (ClosedReturn.fixed r).2.2.2 v
  exact .app (B := sort e) (applyId i (sortArrow r (anywhere (PredicateBinder.testSort r) v))
    (anywhere (evaluator r).1 v)) x

theorem Data.viaCall (u : Data P e Γ m) (r : Rules P e) : Via P e Γ m := by
  have a := PredicateBinder.testSort r
  have t := (evaluator r).1
  have k := anywhere (fixedHead r) (valid u.has)
  have d := Has.wk u.has k
  rw [closedRen a] at d
  have x := headed r (anywhere a (valid u.has)) (anywhere t (valid u.has)) u.has
  unfold sh at x
  rw [closedRen a, closedRen t] at x
  have z := valid x
  have b := sorted r (anywhere a z) (anywhere t z) d
  obtain ⟨_, n, _, i⟩ := ClosedReturn.fixed r
  have g := (PredicateBinder.normal e).2.2.1
  have h := (evaluator r).2
  have y := u.normal.ren Nat.succ
  refine ⟨.app (normalSpine .var (by intro _ _ e; cases e) g h y) n
    (by intro _ _ e; cases e), ⟨_, _, rfl⟩, normalFamily e g h y,
    b, x, anywhere i z, .app x (anywhere i z), ?_, ?_, noShift k u.loss⟩
  · rw [ClosedReturn.expose]
    exact resultTy r d
  · rw [ClosedReturn.expose]
    have q := u.via.ren Nat.succ
    unfold result spine at q
    rw [ren, ren, ren, closedRen i, closedRen (sortArrow r a), closedRen t] at q
    exact q

end FrontierResearch.ThreeInputs
