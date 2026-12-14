import FrontierResearch.ThreeInputsFixed

namespace FrontierResearch.ThreeInputs
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Rules applyConv closedRen anywhere seven finish check checkRen)
open NormalReturn (arrRen)
open HeadCall (CanType Recover)
open ExtraArgument.Fixed (NF)
open TwinStream (Head)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e t : S} {Y T U W : Tm S}
  {a b c d g h r w x y : Tm S} {j k : Nat}

def finish (e : S) := app (var 0) (sh (lambdaBody e))
def inside (e : S) := app (var 1) (lambdaBody e)
def jump (e : S) (U : Tm S) := app (lam (controlled e U) (inside e)) (var 1)

theorem alone (e : S) (U : Tm S) : WeakHead.Step (jump e U) (finish e) := by
  have k : (inside e).inst (var 1) = finish e := rfl
  rw [← k]
  exact .root

theorem fixedBody (e : S) : NF (inside e) ∧ NF (finish e) :=
  ⟨.app .var (bodyNF _) (by intro _ _ h; cases h),
    .app .var ((bodyNF _).ren _) (by intro _ _ h; cases h)⟩

theorem bodyTyped (r : Rules P e) (x : R P Γ U (sort e)) :
    R P (controlled e U :: Γ) (lambdaBody e) (NormalTelescope.dummy e (sh U)) := by
  have t := typeSort r x
  have j := Has.start t
  unfold controlled at j
  rw [arrRen, closedRen (ClosedReturn.fixed r).2.2.1] at j
  have g := Has.app j (anywhere (ClosedReturn.fixed r).2.2.2 (valid j))
  rw [inst_ren_succ] at g
  exact .abs (.wk g ((valid g).sorts r.ax)) (NormalTelescope.dummySort r (.wk x t))

theorem jumps (r : Rules P e) (x : R P Γ U (sort e))
    (a : R P Γ (var 1) T) (c : Conv T (controlled e U))
    (y : R P Γ (var 0) (check e U)) : R P Γ (jump e U) (sort e) := by
  have d := typeSort r x
  have j := Has.wk y d
  rw [checkRen] at j
  have g : R P (controlled e U :: Γ) (inside e) (sort e) := .app j (bodyTyped r x)
  have t := Has.abs g (.prod d ((valid g).sorts r.ax) (r.rule _))
  exact applyConv t a c

theorem noEnd (r : Rules P e) (w : R P Γ W (sort e))
    (h : Head W (controlled e (seven e))) (k : ¬ CanType P Γ (seven e)) (Y : Tm S) :
    ¬ Recover P (Y :: W :: Γ) (finish e) := by
  rintro ⟨_, t, _, y⟩
  cases (fixedBody e).2.frozen t
  obtain ⟨_, _, _, b, _⟩ := Pair.appInv y
  exact bodyLoss r w h (k := k)
    (ContextForce.drop (valid (Has.start w)) ⟨_, .refl, _, b⟩)

end FrontierResearch.ThreeInputs
