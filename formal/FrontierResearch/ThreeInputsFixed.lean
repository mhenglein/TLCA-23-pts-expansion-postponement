import FrontierResearch.ThreeInputsBoundary

namespace FrontierResearch.ThreeInputs
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Rules closedRen anywhere seven sevenNF wrap)
open NormalReturn (arr arrRen)
open HeadCall (CanType Recover)
open ExtraArgument.Fixed (NF)
open ClosedReturn (H identity)
open TwinStream (Head)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e s t : S} {T U W : Tm S}
  {u b g h m n r w x y : Tm S} {j k : Nat}

def atIdentity (e : S) := app (var 0) (identity e)
def lambdaBody (e : S) := wrap e (atIdentity e)
def controlled (e : S) (U : Tm S) := arr (H e) U

theorem typeSort (r : Rules P e) (x : R P Γ U (sort e)) :
    R P Γ (controlled e U) (sort e) := by
  have j := anywhere (ClosedReturn.fixed r).2.2.1 (valid x)
  exact .prod j (.wk x j) (r.rule _)

theorem inputNF (e : S) : NF (atIdentity e) := .app .var
  (.lam .sort (.lam .var .var)) (by intro _ _ t; cases t)

theorem bodyNF (e : S) : NF (lambdaBody e) := .lam .sort ((inputNF e).ren _)

theorem resultExact (r : Rules P e) (w : R P Γ W (sort e))
    (h : Head W (controlled e (seven e))) :
    R P (W :: Γ) (atIdentity e) T ↔ T = sh (seven e) := by
  constructor
  · intro u
    obtain ⟨_, _, g, _, t⟩ := Pair.appInv u
    have k := (h.ren Nat.succ).factor (Pair.varInv g .zero)
    have n : NF ((controlled e (seven e)).ren Nat.succ) :=
      (NF.pi (ClosedReturn.fixed r).1 ((sevenNF e).ren Nat.succ)).ren _
    unfold controlled at k n
    rw [arrRen] at k n
    cases n.frozen k
    rw [inst_ren_succ] at t
    exact ((sevenNF e).ren _).frozen t
  · rintro rfl
    have g := Has.reduce rfl (Has.start w) (h.red.ren Nat.succ)
    unfold controlled at g
    rw [arrRen, closedRen (ClosedReturn.fixed r).2.2.1] at g
    have j := Has.app g (anywhere (ClosedReturn.fixed r).2.2.2 (valid g))
    rwa [inst_ren_succ] at j

theorem bodyLoss (r : Rules P e) (w : R P Γ W (sort e))
    (h : Head W (controlled e (seven e))) (k : ¬ CanType P Γ (seven e)) :
    ¬ Recover P (W :: Γ) (lambdaBody e) := by
  intro b
  obtain ⟨_, _, _, t, y, s⟩ := ContextForce.sortedBody r.ax (m := atIdentity e) b
  cases (inputNF e).frozen t
  rw [(resultExact r w h).mp y] at s
  exact noShift w k ⟨_, .refl, _, s⟩

end FrontierResearch.ThreeInputs
