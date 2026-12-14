import FrontierResearch.ThreeInputsOne

namespace FrontierResearch.ThreeInputs
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Rules closed closedRen seven finish arrSub check checkRen)
open NormalReturn (arrRen)
open HeadCall (Recover)
open Penultimate (Seed applied)
open TwinStream (Head)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e p t : S} {T U W : Tm S}
  {a c g h r w x y : Tm S} {σ : Nat → Tm S} {j k : Nat}

/-- The varying annotation is an independent arrow at the same closed
    domain. The argument completing the outer redex is a variable. -/
structure Jump (P : Spec S) (e : S) (Γ : List (Tm S)) (U W : Tm S) : Prop where
  precursor : R P Γ U (sort e)
  endpoint : Head U (seven e)
  declaration : R P Γ W (sort e)
  product : Head W (controlled e (seven e))
  types : ∀ {T}, R P (W :: Γ) (atIdentity e) T ↔ T = sh (seven e)
  missing : ¬ Recover P (W :: Γ) (sh (seven e))
  before : R P (Penultimate.endWith Γ W U e) (jump e (Penultimate.twice U)) (sort e)
  after : ¬ Recover P (Penultimate.endWith Γ W U e) (finish e)

theorem Jump.notEP (k : Jump P e Γ U W) : ¬ EP P := by
  intro ep
  have t := Subject.reduction (Subject.sound k.before) (alone _ _).red
  exact k.after ⟨_, .refl, _, Repair.exactSort (Repair.drop (ep _ _ _ t))⟩

theorem jumpUnder (r : Rules P e) (x : R P Γ U (sort e)) (w : R P Γ W (sort e))
    (c : Conv W (controlled e U)) :
    R P (Penultimate.endWith Γ W U e) (jump e (Penultimate.twice U)) (sort e) := by
  have y := Has.wk (NormalTelescope.checkSorted r x) w
  have j := Has.start y
  have eq := checkRen e (U.ren Nat.succ) Nat.succ
  have g : ((check e U).ren Nat.succ).ren Nat.succ = check e (Penultimate.twice U) := by
    rw [checkRen, eq]; rfl
  rw [g] at j
  have h := Spines.convRen (Spines.convRen c Nat.succ) Nat.succ
  unfold controlled at h
  rw [arrRen, arrRen, closedRen (ClosedReturn.fixed r).2.2.1, closedRen (ClosedReturn.fixed r).2.2.1] at h
  exact jumps r (.wk (.wk x w) y) (.wk (.start w) y) h j

theorem makeJump (r : Rules P e) (h : Seed P e Z Γ σ) :
    Jump P e Γ (applied Z σ (seven e)) (applied Z σ (controlled e (seven e))) := by
  have p := Penultimate.pair r h.tel h.blocks.supply h.sorted h.same
  have t := typeSort r h.sorted
  have w := Penultimate.appliedTyped r h.tel h.blocks.supply t
  have g := Penultimate.appliedHead r h.tel t σ
  unfold controlled at g
  rw [arrSub, closed (ClosedReturn.fixed r).2.2.1, h.same] at g
  have c : Conv (applied Z σ (controlled e (seven e))) (controlled e (applied Z σ (seven e))) :=
    (Conv.red g.red).trans (.symm (.red (.pi .refl (p.fst.red.ren _))))
  exact ⟨p.first, p.fst, w, g, resultExact r w g, noShift w h.lost,
    jumpUnder r p.first w c, noEnd r w g h.lost _⟩

end FrontierResearch.ThreeInputs
