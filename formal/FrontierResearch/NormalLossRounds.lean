import FrontierResearch.NormalLossSteps

namespace FrontierResearch.NormalLoss
open Tm Regular
open NormalTelescope (Tel feed)
open TwoActual (Input top stage feedDev)
open ClosedReturn (Lost)
open PrincipalSupply (question WN)
open Delay (advance)
open ActualIdentity (copy)
open DependentDomain (fixed)
universe u
variable {S : Type u} {P : Spec S} {Z : List (Tm S)} {e : S} {X E a : Tm S} {σ : Nat → Tm S}
  {i k : Nat}

def test (e : S) (Z : List (Tm S)) (E : Tm S) (σ : Nat → Tm S) :=
  top e (source e Z E σ)

theorem one (v : Input P e Z E σ) :
    dev (test e Z E σ) = question e Z (first e Z E) σ := by
  rw [test, top, dev, fixed (seed v).norm, fixed (ClosedReturn.fixed v.rules).2.1]
  exact initial v

theorem two (v : Input P e Z E σ) :
    advance 2 (test e Z E σ) = question e Z (stage e Z E var) σ := by
  change dev (dev _) = _
  rw [one v, questionDev v, first, feedDev (SingleChange.variables v.tel.valid Tel.nil.valid)
    (by intro _ _ eq; cases eq), v.passDev]
  rfl

theorem three (v : Input P e Z E σ) :
    advance 3 (test e Z E σ) = question e Z (copy Z E) σ := by
  rw [show 3 = 2+1 from rfl, Budget.compose, two v, advance, advance, questionDev v, stage,
    feedDev (SingleChange.variables v.tel.valid Tel.nil.valid) (by intro _ _ eq; cases eq)]
  change question e Z (feed Z var (dev (NormalTelescope.abs Z E))) σ = _
  rw [fixed (v.tel.normalAbs v.normal)]
  rfl

theorem fromThree (v : Input P e Z E σ) (k : Nat) :
    advance (3+k) (test e Z E σ) = question e Z (advance k (copy Z E)) σ := by
  rw [Budget.compose, three v, iterate v]

theorem finish (v : Input P e Z E σ) :
    advance (3+Z.length) (test e Z E σ) = question e Z E σ := by
  rw [fromThree v, follow (copied v)]

theorem terminates (v : Input P e Z E σ) : WN (test e Z E σ) := by
  refine ⟨_, ?_, PrincipalSupply.questionNF v⟩
  rw [← finish v]
  exact Budget.later (Nat.zero_le _) _

theorem image (v : Input P e Z E σ) (k : Nat) :
    ∃ X, R P Z X (sort e) ∧ advance (k+1) (test e Z E σ) = question e Z X σ := by
  match k with
  | 0 => exact ⟨_, firstTyped v, one v⟩
  | 1 => exact ⟨_, secondTyped v, two v⟩
  | i+2 =>
    rw [show i+2+1 = 3+i by omega]
    exact ⟨_, (copied v).all (Budget.later (Nat.zero_le i) _), fromThree v i⟩

theorem permanent (v : Input P e Z E σ) (k : Nat) :
    Lost P [] (advance k (test e Z E σ)) ↔ ¬ R P [] (advance k (test e Z E σ)) (sort e) := by
  rw [TwoActual.noSort]
  apply not_congr
  refine ⟨?_, fun w => ⟨_, _, .refl, w⟩⟩
  cases k with
  | zero => exact fun _ => (seed v).start 0 (by decide)
  | succ k =>
    obtain ⟨X, a, w⟩ := image v k
    rw [w]
    exact fun h => (frame v a).mpr (recover v a h)

end FrontierResearch.NormalLoss
