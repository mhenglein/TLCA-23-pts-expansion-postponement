import FrontierResearch.WrappedCalls.Checks
import FrontierResearch.WrappedCalls.Frames

namespace FrontierResearch.WrappedCalls.FrameTest
universe u
open Tm TwinStream HeadFrame Frames Checks Supply
open FrontierResearch.WrappedCalls.Descent
open Loop (Term s)
open Delay (P)

/-- Even a single stage of Q036 cannot be such an instance. No
    typing of the family, equality of annotations or closure is needed
    for this version of the exclusion. -/
theorem impossible {S : Type u} {Q : Spec S} {Γ} {m T n : Tm S} {σ}
    (d : D Q Γ m T) (r : Ready m) (l : Plain σ) (k : Red m n) (t : Stable n)
    (W : Nat → Tm S) (e : W 0 = m.sub σ)
    (h : ∀ i, ∃ s A Z Y, Head (W i) (frame s A Z (W (i+1)) Y)) : False := by
  apply noSequence d r l k t W e
  intro i
  obtain ⟨_,_,_,_,p⟩ := h i
  exact ⟨_,_,_,p,.inr ⟨_,.here,by intro j; cases j⟩⟩

private theorem visit (i : Nat) : Visit (finite i) (finite (i+1)) := by
  let l := DescentTest.family i
  have u : Head (Stream.next l.W l.B) (pi s (Stream.out l.W l.B)) := by
    refine .cons .root ?_
    rw [Stream.contractPi l.x l.y]
    exact .nil
  exact ⟨_,_,_,u,.inr ⟨_,.here,by intro j; cases j⟩⟩

theorem lengths (i : Nat) : Prefix i (finite i) := by
  induction i with
  | zero => exact .stop
  | succ i ih => exact .step (visit i) ih

/-- Without readiness a size-zero open input has typed instances
    giving arbitrarily many visits. Each image is an application. -/
theorem neutral (i : Nat) :
    D P [s] (var 0) s ∧ Stable (var 0 : Term) ∧ ¬ Ready (var 0 : Term) ∧
    mass (var 0 : Term) = 0 ∧ Plain (fun _ => finite (i+1)) ∧
    R P [] (finite (i+1)) s ∧ Prefix (i+1) ((var 0).sub (fun _ => finite (i+1))) := by
  refine ⟨.start (.ax (t := ()) trivial),?_,DemandTest.source.2.2.2,rfl,?_,(down _).1,lengths _⟩
  · intro _ h
    exact h.preserve (Q := fun t => t = var 0) (by rintro _ _ rfl p; cases p; rfl) rfl
  · intro j; constructor <;> intros _ _ e <;> cases e

end FrontierResearch.WrappedCalls.FrameTest
