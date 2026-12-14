import MarkerOne

namespace FrontierResearch.SortMarker
open Tm Regular Uniqueness OneEntry OneEntry.Label
open OneEntry.Identity (Q Rules Answer)
open ExtraArgument.Fixed (q NF)
open Guard (Clean Old changeSort back)

open WeakHead (Step)
universe u
variable {X : OneEntry.Term}

def midway (X : OneEntry.Term) :=
  app (inner (liftOld X)) (witness (liftOld X))

theorem both (x : R Q [] X (sort a)) :
    R M [] (midway X) tag ∧ R M [] (midway X) bTerm := by
  have u : R M [] (liftOld X) (sort A0) := keep x
  have d : R M [] (pi (liftOld X) tag) bTerm :=
    .prod u (.wk (show R M [] tag (sort Q0) from .ax Row.useQ) u) (Rules.keep Rule.strict)
  have f : R M [] (inner (liftOld X)) (pi (liftOld X) tag) := .abs (.wk (.ax Row.self) u) d
  exact ⟨.app (B := tag) f (supply u), .app (B := bTerm) (innerB u) (supply u)⟩

theorem raiseStep {x y : TermM} (h : Step x y) : Step (Guard.up x) (Guard.up y) := by
  unfold Guard.up
  induction h with
  | root => rw [Guard.instanceEq]; exact .root
  | left _ i => exact .left i

theorem annSteps (X : OneEntry.Term) :
    Step (annotation X) (Guard.up (midway X)) ∧ Step (Guard.up (midway X)) (sort m1) := by
  obtain ⟨l, k⟩ := stops (liftOld X) (witness (liftOld X))
  exact ⟨raiseStep l, raiseStep k⟩

theorem annContract {A B : TermN} (h : Step A B) : Erasing.One (shell A) (shell B) := by
  have one : Erasing.One A B := by
    induction h with
    | root => exact .beta
    | left _ i => exact .funPos i
  exact .funPos (.ann one)

def Double (t : TermN) := R N [] t g ∧ R N [] t (sort b1)

/-- The two relevant one-step contractions of the whole call both
    admit both assignments. Other steps under the annotation are allowed. -/
def Corners :=
  ∀ ⦃A B⦄, Step A B → Step B (sort m1) →
    Erasing.One (shell A) (shell B) → Step (shell A) g → Step (shell B) g →
    Double (shell B) → Double g →
    R N [] (shell A) g → D N [] (shell A) (sort b1) → R N [] (shell A) (sort b1)

theorem testOfCorners (h : Corners) : Test := by
  intro X x d
  obtain ⟨l, k⟩ := annSteps X
  obtain ⟨u, w⟩ := both x
  have r := l.red.trans k.red
  exact (iffProbe X).mp (h l k (annContract l) (shellStep _) (shellStep _)
    ⟨early k.red (keep u), late k.red (keep w)⟩ ⟨argSelf, argB⟩
    (early r (keep (initial x))) (request r (keep d)))

theorem cornerCriterion : (∀ (I : Type u) (H : Spec I), EP H) ↔ Corners := by
  refine ⟨?_, fun h => criterion.mpr (testOfCorners h)⟩
  intro ep A B l k _ _ _ _ _ u d
  exact oneCriterion.mp ep (l.red.trans k.red) u d

end FrontierResearch.SortMarker
