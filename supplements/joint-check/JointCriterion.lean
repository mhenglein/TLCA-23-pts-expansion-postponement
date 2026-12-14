import JointLambda
import EdgeFinal
import ProbeFinal
import IHeadFinal

namespace FrontierResearch.JointChecks
open Tm Regular Uniqueness SortPaths
universe u
open DomainLists SortRecovery SortMarker
open OneEntry OneEntry.Label
open OneEntry.Identity (Q Rules Answer)
variable {X Y : OneEntry.Term} {x y : TermM}

theorem sortedFirst (d : R M [] x (sort A0)) : R M [] (tower x tag) bTerm :=
  .prod bTyped (.wk (originalProduct d) bTyped) (Rules.keep Rule.inner)

theorem sortedSecond (v : R M [] y bTerm) : R M [] (tower y bTerm) bTerm :=
  .prod bTyped (.wk (piB v) bTyped) (Rules.keep Rule.inner)

/-- All terms outside the varying annotation are binders and
    literal sorts. Even both product assignments are R-sorted. -/
def TwoBinders :=
  ∀ ⦃x y : TermM⦄, R M [] (outer x) (tower x tag) → R M [] (tower x tag) bTerm →
    R M [] (tower y bTerm) bTerm → D M [] (outer x) (tower y bTerm) →
    Repair.Infer M [] (outer x) (tower y bTerm)

def FixedSquare :=
  ∀ ⦃A B C W : OneEntry.Term⦄, Square A B C W →
    let x := liftOld (pi A B)
    let y := liftOld (pi A C)
    R M [] (outer x) (tower x tag) → R M [] (tower x tag) bTerm →
    R M [] (tower y bTerm) bTerm → D M [] (outer x) (tower y bTerm) →
    Repair.Infer M [] (outer x) (tower y bTerm)

theorem specialize (h : TwoBinders) : FixedSquare := by
  intro A B C W _ x y r s t u
  exact h r s t u

theorem reduceSquare (h : FixedSquare) : Identity.Restricted := by
  intro A B C W s _
  have d := Identity.extend s.first
  have v := Identity.extend s.second
  have c := Guard.converts some s.conv
  have w := h s (first (keep d)) (sortedFirst (keep d)) (sortedSecond (keep v))
    (second (keep d) (keep v) c)
  exact ⟨_, .refl, Identity.restore d ((relaxed d c).mp w)⟩

theorem binders : (∀ (S : Type u) (P : Spec S), EP P) ↔ TwoBinders := by
  refine ⟨?_, fun k => Identity.restrictedCriterion.mpr (reduceSquare (specialize k))⟩
  intro ep x y _ _ _ d
  exact Repair.drop (small ep _ _ _ d)

theorem square : (∀ (S : Type u) (P : Spec S), EP P) ↔ FixedSquare :=
  ⟨fun ep => specialize (binders.mp ep),
    fun k => Identity.restrictedCriterion.mpr (reduceSquare k)⟩

open OneEntry.Control (U V W)

/-- The stronger request that fixes the source domain fails on
    an explicit square, even when historical recovery succeeds. -/
theorem boundary :
    let x := liftOld (OneEntry.wrap U)
    let y := liftOld (OneEntry.wrap V)
    R M [] (outer x) (tower x tag) ∧ R M [] (tower x tag) bTerm ∧
    R M [] (tower y bTerm) bTerm ∧ D M [] (outer x) (tower y bTerm) ∧
    Repair.Infer M [] (outer x) (tower y bTerm) ∧
    (¬ R M [] (outer x) (tower x bTerm)) ∧
    ¬ Compare M [] (outer x) (tower x tag) (tower y bTerm) := by
  obtain ⟨d,v,c,_,_,_,n⟩ := Same.incomparable
  have j := Guard.converts some c
  refine ⟨first (keep d), sortedFirst (keep d), sortedSecond (keep v), second (keep d) (keep v) j,
    (relaxed d j).mpr ⟨OneEntry.wrap W,.pi .refl Control.square.left.red, Same.changed.2.2⟩,
    fun k => n (Subject.sound ((unchanged d).mp k)), ?_⟩
  intro k
  have h := Compare.apply k bTyped
  rw [inst_ren_succ, inst_ren_succ] at h
  exact actual.2.2.1 h

end FrontierResearch.JointChecks
