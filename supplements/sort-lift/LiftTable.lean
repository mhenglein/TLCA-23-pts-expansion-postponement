import LiftTransfer
import CloudPilot23
import Recovery
import CofinalSort

namespace FrontierResearch.SortLift
open Tm Regular Uniqueness SortPaths

/-- 0:0, 0:1, 1:1. Both rules start in 0 and return their second input. -/
inductive TwoAx : Bool → Bool → Prop where
  | zz : TwoAx false false
  | zo : TwoAx false true
  | oo : TwoAx true true

inductive TwoRule : Bool → Bool → Bool → Prop where
  | z : TwoRule false false false
  | o : TwoRule false true true

def two : Spec Bool := ⟨TwoAx, TwoRule⟩

theorem twoFinite : Palette Bool := by
  refine ⟨[false, true], ?_⟩
  intro p
  cases p <;> simp

theorem twoUnique : UniqueInputs two := by
  intro _ _ _ _ _ f g _ _
  cases f <;> cases g <;> exact ⟨rfl, rfl⟩

theorem twoNoConflict (lo : Nat) : ¬ LambdaInput.Conflict two lo := by
  intro h
  obtain ⟨_, z⟩ := conflictLoss twoFinite h
  exact noLoss (finiteInputs twoFinite) (uniqueRanked twoUnique) z

theorem twoJoint : Joint two false true := .ax TwoAx.zz TwoAx.zo

theorem twoUnstable : ¬ SortRecovery.AxStable two := by
  intro h
  cases h twoJoint TwoAx.zz

theorem twoTwin : CloudPilot23.Twin two false true :=
  ⟨twoJoint, false, false, .diag _, ⟨_, _, TwoAx.zz, TwoRule.z⟩, ⟨_, _, TwoAx.oo, TwoRule.o⟩⟩

theorem twoIncompatible : ¬ CloudPilot23.Compatible two := by
  intro h
  obtain ⟨a, b, x, y, r⟩ := h TwoRule.z TwoRule.o (.diag _) twoJoint
  have k : b = false := by
    rcases y with z | ⟨_, z⟩
    · exact z
    · exact (z twoTwin).elim
  cases k
  cases r

theorem twoPossible : CofinalSort.Possible two false true := by
  have z : Active two false := ⟨_, _, _, TwoAx.zz, TwoRule.z⟩
  have h : false ≠ true := by decide
  refine ⟨h, twoJoint, .base ⟨h, z, twoJoint⟩, false, ?_, ?_⟩
  · exact .left h TwoRule.z TwoRule.o (.diag _) twoJoint (.stop _)
  · exact fun g => g (RuleRoute.Reach.refl _ _) z

theorem twoUnranked (r : CofinalSort.Ranking two) : False := by
  have edge : CofinalSort.Edge two false true false true :=
    .cod TwoRule.z TwoRule.o (.diag _) twoJoint (by intro miss; cases miss) (by intro miss; cases miss)
  have active : Active two true := ⟨_, _, _, TwoAx.oo, TwoRule.o⟩
  exact (Nat.lt_irrefl _) ((r.down twoPossible twoPossible edge).2 active)

/-- The new graph has loops too. No change of source input can occur. -/
theorem twoLoop : Edge two False (false,true) (false,true) :=
  .right (a := false) (b := false) (i := false) (k := false)
    ⟨(by decide), TwoRule.z, TwoRule.z, TwoRule.o, (by intro miss; cases miss),
      .diag _, twoJoint, .diag _, twoJoint, .diag _, .diag _⟩ (by decide) False.elim

end FrontierResearch.SortLift
