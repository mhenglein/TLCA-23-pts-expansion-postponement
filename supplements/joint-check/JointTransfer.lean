import DomainTable
import LiftControl
import MarkerCorners

namespace FrontierResearch.JointChecks
open Tm Regular Uniqueness SortPaths
universe u

open DomainLists SortLift LambdaInput

/-- Once an R-typed subject can change its sort to any ordinary
    one, there is no need to select a fixed cofinal source sort. -/
theorem transferOfSwitch {S : Type u} {P : Spec S} {Γ : List (Tm S)} {m n : Tm S} {q : S}
    (k : SortMarker.Switch P) (h : Cofinal P Γ m) (d : D P Γ n (sort q)) (c : Conv m n) :
    Stays P Γ m q := by
  obtain ⟨_, l, r⟩ := c.join
  apply SortLift.Stays.up (r := l)
  intro X x
  obtain ⟨_, _, u, z⟩ := h (l.trans x)
  exact ⟨_, u, k z (Subject.reduction d ((r.trans x).trans u))⟩

theorem noLossOfLists {S : Type u} {P : Spec S} (g : CompatibleLists P) (v : S × S) :
    ¬ SortLift.Loss P v := by
  rintro ⟨Γ, m, x, h, bad⟩
  have c : Cofinal P Γ m := by
    intro V k
    obtain ⟨_, r, y⟩ := x k
    exact ⟨_, _, r, y⟩
  exact bad (transferOfSwitch (fun _ _ _ _ a b => exactSort g a b) c h (.red .refl))

theorem changed : SortLift.Edge table True (true,false) (true,false) :=
  .right (a := false) (b := false) (i := false) (k := false)
    ⟨by decide, Three.extra, Three.one, Three.zero, (by intro h; cases h),
      .diag _, .diag _, .diag _, pair, .diag _, pair⟩ (by decide) (by intro _; decide)

theorem cycleWithoutLoss :
    Cycle table ∧ ¬ Ranked table ∧ ∀ v, ¬ Loss table v := by
  refine ⟨⟨_, _, changed, .nil⟩, ?_, noLossOfLists accepts⟩
  rintro ⟨_, _, h⟩
  exact (Nat.lt_irrefl _) (h changed)

theorem fixedDouble :
    (∀ (S : Type u) (P : Spec S), EP P) ↔ DoubleTest SortMarker.M :=
  SortMarker.fixed.trans (doubleCriterion _)

end FrontierResearch.JointChecks
