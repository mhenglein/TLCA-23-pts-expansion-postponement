import FrontierResearch.GuardTest
import FrontierResearch.ManySorts

namespace FrontierResearch.PairTest
open Tm
universe u
variable {S : Type u} {P : Spec S}

/-- No unique sorts, rule completion or normalization hypotheses. -/
theorem sufficient (base : Pair.Test P)
    (extra : ∀ q, Pair.Test (Guard.spec P q)) : EP P := by
  apply Companion.sufficient base
  intro Γ b U V p q s t k w d c r
  obtain ⟨_, g, h⟩ := GuardTest.transfer (extra q) k w d c
  exact ⟨_, _, _, g, h, r⟩

/-- An equivalence of universal statements, at each universe. -/
theorem criterion :
    (∀ (S : Type u) (P : Spec S), EP P) ↔
    (∀ (S : Type u) (P : Spec S), Pair.Test P) :=
  ⟨fun all _ _ => Pair.necessary (all _ _),
   fun all _ _ => sufficient (all _ _) (fun _ => all _ _)⟩

namespace Controls
open ManySorts

private theorem z0 : R ManySorts.P [] z z := .ax (.inl ⟨rfl, rfl⟩)
private theorem y0 : R ManySorts.P [] Y z := by
  have d : R ManySorts.P [] (pi z z) (sort 3) :=
    .prod z0 (.wk z0 z0) (.inl ⟨rfl, rfl, rfl⟩)
  exact .app (B := z) (.abs (.wk z0 z0) d) z0

def context := [pi z Y, z]
def call : Tm Nat := app (var 0) (var 1)

/-- A real input with two distinct possible outputs. The product's
    sort itself has no axiom. -/
theorem twoResults :
    Pair.Test ManySorts.P ∧ R ManySorts.P [] (pi z Y) (sort 3) ∧
    R ManySorts.P [] z z ∧ R ManySorts.P context call Y ∧ R ManySorts.P context call z ∧
    Y ≠ z ∧ ¬ ∃ t, ManySorts.P.ax 3 t := by
  have w : R ManySorts.P [] (pi z Y) (sort 3) :=
    .prod z0 (.wk y0 z0) (.inl ⟨rfl, rfl, rfl⟩)
  have f : R ManySorts.P context (var 0) (pi z Y) := .start (.wk w z0)
  have x : R ManySorts.P context (var 1) z := .wk (.start z0) (.wk w z0)
  have k : R ManySorts.P context call Y := .app (B := Y) f x
  exact ⟨Pair.necessary ep, w, z0, k, .reduce rfl k (.beta (b := z)),
    by simp [Y, z, ManySorts.P]⟩

/-- The guarded test at 1 would have to repair a genuine mismatch.
    The right-hand conclusion also holds directly by contracting Y. -/
theorem mismatch :
    R ManySorts.P [Y] Y (sort 0) ∧ R ManySorts.P [Y] z (sort 1) ∧
    (Pair.Test (Guard.spec ManySorts.P 1) →
      ∃ E, Red Y E ∧ R ManySorts.P [Y] E (sort 1)) ∧
    (∃ E, Red Y E ∧ R ManySorts.P [Y] E (sort 1)) := by
  have d : R ManySorts.P [Y] z (sort 1) :=
    .wk (show R ManySorts.P [] z (sort 1) from .ax (.inr (.inl ⟨rfl, rfl⟩))) y0
  have w : R ManySorts.P [Y] Y z := .wk y0 y0
  have k : R ManySorts.P [Y] (var 0) Y := .start y0
  have r : Red Y z := .beta
  exact ⟨w, d, fun t => GuardTest.transfer t k w d (.symm (.red r)), z, r, d⟩

end Controls
end FrontierResearch.PairTest
