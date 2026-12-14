import FrontierResearch.LambdaInputCriterion
import FrontierResearch.RequestSupportControl

namespace FrontierResearch.LambdaInput.Control
open Tm
open ExtraArgument.Fixed (NF)
open RequestSupport.Control (P e K)

def I : Tm Bool := lam e (var 0)
def B : Tm Bool := app (var 0) e
def W : Tm Bool := pi (K e) B

theorem normals : NF B ∧ NF W ∧ NF I ∧ NF (app (var 0) I) := by
  have b : NF B := .app .var .sort (by intro _ _ g; cases g)
  have i : NF I := .lam .sort .var
  exact ⟨b, .pi (.pi .sort .sort) b, i, .app .var i (by intro _ _ h; cases h)⟩

/-- The normal input lambda creates a contraction with no earlier step.
    But the actual result has two sorts and the call succeeds. -/
theorem succeeds :
    R P [W] (var 0) W ∧ R P [W] I (K e) ∧ R P [W] W e ∧ Cofinal P [W] W ∧
    R P [W] (app (var 0) I) (B.inst I) ∧ Red (B.inst I) e ∧
    (∀ Y, Red B Y → e ≠ Y.inst I) ∧
    R P [W] e e ∧ R P [W] e (sort true) ∧ Cofinal P [W] (B.inst I) := by
  have z : R P [] e e := .ax trivial
  have k : R P [] (K e) e := .prod z (.wk z z) trivial
  have y : R P [K e] B e := .app (.start k) (.wk z k)
  have w : R P [] W e := .prod k y trivial
  have f : R P [W] (var 0) W := .start w
  have x : R P [W] e e := .wk z w
  have i : R P [W] I (K e) := .abs (s := false) (.start x) (.prod x (.wk x x) trivial)
  have u : R P [W] W e := .wk w w
  have r : Red (B.inst I) e := .beta
  refine ⟨f, i, u, ?_, .app f i, r, ?_, x, .wk (.ax trivial) w, Cofinal.back ?_ r⟩
  · intro _ d
    cases normals.2.1.frozen d
    exact ⟨_, _, .refl, u⟩
  · intro _ d eq
    cases normals.1.frozen d
    cases eq
  · intro _ d
    cases NF.sort.frozen d
    exact ⟨_, _, .refl, x⟩

end FrontierResearch.LambdaInput.Control
