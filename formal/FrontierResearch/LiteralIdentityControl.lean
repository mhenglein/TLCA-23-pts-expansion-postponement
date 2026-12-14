import FrontierResearch.LiteralIdentityCriterion
import FrontierResearch.LambdaInputControl

namespace FrontierResearch.LiteralIdentity.Control
open Tm
open RequestSupport.Control (P e)
open ExtraArgument.Fixed (NF)
open LambdaInput.Control (W B normals succeeds)

/-- The hypotheses include exact, inhabited judgments. The instantiation
    creates a new step, yet its endpoint has a sort. -/
theorem literal :
    NF (app (var 0) (I false)) ∧ R P [W] (var 0) W ∧
    R P [W] (I false) (F false) ∧ R P [W] W e ∧ LambdaInput.Cofinal P [W] W ∧
    Red (B.inst (I false)) e ∧ ∃ s, R P [W] e (sort s) := by
  obtain ⟨x, y, z, c, _, r, _⟩ := succeeds
  exact ⟨normals.2.2.2, x, y, z, c, r, normal y c r .sort⟩

def K := F false
def G := pi K K
def J := lam K (var 0)
def b := app (app (var 0) (I false)) e

/-- At a product instead of a literal sort the omitted call is a
    function. Erasing it leaves a second redex, despite source normality. -/
theorem second :
    R P [] J G ∧ NF J ∧ R P [G] (app (var 0) (I false)) K ∧
    R P [G] b e ∧ NF b ∧ erase false singleMark b = app (I false) e ∧
    Red (b.inst J) (app (I false) e) ∧ Red (app (I false) e) e ∧
    (∀ M, Red b M → erase false singleMark M ≠ e) ∧ R P [] e e := by
  have z : R P [] e e := .ax trivial
  have k : R P [] K e := .prod z (.wk z z) trivial
  have g : R P [] G e := .prod k (.wk k k) trivial
  have j : R P [] J G := .abs (s := false) (.start k) g
  have i : R P [] (I false) K := .abs (s := false) (.start z) k
  have y : R P [G] (app (var 0) (I false)) K := .app (.start g) (.wk i g)
  have n : NF b := .app normals.2.2.2 .sort (by intro _ _ h; cases h)
  refine ⟨j, .lam (.pi .sort .sort) .var, y, .app y (.wk z g), n, rfl, .app .beta .refl,
    .beta, ?_, z⟩
  intro M r u
  cases n.frozen r
  cases u

/-- Instantiating an unmarked parameter with a marked variable can
    require a genuine forward reduction in the substitution law. -/
theorem direction :
    (erase false (up singleMark) B).inst (erase false singleMark (var 0)) = app (I false) e ∧
    erase false singleMark (B.inst (var 0)) = e ∧ ¬ Red e (app (I false) e) :=
  ⟨rfl, rfl, fun h => by cases h.fromSort⟩

end FrontierResearch.LiteralIdentity.Control
