import FrontierResearch.SortArgumentFixed
import FrontierResearch.TypedDiamondControl

namespace FrontierResearch.SortArgument.Control
open Tm Regular Erasing Universal
open PairWitness (box hide)
open TypedDiamond.Control (A H)
open HeadCall (CanType)

private theorem eGood : R Ω [] e e := .ax trivial
private theorem aGood : R Ω [] A e := accept eGood
private theorem kGood : R Ω [] H e :=
  ContextInput.prepare ContextForce.rules
    (show R Ω [] (pi A e) e from .prod aGood (.wk eGood aGood) trivial)

/-- The domain differs from e. The result is the bound variable,
    so specializing it at e is essential. -/
def idType := pi A (var 0)

theorem mismatch :
    R Ω [H] idType e ∧
    (¬ ∃ Z, Red e Z ∧ R Ω [H] Z A) ∧
    R Ω [idType,H] (call none) e ∧ CanType Ω [idType,H] (five none) := by
  have d : R Ω [H] A e := .wk aGood kGood
  have w : R Ω [H] idType e := .prod d (.reduce rfl (.start d) .beta) trivial
  have y : R Ω [idType,H] (call none) e :=
    applyAtSort ContextForce.rules w (B := var 0) (.pi .beta .refl)
  exact ⟨w,TypedDiamond.Control.mismatch.2,y,positive w ⟨_,y⟩ .refl ⟨_,w⟩⟩

/-- Reducing inside the first product may discard an actual assignment.
    Here g e has type A, and A is not a reduct of the later codomain e. -/
theorem later :
    R Ω [] (box none A) e ∧ Red (box none A) (box none e) ∧
    R Ω [box none A] (call none) A ∧ ¬ Red e A ∧
    CanType Ω [box none A] (five none) := by
  have w : R Ω [] (box none A) e := .prod eGood (.wk aGood eGood) trivial
  have y : R Ω [box none A] (call none) A := applyAtSort ContextForce.rules w .refl
  exact ⟨w,.pi .refl .beta,y,(fun k => by cases k.fromSort),positive w ⟨_,y⟩ .refl ⟨_,w⟩⟩

/-- All three premises of the restricted question, including a strict
    step on the additional input. The result is built unconditionally. -/
theorem inhabited :
    R Ω [] (hide none e e e) e ∧ R Ω [] A e ∧ One A (e.inst e) ∧
    CanType Ω [hide none e e e] (five none) := by
  have b : R Ω [e] (box none e) e :=
    .prod (.wk eGood eGood) (.wk (.wk eGood eGood) (.wk eGood eGood)) trivial
  have k : R Ω [] (pi e e) e := .prod eGood (.wk eGood eGood) trivial
  have w : R Ω [] (hide none e e e) e := .app (B := e) (.abs b k) eGood
  exact ⟨w,aGood,.beta,(pointwise w (.cons (PairWitness.root _ _ _ _) .nil)).mpr
    ⟨_,.refl,_,eGood⟩⟩

theorem excluded : ¬ NoAppliedBody (five none : Term) := fun h => h.2.2

end FrontierResearch.SortArgument.Control
