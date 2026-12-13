import FrontierResearch.CompatibleSubstitutions.FixedBody
import FrontierResearch.ContextTest

namespace FrontierResearch.CompatibleSubstitutions.OneHead
open Tm Regular ContextStep ContextInput Universal Erasing
open ContextTest (A H Γ J F useG oldResult newResult premises two)

def old := app (app (var 0) (var 1)) (app F (var 1))

theorem strictExample :
    (¬ R Ω (J :: Γ) useG oldResult) ∧
    Erasing.One oldResult newResult ∧
    Red (W none ContextTest.W (var 1)) (pi (sh J) (body none (var 1))) ∧
    R Ω (sh J :: K none old :: Γ) (body none (var 1)) e ∧
    Answer Ω Γ none ContextTest.W J (var 1) old := by
  have z : R Ω [] e e := .ax trivial
  have d : R Ω [] A e := Erasing.accept z
  have p : R Ω [] (pi A e) e := .prod d (.wk z d) trivial
  have t : R Ω [] H e := prepare ContextForce.rules p
  have j : R Ω [e] H e := .wk t z
  have k : R Ω Γ (var 0) (checker none A e) := .start j
  have w : R Ω Γ (pi A e) e := .wk (.wk p z) j
  have a : R Ω Γ A e := .wk (.wk d z) j
  have b : Plan Ω older (A :: Γ) (var 0) e := .reduce (.start a) (erases e).red
  have y : R Ω Γ (var 1) e := .wk (.start z) j
  have g := taggedRepair ContextForce.rules k w b y (erases e).red premises.1 premises.2.1
  have l : Red (W none ContextTest.W (var 1)) (pi (sh J) (body none (var 1))) :=
    .pi (premises.2.2.1.red.ren _) .refl
  exact ⟨two.2.2.2.2.2.1, two.1, l, g, _, _, _, l, .refl, g⟩

end FrontierResearch.CompatibleSubstitutions.OneHead
