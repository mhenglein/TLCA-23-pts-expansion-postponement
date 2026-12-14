import FrontierResearch.VisibleArgumentSeparate
import FrontierResearch.DependentDomainInfinite

namespace FrontierResearch.VisibleArgument
open Tm Regular
open Delay (P)
open Loop (s Term)
open DependentDomain.Control (tower sorted unfoldTower noNormal)
open NormalTelescope (anywhere starRules closedRen)
open NormalReturn (arr)
open ContextStep (sh)
open BareResult (Bare)

/-- A variable z at the nonnormalizing tower has an assignment
    ★ → tower 1. Both z and z ★ occur as arguments of h. -/
def headType : Term := arr (tower 0) (arr (tower 1) s)
def result : Term := app (app (var 1) (var 0)) (app (var 0) s)
def familyType : Term := pi (tower 0) result

theorem headSorted : R P [] headType s :=
  SingleChange.arrow starRules (sorted 0)
    (SingleChange.arrow starRules (sorted 1) (.ax starRules.ax))

theorem resultSorted : R P [tower 0, headType] result s := by
  have d := anywhere (sorted 0) ((valid headSorted).extend headSorted)
  have x : R P [tower 0, headType] (var 0) (tower 0) := by
    have a := Has.start d
    rwa [closedRen (sorted 0)] at a
  have y : R P [tower 0, headType] (var 1) headType := by
    have a := Has.wk (Has.start headSorted) d
    rwa [closedRen headSorted, closedRen headSorted] at a
  have t : R P [tower 0, headType] (app (var 1) (var 0)) (arr (tower 1) s) := by
    have a := Has.app (B := sh (arr (tower 1) s)) y x
    unfold sh at a
    rwa [inst_ren_succ] at a
  have u : R P [tower 0, headType] (app (var 0) s) (tower 1) := by
    have a := Has.app (B := sh (tower 1)) (.reduce rfl x (unfoldTower 0))
      ((valid x).sorts starRules.ax)
    unfold sh at a
    rwa [inst_ren_succ] at a
  exact .app (B := sort ()) t u

theorem chosen : Family P [headType] 0 (tower 0) result := by
  refine ⟨knows (.inl Reflection.oneSort.1), .inr ?_, .functional Reflection.oneSort.1,
    ⟨(), .prod (anywhere (sorted 0) ((valid headSorted).extend headSorted))
      resultSorted trivial⟩, ⟨_, .refl, .more (.here .var)⟩⟩
  exact .app (.app .var .var) (.app .var .sort)

theorem notNormal : FailedReturn.NoNormal familyType := by
  intro _ r n
  obtain ⟨_, _, rfl, k, _⟩ := r.pi_inv
  cases n with
  | pi a _ => exact noNormal 0 k a

def expanded (X : Term) := app (lam s (sh X)) s

theorem expands (X : Term) : Red (expanded X) X :=
  Red.beta.trans (by rw [sh, inst_ren_succ]; exact .refl)

theorem strict :
    Fits P [familyType, headType] (var 0) (expanded (sh familyType)) ∧
    ¬ DependentDomain.Fit P [familyType, headType] (var 0) (expanded (sh familyType)) := by
  obtain ⟨_, t⟩ := chosen.typed
  exact separates (chosen.up t) .zero (.red (expands _))

end FrontierResearch.VisibleArgument
