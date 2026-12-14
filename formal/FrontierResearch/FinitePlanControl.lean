import FrontierResearch.FinitePlanTrap
import FrontierResearch.LoopTest

namespace FrontierResearch.FinitePlan.Control
open Tm Regular Loop LoopTest Uniqueness
open Delay (P)

/-- The weaker test picks *some* plan, then one entry, at each stage.
    Use the Barthe–Coquand loop as specialized in C018. -/
def Active (x : Node Unit) :=
  Request P x ∧ ∃ A Y, x.term = pi A (app (var 0) (lam Y (var 0))) ∧ Live Y

theorem progress {x} (h : Active x) :
    ∃ L, Plan P x.ctx x.term (sort x.level) L ∧ ∃ y ∈ L, Active y := by
  rcases x with ⟨Γ, m, ⟨⟩⟩
  obtain ⟨⟨d, _⟩, A, Y, eq, live⟩ := h
  change m = _ at eq
  subst m
  change D P Γ (pi A (app (var 0) (lam Y (var 0)))) s at d
  cases view d with
  | prod a b _ _ =>
    obtain ⟨_, u, _⟩ := atSort (cover Active a)
    cases view b with
    | app f z c =>
      cases view f with
      | varAt l fc =>
        cases view z with
        | abs body form zc =>
          cases view body with
          | varAt loc bc =>
            cases loc
            obtain ⟨_, y⟩ := domain form
            obtain ⟨_, yp, _⟩ := atSort (cover Active y)
            obtain ⟨A', Y', r, next⟩ := expose (live.renames Nat.succ)
            have yd := Subject.reduction (Has.wk y y) r
            let child : Node Unit := ⟨Y :: A :: Γ, pi A' (app (var 0) (lam Y' (var 0))), ()⟩
            have zplan := Plan.abs (t := ()) yp ((Plan.get .zero).reduce r) yd trivial
            have conv := (piCod Y ((Conv.red r).symm.trans bc)).trans zc
            obtain ⟨_, rf, rp⟩ := fc.join
            obtain ⟨_, _, rfl, dom, cod⟩ := rp.pi_inv
            obtain ⟨_, arg, funDom⟩ := Conv.join (conv.trans (.red dom))
            have call := Plan.app ((Plan.get l).reduce (rf.trans (.pi funDom .refl)))
              (zplan.reduce arg)
            obtain ⟨_, out, same⟩ := Conv.join ((Conv.red (cod.sub (Tm.single (lam Y (var 0))))).symm.trans c)
            cases same.fromSort
            have whole := Plan.prod (t := ()) u (call.reduce out) trivial
            refine ⟨_, whole, child, ?_, ?_⟩
            · exact List.mem_append_right _ (List.mem_append_right [] (.head _))
            exact ⟨requested whole (valid d)
              (List.mem_append_right _ (List.mem_append_right [] (.head _))), A', Y', rfl, next⟩

theorem rootSort : R P [] (frame seed) s := by
  have y := Certify.typed
  have a : R P [] (arr seed seed) s := .prod y (.wk y y) trivial
  have u : R P [] (pow (arr seed seed)) s := .prod a (.wk (.ax (t := ()) trivial) a) trivial
  exact .prod u (.app (.start u) (.wk LoopTest.direct u)) trivial

def first : Node Unit := ⟨[frame seed], (frame seed).ren Nat.succ, ()⟩

theorem start : Active first ∧ R P first.ctx first.term (sort first.level) := by
  have r := Has.wk rootSort rootSort
  refine ⟨⟨⟨Subject.sound r, [], frame seed, (), (), var 0, rfl, Subject.sound rootSort,
    trivial, Subject.sound (.start rootSort)⟩, _, _, rfl, ?_⟩, r⟩
  exact (liveSeed.renames Nat.succ).renames (under Nat.succ)

theorem notTrap : ¬ Trap P Active :=
  fun t => excluded t.2.2 start.1 start.2

end FrontierResearch.FinitePlan.Control
