import FrontierResearch.SupplyReturnBoundary

namespace FrontierResearch.SupplyReturn.Control
open Tm Regular
open ExtraArgument.Fixed (NF)
open NormalTelescope (Tel Supply Blocks starRules dummy dummySort genericFive)
open NormalTelescope.Control (idArg)
open NormalTelescope.Control renaming D → unary
open HeadCall (CanType)
open SortArgument (five)
open Delay (star P)


def givePoly := app (app (var 0) star) poly
def declarations := [dummy () givePoly, poly]
def result := pi star poly

theorem notRight : ¬ Right result := by
  intro r
  obtain ⟨_, h, w⟩ := r.parts
  have g := congrArg (fun t : Tm Unit => t.ren Nat.pred) h
  unfold ContextStep.sh at g
  rw [Thin.lower] at g
  rw [← g] at w
  have p : Right (pi star tailType) := w
  obtain ⟨_, z, _⟩ := p.parts
  exact dependentTail _ z

/-- Now the target type has a dependent codomain farther down
    the right branch. Even the strengthened test has positive cases. -/
theorem remains : Tel P declarations ∧ Blocks P declarations [result] images ∧
    Residual P declarations [result] images ∧ CanType P declarations (five ()) ∧
    CanType P [result] (five ()) := by
  have x : R P [] star star := .ax trivial
  have a : R P [star] (var 0) star := .start x
  have v : R P [star] tailType star := .prod a (.wk a a) trivial
  have f : R P [] poly star := .prod x v trivial
  have y : R P [] result star := .prod x (.wk f x) trivial
  have q : R P [] ident poly := .abs (.abs (.start a) v) f
  have u : R P [poly] givePoly star := .app (.app (.start f) (.wk x f)) (.wk f f)
  have p : NF poly := .pi .sort (.pi .var .var)
  have n : NF result := .pi .sort p
  have h : NF givePoly := .app (.app .var .sort (by intro _ _ g; cases g))
    p (by intro _ _ g; cases g)
  have d : Supply P [poly] [] (fun _ => ident) := by
    refine ⟨valid q, fun _ _ => .lam .sort (.lam .var .var), ?_⟩
    intro i U g
    cases g with
    | zero => exact ⟨_, q, .red .refl⟩
    | succ z => cases z
  have t : Tel P declarations :=
    .cons (.cons .nil p f) (.pi .sort (h.ren _)) (dummySort starRules u)
  have b : Blocks P declarations [result] images :=
    .more (.base d) y (.symm (.red (.pi .refl (.trans (.app .beta .refl) .beta))))
  refine ⟨t, b, ⟨?_, ?_, gap t b.supply ?_⟩, ⟨_, genericFive starRules u⟩,
    ⟨_, genericFive starRules f⟩⟩
  · rcases firstOrCritical t b with o | o
    · exact (excluded (o (.succ .zero) rfl)).elim
    · exact o
  · intro w
    have c : Cut declarations images images := by
      refine ⟨fun _ _ => rfl, ?_⟩
      rintro (_ | i) l
      · rfl
      · simp [declarations] at l; omega
    have z : NF (pi star (app idArg poly)) := w c .zero
    have r : Red (pi star (app idArg poly)) result := .pi .refl .beta
    cases z.frozen r
  · intro g
    rcases g .zero with m | ⟨X, _, l, w, _⟩
    · have r : Red result (pi star (app idArg poly)) := Pair.varInv m .zero
      cases n.frozen r
    · have r : Conv X result := l.symm.trans (.red (.pi .refl (.trans (.app .beta .refl) .beta)))
      cases w.nf.frozen (n.down r)
      exact notRight w

end FrontierResearch.SupplyReturn.Control
