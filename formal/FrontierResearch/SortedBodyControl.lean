import FrontierResearch.SortedBodySharp

namespace FrontierResearch.SortedBody
open Tm Regular ContextStep
open PrefixCalls (wrapped call)
open PrefixCalls.Control (frame slim wide)
open NormalIdentity (checker seven)
open PairWitness (root)
open Probe (V)
universe u
variable {S : Type u} {P : Spec S} {e : S}

/-- All side conditions hold, including failure of finite tracking.
    The fixed seven-node term nevertheless has its exact sort. -/
theorem control (r : ContextInput.Rules P e) :
    let W := wrapped e (wide e)
    let Γ := W :: frame e (slim e)
    let I := sh (call (wide e))
    Input P e Γ I (sh V) ∧ R P (checker e I :: Γ) (seven e) (sort e) := by
  obtain ⟨w,i,_,_,bad,v⟩ := (PrefixCalls.Control.remains r).1
  have m : Mismatch (call (wide e)) V := by
    refine ⟨⟨wide e,app (var 3) (var 0),var 1,rfl,rfl⟩,?_⟩
    intro U l
    cases Probe.neutral l
    exact ⟨_,_,rfl,by intro _ _ eq; cases eq⟩
  have j := SortArgument.applyAtSort r w (root _ _ _ _).red
  unfold PairWitness.up at j
  rw [inst_ren_succ] at j
  have h : ∀ {T}, R P (wrapped e (wide e) :: frame e (slim e)) (SortArgument.call e) T →
      Red (sh V) T := by
    intro T d
    have l := SortArgument.principal (.cons (root _ _ _ _) .nil) d
    unfold PairWitness.up at l
    rwa [inst_ren_succ] at l
  refine ⟨⟨.wk i w,j,m.shift,h,?_⟩,?_⟩
  · rintro ⟨U,g,d⟩
    have u := h d
    cases BareResult.Bare.fixed (.app .var .var) (T := sh V) u
    have p := g.walk (by intro _ _ eq; cases eq)
    have l := VariableArgument.Change.ren (.walk p) Nat.pred
    rw [Thin.lower,Thin.lower] at l
    exact bad _ .refl (ArgumentCriterion.Run.walk (.one l) (by intro _ _ eq; cases eq))
  · obtain ⟨_,_,_,p,z,y⟩ := ContextForce.sortedBody (m := SortArgument.call e) r.ax ⟨_,.refl,v⟩
    cases BareResult.Bare.fixed (.app .var .sort) p
    have u := m.shift.step.red.trans (h z)
    exact test r.ax (r.rule _) (.wk i w) (nonproduct m.shift)
      (a := SortArgument.call e) (fun {_ _ _ _} => replay ⟨_,_,z,y,.red u⟩)

end FrontierResearch.SortedBody
