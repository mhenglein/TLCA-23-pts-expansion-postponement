import LiftTable
import LoopBody

namespace FrontierResearch.SortLift
open Tm Regular Uniqueness SortPaths LambdaInput
open Guard (changeSort)
open LoopCofinal (copy advanceCopy)
open FailedReturn (NoNormal)
open ExtraArgument.Fixed (NF)

private theorem forgetCopy (m : Loop.Term) :
    changeSort (fun _ : Bool => ()) (copy false m) = m := by
  unfold copy
  induction m <;> simp only [changeSort, *]

private theorem forgetNormal {m : Tm Bool} (n : NF m) :
    NF (changeSort (fun _ => ()) m) := by
  induction n with
  | var => exact .var
  | sort => exact .sort
  | lam _ _ i j => exact .lam i j
  | pi _ _ i j => exact .pi i j
  | @app f _ _ _ u i j =>
    refine .app i j ?_
    cases f with
    | lam => exact (u rfl).elim
    | _ => intro _ _ h; cases h

def W := copy false (LoopCofinal.Body.loop 0 (var 0))
def Z : Tm Bool := sort false
def C : Tm Bool := app (lam Z Z) Z
def H : Tm Bool := pi W C

theorem controlDomain : R two [] W Z ∧ Stays two [] W false ∧ NoNormal W := by
  obtain ⟨d, n, h⟩ := LoopCofinal.Body.identityCase 0
  refine ⟨FiniteTable.translate (Q := two) (fun _ => false) (fun _ => TwoAx.zz)
    (fun _ => TwoRule.z) d, ?_, ?_⟩
  · intro V v
    obtain ⟨k, u⟩ := Parallel.count v
    have y := Delay.bound u
    unfold W at y
    rw [advanceCopy] at y
    obtain ⟨_, _, r, t⟩ := h (LoopCofinal.progress k _)
    exact ⟨_, y.trans (Guard.reduces _ r),
      FiniteTable.translate (Q := two) (fun _ => false) (fun _ => TwoAx.zz)
        (fun _ => TwoRule.z) t⟩
  · intro V v w
    have g := Guard.reduces (fun _ => ()) v
    unfold W at g
    rw [forgetCopy] at g
    exact n.noNormal g (forgetNormal w)

theorem controlBody {Γ : List (Tm Bool)} (v : Valid two .only Γ) :
    R two Γ C Z ∧ R two Γ C (sort true) := by
  have e : R two Γ Z Z := v.sorts TwoAx.zz
  have k : R two Γ Z (sort true) := v.sorts TwoAx.zo
  have t : R two Γ (sort true) (sort true) := v.sorts TwoAx.oo
  exact ⟨.app (B := Z) (.abs (.wk e e) (.prod e (.wk e e) TwoRule.z)) e,
    .app (B := sort true) (.abs (.wk k e) (.prod e (.wk t e) TwoRule.o)) e⟩

/-- Closed, inhabited, nonnormalizing, with both sorts and a
    cofinal source. Even the requested sort recurs cofinally. -/
theorem control : (∃ b, R two [] b H) ∧ R two [] H Z ∧ D two [] H (sort true) ∧
    NoNormal H ∧ Stays two [] H false ∧ Stays two [] H true := by
  obtain ⟨w, u, n⟩ := controlDomain
  obtain ⟨x, y⟩ := controlBody ((valid w).extend w)
  have r : R two [] H Z := .prod w x TwoRule.z
  have d := Subject.sound (show R two [] H (sort true) from .prod w y TwoRule.o)
  have c : Stays two [] H false := by
    apply assemble TwoRule.z u
    intro X s _ b
    apply Stays.up (m := C) (n := Z) (r := .beta)
    intro Y p
    cases p.fromSort
    exact ⟨_, .refl, ((valid b).extend b).sorts TwoAx.zz⟩
  refine ⟨⟨_, .app (B := var 0) (PersistentSorting.bottomTyped TwoAx.zz TwoRule.z) r⟩,
    r, d, ?_, c, transferFixed (finiteInputs twoFinite) (uniqueRanked twoUnique)
      c d (.red .refl)⟩
  intro V z h
  obtain ⟨_, _, rfl, p, _⟩ := z.pi_inv
  cases h with | pi l _ => exact n p l

end FrontierResearch.SortLift
