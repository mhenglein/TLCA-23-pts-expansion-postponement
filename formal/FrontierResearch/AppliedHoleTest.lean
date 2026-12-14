import FrontierResearch.AppliedHoleUse

namespace FrontierResearch.AppliedHole
open Tm Regular
open Loop (Term s)
open Delay (P)
variable {Γ : List Term} {A Y T U V g b c a d m t r p v : Term} {i k l : Nat}

variable {o : Term}

open BareResult (Bare)
open VisibleArgument (Obstruction)

theorem simple (i : Nat) : Bare (family i s) :=
  .prod (.prod .sort .sort) (.app .var (.app .var .sort))

theorem ready (v : R P Γ A s) (c : Conv A (family i s)) : Ready Γ i s :=
  ⟨(valid v).sorts trivial, (fun t => by cases t.fromSort),
    (simple i).restore (valid v) (Subject.reduction (Subject.sound v) ((simple i).down c))⟩

/-- All expansions on both sides, no requirement on the reduction path. -/
theorem literal (v : Conv A (family i s)) (w : Conv A T) (x : R P Γ a T)
    (d : R P (A :: Γ) m U) : ∃ V, Red (U.inst a) V ∧ R P Γ (m.inst a) V := by
  obtain ⟨_, y⟩ := ProductHead.previous ((valid d).vars .zero)
  exact replace (ready y v) (.reduce rfl x ((simple i).down (w.symm.trans v))) v d

theorem literalMove (v : Conv A (family i s)) (w : Conv A T) (x : R P Γ T s)
    (d : R P (A :: Γ) m U) : ∃ V, Red U V ∧ R P (T :: Γ) m V := by
  have p := w.symm.trans v
  exact move (ready x p) x v ((simple i).down p) d

theorem excluded (h : Obstruction P Γ a A b) (w : Ready Γ i o)
    (g : R P Γ a T) (c : Conv A T) (r : Red T (family i o)) : False := by
  obtain ⟨_, _, _, _, _, l, _, _, _, _, y, bad⟩ := h
  obtain ⟨_, _, x⟩ := replace w (.reduce rfl g r)
    ((Conv.red l).symm.trans (c.trans (.red r))) y
  exact bad ⟨_, .refl, _, x⟩

theorem missed (h : Obstruction P Γ a A b) (i : Nat) : ¬ Conv A (family i s) := by
  rintro v
  obtain ⟨_, _, _, _, _, l, _, k, x, _, y, bad⟩ := h
  obtain ⟨_, _, z⟩ := literal ((Conv.red l).symm.trans v) (.red k) x y
  exact bad ⟨_, .refl, _, z⟩

theorem fixedAbsent (h : SingleChange.Change P Γ A Y b) (i : Nat) :
    ¬ Conv A (family i s) := by
  intro v
  obtain ⟨_, y⟩ := h.after
  obtain ⟨_, g⟩ := h.before
  obtain ⟨_, x⟩ := codomain g
  obtain ⟨_, k, t⟩ := literalMove v h.compatible y x
  rw [k.fromSort] at t
  exact h.no .refl _ t

end FrontierResearch.AppliedHole
