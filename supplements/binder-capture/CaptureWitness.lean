import CaptureSeed
import CaptureOpaque
import FrontierResearch.PredicateBinderFinal

/-! There is no normal inhabitant of the fresh type X in X : ★.
Probe a marked inhabitant by a bound tester and take the outer product. -/
namespace FrontierResearch.BinderCapture
open Tm Regular Loop Delay
open ExtraArgument.Fixed (NF NonLam Passive)
open PrincipalSupply (WN)
open ContextStep (sh)
open NormalTelescope (starRules)
open Delay (P)

theorem nonlam {m T : Term} (n : NF m) (u : NonLam m) (d : D P [s] m T) :
    Conv s T := by
  induction n generalizing T with
  | var =>
    cases Uniqueness.view d with
    | varAt l h =>
      cases l with
      | zero => exact h
      | succ g => cases g
  | sort => cases Uniqueness.view d with | ax _ h => exact h
  | pi => cases Uniqueness.view d with | prod _ _ _ h => exact h
  | lam => exact False.elim (u rfl)
  | app _ _ k i _ =>
    cases Uniqueness.view d with
    | app f _ _ =>
      obtain ⟨_, r, t⟩ := (i k f).join
      obtain ⟨_, _, rfl, _⟩ := t.pi_inv
      cases r.fromSort

theorem noInhabitant {m : Term} (n : NF m) (d : D P [s] m (var 0)) : False := by
  have k : NonLam m := by
    rintro _ _ rfl
    cases Uniqueness.view d with
    | abs _ _ h =>
      obtain ⟨_, t, r⟩ := h.join
      obtain ⟨_, _, rfl, _⟩ := t.pi_inv
      cases FreshSpine.variableOnly r
  obtain ⟨_, l, t⟩ := (nonlam n k d).join
  rw [FreshSpine.variableOnly t] at l
  cases l.fromSort

theorem perpetual : ¬ WN bad := by
  rintro ⟨_, r, n⟩
  exact noInhabitant n (Subject.reduction (Subject.sound certified) r)

def tester := pi (var 0 : Term) s
def body := pi tester (app (var 0) (sh bad))
def witness := pi s body

theorem testSort : R P [s] tester s := by
  have b : R P [s] (var 0) s := .start top
  exact .prod b ((valid b).extend b |>.sorts starRules.ax) trivial

theorem typed : R P [] witness s := by
  have x : R P [tester, s] (var 0) (pi (var 1) s) := .start testSort
  have g : R P [tester, s] (sh bad) (var 1) := .wk certified testSort
  exact .prod (t := ()) top (.prod testSort (.app (B := s) x g) trivial) trivial

theorem locked : Tagged 0 body :=
  .pi (.pi .var .sort) (.app .var (marked.ren Nat.succ))

theorem persistent : ¬ WN body := by
  rintro ⟨_, r, n⟩
  obtain ⟨_, _, rfl, _, t⟩ := r.pi_inv
  obtain ⟨_, _, x, y, j⟩ := Root.fromApp t
  rcases j with rfl | ⟨_, _, rfl, _⟩
  · cases n with
    | pi _ k => cases k with
      | app _ q _ => exact perpetual (PrincipalSupply.lower ⟨_, y, q⟩)
  · exact FixedPredicate.varStill 0 x

theorem outside : ¬ ∃ V, Red witness V ∧ Made V := by
  have p : Passive (var : Nat → Term) := fun _ => ⟨.var, by intro _ _ h; cases h⟩
  have q := protectedBody (A := s) (σ := var) locked persistent (fun k => k rfl) p
  rwa [sub_id] at q

end FrontierResearch.BinderCapture
