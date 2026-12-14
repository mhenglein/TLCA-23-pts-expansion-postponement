import FrontierResearch.LastCallControl

namespace FrontierResearch.LastCall
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open NormalTelescope (Rules)
open NormalReturn (call)
universe u
variable {S : Type u} {P : Spec S} {e p t : S} {B U g a m n w : Tm S} {i : Nat}
  {k : Nat → Bool}

open ClosedReturn (H identity)
open SupplyReturn (Allowed Simple)

theorem noShell (B : Tm S) :
    pi (.var 0 : Tm S) (var 1) ≠ B.ren Nat.succ := by
  cases B with
  | pi => intro h; exact depends _ (Tm.pi.inj h).1
  | _ => intro h; cases h

theorem hNoChain (e : S) : ¬ Chain (H e) := by
  intro h
  generalize r : H e = U at h
  cases h with
  | leaf _ p => cases r; exact p .refl
  | step => exact noShell _ (Tm.pi.inj r).2
  | last _ _ _ p => cases r; exact p .refl

theorem hNoFits (e : S) : ¬ Fits (ClosedReturn.identity e) (H e) := by
  intro h
  generalize r : H e = U at h
  generalize w : ClosedReturn.identity e = m at h
  cases h with
  | first => exact noShell _ (Tm.pi.inj r).2
  | rest t => cases r; exact hNoChain e t

theorem hNoOld (e : S) : ¬ NormalReturn.Fits (ClosedReturn.identity e) (H e) := by
  intro h
  obtain ⟨_, w, _⟩ := h.tail
  exact noShell _ w

theorem hNoSimple (e : S) : ¬ Simple i (H e) := by
  intro h
  generalize r : H e = U at h
  cases h with
  | leaf _ p => cases r; exact p .refl
  | arrow => exact noShell _ (Tm.pi.inj r).2

theorem hNoReady (e : S) : ¬ NormalReturn.Ready (ClosedReturn.identity e) := by
  intro h
  cases h with
  | stop n => exact n rfl
  | more _ _ t =>
    have g : NormalReturn.Ready (J e) := t id (Q e)
    exact noReady e g

theorem boundary (e : S) : ¬ Admits (ClosedReturn.identity e) (H e) := by
  have n : NF (H e) := .pi .sort (.pi .var .var)
  rintro (⟨_, k, h | h | ⟨_, h⟩⟩ | ⟨_, k, h⟩)
  · exact hNoReady e h
  · cases n.frozen (h.normal.down k); exact hNoOld e h
  · cases n.frozen (h.nf.down k); exact hNoSimple e h
  · cases n.frozen (h.normal.down k); exact hNoFits e h

/-- At the excluded product codomain the translated operator can
    already be a lambda, even though the argument is not. -/
theorem notStopped (r : Rules P e) :
    R P [] (ClosedReturn.identity e) (H e) ∧ R P [] (K e) (sort e) ∧
    NonLam (K e) ∧ ¬ NonLam (call true (ClosedReturn.identity e) (K e)) := by
  have x : R P [] (sort e) (sort e) := .ax r.ax
  exact ⟨(ClosedReturn.fixed r).2.2.2, .prod x (.wk x x) (r.rule _),
    (by intro _ _ k; cases k), fun n => n rfl⟩

end FrontierResearch.LastCall
