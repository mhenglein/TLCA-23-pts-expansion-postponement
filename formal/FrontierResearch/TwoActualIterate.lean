import FrontierResearch.TwoActualDelay

namespace FrontierResearch.TwoActual
open Tm Regular
open NormalTelescope (Rules system)
open ClosedReturn (H identity Lost Long)
open Delay (advance)
open LambdaInput (Cofinal)
universe u
variable {S : Type u} {P : Spec S} {e t : S} {A I c a d m n w : Tm S} {j k lo : Nat}

theorem prepare (r : Rules P e) (h : ¬ ClosedReturn.One P e) (lo n : Nat) :
    ∃ m, Seed P e m ∧ Early P e n m ∧ ¬ Cofinal P [] (top e m) := by
  induction n with
  | zero =>
    apply Classical.byContradiction
    intro k
    apply h
    intro m y x
    have v : Seed P e m := ⟨r, y, x⟩
    exact Classical.byContradiction fun d => k ⟨_, v, v.start, d⟩
  | succ n ih =>
    obtain ⟨_, v, t, no⟩ := ih
    exact ⟨_, v.again lo, fun _ j => v.delay lo t _ (by omega), fun c => no ((v.core lo).mp c)⟩

/-- The success bound and the strict lower bound on local length
    are independent. A single sample must meet all the requirements. -/
def Late (P : Spec S) (e : S) (lo n : Nat) :=
  ∃ m, Seed P e m ∧
    Long P e lo (domain e [H e] m) (run e [H e] m) (fn e lo [H e] m (Tm.single (identity e))) ∧
    eligible P e lo [H e] m (Tm.single (identity e)) ∧
    Early P e n (next e lo m) ∧ ∃ k, n < k ∧ Lost P [] (advance k (top e (next e lo m)))

theorem late (r : Rules P e) (lo n : Nat) : (¬ ClosedReturn.One P e) ↔ Late P e lo n := by
  constructor
  · intro h
    obtain ⟨m, v, t, no⟩ := prepare r h lo n
    have u : ¬ Cofinal P [] (m.inst (identity e)) := fun c => no (c.back .beta)
    have a : Early P e n (next e lo m) := fun _ j => v.delay lo t _ (by omega)
    obtain ⟨k, w⟩ := ClosedReturn.escape (fun c => no ((v.core lo).mp c))
    exact ⟨_, v, v.input.long lo, v.input.narrow u lo, a, k,
      Nat.lt_of_not_ge (fun j => w .refl _ (a _ j)), w⟩
  · rintro ⟨m, v, _, _, _, k, _, d⟩ h
    have y := v.again lo
    have c : Cofinal P [] (top e (next e lo m)) := h y.norm y.typed
    exact noSort.mp d (c (Budget.later (Nat.zero_le k) _))

theorem universalLate (lo n : Nat) :
    (¬ ∀ (I : Type u) (Q : Spec I), EP Q) ↔ Late system none lo n :=
  (not_congr ClosedReturn.universalOne).trans (late NormalTelescope.rules lo n)

theorem singleLate (lo n : Nat) :
    (¬ EP Delay.P) ↔ Late Delay.P () lo n :=
  (not_congr ClosedReturn.singleOne).trans (late NormalTelescope.starRules lo n)

end FrontierResearch.TwoActual
