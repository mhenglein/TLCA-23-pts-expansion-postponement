import FrontierResearch.TwoActualFinal

namespace FrontierResearch.TwoActual
open Tm Regular
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules Tel)
open ClosedReturn (H identity Lost)
open Delay (advance)
open LambdaInput (Cofinal)
universe u
variable {S : Type u} {P : Spec S} {e p t : S} {B T b a m n z : Tm S} {i k l lo : Nat}

/-- Now even the inner telescope is fixed. Only the normal body m varies. -/
structure Seed (P : Spec S) (e : S) (m : Tm S) : Prop where
  rules : Rules P e
  norm : NF m
  typed : R P [H e] m (sort e)

def top (e : S) (m : Tm S) := app (lam (H e) m) (identity e)

def next (e : S) (lo : Nat) (m : Tm S) :=
  ClosedReturn.body e (domain e [H e] m)
    (lam (domain e [H e] m) (run e [H e] m)) (fn e lo [H e] m (Tm.single (identity e)))

theorem Seed.input (v : Seed P e m) :
    Input P e [H e] m (Tm.single (identity e)) := by
  obtain ⟨n, y, a, b⟩ := ClosedReturn.fixed v.rules
  refine ⟨v.rules, .cons .nil n a, v.typed, v.norm, Tel.nil.valid,
    fun _ _ => SupplyReturn.singleNF y _, ?_⟩
  intro i T l
  cases l with
  | zero => rw [← inst, inst_ren_succ]; exact ⟨_, b, .red .refl⟩
  | succ h => cases h

theorem Seed.apply (v : Seed P e m) : R P [] (m.inst (identity e)) (sort e) :=
  instantiate v.typed (ClosedReturn.fixed v.rules).2.2.2

theorem Seed.core (v : Seed P e m) (lo : Nat) :
    Cofinal P [] (top e (next e lo m)) ↔ Cofinal P [] (top e m) := by
  change Cofinal P [] (sample e lo [H e] m (Tm.single (identity e))) ↔ _
  rw [v.input.cofinal]
  exact ⟨fun h => h.back .beta, fun h => h.red .beta⟩

theorem Seed.again (v : Seed P e m) (lo : Nat) : Seed P e (next e lo m) :=
  ⟨v.rules, (ClosedReturn.toFixed v.rules (v.input.data lo)).parts.2.1,
    (ClosedReturn.toFixed v.rules (v.input.data lo)).parts.2.2⟩

theorem Seed.six (v : Seed P e m) (lo : Nat) :
    R P [] (advance 6 (sample e lo [H e] m (Tm.single (identity e)))) (sort e) :=
  (v.input.atSix lo).mpr ⟨_, _, .refl, v.apply⟩

theorem Seed.after (v : Seed P e m) (lo k : Nat) :
    (R P [] (advance (7+k) (top e (next e lo m))) (sort e) ↔
      ∃ p, R P [] (advance k (top e m)) (sort p)) ∧
    (Lost P [] (advance (7+k) (top e (next e lo m))) ↔
      Lost P [] (advance k (top e m))) :=
  v.input.after k (v.six lo)

def Early (P : Spec S) (e : S) (n : Nat) (m : Tm S) :=
  ∀ k, k ≤ n → R P [] (advance k (top e m)) (sort e)

theorem Seed.start (v : Seed P e m) : Early P e 0 m := by
  intro k l
  cases Nat.eq_zero_of_le_zero l
  obtain ⟨_, _, a, b⟩ := ClosedReturn.fixed v.rules
  exact Has.app (B := sort e) (.abs v.typed
    (.prod a ((valid v.typed).sorts v.rules.ax) (v.rules.rule _))) b

theorem Seed.delay (v : Seed P e m) (lo : Nat) (h : Early P e k m) :
    Early P e (7+k) (next e lo m) := by
  intro i y
  by_cases z : i ≤ 5
  · exact ClosedReturn.firstFive v.rules (v.input.data lo) _ z
  by_cases t : i = 6
  · subst i
    exact v.six lo
  rw [show i = 7+(i-7) by omega]
  exact (v.after lo _).1.mpr ⟨_, h _ (by omega)⟩

end FrontierResearch.TwoActual
