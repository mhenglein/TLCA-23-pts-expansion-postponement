import FrontierResearch.PairWitness.Lift

namespace FrontierResearch.PairWitness
open Tm Regular ContextInput
open ContextStep (tagged underOne)
open HeadCall (Recover)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p : S} {A B a b L : Tm S}

/-- Form the two sides before extending the sort set. The two copies of a
    never have to match the expanded A. -/
theorem construction (z : ContextInput.Rules P e)
    (k : R P Γ (var 0) (checker e A B))
    (d : R P (A :: Γ) b B) (w : R P Γ (pi A B) (sort p))
    (y : R P Γ a L) (l : Red A L) :
    let I := app (app (var 0) a) (app (lam A b) a)
    let t := tagged (var 0) b
    R P Γ I (sort e) ∧ R P (A :: Γ) t (sort e) ∧
    R P Γ (hide e A t a) (sort e) ∧ Erasing.One I (t.inst a) := by
  obtain ⟨_, x⟩ := domain w
  have p := (formations z x k (.abs d w) d).1
  have i := (useBefore k (.abs d w) p y l).2
  have j : R P (A :: Γ) (tagged (var 0) b) (sort e) :=
    .app (B := sort e) (fresh x k) d
  have s := (valid j).sorts z.ax
  have g := Has.abs (.prod s (.wk j s) (z.rule _)) (.prod x s (z.rule _))
  exact ⟨i, j, .app (B := sort e) (.reduce rfl g (.pi l .refl)) y, .arg .beta⟩

theorem reduceCall (z : ContextInput.Rules P e)
    (t : Test (extend P e) (old e) last testSort)
    (k : R P Γ (var 0) (checker e A B))
    (d : R P (A :: Γ) b B) (w : R P Γ (pi A B) (sort p))
    (y : R P Γ a L) (l : Red A L) : Recover P Γ (b.inst a) := by
  obtain ⟨i, _, j, f⟩ := construction z k d w y l
  obtain ⟨_, r, _, h⟩ := restrict z.ax (z.rule e) t i j f
  change Red (app (app (var 0) a) (b.inst a)) _ at r
  obtain ⟨_, _, rfl, _, u⟩ := ContextForce.rigid r
  obtain ⟨_, _, _, g, _⟩ := Pair.appInv h
  exact ⟨_, u, _, g⟩

/-- Drop the fresh h by strengthening, even when its type has no given inhabitant. -/
theorem calls (z : ContextInput.Rules P e)
    (t : Test (extend P e) (old e) last testSort) : HeadCall.Test P := by
  intro Γ A b a T d
  obtain ⟨_, _, g, y, _⟩ := Pair.appInv d
  obtain ⟨B, _, r, x, w⟩ := Repair.generation g
  obtain ⟨_, _, eq, l, _⟩ := r.pi_inv
  cases eq
  have v := prepare z w
  have k : R P (checker e A B :: Γ) (var 0) (checker e (up A) (underOne B)) := .start v
  have h := reduceCall z t k (Regular.below x v) (.wk w v) (.wk y v) (l.ren Nat.succ)
  unfold up at h
  rw [← ren_inst] at h
  exact ContextForce.drop (valid w) h

/-- A single countable system with the two fresh sorts. -/
theorem fixed : (∀ (S : Type u) (P : Spec S), EP P) ↔
    Test (extend Universal.Ω none) (old none) last testSort := by
  rw [HeadCall.universal]
  constructor
  · intro h
    have g := gate ContextForce.rules.ax (ContextForce.rules.rule none)
    intro Γ A b a I v u j
    exact necessary g (HeadCall.universal.{0}.mpr h _ _) v u j
  · exact calls ContextForce.rules

end FrontierResearch.PairWitness
