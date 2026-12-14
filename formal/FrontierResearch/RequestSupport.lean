import FrontierResearch.FinitePlanTrap
import FrontierResearch.Thin

namespace FrontierResearch.RequestSupport
open Tm Regular FinitePlan
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {m A B T U a : Tm S} {k n i : Nat} {L : List (Node S)} {X : Node S → Prop} {x : Node S}

/-- Insensitive to arbitrary changes of the k newest indices. -/
def Old (k : Nat) (m : Tm S) :=
  ∀ ⦃ρ τ : Nat → Nat⦄, (∀ i, k ≤ i → ρ i = τ i) → m.ren ρ = m.ren τ

def Drops (k : Nat) (m : Tm S) := ∃ v, Red m v ∧ Old k v

theorem oldZero (m : Tm S) : Old 0 m := by
  intro ρ τ g
  rw [show ρ = τ from funext fun i => g i (Nat.zero_le i)]

theorem Old.red (h : Old k m) (r : Red m T) : Old k T :=
  fun _ _ g => Thin.through r (h g)

theorem Drops.red (h : Drops k m) (r : Red m T) : Drops k T := by
  obtain ⟨_, d, e⟩ := h
  obtain ⟨_, t, v⟩ := Conv.join ((Conv.red r).symm.trans (.red d))
  exact ⟨_, t, e.red v⟩

theorem Old.instantiate (p : Old k (pi A B)) (h : Old k a) : Old k (B.inst a) := by
  intro ρ τ g
  rw [ren_inst, ren_inst, (Tm.pi.inj (p g)).2, h g]

theorem Drops.instantiate (p : Drops k (pi A B)) (h : Drops k a) :
    Drops k (B.inst a) := by
  obtain ⟨_, d, g⟩ := p
  obtain ⟨_, _, rfl, _, b⟩ := d.pi_inv
  obtain ⟨_, r, w⟩ := h
  exact ⟨_, (b.sub (single a)).trans (Root.arg _ r), g.instantiate w⟩

theorem lookup (l : Lookup Γ i T) (h : k ≤ i) : k < Γ.length ∧ Old (k+1) T := by
  induction l generalizing k with
  | zero =>
    cases h
    refine ⟨Nat.succ_pos _, ?_⟩
    intro ρ τ g
    rw [ren_ren, ren_ren]
    exact congrArg (ren · _) (funext fun n => g (n+1) (Nat.succ_pos _))
  | succ l ih =>
    obtain ⟨e, p⟩ := ih (Nat.le_refl _)
    refine ⟨Nat.lt_of_le_of_lt h (Nat.succ_lt_succ e), ?_⟩
    intro ρ τ g
    rw [ren_ren, ren_ren]
    exact p (fun n a => g (n+1) (by omega))

/-- A call of an external variable. The arguments may mention younger
    variables if some reduct of each argument forgets them. -/
inductive Call (k : Nat) : Tm S → Prop
  | head {j} : k ≤ j → Call k (var j)
  | arg {f b} : Call k f → Drops (k+1) b → Call k (app f b)

theorem result (p : Plan P Γ m T L) (c : Call k m) :
    k < Γ.length ∧ Drops (k+1) T := by
  induction p with
  | get l =>
    cases c with
    | head h =>
      obtain ⟨e, g⟩ := lookup l h
      exact ⟨e, _, .refl, g⟩
  | app _ _ i _ =>
    cases c with
    | arg f a =>
      obtain ⟨e, g⟩ := i f
      exact ⟨e, g.instantiate a⟩
  | reduce _ r i =>
    obtain ⟨e, g⟩ := i c
    exact ⟨e, g.red r⟩
  | _ => cases c

end FrontierResearch.RequestSupport
