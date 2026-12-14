import FrontierResearch.NormalLossFinal
import FrontierResearch.FreshAppliedFinal

namespace FrontierResearch.PolyReturn
open Tm Regular
open ExtraArgument.Fixed (NF)
open HeadCall (CanType)
open MarkedStop (Hide)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e s t : S} {A B T g b a d m n z : Tm S}
  {σ : Nat → Tm S} {ρ ψ : Nat → Nat} {i j l : Nat} {path : List Bool}

/-- Follow a designated variable along a product path (true for codomain).
    The other components need not be independent or typable. -/
inductive Tip : List Bool → Nat → Tm S → Prop
  | here {i : Nat} : Tip [] i (var i)
  | down {path i A B : _} : Tip path (i+1) B → Tip (true::path) i (pi A B)
  | left {path i A B : _} : Tip path i A → Tip (false::path) i (pi A B)

theorem Tip.red (x : Tip path i m) (r : Red m n) : Tip path i n := by
  induction x generalizing n with
  | here => cases (NF.var.frozen r); exact .here
  | down _ j =>
    obtain ⟨_, _, rfl, _, t⟩ := r.pi_inv
    exact .down (j t)
  | left _ j =>
    obtain ⟨_, _, rfl, t, _⟩ := r.pi_inv
    exact .left (j t)

theorem Tip.hide (x : Tip path i m) (h : Hide l m n) : Tip path i n := by
  induction x generalizing l n with
  | here => cases h; exact .here
  | down _ j => cases h with | pi _ z => exact .down (j z)
  | left _ j => cases h with | pi z _ => exact .left (j z)

theorem Tip.sub (x : Tip path i m) (v : σ i = var j) : Tip path j (m.sub σ) := by
  induction x generalizing j σ with
  | here => rw [sub, v]; exact .here
  | down _ g => exact .down (g (by rw [lift, v]; rfl))
  | left _ g => exact .left (g v)

theorem Tip.pull (x : Tip path i (m.ren ρ)) : ∃ j, ρ j = i ∧ Tip path j m := by
  induction m generalizing path i ρ with
  | var j => cases x; exact ⟨_, rfl, .here⟩
  | pi A B a b =>
    cases x with
    | left z =>
      obtain ⟨j, h, v⟩ := a z
      exact ⟨_, h, .left v⟩
    | down z =>
      obtain ⟨j, h, v⟩ := b z
      cases j with
      | zero => cases h
      | succ j => exact ⟨_, Nat.succ.inj h, .down v⟩
  | _ => cases x

theorem Tip.diff (x : Tip path i m) (h : ρ i ≠ ψ i) : m.ren ρ ≠ m.ren ψ := by
  induction x generalizing ρ ψ with
  | here => exact fun e => h (Tm.var.inj e)
  | down _ g =>
    intro e
    exact g (ρ := under ρ) (ψ := under ψ) (fun l => h (Nat.succ.inj l)) (Tm.pi.inj e).2
  | left _ g => exact fun e => g h (Tm.pi.inj e).1

def Follows (path : List Bool) (m : Tm S) := ∃ T, Red m T ∧ Tip path 0 T

theorem Follows.red (x : Follows path m) (r : Red m n) : Follows path n := by
  obtain ⟨_, l, v⟩ := x
  obtain ⟨_, s, t⟩ := ((Conv.red r).symm.trans (.red l)).join
  exact ⟨_, s, v.red t⟩

theorem Follows.conv (x : Follows path m) (r : Conv m n) : Follows path n := by
  obtain ⟨_, a, b⟩ := r.join
  obtain ⟨_, u, w⟩ := x.red a
  exact ⟨_, b.trans u, w⟩

theorem Follows.hide (x : Follows path m) (u : Hide 0 m n) : Follows path n := by
  obtain ⟨_, a, b⟩ := x
  obtain ⟨_, g, y⟩ := u.projectThrough a
  exact ⟨_, y, b.hide g⟩

theorem Follows.read (x : Follows path m) (d : R P Γ (m.inst a) T) : CanType P Γ a := by
  obtain ⟨_, h, v⟩ := x
  exact MarkedStop.readOccurrence d (fun t => v.diff (by decide) (Thin.through h t))

end FrontierResearch.PolyReturn
