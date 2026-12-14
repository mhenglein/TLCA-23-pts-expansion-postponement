import FrontierResearch.PolyReturnFinal

namespace FrontierResearch.DependentRead
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Rules Tel applyConv)
open NormalReturn (arr)
open HeadCall (CanType)
open ExtraArgument.Fixed (NF)
open Uniqueness (view piParts)
open FreshApplied (Fresh)
open VisibleArgument (Seen)
open MarkedStop (Hide)
open PolyReturn (push pushSub pushSucc pushZero point restore)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p q s t o : S}
  {A B C L X Y T U V W I E F G M N D₀ J K O R₀ : Tm S}
  {p₀ u v a b c d f g h m n r w x y z : Tm S} {args rest : List (Tm S)}
  {σ τ δ ε : Nat → Tm S} {ρ ψ : Nat → Nat} {i j k l lo : Nat}

/-- At a test binder, only its own variable is a protected head. -/
inductive Address where
  | leaf
  | test
  | down : Address → Address
  | left : Address → Address

variable {path : Address}

inductive Tip : Address → Nat → Tm S → Prop
  | here {i : Nat} : Tip .leaf i (var i)
  | test {i A B : _} : Seen 0 (i+1) B → Tip .test i (pi A B)
  | down {path i A B : _} : Tip path (i+1) B → Tip (.down path) i (pi A B)
  | left {path i A B : _} : Tip path i A → Tip (.left path) i (pi A B)

theorem Tip.red (x : Tip path i m) (r : Red m n) : Tip path i n := by
  induction x generalizing n with
  | here => cases (NF.var.frozen r); exact .here
  | test y =>
    obtain ⟨_, _, rfl, _, t⟩ := r.pi_inv
    exact .test (y.red t)
  | down _ j =>
    obtain ⟨_, _, rfl, _, t⟩ := r.pi_inv
    exact .down (j t)
  | left _ j =>
    obtain ⟨_, _, rfl, t, _⟩ := r.pi_inv
    exact .left (j t)

theorem Tip.hide (x : Tip path i m) (h : Hide l m n) : Tip path i n := by
  induction x generalizing l n with
  | here => cases h; exact .here
  | test y => cases h with | pi _ z => exact .test (y.hide (by omega) z)
  | down _ j => cases h with | pi _ z => exact .down (j z)
  | left _ j => cases h with | pi z _ => exact .left (j z)

theorem Tip.sub (x : Tip path i m) (v : σ i = var j) : Tip path j (m.sub σ) := by
  induction x generalizing j σ with
  | here => rw [sub, v]; exact .here
  | test y => exact .test (y.sub rfl (by rw [lift, v]; rfl))
  | down _ g => exact .down (g (by rw [lift, v]; rfl))
  | left _ g => exact .left (g v)

theorem Tip.pull (x : Tip path i (m.ren ρ)) : ∃ j, ρ j = i ∧ Tip path j m := by
  induction m generalizing path i ρ with
  | var j => cases x; exact ⟨_, rfl, .here⟩
  | pi A B a b =>
    cases x with
    | test z =>
      obtain ⟨j, k, a, b, v⟩ := z.pull
      cases j with
      | succ => cases a
      | zero =>
        cases k with
        | zero => cases b
        | succ k => exact ⟨_, Nat.succ.inj b, .test v⟩
    | left z =>
      obtain ⟨j, h, v⟩ := a z
      exact ⟨_, h, .left v⟩
    | down z =>
      obtain ⟨j, h, v⟩ := b z
      cases j with
      | zero => cases h
      | succ j => exact ⟨_, Nat.succ.inj h, .down v⟩
  | _ => cases x

theorem differ (x : Seen l i m) (h : ρ i ≠ ψ i) : m.ren ρ ≠ m.ren ψ := by
  induction x with
  | here => exact fun g => h (Tm.var.inj (Tm.app.inj g).2)
  | more _ k => exact fun g => k (Tm.app.inj g).1

theorem Tip.diff (x : Tip path i m) (h : ρ i ≠ ψ i) : m.ren ρ ≠ m.ren ψ := by
  induction x generalizing ρ ψ with
  | here => exact fun e => h (Tm.var.inj e)
  | test y =>
    intro e
    exact differ y (ρ := under ρ) (ψ := under ψ) (fun l => h (Nat.succ.inj l)) (Tm.pi.inj e).2
  | down _ g =>
    intro e
    exact g (ρ := under ρ) (ψ := under ψ) (fun l => h (Nat.succ.inj l)) (Tm.pi.inj e).2
  | left _ g => exact fun e => g h (Tm.pi.inj e).1

def Follows (path : Address) (m : Tm S) := ∃ T, Red m T ∧ Tip path 0 T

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



end FrontierResearch.DependentRead
