import FrontierResearch.MarkedStopDomain
import FrontierResearch.ChangeSubst

namespace FrontierResearch.DelayedTree
open Tm BareResult TypeChange
universe u
variable {S : Type u} {T U : Tm S} {σ τ : Nat → Tm S} {ρ : Nat → Nat}
  {n k : Nat} {d e : Option Nat}

structure Fixed (T : Tm S) : Prop where
  closed : ∀ σ, T.sub σ = T
  normal : ∀ {U}, Red T U → U = T

theorem Fixed.tree (t : Tree T) : Fixed T := ⟨t.closed,fun r => t.normal r⟩

theorem Fixed.ren (d : Fixed T) (ρ : Nat → Nat) : T.ren ρ = T := by
  rw [ren_as_sub,d.closed]

/-- 'none' recovers the original unrestricted substitution square.
    'some n' reserves the variables at index n and above for renaming. -/
def deeper (d : Option Nat) := d.map Nat.succ

def Admits (d e : Option Nat) (σ : Nat → Tm S) : Prop :=
  match d, e with
  | none, _ => True
  | some n, some k => Keeps n k σ
  | some _, none => False

theorem Admits.ident (d : Option Nat) : Admits d d (var : Nat → Tm S) := by
  cases d with
  | none => trivial
  | some n => exact fun i p => ⟨i,p,rfl⟩

theorem Admits.lifted (h : Admits d e σ) : Admits (deeper d) (deeper e) (lift σ) := by
  cases d with
  | none => trivial
  | some n =>
    cases e with
    | none => exact False.elim h
    | some k => exact Keeps.lifted h

theorem Admits.under (h : Admits d e (fun i => var (S := S) (ρ i))) :
    Admits (deeper d) (deeper e) (fun i => var (S := S) (Tm.under ρ i)) := by
  have a : (fun i => var (S := S) (Tm.under ρ i)) = lift (fun i => var (ρ i)) := by
    funext i; cases i <;> rfl
  rw [a]; exact h.lifted

theorem Admits.shift (d : Option Nat) :
    Admits d (deeper d) (fun i => var (S := S) (i+1)) := by
  cases d with
  | none => trivial
  | some _ => exact fun i h => ⟨_,Nat.succ_le_succ h,rfl⟩

theorem Admits.plug (d : Option Nat) (a : Tm S) : Admits (deeper d) d (single a) := by
  cases d with
  | none => trivial
  | some k => exact Keeps.plug k a

/-- Only the target term is tested. This includes terms with a beta
    self-loop, matching the no-distinct-reduct condition in Fixed. -/
def Stable (d : Option Nat) (T : Tm S) : Prop :=
  match d with
  | none => Fixed T
  | some n => ∀ σ, Keeps n 0 σ → ∀ {U}, Red (T.sub σ) U → U = T.sub σ

theorem Stable.normal (h : Stable d T) (r : Red T U) : U = T := by
  cases d with
  | none => exact Fixed.normal h r
  | some n =>
    have z := h var (fun i _ => ⟨i,Nat.zero_le _,rfl⟩) (U := U)
    rw [sub_id] at z
    exact z r

theorem Fixed.stable (h : Fixed T) (d : Option Nat) : Stable d T := by
  cases d with
  | none => exact h
  | some n =>
    intro σ _ U r
    rw [h.closed] at r ⊢
    exact h.normal r

theorem Stable.sub (h : Stable d T) (a : Admits d e σ) : Stable e (T.sub σ) := by
  cases d with
  | none =>
    have f : Fixed T := h
    rw [f.closed]
    exact f.stable e
  | some n =>
    cases e with
    | none => exact False.elim a
    | some k =>
      intro τ g U r
      rw [sub_sub] at r ⊢
      refine h _ ?_ r
      intro i l
      obtain ⟨j,w,t⟩ := a i l
      simp only [t,Tm.sub]
      exact g j w

theorem Stable.ren (h : Stable d T) (a : Admits d e (fun i => var (S := S) (ρ i))) :
    Stable e (T.ren ρ) := by
  rw [ren_as_sub]; exact h.sub a

theorem Stable.top (h : ∀ {U}, Red T U → U = T) : Stable (some 0) T := by
  intro σ k U r
  obtain ⟨ρ,rfl⟩ := MarkedStop.keepsVars k
  rw [← ren_as_sub] at r ⊢
  apply r.preserve (Q := fun z => z = T.ren ρ) _ rfl
  rintro _ _ rfl p
  obtain ⟨_,q,rfl⟩ := Subject.pull _ _ p
  rw [h q.red]

theorem Stable.var (p : n ≤ k) : Stable (some n) (Tm.var (S := S) k) := by
  intro σ g U r
  obtain ⟨j,_,l⟩ := g k p
  rw [Tm.sub,l] at r ⊢
  exact Bare.var.fixed r

end FrontierResearch.DelayedTree
