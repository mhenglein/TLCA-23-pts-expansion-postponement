import FrontierResearch.PendingDomainWalk

namespace FrontierResearch.PendingDomain
open Tm Regular
open NormalTelescope (anywhere)
open InteriorSupply (redex ann)
open RigidPrefix (Rigid Fixes Accept)
universe u
variable {S : Type u} {P : Spec S} {e : S} {A B : Tm S} {u a b f g h m x : Tm S}
  {σ τ : Nat → Tm S} {i k l : Nat} {Q : Nat → Tm S → Prop}

/-- A literal redex anywhere. Count intervening binders, including
    product binders, on the way to its domain. -/
inductive Find (Q : Nat → Tm S → Prop) : Nat → Tm S → Prop
  | root {k A b a : _} : Q k A → Find Q k (app (lam A b) a)
  | fn {k f a : _} : Find Q k f → Find Q k (app f a)
  | arg {k f a : _} : Find Q k a → Find Q k (app f a)
  | ann {k A b : _} : Find Q k A → Find Q k (lam A b)
  | body {k A b : _} : Find Q (k+1) b → Find Q k (lam A b)
  | dom {k A B : _} : Find Q k A → Find Q k (pi A B)
  | cod {k A B : _} : Find Q (k+1) B → Find Q k (pi A B)

structure Shift (k l : Nat) (σ τ : Nat → Tm S) : Prop where
  forward : Fixes k l σ
  back : Fixes l k τ
  undo : ∀ i, (σ i).sub τ = var i

theorem Shift.more (h : Shift k l σ τ) : Shift (k+1) (l+1) (lift σ) (lift τ) where
  forward := h.forward.up
  back := h.back.up
  undo := by
    intro i
    cases i with
    | zero => rfl
    | succ i => rw [lift, sub_ren_succ, h.undo]; rfl

theorem Shift.raised (k : Nat) :
    Shift 0 k (fun i => (var (k+i) : Tm S)) (fun i => var (i-k)) where
  forward := by intro i; simp
  back := by intro i; simp
  undo := by intro i; simp [sub]

theorem Shift.restore (h : Shift k l σ τ) (m : Tm S) : (m.sub σ).sub τ = m := by
  have e : (fun i => (σ i).sub τ) = var := funext h.undo
  rw [sub_sub, e, sub_id]

theorem rigid (h : Rigid k A) (g : Fixes k l σ) : Rigid l (A.sub σ) := by
  obtain ⟨B, rfl⟩ := h
  refine ⟨B, ?_⟩
  have u : (fun i => σ (k+i)) = (fun i => var (S := S) (l+i)) := funext g
  rw [sub_ren, u, ren_as_sub]

theorem Shift.reflect (h : Shift k l σ τ) (f : Rigid l (A.sub σ)) : Rigid k A := by
  have g := rigid f h.back
  rwa [h.restore] at g

theorem Shift.reject (h : Shift k l σ τ) (f : ¬ Accept P k A) : ¬ Accept P l (A.sub σ) := by
  intro g
  apply f
  rw [← h.restore A]
  exact g.move h.back

def Preserved (Q : Nat → Tm S → Prop) :=
  ∀ {k l σ τ m}, Shift k l σ τ → Q k m → Q l (m.sub σ)

theorem Find.preserved (h : Preserved Q) : Preserved (Find Q) := by
  intro k l σ τ m u x
  induction x generalizing l σ τ with
  | root g => exact .root (h u g)
  | fn _ i => exact .fn (i u)
  | arg _ i => exact .arg (i u)
  | ann _ i => exact .ann (i u)
  | body _ i => exact .body (i u.more)
  | dom _ i => exact .dom (i u)
  | cod _ i => exact .cod (i u.more)

theorem raised (h : Preserved Q) (g : Q 0 m) (k : Nat) : Q k (up k m) := by
  rw [up, ren_as_sub]
  exact h (.raised k) g

end FrontierResearch.PendingDomain
