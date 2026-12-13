import FrontierResearch.BlockedCalls.LossChain.Collapse

namespace FrontierResearch.BlockedCalls.LossChain
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
universe u
variable {S : Type u} {m n b a f A B D₀ E T X Y L : Tm S}
  {P : Spec S} {Γ : List (Tm S)} {σ : Nat → Tm S} {i j : Nat}
open WrappedCalls.Projection WrappedCalls.Descent

/-- At least one genuine head contraction. -/
def Strict (m n : Tm S) := ∃ z, WeakHead.Step m z ∧ Head z n

/-- The approximant on the right can omit computation after k
    unfoldings on a branch. Structural steps do not spend the budget. -/
inductive Approx : Nat → Tm S → Tm S → Prop
  | stop {m n : Tm S} : Approx 0 m n
  | unfold {k : Nat} {m t n : Tm S} : Strict m t → Approx k t n → Approx (k+1) m n
  | var {k i : Nat} : Approx k (var i) (var i)
  | sort {k : Nat} {s : S} : Approx k (sort s) (sort s)
  | app {k : Nat} {f a g b : Tm S} : Approx k f g → Approx k a b → Approx k (app f a) (app g b)
  | lam {k : Nat} {L b X y : Tm S} : Approx k L X → Approx k b y → Approx k (lam L b) (lam X y)
  | pi {k : Nat} {L b X y : Tm S} : Approx k L X → Approx k b y → Approx k (pi L b) (pi X y)

variable {k l : Nat} {τ : Nat → Tm S}

theorem Approx.refl (k : Nat) (m : Tm S) : Approx k m m := by
  induction m with
  | var => exact .var
  | sort => exact .sort
  | app _ _ u v => exact .app u v
  | lam _ _ u v => exact .lam u v
  | pi _ _ u v => exact .pi u v

theorem Approx.lower (p : Approx k m n) (h : l ≤ k) : Approx l m n := by
  induction p generalizing l with
  | stop => cases h; exact .stop
  | unfold e _ u =>
    cases l with
    | zero => exact .stop
    | succ => exact .unfold e (u (Nat.le_of_succ_le_succ h))
  | var => exact .var
  | sort => exact .sort
  | app _ _ u v => exact .app (u h) (v h)
  | lam _ _ u v => exact .lam (u h) (v h)
  | pi _ _ u v => exact .pi (u h) (v h)

private theorem strictSub (h : Strict m n) (σ : Nat → Tm S) : Strict (m.sub σ) (n.sub σ) := by
  obtain ⟨_,t,r⟩ := h
  obtain ⟨_,u⟩ := argument t
  exact ⟨_,(u.map σ).step,mapHead r σ⟩

private theorem renameApprox (p : Approx k m n) (ρ : Nat → Nat) :
    Approx k (m.ren ρ) (n.ren ρ) := by
  induction p generalizing ρ with
  | stop => exact .stop
  | unfold e _ u =>
    refine .unfold ?_ (u ρ)
    rw [ren_as_sub,ren_as_sub]
    exact strictSub e _
  | var => exact .var
  | sort => exact .sort
  | app _ _ u v => exact .app (u _) (v _)
  | lam _ _ u v => exact .lam (u _) (v _)
  | pi _ _ u v => exact .pi (u _) (v _)

private theorem upApprox (x : ∀ i, Approx k (σ i) (τ i)) :
    ∀ i, Approx k (lift σ i) (lift τ i) := by
  rintro (_|i)
  · exact .var
  exact renameApprox (x i) _

theorem Approx.sub (p : Approx k m n) (x : ∀ i, Approx k (σ i) (τ i)) :
    Approx k (m.sub σ) (n.sub τ) := by
  induction p generalizing σ τ with
  | stop => exact .stop
  | unfold e _ u => exact .unfold (strictSub e σ) (u (fun i => (x i).lower (Nat.le_succ _)))
  | var => exact x _
  | sort => exact .sort
  | app _ _ u v => exact .app (u x) (v x)
  | lam _ _ u v => exact .lam (u x) (v (upApprox x))
  | pi _ _ u v => exact .pi (u x) (v (upApprox x))

theorem Approx.inst (p : Approx k m n) (q : Approx k X Y) :
    Approx k (m.inst X) (n.inst Y) := by
  apply p.sub (σ := single X) (τ := single Y)
  rintro (_|i)
  · exact q
  exact .var

private theorem advance (h : WeakHead.Step m n) (p : Approx (k+1) m X) :
    ∃ u v, Head n u ∧ Head X v ∧ Approx k u v := by
  induction h generalizing X with
  | root =>
    cases p with
    | unfold e j =>
      obtain ⟨_,t,r⟩ := e
      cases stepUnique .root t
      exact ⟨_,_,r,.nil,j⟩
    | app f a =>
      cases f with
      | unfold e _ => obtain ⟨_,t,_⟩ := e; cases t
      | lam _ b => exact ⟨_,_,.nil,.cons .root .nil,(b.inst a).lower (Nat.le_succ _)⟩
  | left s ih =>
    cases p with
    | unfold e j =>
      obtain ⟨_,t,r⟩ := e
      cases stepUnique (.left s) t
      exact ⟨_,_,r,.nil,j⟩
    | app f a =>
      obtain ⟨_,_,r,t,g⟩ := ih f
      exact ⟨_,_,r.left _,t.left _,.app g (a.lower (Nat.le_succ _))⟩

/-- Strictness in the unfold rule gives a uniform finite budget.
    Use one more unit at the final product, even for a zero-step path. -/
theorem budget (h : Ready m) :
    ∃ k, ∀ u n, Head m u → Approx k u n → Ready n := by
  obtain ⟨A,B,p⟩ := h
  generalize e : pi A B = y at p
  induction p with
  | nil =>
    cases e
    refine ⟨1,?_⟩
    intro u n j a
    cases j with
    | cons t _ => cases t
    | nil =>
      cases a with
      | unfold r _ => obtain ⟨_,t,_⟩ := r; cases t
      | pi => exact ⟨_,_,.nil⟩
  | cons s _ ih =>
    obtain ⟨k,g⟩ := ih e
    refine ⟨k+1,?_⟩
    intro u n j a
    cases j with
    | nil =>
      obtain ⟨_,_,t,r,q⟩ := advance s a
      obtain ⟨_,_,l⟩ := g _ _ t q
      exact ⟨_,_,r.trans l⟩
    | cons j r =>
      cases stepUnique s j
      exact g _ _ r (a.lower (Nat.le_succ _))

end FrontierResearch.BlockedCalls.LossChain
