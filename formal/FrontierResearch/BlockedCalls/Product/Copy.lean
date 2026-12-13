import FrontierResearch.BlockedCalls.Product.Source

namespace FrontierResearch.BlockedCalls.Product
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
open WrappedCalls.Projection WrappedCalls.Descent
open FrontierResearch.Loop (Term s arr)
open Delay (P)
open WrappedCalls.Checks (base)
variable {m n f g a b L X Y A B T U V Z : Term} {Γ : List Term}
  {σ τ : Nat → Term} {i : Nat}


/-- The erased argument retains the old function and its last
    application at the same binder depth in the raw syntax. -/
def showCall (g Y L : Term) :=
  app (lam L (g.ren Nat.succ)) (app g (mask (ident Y)))

def emit (g Y T L : Term) := run Y T (showCall g Y L)

theorem runCall (g Y L T : Term) : Head (emit g Y T L) (app g (ident Y)) := by
  have j : Head (showCall g Y L) g :=
    .cons .root (by rw [inst_ren_succ]; exact .nil)
  exact (expose _ _ _).trans (j.left _)

theorem emitSub (g Y T L : Term) (σ : Nat → Term) :
    (emit g Y T L).sub σ = emit (g.sub σ) (Y.sub σ) (T.sub σ) (L.sub σ) := by
  have e := TypeEquation.closed genTyped σ
  simp only [emit,run,showCall,mask,sub,sub_ren_succ,e,ident,s,lift]

private theorem emitRen (g Y T L : Term) (ρ : Nat → Nat) :
    (emit g Y T L).ren ρ = emit (g.ren ρ) (Y.ren ρ) (T.ren ρ) (L.ren ρ) := by
  simp only [ren_as_sub,emitSub]

inductive Copy : Term → Term → Prop
  | var {i : Nat} : Copy (var i) (var i)
  | sort : Copy s s
  | app {f g a b : Term} : Copy f g → Copy a b → Copy (app f a) (app g b)
  | lam {f g a b : Term} : Copy f g → Copy a b → Copy (lam f a) (lam g b)
  | pi {f g a b : Term} : Copy f g → Copy a b → Copy (pi f a) (pi g b)
  | supply {f g X Y T L : Term} : Copy f g → Copy X Y →
      Copy (app f (ident X)) (emit g Y T L)

theorem Copy.red (c : Copy m n) : Red n m := by
  induction c with
  | var | sort => exact .refl
  | app _ _ u v => exact .app u v
  | lam _ _ u v => exact .lam u v
  | pi _ _ u v => exact .pi u v
  | supply _ _ u v => exact .trans (runCall _ _ _ _).red (.app u (.lam v .refl))

theorem Copy.ren (c : Copy m n) (ρ : Nat → Nat) : Copy (m.ren ρ) (n.ren ρ) := by
  induction c generalizing ρ with
  | var => exact .var
  | sort => exact .sort
  | app _ _ u v => exact .app (u _) (v _)
  | lam _ _ u v => exact .lam (u _) (v _)
  | pi _ _ u v => exact .pi (u _) (v _)
  | supply _ _ u v =>
    rw [emitRen]
    exact .supply (u _) (v _)

private theorem up (p : ∀ i, Copy (σ i) (τ i)) :
    ∀ i, Copy (lift σ i) (lift τ i) := by
  rintro (_|i)
  · exact .var
  exact (p i).ren _

theorem Copy.sub (c : Copy m n) (p : ∀ i, Copy (σ i) (τ i)) :
    Copy (m.sub σ) (n.sub τ) := by
  induction c generalizing σ τ with
  | var => exact p _
  | sort => exact .sort
  | app _ _ u v => exact .app (u p) (v p)
  | lam _ _ u v => exact .lam (u p) (v (up p))
  | pi _ _ u v => exact .pi (u p) (v (up p))
  | supply _ _ u v =>
    rw [emitSub]
    exact .supply (u p) (v p)

theorem Copy.inst (c : Copy m n) (p : Copy a b) : Copy (m.inst a) (n.inst b) := by
  apply c.sub (σ := single a) (τ := single b)
  rintro (_|i)
  · exact p
  exact .var

private theorem step (j : WeakHead.Step m n) (t : Copy m f) :
    ∃ g, Head f g ∧ Copy n g := by
  induction j generalizing f with
  | root =>
    cases t with
    | app u v => cases u with | lam _ k => exact ⟨_,.cons .root .nil,k.inst v⟩
    | supply u v =>
      cases u with
      | lam _ k =>
        exact ⟨_,(runCall _ _ _ _).trans (.cons .root .nil),k.inst (.lam v .var)⟩
  | left _ ih =>
    cases t with
    | app u v =>
      obtain ⟨_,h,q⟩ := ih u
      exact ⟨_,h.left _,.app q v⟩
    | supply u v =>
      obtain ⟨_,h,q⟩ := ih u
      exact ⟨_,(runCall _ _ _ _).trans (h.left _),.app q (.lam v .var)⟩

theorem Copy.head (t : Copy m f) (h : Head m n) : ∃ g, Head f g ∧ Copy n g := by
  induction h generalizing f with
  | nil => exact ⟨_,.nil,t⟩
  | cons j _ ih =>
    obtain ⟨_,h,q⟩ := step j t
    obtain ⟨_,p,r⟩ := ih q
    exact ⟨_,h.trans p,r⟩

end FrontierResearch.BlockedCalls.Product

