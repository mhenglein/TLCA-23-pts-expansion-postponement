import FrontierResearch.BlockedCalls.LossChain.Surface

namespace FrontierResearch.BlockedCalls.Product
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
open WrappedCalls.Projection WrappedCalls.Descent
open FrontierResearch.Loop (Term s arr)
open Delay (P)
open WrappedCalls.Checks (base)
variable {m n f g a b L X Y A B T U V Z : Term} {Γ : List Term}
  {σ τ : Nat → Term} {i : Nat}

/-- Only immediate arguments of applications are tested. -/
def Plain (m : Term) := ∀ Y, m ≠ ident Y

def SilentArgs : Term → Prop
  | var _ | sort _ => True
  | app f a => SilentArgs f ∧ SilentArgs a ∧ Plain a
  | pi f a | lam f a => SilentArgs f ∧ SilentArgs a

private theorem nonzero (e : b ≠ var 0) (τ : Nat → Term) :
    b.sub (lift τ) ≠ var 0 := fun h => e ((fresh τ).fixed h)

private theorem plainSub (a0 : Plain a) (p : ∀ i, Plain (σ i)) : Plain (a.sub σ) := by
  cases a with
  | var => exact p _
  | lam L b =>
    intro X h
    have n : b ≠ var 0 := by rintro rfl; exact a0 _ rfl
    exact nonzero n σ (Tm.lam.inj h).2
  | _ => intro X e; cases e

private theorem renSilent (c : SilentArgs m) (ρ : Nat → Nat) : SilentArgs (m.ren ρ) := by
  induction m generalizing ρ with
  | var | sort => trivial
  | app _ a u v =>
    have p := plainSub c.2.2 (σ := fun i => var (ρ i)) (by intro i X e; cases e)
    rw [← ren_as_sub] at p
    exact ⟨u c.1 _,v c.2.1 _,p⟩
  | lam _ _ u v | pi _ _ u v => exact ⟨u c.1 _,v c.2 _⟩

private theorem up (p : ∀ i, SilentArgs (σ i) ∧ Plain (σ i)) :
    ∀ i, SilentArgs (lift σ i) ∧ Plain (lift σ i) := by
  rintro (_|i)
  · exact ⟨trivial,by intro X e; cases e⟩
  have q := plainSub (p i).2 (σ := fun j => var (Nat.succ j)) (by intro j X e; cases e)
  rw [← ren_as_sub] at q
  exact ⟨renSilent (p i).1 _,q⟩

private theorem subSilent (c : SilentArgs m) (p : ∀ i, SilentArgs (σ i) ∧ Plain (σ i)) :
    SilentArgs (m.sub σ) := by
  induction m generalizing σ with
  | var i => exact (p i).1
  | sort => trivial
  | app _ _ u v => exact ⟨u c.1 p,v c.2.1 p,plainSub c.2.2 (fun i => (p i).2)⟩
  | lam _ _ u v | pi _ _ u v => exact ⟨u c.1 p,v c.2 (up p)⟩

private theorem step (h : WeakHead.Step m n) (c : SilentArgs m) : SilentArgs n := by
  induction h with
  | root =>
    apply subSilent c.1.2
    rintro (_|i)
    · exact c.2
    exact ⟨trivial,by intro X e; cases e⟩
  | left _ ih => exact ⟨ih c.1,c.2⟩

theorem SilentArgs.head (c : SilentArgs m) (h : Head m n) : SilentArgs n := by
  induction h with
  | nil => exact c
  | cons e _ ih => exact ih (step e c)

private theorem noFeed (c : SilentArgs m) (e : Feed m (ident Y) n) : False := by
  generalize h : ident Y = a at e
  induction e with
  | root => exact c.2.2 Y h.symm
  | left _ ih => exact ih c.1 h

theorem SilentArgs.inactive (c : SilentArgs m) (h : Active Y m) : False := by
  obtain ⟨_,_,_,p,q,_⟩ := h.need
  exact noFeed (c.head p) q

private theorem keep (c : SilentArgs m) (e : Place X m) : SilentArgs X := by
  induction m with
  | var | sort => rcases e with rfl|e; exact c; cases e
  | app _ _ u v =>
    rcases e with rfl|e|e
    · exact c
    · exact u c.1 e
    exact v c.2.1 e
  | pi _ _ u v =>
    rcases e with rfl|e|e
    · exact c
    · exact u c.1 e
    exact v c.2 e
  | lam _ _ u v =>
    rcases e with rfl|e|e|⟨_,j⟩
    · exact c
    · exact u c.1 e
    · exact v c.2 e
    exact (SilentArgs.head c.1 j).2

theorem SilentArgs.project (c : SilentArgs m) (d : D P Γ m T) : Acc Project m := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨_,p,_,_,t,f⟩ := fromProject d bad
  obtain ⟨W,e,h⟩ := infiniteLoss t f
  exact (show SilentArgs (W 0) by rw [e]; exact keep c p).inactive (active (h 0))

private theorem keepSelect (c : SilentArgs m) (e : Select false X m) : SilentArgs X := by
  induction m with
  | var | sort => cases e
  | app _ _ u v => exact Or.elim e (u c.1) (v c.2.1)
  | pi _ _ u v => exact Or.elim e (u c.1) (v c.2)
  | lam _ _ u v =>
    rcases e with ⟨rfl,_⟩|e|e
    · exact c.1
    · exact u c.1 e
    exact v c.2 e

theorem SilentArgs.full (c : SilentArgs m) (d : D P Γ m T) : Acc (Move false) m := by
  have r := WrappedCalls.Descent.accessible false d
  clear d
  induction r with
  | intro m _ ih =>
    constructor
    rintro x ⟨_,_,p,h⟩
    exact ih _ ⟨fun _ a => c.inactive a,_,_,p,h⟩ (keepSelect (c.head p) h)

end FrontierResearch.BlockedCalls.Product

