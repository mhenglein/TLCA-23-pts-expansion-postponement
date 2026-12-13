import FrontierResearch.BlockedCalls.LossChain.Sequences

namespace FrontierResearch.BlockedCalls.LossChain
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
universe u
variable {S : Type u} {m n b a f A B D₀ E T X Y L : Tm S}
  {P : Spec S} {Γ : List (Tm S)} {σ : Nat → Tm S} {i j : Nat}
open WrappedCalls.Projection WrappedCalls.Descent

universe v
variable {Z : Type v} {p q r : Tm Z}

/-- Only sort labels may change. We do not identify or rename variables. -/
inductive Shape : Tm S → Tm Z → Prop
  | var {i : Nat} : Shape (var i) (var i)
  | sort {s : S} {t : Z} : Shape (sort s) (sort t)
  | app {x y : Tm S} {z w : Tm Z} : Shape x z → Shape y w → Shape (app x y) (app z w)
  | lam {x y : Tm S} {z w : Tm Z} : Shape x z → Shape y w → Shape (lam x y) (lam z w)
  | pi {x y : Tm S} {z w : Tm Z} : Shape x z → Shape y w → Shape (pi x y) (pi z w)

theorem Shape.flip (k : Shape m p) : Shape p m := by
  induction k with
  | var => exact .var
  | sort => exact .sort
  | app _ _ h g => exact .app h g
  | lam _ _ h g => exact .lam h g
  | pi _ _ h g => exact .pi h g

theorem painted (z : Z) (m : Tm S) : Shape m (Collapse.paint z m) := by
  induction m with
  | var => exact .var
  | sort => exact .sort
  | app _ _ h g => exact .app h g
  | lam _ _ h g => exact .lam h g
  | pi _ _ h g => exact .pi h g

private theorem ren (k : Shape m p) (ρ : Nat → Nat) : Shape (m.ren ρ) (p.ren ρ) := by
  induction k generalizing ρ with
  | var => exact .var
  | sort => exact .sort
  | app _ _ h g => exact .app (h _) (g _)
  | lam _ _ h g => exact .lam (h _) (g _)
  | pi _ _ h g => exact .pi (h _) (g _)

private theorem up {τ : Nat → Tm Z} (h : ∀ i, Shape (σ i) (τ i)) :
    ∀ i, Shape (lift σ i) (lift τ i) := by
  rintro (_|i)
  · exact .var
  exact ren (h i) _

private theorem sub {τ : Nat → Tm Z} (k : Shape m p) (l : ∀ i, Shape (σ i) (τ i)) :
    Shape (m.sub σ) (p.sub τ) := by
  induction k generalizing σ τ with
  | var => exact l _
  | sort => exact .sort
  | app _ _ h g => exact .app (h l) (g l)
  | lam _ _ h g => exact .lam (h l) (g (up l))
  | pi _ _ h g => exact .pi (h l) (g (up l))

private theorem inst (k : Shape m p) (l : Shape a q) : Shape (m.inst a) (p.inst q) := by
  apply sub k (σ := single a) (τ := single q)
  rintro (_|i)
  · exact l
  exact .var

private theorem step (k : Shape m p) (h : WeakHead.Step m n) :
    ∃ q, WeakHead.Step p q ∧ Shape n q := by
  induction h generalizing p with
  | root =>
    cases k with
    | app f a => cases f with | lam _ b => exact ⟨_,.root,inst b a⟩
  | left _ ih =>
    cases k with
    | app f a =>
      obtain ⟨_,j,w⟩ := ih f
      exact ⟨_,.left j,.app w a⟩

theorem Shape.head (k : Shape m p) (h : Head m n) : ∃ q, Head p q ∧ Shape n q := by
  induction h generalizing p with
  | nil => exact ⟨_,.nil,k⟩
  | cons h _ ih =>
    obtain ⟨_,j,w⟩ := step k h
    obtain ⟨_,t,r⟩ := ih w
    exact ⟨_,.cons j t,r⟩

theorem Shape.uses (k : Shape m p) (h : Uses i m) : Uses i p := by
  induction k generalizing i with
  | var | sort => cases h
  | app c _ u v =>
    rcases h with rfl|t|t
    · cases c; exact .inl rfl
    · exact .inr (.inl (u t))
    exact .inr (.inr (v t))
  | pi _ _ u v | lam _ _ u v => exact Or.imp u v h

private theorem identity (k : Shape (ident X) p) : ∃ q, p = ident q ∧ Shape X q := by
  cases k with
  | lam x b => cases b; exact ⟨_,rfl,x⟩

theorem Shape.wrap (k : Shape m p) (h : Wrap i m Y) : ∃ q, Wrap i p q ∧ Shape Y q := by
  induction h generalizing p with
  | here =>
    cases k with
    | app f _ =>
      cases f with
      | app x y =>
        cases y
        obtain ⟨_,rfl,w⟩ := identity x
        exact ⟨_,.here,w⟩
  | left _ ih => cases k with | app f _ => obtain ⟨_,t,w⟩ := ih f; exact ⟨_,.left t,w⟩
  | right _ ih => cases k with | app _ a => obtain ⟨_,t,w⟩ := ih a; exact ⟨_,.right t,w⟩
  | dom _ ih => cases k with | pi f _ => obtain ⟨_,t,w⟩ := ih f; exact ⟨_,.dom t,w⟩
  | cod _ ih => cases k with | pi _ a => obtain ⟨_,t,w⟩ := ih a; exact ⟨_,.cod t,w⟩
  | ann _ ih => cases k with | lam f _ => obtain ⟨_,t,w⟩ := ih f; exact ⟨_,.ann t,w⟩
  | body _ ih => cases k with | lam _ a => obtain ⟨_,t,w⟩ := ih a; exact ⟨_,.body t,w⟩

theorem Shape.hit (k : Shape m p) (h : Hit i m) : Hit i p := by
  induction h generalizing p with
  | here =>
    cases k with
    | app f _ =>
      cases f with
      | app x y => cases x; cases y; exact .here
  | left _ ih => cases k with | app f _ => exact .left (ih f)
  | right _ ih => cases k with | app _ a => exact .right (ih a)
  | dom _ ih => cases k with | pi f _ => exact .dom (ih f)
  | cod _ ih => cases k with | pi _ a => exact .cod (ih a)
  | ann _ ih => cases k with | lam f _ => exact .ann (ih f)
  | body _ ih => cases k with | lam _ a => exact .body (ih a)
  | direct t r _ ih =>
    cases k with
    | lam l b =>
      obtain ⟨_,j,c⟩ := l.head r
      cases c with
      | pi a d => exact .direct (b.uses t) j (ih (.pi a d))
  | wrap r _ ih =>
    cases k with
    | app f _ =>
      cases f with
      | app x y =>
        cases y
        obtain ⟨_,rfl,w⟩ := identity x
        obtain ⟨_,j,c⟩ := w.head r
        cases c with
        | pi a d => exact .wrap j (ih (.pi a d))
  | follow _ t r _ ih ih' =>
    cases k with
    | lam l b =>
      obtain ⟨_,j,c⟩ := l.head t
      cases c with
      | pi _ d =>
        obtain ⟨_,f,g⟩ := d.head r
        cases g with
        | pi a z => exact .follow (ih b) j f (ih' (.pi a z))

end FrontierResearch.BlockedCalls.LossChain
