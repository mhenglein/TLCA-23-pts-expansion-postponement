import FrontierResearch.BlockedCalls.LossChain.Build

namespace FrontierResearch.BlockedCalls.LossChain
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
universe u
variable {S : Type u} {m n b a f A B D₀ E T X Y L : Tm S}
  {P : Spec S} {Γ : List (Tm S)} {σ : Nat → Tm S} {i j : Nat}
open WrappedCalls.Projection WrappedCalls.Descent

theorem Coat.inst (c : Coat b m) (q : Coat a n) : Coat (b.inst a) (m.inst n) := by
  apply c.sub (σ := single a) (τ := single n)
  rintro (_|i)
  · exact q
  exact .var

private theorem singleStep (h : WeakHead.Step m n) (p : Coat m X) :
    ∃ Y, WeakHead.Step X Y ∧ Coat n Y := by
  induction h generalizing X with
  | root =>
    cases p with
    | app u v =>
      cases u with
      | plain _ q _ | tag _ q _ _ _ _ => exact ⟨_,.root,q.inst v⟩
  | left _ ih =>
    cases p with
    | app u v =>
      obtain ⟨_,r,w⟩ := ih u
      exact ⟨_,.left r,.app w v⟩

theorem Coat.head (c : Coat m X) (h : Head m n) : ∃ Y, Head X Y ∧ Coat n Y := by
  induction h generalizing X with
  | nil => exact ⟨_,.nil,c⟩
  | cons k _ ih =>
    obtain ⟨_,p,t⟩ := singleStep k c
    obtain ⟨_,q,w⟩ := ih t
    exact ⟨_,.cons p q,w⟩

theorem Coat.ready (c : Coat m X) (h : Ready m) : Ready X := by
  obtain ⟨_,_,j⟩ := h
  obtain ⟨_,p,t⟩ := c.head j
  cases t
  exact ⟨_,_,p⟩

theorem Coat.identity (c : Coat (ident Y) n) : ∃ X, n = ident X ∧ Coat Y X := by
  cases c with
  | plain u v _ => cases v; exact ⟨_,rfl,u⟩
  | tag _ _ k _ _ _ => exact (k rfl).elim

theorem Coat.direct (c : Coat m n) (h : Uses i m) : Uses i n := by
  induction c generalizing i with
  | var | sort => cases h
  | app c _ u v =>
    rcases h with rfl|p|p
    · cases c; exact .inl rfl
    · exact .inr (.inl (u p))
    exact .inr (.inr (v p))
  | pi _ _ u v | plain _ _ _ u v => exact Or.imp u v h
  | tag _ _ _ _ _ _ u v _ =>
    exact Or.imp (fun p => .inr (.inr (u p))) v h

theorem Coat.wrap (c : Coat m n) (h : Wrap i m Y) : ∃ Z, Wrap i n Z ∧ Coat Y Z := by
  induction h generalizing n with
  | here =>
    cases c with
    | app g _ =>
      cases g with
      | app t v =>
        cases v
        obtain ⟨_,rfl,p⟩ := t.identity
        exact ⟨_,.here,p⟩
  | left _ ih =>
    cases c with
    | app a _ => obtain ⟨_,x,y⟩ := ih a; exact ⟨_,.left x,y⟩
  | right _ ih =>
    cases c with
    | app _ a => obtain ⟨_,x,y⟩ := ih a; exact ⟨_,.right x,y⟩
  | dom _ ih =>
    cases c with
    | pi a _ => obtain ⟨_,x,y⟩ := ih a; exact ⟨_,.dom x,y⟩
  | cod _ ih =>
    cases c with
    | pi _ a => obtain ⟨_,x,y⟩ := ih a; exact ⟨_,.cod x,y⟩
  | ann _ ih =>
    cases c with
    | plain a _ _ => obtain ⟨_,x,y⟩ := ih a; exact ⟨_,.ann x,y⟩
    | tag a _ _ _ _ _ => obtain ⟨_,x,y⟩ := ih a; exact ⟨_,.ann (.right x),y⟩
  | body _ ih =>
    cases c with
    | plain _ a _ | tag _ a _ _ _ _ => obtain ⟨_,x,y⟩ := ih a; exact ⟨_,.body x,y⟩

theorem Coat.supply (c : Coat m X) (p : AtSupply L b Y m n) (w : Hit 0 b) :
    ∃ Z V, Consume X (ident Z) V ∧ Coat Y Z ∧ Coat n V := by
  induction p generalizing X with
  | root =>
    cases c with
    | app g a =>
      obtain ⟨_,rfl,k⟩ := a.identity
      cases g with
      | plain _ v _ | tag _ v _ _ _ _ =>
        obtain ⟨_,r,t⟩ := w.may
        exact ⟨_,_,.root ⟨_,v.erase.trans r,t⟩,k,v.inst a⟩
  | left _ ih =>
    cases c with
    | app u v =>
      obtain ⟨_,_,r,s,t⟩ := ih u
      exact ⟨_,_,.left r,s,.app t v⟩

end FrontierResearch.BlockedCalls.LossChain
