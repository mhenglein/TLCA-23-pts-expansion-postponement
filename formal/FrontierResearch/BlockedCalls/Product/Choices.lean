import FrontierResearch.BlockedCalls.Product.Copy

namespace FrontierResearch.BlockedCalls.Product
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
open WrappedCalls.Projection WrappedCalls.Descent
open FrontierResearch.Loop (Term s arr)
open Delay (P)
open WrappedCalls.Checks (base)
variable {m n f g a b L X Y A B T U V Z : Term} {Γ : List Term}
  {σ τ : Nat → Term} {i : Nat}


theorem Copy.direct (t : Copy m n) (h : Uses i m) : Uses i n := by
  induction t generalizing i with
  | var | sort => cases h
  | app c _ u v =>
    rcases h with rfl|h|h
    · cases c; exact .inl rfl
    · exact .inr (.inl (u h))
    exact .inr (.inr (v h))
  | lam _ _ u v | pi _ _ u v => exact Or.imp u v h
  | supply c _ u v =>
    rcases h with rfl|h|h|h
    · cases c; exact .inr (.inr (.inr (.inr (.inl rfl))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl (u h))))))
    · exact .inr (.inl (.inr (.inl (.inr (.inr (v h))))))
    cases h

private theorem exactId (t : Copy (ident X) g) : ∃ Y, g = ident Y ∧ Copy X Y := by
  cases t with | lam e v => cases v; exact ⟨_,rfl,e⟩

private theorem firstApp (t : Copy (app (ident X) (var i)) g) :
    ∃ Y, g = app (ident Y) (var i) ∧ Copy X Y := by
  cases t with
  | app e v =>
    cases v
    obtain ⟨_,rfl,q⟩ := exactId e
    exact ⟨_,rfl,q⟩

theorem Copy.wrap (t : Copy m n) (w : Wrap i m X) : ∃ Y, Wrap i n Y ∧ Copy X Y := by
  induction w generalizing n with
  | here =>
    cases t with
    | app e _ =>
      obtain ⟨_,rfl,q⟩ := firstApp e
      exact ⟨_,.here,q⟩
    | supply e _ =>
      obtain ⟨_,rfl,q⟩ := firstApp e
      exact ⟨_,.right (.right .here),q⟩
  | left _ ih =>
    cases t with
    | app e _ => obtain ⟨_,u,q⟩ := ih e; exact ⟨_,.left u,q⟩
    | supply e _ => obtain ⟨_,u,q⟩ := ih e; exact ⟨_,.right (.right (.left u)),q⟩
  | right _ ih =>
    cases t with
    | app _ e => obtain ⟨_,u,q⟩ := ih e; exact ⟨_,.right u,q⟩
    | supply _ e =>
      obtain ⟨_,u,q⟩ := ih (.lam e .var)
      cases u with
      | ann u => exact ⟨_,.left (.left (.right u)),q⟩
      | body u => cases u
  | dom _ ih => cases t with | pi e _ => obtain ⟨_,u,q⟩ := ih e; exact ⟨_,.dom u,q⟩
  | cod _ ih => cases t with | pi _ e => obtain ⟨_,u,q⟩ := ih e; exact ⟨_,.cod u,q⟩
  | ann _ ih => cases t with | lam e _ => obtain ⟨_,u,q⟩ := ih e; exact ⟨_,.ann u,q⟩
  | body _ ih => cases t with | lam _ e => obtain ⟨_,u,q⟩ := ih e; exact ⟨_,.body u,q⟩

theorem Copy.report (t : Copy m n) (w : Report X m) : ∃ Y, Report Y n ∧ Copy X Y := by
  induction t with
  | var | sort => cases w
  | app _ _ u v | pi _ _ u v =>
    rcases w with h|h
    · obtain ⟨_,k,c⟩ := u h; exact ⟨_,.inl k,c⟩
    obtain ⟨_,k,c⟩ := v h; exact ⟨_,.inr k,c⟩
  | lam a b u v =>
    rcases w with d|h|h
    · cases d with
      | direct p => exact ⟨_,.inl (.direct (b.direct p)),a⟩
      | wrap p => obtain ⟨_,k,c⟩ := b.wrap p; exact ⟨_,.inl (.wrap k),c⟩
    · obtain ⟨_,k,c⟩ := u h; exact ⟨_,.inr (.inl k),c⟩
    obtain ⟨_,k,c⟩ := v h; exact ⟨_,.inr (.inr k),c⟩
  | supply _ _ u v =>
    rcases w with h|d|h|h
    · obtain ⟨_,k,c⟩ := u h; exact ⟨_,.inr (.inr (.inl k)),c⟩
    · cases d with | wrap z => cases z | direct z => cases z
    · obtain ⟨_,k,c⟩ := v h; exact ⟨_,.inl (.inl (.inr k)),c⟩
    cases h

theorem Copy.select (t : Copy m n) (w : Select false X m) :
    ∃ Y, Select false Y n ∧ Copy X Y := by
  induction t with
  | var | sort => cases w
  | app _ _ u v | pi _ _ u v =>
    rcases w with h|h
    · obtain ⟨_,k,c⟩ := u h; exact ⟨_,.inl k,c⟩
    obtain ⟨_,k,c⟩ := v h; exact ⟨_,.inr k,c⟩
  | lam a b u v =>
    rcases w with ⟨rfl,d|⟨_,p,_⟩⟩|h|h
    · exact ⟨_,.inl ⟨rfl,.inl (b.direct d)⟩,a⟩
    · obtain ⟨_,k,_⟩ := b.wrap p
      exact ⟨_,.inl ⟨rfl,.inr ⟨_,k,by intro e; cases e⟩⟩,a⟩
    · obtain ⟨_,k,c⟩ := u h; exact ⟨_,.inr (.inl k),c⟩
    obtain ⟨_,k,c⟩ := v h; exact ⟨_,.inr (.inr k),c⟩
  | supply _ _ u v =>
    rcases w with h|⟨_,d|⟨_,p,_⟩⟩|h|h
    · obtain ⟨_,k,c⟩ := u h; exact ⟨_,.inr (.inr (.inl k)),c⟩
    · cases d
    · cases p
    · obtain ⟨_,k,c⟩ := v h; exact ⟨_,.inl (.inl (.inr k)),c⟩
    cases h

theorem Copy.project (t : Copy m n) (k : Acc Project n) : Acc Project m := by
  induction k generalizing m with
  | intro n _ ih =>
    constructor
    rintro x ⟨_,_,p,h⟩
    obtain ⟨_,j,g⟩ := t.head p
    obtain ⟨_,q,w⟩ := g.report h
    cases g
    exact ih _ ⟨_,_,j,q⟩ w

theorem Copy.full (t : Copy m n) (k : Acc (Move false) n) : Acc (Move false) m := by
  induction k generalizing m with
  | intro n _ ih =>
    constructor
    rintro x ⟨_,_,p,h⟩
    obtain ⟨_,j,g⟩ := t.head p
    obtain ⟨_,q,w⟩ := g.select h
    cases g
    exact ih _ ⟨_,_,j,q⟩ w

end FrontierResearch.BlockedCalls.Product

