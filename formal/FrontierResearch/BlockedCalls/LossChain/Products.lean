import FrontierResearch.BlockedCalls.LossChain.Delay

namespace FrontierResearch.BlockedCalls.LossChain
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
universe u
variable {S : Type u} {m n b a f A B D₀ E T X Y L : Tm S}
  {P : Spec S} {Γ : List (Tm S)} {σ : Nat → Tm S} {i j : Nat}
open WrappedCalls.Projection WrappedCalls.Descent

private theorem first (p : Later m n) (u : Ready n) (j : Head m (pi A B)) :
    ∃ C F, Head n (pi C F) ∧ Later A C ∧ Later B F := by
  obtain ⟨_,_,r⟩ := u
  obtain ⟨_,t,k⟩ := p.head r
  cases k with
  | pi x y =>
    cases same j t rfl rfl
    exact ⟨_,_,r,x,y⟩

private theorem two (p : Later L X) (u : Double X) (j : Head L (pi D₀ E))
    (h : Head E (pi A B)) :
    ∃ D F C G, Head X (pi D F) ∧ Head F (pi C G) ∧ Later (pi A B) (pi C G) := by
  obtain ⟨_,_,t,r⟩ := u
  obtain ⟨_,_,v,_,l⟩ := first p ⟨_,_,t⟩ j
  cases same v t rfl rfl
  obtain ⟨_,_,k,x,y⟩ := first l r h
  exact ⟨_,_,_,_,v,k,.pi x y⟩

/-- A hidden closed application cannot supply the tracked variable.
    At the extra inspections we need typing on the exposed side. -/
theorem Later.hit (p : Later m n) (d : D P Γ n T) (g : Hit i m) : Hit i n := by
  induction g generalizing Γ n T with
  | here =>
    cases p with
    | hide c _ _ _ => exact (c.noHit .here).elim
    | app f _ =>
      cases f with
      | hide c _ _ _ => exact c.notVarArg.elim
      | app u v => cases u; cases v; exact .here
  | left h ih =>
    cases p with
    | hide c _ _ _ => exact (c.noHit (.left h)).elim
    | app f _ => cases view d with | app t _ _ => exact .left (ih f t)
  | right h ih =>
    cases p with
    | hide c _ _ _ => exact (c.noHit (.right h)).elim
    | app _ a => cases view d with | app _ t _ => exact .right (ih a t)
  | dom _ ih =>
    cases p with | pi x _ => cases view d with | prod t _ _ _ => exact .dom (ih x t)
  | cod _ ih =>
    cases p with | pi _ y => cases view d with | prod _ t _ _ => exact .cod (ih y t)
  | ann _ ih =>
    cases p with
    | lam x _ =>
      cases view d with
      | abs _ k _ => obtain ⟨_,l⟩ := domain k; exact .ann (ih x l)
  | body _ ih =>
    cases p with | lam _ y => cases view d with | abs t _ _ => exact .body (ih y t)
  | direct u j _ ih =>
    cases p with
    | lam x y =>
      cases view d with
      | abs t k _ =>
        obtain ⟨_,l⟩ := domain k
        have r := y.uses u
        obtain ⟨_,_,h,a,b⟩ := first x ((Want.direct (eq := true) r).ready t) j
        exact .direct r h (ih (.pi a b) (Subject.reduction l h.red))
  | wrap j w ih =>
    cases p with
    | hide c _ _ _ => exact (c.noHit (.wrap j w)).elim
    | app f _ =>
      cases f with
      | hide c _ _ _ => exact c.notVarArg.elim
      | app x y =>
        cases y
        cases x with
        | lam l b =>
          cases b
          cases view d with
          | app u _ _ =>
            cases view u with
            | app v z _ =>
              cases view z with
              | varAt a _ =>
                obtain ⟨_,_,h,e,r⟩ := first l (atCall d a).2.2 j
                cases view v with
                | abs _ k _ =>
                  obtain ⟨_,c⟩ := domain k
                  exact .wrap h (ih (.pi e r) (Subject.reduction c h.red))
  | follow _ j w _ ih ih' =>
    cases p with
    | lam x y =>
      cases view d with
      | abs t k _ =>
        obtain ⟨_,l⟩ := domain k
        have a := ih y t
        obtain ⟨_,_,_,_,r,q,e⟩ := two x (atBinder a t) j w
        obtain ⟨_,c⟩ := codomain (Subject.reduction l r.red)
        exact .follow a r q (ih' e (Subject.reduction c q.red))

theorem Later.book (p : Later m n) (d : D P Γ n T) (h : Book n) : Book m := by
  induction h generalizing m Γ T with
  | var => cases p; exact .var
  | sort => cases p; exact .sort
  | app _ _ u v =>
    cases p with
    | hide _ k _ _ => exact k
    | app f a => cases view d with | app t y _ => exact .app (u f t) (v a y)
  | pi _ _ u v =>
    cases p with
    | pi x y => cases view d with | prod a b _ _ => exact .pi (u x a) (v y b)
  | lam _ _ _ _ u v req cod =>
    cases p with
    | lam x y =>
      cases view d with
      | abs t k _ =>
        obtain ⟨_,l⟩ := domain k
        refine .lam (u x l) (v y t) ?_ ?_
        · intro z w A B j
          cases w with
          | direct e =>
            have r := y.uses e
            obtain ⟨_,_,q,a,b⟩ := first x ((Want.direct (eq := true) r).ready t) j
            exact req _ (.direct r) _ _ q (.pi a b) (Subject.reduction l q.red)
          | wrap e =>
            obtain ⟨_,r,g⟩ := y.wrap e
            obtain ⟨_,_,q,a,b⟩ := first g (r.ready t .zero).2 j
            obtain ⟨_,_,z⟩ := r.typed t
            exact req _ (.wrap r) _ _ q (.pi a b) (Subject.reduction z q.red)
        · intro e D E j A B w
          have a := y.hit t e
          obtain ⟨_,_,_,_,r,q,g⟩ := two x (atBinder a t) j w
          obtain ⟨_,c⟩ := codomain (Subject.reduction l r.red)
          exact cod a _ _ r _ _ q g (Subject.reduction c q.red)

theorem Later.covered (p : Later m n) (d : D P Γ n T) (h : Covered n) : Covered m := by
  obtain ⟨_,_,q,b⟩ := h
  obtain ⟨_,j,w⟩ := p.head q
  have a := w.book (Subject.reduction d q.red) b
  cases w
  exact ⟨_,_,j,a⟩

end FrontierResearch.BlockedCalls.LossChain
