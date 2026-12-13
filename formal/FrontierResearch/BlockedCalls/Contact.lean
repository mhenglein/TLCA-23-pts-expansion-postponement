import FrontierResearch.BlockedCalls.Locations

namespace FrontierResearch.BlockedCalls
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
universe u
variable {S : Type u} {m n b a f A B D₀ E T X Y L : Tm S}
  {P : Spec S} {Γ : List (Tm S)} {σ : Nat → Tm S} {i j : Nat}
open WrappedCalls.Projection WrappedCalls.Descent

/-- In the original body, u is the head and h its first argument. -/
inductive Contact : Nat → Nat → Tm S → Prop
  | here {j i : Nat} {a : Tm S} : Contact j i (app (app (var j) (var i)) a)
  | left {j i : Nat} {f a : Tm S} : Contact j i f → Contact j i (app f a)
  | right {j i : Nat} {f a : Tm S} : Contact j i a → Contact j i (app f a)
  | dom {j i : Nat} {A b : Tm S} : Contact j i A → Contact j i (pi A b)
  | cod {j i : Nat} {A b : Tm S} : Contact (j+1) (i+1) b → Contact j i (pi A b)
  | ann {j i : Nat} {A b : Tm S} : Contact j i A → Contact j i (lam A b)
  | body {j i : Nat} {A b : Tm S} : Contact (j+1) (i+1) b → Contact j i (lam A b)

private theorem fromLift (e : lift σ j = ident Y) :
    ∃ k X, j = k+1 ∧ σ k = ident X := by
  cases j with
  | zero => cases e
  | succ j =>
    have t := congrArg (fun z => inst z Y) e
    change ((σ j).ren Nat.succ).inst Y = ident (Y.inst Y) at t
    rw [inst_ren_succ] at t
    exact ⟨_,_,rfl,t⟩

private theorem recoverContact (p : Protect i σ) (w : Wrap i (m.sub σ) Y) :
    (∃ X, Wrap i m X) ∨ (∃ j X, σ j = ident X ∧ Contact j i m) := by
  induction m generalizing i σ with
  | var j =>
    rcases p j with ⟨_,e⟩|⟨t,ρ,k,e⟩
    · rw [sub,e] at w; cases w
    rw [sub,e] at w
    exact (outsideWrap k w).elim
  | sort => cases w
  | app f a u v =>
    change Wrap i (app (f.sub σ) (a.sub σ)) Y at w
    generalize e : f.sub σ = t at w
    cases w with
    | here =>
      cases f with
      | var j =>
        rcases p j with ⟨_,h⟩|⟨x,ρ,k,h⟩
        · rw [sub,h] at e; cases e
        rw [sub,h] at e
        cases x with
        | app _ g =>
          have l := (Tm.app.inj e).2
          cases g with
          | var j => exact (k j (Tm.var.inj l)).elim
          | _ => cases l
        | _ => cases e
      | app g z =>
        obtain ⟨t,r⟩ := Tm.app.inj e
        cases p.fixed r
        cases g with
        | var j => exact .inr ⟨j,Y,t,.here⟩
        | lam A b =>
          obtain ⟨_,h⟩ := Tm.lam.inj t
          cases (fresh σ).fixed h
          exact .inl ⟨_,.here⟩
        | _ => cases t
      | _ => cases e
    | left h =>
      subst t
      rcases u p h with ⟨_,k⟩|⟨_,_,l,k⟩
      · exact .inl ⟨_,.left k⟩
      exact .inr ⟨_,_,l,.left k⟩
    | right h =>
      rcases v p h with ⟨_,k⟩|⟨_,_,l,k⟩
      · exact .inl ⟨_,.right k⟩
      exact .inr ⟨_,_,l,.right k⟩
  | lam _ _ u v =>
    cases w with
    | ann h =>
      rcases u p h with ⟨_,k⟩|⟨_,_,l,k⟩
      · exact .inl ⟨_,.ann k⟩
      exact .inr ⟨_,_,l,.ann k⟩
    | body h =>
      rcases v p.up h with ⟨_,k⟩|⟨_,_,l,k⟩
      · exact .inl ⟨_,.body k⟩
      obtain ⟨_,_,rfl,e⟩ := fromLift l
      exact .inr ⟨_,_,e,.body k⟩
  | pi _ _ u v =>
    cases w with
    | dom h =>
      rcases u p h with ⟨_,k⟩|⟨_,_,l,k⟩
      · exact .inl ⟨_,.dom k⟩
      exact .inr ⟨_,_,l,.dom k⟩
    | cod h =>
      rcases v p.up h with ⟨_,k⟩|⟨_,_,l,k⟩
      · exact .inl ⟨_,.cod k⟩
      obtain ⟨_,_,rfl,e⟩ := fromLift l
      exact .inr ⟨_,_,e,.cod k⟩

private def Pair (Γ : List (Tm S)) (j : Nat) (X : Tm S) :=
  ∃ L F G, Lookup Γ j L ∧ Head L (pi F G) ∧ Conv F X ∧ Ready G

private theorem dropPair (p : Pair (A :: Γ) (j+1) (X.ren Nat.succ)) :
    Pair Γ j X := by
  obtain ⟨_,_,_,z,h,c,u⟩ := p
  cases z with
  | @succ _ _ _ L v =>
    obtain ⟨_,_,k⟩ := readyRen (show Ready (L.ren Nat.succ) from ⟨_,_,h⟩)
    cases same h (k.ren Nat.succ) rfl rfl
    have t := convSub c (single X)
    rw [← inst,← inst,inst_ren_succ,inst_ren_succ] at t
    exact ⟨_,_,_,v,k,t,readyRen u⟩

private theorem pair (w : Contact j i b) (d : D P Γ b T) (e : Lookup Γ i X) :
    Pair Γ j X := by
  induction w generalizing Γ T X with
  | here =>
    cases view d with
    | app f _ _ =>
      cases view f with
      | app g a _ =>
        cases view g with
        | varAt l c =>
          cases view a with
          | varAt q v =>
            cases lookupEq q e
            obtain ⟨_,_,p,r⟩ := twiceVar d l
            exact ⟨_,_,_,l,p,(piParts ((Conv.red p.red).symm.trans c)).1.trans v.symm,r⟩
  | left _ ih => cases view d with | app f _ _ => exact ih f e
  | right _ ih => cases view d with | app _ t _ => exact ih t e
  | dom _ ih => cases view d with | prod g _ _ _ => exact ih g e
  | cod _ ih => cases view d with | prod _ g _ _ => exact dropPair (ih g (.succ e))
  | ann _ ih =>
    cases view d with
    | abs _ p _ => obtain ⟨_,g⟩ := domain p; exact ih g e
  | body _ ih => cases view d with | abs g _ _ => exact dropPair (ih g (.succ e))

/-- In the initial syntax there must be an earlier lambda u
    applied to h and another argument. Read its declaration before
    substitution. The codomain is ready, but the domain is not. -/
theorem original (d : D P Γ m T) (h : ¬ Acc (Move false) m) :
    ∃ μ X b j σ Y Δ Z L F G,
      Position μ X b initial m ∧ μ j = true ∧ Contact (j+1) 0 b ∧
      ¬ Ready X ∧ Fixed μ σ ∧ σ j = ident Y ∧ Ready (X.sub σ) ∧
      D P Δ (lam X b) Z ∧ Lookup Δ j L ∧ Head L (pi F G) ∧
      Conv F X ∧ ¬ Ready F ∧ Ready G := by
  obtain ⟨μ,X,b,σ,_,p,f,u,r,_,z,w,_,_,_,g⟩ := newSite d h
  rcases recoverContact (fresh σ) w with ⟨_,k⟩|⟨_,_,l,k⟩
  · exact (z _ k).elim
  obtain ⟨j,Y,rfl,e⟩ := fromLift l
  have a : μ j = true := by
    cases eq : μ j with
    | true => rfl
    | false =>
      obtain ⟨_,v⟩ := f _ eq
      rw [v] at e
      cases e
  cases view g with
  | abs body _ _ =>
    obtain ⟨_,_,_,s,t,c,o⟩ := dropPair (pair k body .zero)
    refine ⟨_,_,_,_,_,_,_,_,_,_,_,p,a,k,u,f,e,r,g,s,t,c,?_,o⟩
    rintro ⟨_,_,l⟩
    obtain ⟨_,k,j⟩ := (c.symm.trans (.red l.red)).join
    obtain ⟨_,_,rfl,_⟩ := j.pi_inv
    exact u (readyOf (WeakHead.standard k))

end FrontierResearch.BlockedCalls
