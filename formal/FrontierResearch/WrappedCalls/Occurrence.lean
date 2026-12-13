import FrontierResearch.WrappedCalls.Supply

namespace FrontierResearch.WrappedCalls.Occurrence
open Tm Supply Demand HeadFrame TwinStream Regular Uniqueness
universe u
variable {S : Type u} {m b T A X Y Z a : Tm S} {σ : Nat → Tm S} {i : Nat}
  {P : Spec S} {Γ : List (Tm S)}

/-- Y is returned at its actual depth, including the binder of h. -/
inductive Wrap : Nat → Tm S → Tm S → Prop
  | here {i : Nat} {Y a : Tm S} : Wrap i (app (app (ident Y) (var i)) a) Y
  | left {i : Nat} {f a Y : Tm S} : Wrap i f Y → Wrap i (app f a) Y
  | right {i : Nat} {f a Y : Tm S} : Wrap i a Y → Wrap i (app f a) Y
  | dom {i : Nat} {X b Y : Tm S} : Wrap i X Y → Wrap i (pi X b) Y
  | cod {i : Nat} {X b Y : Tm S} : Wrap (i+1) b Y → Wrap i (pi X b) Y
  | ann {i : Nat} {X b Y : Tm S} : Wrap i X Y → Wrap i (lam X b) Y
  | body {i : Nat} {X b Y : Tm S} : Wrap (i+1) b Y → Wrap i (lam X b) Y

def Back (ρ : Nat → Nat) := ∃ τ : Nat → Nat, ∀ i, τ (ρ i) = i

theorem Back.up {ρ} (d : Back ρ) : Back (under ρ) := by
  obtain ⟨τ,h⟩ := d
  refine ⟨under τ, ?_⟩
  rintro (_ | i)
  · rfl
  · exact congrArg Nat.succ (h i)

theorem Back.comp {ρ τ} (d : Back ρ) (e : Back τ) : Back (fun i => τ (ρ i)) := by
  obtain ⟨u,h⟩ := d
  obtain ⟨v,g⟩ := e
  exact ⟨fun i => u (v i), fun i => by simp only [g,h]⟩

theorem Wrap.ren (w : Wrap i m Y) {ρ} (r : Back ρ) :
    ∃ τ, Back τ ∧ Wrap (ρ i) (m.ren ρ) (Y.ren τ) := by
  induction w generalizing ρ with
  | here => exact ⟨_,r,.here⟩
  | left _ ih => obtain ⟨_,p,u⟩ := ih r; exact ⟨_,p,.left u⟩
  | right _ ih => obtain ⟨_,p,u⟩ := ih r; exact ⟨_,p,.right u⟩
  | dom _ ih => obtain ⟨_,p,u⟩ := ih r; exact ⟨_,p,.dom u⟩
  | cod _ ih => obtain ⟨_,p,u⟩ := ih r.up; exact ⟨_,p,.cod u⟩
  | ann _ ih => obtain ⟨_,p,u⟩ := ih r; exact ⟨_,p,.ann u⟩
  | body _ ih => obtain ⟨_,p,u⟩ := ih r.up; exact ⟨_,p,.body u⟩

private theorem drop (d : Ready (A.ren Nat.succ)) : Ready A := by
  have h := readySub d (single A)
  rwa [← inst, inst_ren_succ] at h

/-- At the call itself, invert both uses of variables. This uses no
    global uniqueness of assigned types. -/
theorem atCall (g : D P Γ (app (app (ident Y) (var i)) a) T) (l : Lookup Γ i X) :
    Conv X Y ∧ Ready X ∧ Ready Y := by
  have r := DirectDemand.required
    (Subject.reduction g (show Red _ (app (var i) a) from .app .beta .refl)) l (Or.inl rfl)
  have e : Conv X Y := by
    cases view g with
    | app f _ _ =>
      cases view f with
      | app u x _ =>
        cases view u with
        | abs _ _ c =>
          cases view x with
          | varAt k d =>
            cases lookupEq k l
            exact d.trans (piParts c).1.symm
  obtain ⟨_,_,h⟩ := r
  obtain ⟨_,q,p⟩ := (e.symm.trans (.red h.red)).join
  obtain ⟨_,_,rfl,_⟩ := p.pi_inv
  exact ⟨e,⟨_,_,h⟩,readyOf (WeakHead.standard q)⟩

theorem Wrap.ready (w : Wrap i m Y) (g : D P Γ m T) (l : Lookup Γ i X) :
    Ready X ∧ Ready Y := by
  induction w generalizing Γ X T with
  | here => exact (atCall g l).2
  | left _ ih => cases view g with | app f _ _ => exact ih f l
  | right _ ih => cases view g with | app _ z _ => exact ih z l
  | dom _ ih => cases view g with | prod x _ _ _ => exact ih x l
  | cod _ ih =>
    cases view g with
    | prod _ b _ _ => have k := ih b (.succ l); exact ⟨drop k.1,k.2⟩
  | ann _ ih =>
    cases view g with
    | abs _ p _ => obtain ⟨_,x⟩ := domain p; exact ih x l
  | body _ ih =>
    cases view g with
    | abs b _ _ => have k := ih b (.succ l); exact ⟨drop k.1,k.2⟩

/-- The two projections coincide up to weakening in the equal case.
    For the wider case the record must follow X itself. -/
inductive Want (eq : Bool) (X b : Tm S) : Tm S → Prop
  | direct : Uses 0 b → Want eq X b X
  | wrap {Y : Tm S} : Wrap 0 b Y → Want eq X b (if eq then Y else X)

theorem Want.ready {eq} (w : Want eq X b Z) (g : D P (X :: Γ) b T) : Ready Z := by
  cases w with
  | direct u => exact drop (DirectDemand.required g .zero u)
  | wrap u =>
    have d := u.ready g .zero
    cases eq
    · exact drop d.1
    · exact d.2

theorem Want.ren {eq ρ} (w : Want eq X b Z) (r : Back ρ) :
    ∃ τ, Back τ ∧ Want eq (X.ren ρ) (b.ren (under ρ)) (Z.ren τ) := by
  cases w with
  | direct u =>
    suffices ∀ {m : Tm S} {i} (ρ : Nat → Nat), Uses i m → Uses (ρ i) (m.ren ρ)
      from ⟨_,r,.direct (this (under ρ) u)⟩
    intro m i f h
    induction m generalizing f i with
    | var | sort => cases h
    | app _ _ j k =>
      rcases h with rfl|h|h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (j _ h))
      · exact Or.inr (Or.inr (k _ h))
    | pi _ _ j k | lam _ _ j k =>
      rcases h with h|h
      · exact Or.inl (j _ h)
      · exact Or.inr (k (under f) h)
  | wrap u =>
    obtain ⟨_,v,t⟩ := u.ren r.up
    cases eq
    · exact ⟨_,r,.wrap t⟩
    · exact ⟨_,v,.wrap t⟩

/-- Variables older than a protected binder cannot contain its index. -/
private def Avoid (i : Nat) (m : Tm S) :=
  ∃ t ρ, (∀ j, ρ j ≠ i) ∧ m = Tm.ren (S := S) ρ t

private theorem old {ρ : Nat → Nat} (p : ∀ j, ρ j ≠ i) :
    ∀ j, under ρ j ≠ i+1 := by
  rintro (_ | j) h
  · cases h
  · exact p _ (Nat.succ.inj h)

private theorem avoidVar (d : Avoid i m) : m ≠ var i := by
  obtain ⟨t,ρ,r,rfl⟩ := d
  intro e
  cases t with
  | var j => exact r _ (Tm.var.inj e)
  | _ => cases e

private theorem avoidApp (d : Avoid i m) (e : m = app b a) : Avoid i b ∧ Avoid i a := by
  obtain ⟨t,ρ,r,rfl⟩ := d
  cases t with
  | app => cases e; exact ⟨⟨_,_,r,rfl⟩,⟨_,_,r,rfl⟩⟩
  | _ => cases e

private theorem avoids (d : Avoid i m) (h : Wrap i m Y) : False := by
  induction h with
  | here => exact avoidVar (avoidApp (avoidApp d rfl).1 rfl).2 rfl
  | left _ ih => exact ih (avoidApp d rfl).1
  | right _ ih => exact ih (avoidApp d rfl).2
  | dom _ ih | ann _ ih =>
    obtain ⟨t,ρ,r,e⟩ := d
    cases t <;> cases e
    exact ih ⟨_,_,r,rfl⟩
  | cod _ ih | body _ ih =>
    obtain ⟨t,ρ,r,e⟩ := d
    cases t <;> cases e
    exact ih ⟨_,_,old r,rfl⟩

private def Fixes (i : Nat) (σ : Nat → Tm S) :=
  ∀ j, (j = i ∧ σ j = var i) ∨ Avoid i (σ j)

private theorem atZero (σ : Nat → Tm S) : Fixes 0 (lift σ) := by
  rintro (_ | j)
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨σ j,Nat.succ,fun _ => Nat.succ_ne_zero _,rfl⟩

private theorem up (d : Fixes i σ) : Fixes (i+1) (lift σ) := by
  rintro (_ | j)
  · exact .inr ⟨var 0,fun _ => 0,(fun _ h => by cases h),rfl⟩
  rcases d j with ⟨rfl,e⟩ | ⟨t,ρ,r,e⟩
  · exact .inl ⟨rfl,by rw [lift,e]; rfl⟩
  · right
    refine ⟨t,fun j => ρ j + 1,fun k h => r k (Nat.succ.inj h),?_⟩
    rw [lift,e,ren_ren]

private theorem comesFromVar (d : Fixes i σ) (h : m.sub σ = var i) : m = var i := by
  cases m with
  | var j =>
    rcases d j with ⟨rfl,_⟩ | g
    · rfl
    · exact (avoidVar g h).elim
  | _ => cases h

private theorem comesFromId (h : m.sub σ = ident Y) :
    (∃ X, m = ident X ∧ X.sub σ = Y) ∨ ∃ i, σ i = ident Y ∧ m = var i := by
  cases m with
  | var j => exact .inr ⟨j,h,rfl⟩
  | lam A b =>
    obtain ⟨e,k⟩ := Tm.lam.inj h
    cases comesFromVar (atZero σ) k
    exact .inl ⟨_,rfl,e⟩
  | _ => cases h

/-- Any new identity comes literally from an image, up to weakening. -/
def FromImage (σ : Nat → Tm S) (Y : Tm S) :=
  ∃ j A ρ, σ j = ident A ∧ Back ρ ∧ Y = A.ren ρ

theorem lowerImage (d : FromImage (lift σ) Y) : FromImage σ Y := by
  obtain ⟨_|j,A,ρ,p,r,e⟩ := d
  · cases p
  change (σ j).ren Nat.succ = ident A at p
  cases g : σ j with
  | lam K b =>
    rw [g] at p
    obtain ⟨rfl,m⟩ := Tm.lam.inj p
    rw [ren_as_sub] at m
    have w : (fun n => var (S := S) (under Nat.succ n)) = lift (fun i => var (i+1)) := by
      funext n; cases n <;> rfl
    rw [w] at m
    cases comesFromVar (atZero _) m
    have back : Back Nat.succ := ⟨Nat.pred,fun _ => rfl⟩
    exact ⟨j,K,_,g,back.comp r,e.trans (ren_ren _ _ _)⟩
  | _ => rw [g] at p; cases p

private theorem pullHead (d : Fixes i σ) (e : m.sub σ = app (ident Y) (var i)) :
    (∃ X, m = app (ident X) (var i) ∧ X.sub σ = Y) ∨
    (FromImage σ Y ∧ ∀ a, ¬ Quiet σ (app m a)) := by
  cases m with
  | var j =>
    rcases d j with ⟨_,g⟩|k
    · rw [sub,g] at e; cases e
    · exact (avoidVar (avoidApp k e).2 rfl).elim
  | app f a =>
    obtain ⟨h,p⟩ := Tm.app.inj e
    cases comesFromVar d p
    rcases comesFromId h with ⟨_,rfl,v⟩|⟨j,v,rfl⟩
    · exact .inl ⟨_,rfl,v⟩
    · exact .inr ⟨⟨j,_,id,v,⟨id,fun _ => rfl⟩,(Spines.renId _).symm⟩,
        fun _ q => q j _ v ⟨_,.refl,.here⟩⟩
  | _ => cases e

inductive Extension : (Nat → Tm S) → (Nat → Tm S) → Prop
  | same {σ : Nat → Tm S} : Extension σ σ
  | up {σ τ : Nat → Tm S} : Extension (lift σ) τ → Extension σ τ

private theorem pull (d : Fixes i σ) (h : Wrap i (m.sub σ) Y) :
    (∃ X τ, Extension σ τ ∧ Wrap i m X ∧ X.sub τ = Y ∧
      (Quiet σ m → Quiet τ X)) ∨ (FromImage σ Y ∧ ¬ Quiet σ m) := by
  induction m generalizing i σ with
  | var j =>
    rcases d j with ⟨_,p⟩ | q
    · rw [sub,p] at h; cases h
    · exact (avoids q h).elim
  | sort => cases h
  | app f a u v =>
    change Wrap i (app (f.sub σ) (a.sub σ)) Y at h
    generalize ef : f.sub σ = F at h
    cases h with
    | here =>
      rcases pullHead d ef with ⟨_,e,p⟩|q
      · subst f; exact .inl ⟨_,_,.same,.here,p,fun g => g.app.1.app.1.lam.1⟩
      · exact .inr ⟨q.1,q.2 a⟩
    | left h =>
      subst F
      rcases u d h with ⟨_,_,u₁,w,p,r⟩|q
      · exact .inl ⟨_,_,u₁,.left w,p,fun g => r g.app.1⟩
      · exact .inr ⟨q.1,fun g => q.2 g.app.1⟩
    | right h =>
      rcases v d h with ⟨_,_,u₁,w,p,r⟩|q
      · exact .inl ⟨_,_,u₁,.right w,p,fun g => r g.app.2⟩
      · exact .inr ⟨q.1,fun g => q.2 g.app.2⟩
  | pi A b u v =>
    cases h with
    | dom h =>
      rcases u d h with ⟨_,_,u₁,w,p,r⟩|q
      · exact .inl ⟨_,_,u₁,.dom w,p,fun g => r g.pi.1⟩
      · exact .inr ⟨q.1,fun g => q.2 g.pi.1⟩
    | cod h =>
      rcases v (up d) h with ⟨_,_,u₁,w,p,r⟩|q
      · exact .inl ⟨_,_,.up u₁,.cod w,p,fun g => r g.pi.2⟩
      · exact .inr ⟨lowerImage q.1,fun g => q.2 g.pi.2⟩
  | lam A b u v =>
    cases h with
    | ann h =>
      rcases u d h with ⟨_,_,u₁,w,p,r⟩|q
      · exact .inl ⟨_,_,u₁,.ann w,p,fun g => r g.lam.1⟩
      · exact .inr ⟨q.1,fun g => q.2 g.lam.1⟩
    | body h =>
      rcases v (up d) h with ⟨_,_,u₁,w,p,r⟩|q
      · exact .inl ⟨_,_,.up u₁,.body w,p,fun g => r g.lam.2⟩
      · exact .inr ⟨lowerImage q.1,fun g => q.2 g.lam.2⟩

theorem origin (h : Wrap 0 (b.sub (lift σ)) Y) :
    (∃ X τ, Extension σ τ ∧ Wrap 0 b X ∧ X.sub τ = Y ∧
      (Quiet (lift σ) b → Quiet τ X)) ∨ (FromImage σ Y ∧ ¬ Quiet (lift σ) b) :=
  (pull (atZero σ) h).imp (fun ⟨x,τ,e,p,q⟩ => ⟨x,τ,.up e,p,q⟩) (fun g => ⟨lowerImage g.1,g.2⟩)

def Typed (P : Spec S) (m : Tm S) := ∃ Γ T, D P Γ m T

theorem Wrap.typed (w : Wrap i m Y) (d : D P Γ m T) : Typed P Y := by
  induction w generalizing Γ T with
  | here =>
    cases view d with
    | app f _ _ =>
      cases view f with
      | app u _ _ =>
        cases view u with
        | abs _ t _ => obtain ⟨_,p⟩ := domain t; exact ⟨_,_,p⟩
  | left _ ih => cases view d with | app f _ _ => exact ih f
  | right _ ih => cases view d with | app _ a _ => exact ih a
  | dom _ ih => cases view d with | prod a _ _ _ => exact ih a
  | cod _ ih => cases view d with | prod _ b _ _ => exact ih b
  | ann _ ih => cases view d with | abs _ p _ => obtain ⟨_,g⟩ := domain p; exact ih g
  | body _ ih => cases view d with | abs g _ _ => exact ih g

theorem Want.typed {eq} (w : Want eq A b Z) (d : D P Γ (lam A b) T) : Typed P Z := by
  cases view d with
  | abs u p _ =>
    obtain ⟨_,g⟩ := domain p
    cases w with
    | direct => exact ⟨_,_,g⟩
    | wrap t => cases eq; exact ⟨_,_,g⟩; exact t.typed u

end FrontierResearch.WrappedCalls.Occurrence
