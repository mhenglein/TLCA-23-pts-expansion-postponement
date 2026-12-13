import FrontierResearch.WrappedCalls.Chain

namespace FrontierResearch.BlockedCalls
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
universe u
variable {S : Type u} {m n b a f A B D₀ E T X Y L : Tm S}
  {P : Spec S} {Γ : List (Tm S)} {σ : Nat → Tm S} {i j : Nat}

/-- A variable first argument matters. It provides a renaming of the
    codomain. A general argument could itself supply the first product. -/
def Double (A : Tm S) := ∃ D E, Head A (pi D E) ∧ Ready E

private theorem prodOfConv (c : Conv A (pi X Y)) : Ready A := by
  obtain ⟨_,p,q⟩ := c.join
  obtain ⟨_,_,rfl,_⟩ := q.pi_inv
  exact readyOf (WeakHead.standard p)

private theorem pullRen {ρ : Nat → Nat} (d : Red (m.ren ρ) n) :
    ∃ t, Red m t ∧ n = t.ren ρ := by
  apply Red.preserve d (Q := fun x => ∃ t, Red m t ∧ x = t.ren ρ) _ ⟨_,.refl,rfl⟩
  rintro _ _ ⟨_,r,rfl⟩ p
  obtain ⟨_,k,e⟩ := Subject.pull _ _ p
  exact ⟨_,r.trans k.red,e⟩

private theorem readyRen {ρ : Nat → Nat} (r : Ready (m.ren ρ)) : Ready m := by
  obtain ⟨_,_,h⟩ := r
  obtain ⟨t,d,e⟩ := pullRen h.red
  cases t <;> cases e
  exact readyOf (WeakHead.standard d)

private theorem dropDouble (g : Double (A.ren Nat.succ)) : Double A := by
  obtain ⟨_,_,h,r⟩ := g
  obtain ⟨_,_,k⟩ := readyRen (show Ready (A.ren Nat.succ) from ⟨_,_,h⟩)
  cases same h (k.ren Nat.succ) rfl rfl
  exact ⟨_,_,k,readyRen r⟩

theorem twiceVar (t : D P Γ (app (app (var i) (var j)) a) T)
    (l : Lookup Γ i L) : Double L := by
  cases view t with
  | app d _ _ =>
    cases view d with
    | @app _ _ F G _ k _ c =>
      cases view k with
      | varAt p e =>
        cases lookupEq p l
        obtain ⟨_,_,h⟩ := prodOfConv e
        have y := (piParts ((Conv.red h.red).symm.trans e)).2
        have z := convSub y (single (var j))
        have w := prodOfConv (z.trans c)
        let ρ : Nat → Nat := fun n => Nat.casesOn n j id
        have eq : single (S := S) (var j) = fun n => var (ρ n) := by
          funext n; cases n <;> rfl
        rw [eq, ← ren_as_sub] at w
        exact ⟨_,_,h,readyRen w⟩

/-- Inspect syntax and just the products that can be stored by the
    record below. The codomain inspection needs its own finite trigger. -/
inductive Hit : Nat → Tm S → Prop
  | here {i j : Nat} {a : Tm S} : Hit i (app (app (var i) (var j)) a)
  | left {i : Nat} {f a : Tm S} : Hit i f → Hit i (app f a)
  | right {i : Nat} {f a : Tm S} : Hit i a → Hit i (app f a)
  | ann {i : Nat} {L b : Tm S} : Hit i L → Hit i (lam L b)
  | body {i : Nat} {L b : Tm S} : Hit (i+1) b → Hit i (lam L b)
  | dom {i : Nat} {L b : Tm S} : Hit i L → Hit i (pi L b)
  | cod {i : Nat} {L b : Tm S} : Hit (i+1) b → Hit i (pi L b)
  | direct {i : Nat} {L b A B : Tm S} : Uses 0 b → Head L (pi A B) →
      Hit i (pi A B) → Hit i (lam L b)
  | wrap {i j : Nat} {Y a A B : Tm S} : Head Y (pi A B) → Hit i (pi A B) →
      Hit i (app (app (ident Y) (var j)) a)
  | follow {i : Nat} {L b D E A B : Tm S} : Hit 0 b → Head L (pi D E) → Head E (pi A B) →
      Hit (i+1) (pi A B) → Hit i (lam L b)

theorem Hit.may (h : Hit i m) : May i m := by
  induction h with
  | here => exact ⟨_,.refl,.here⟩
  | left _ ih => obtain ⟨_,r,t⟩ := ih; exact ⟨_,.app r .refl,.left t⟩
  | right _ ih => obtain ⟨_,r,t⟩ := ih; exact ⟨_,.app .refl r,.right t⟩
  | ann _ ih => obtain ⟨_,r,t⟩ := ih; exact ⟨_,.lam r .refl,.ann t⟩
  | body _ ih => obtain ⟨_,r,t⟩ := ih; exact ⟨_,.lam .refl r,.body t⟩
  | dom _ ih => obtain ⟨_,r,t⟩ := ih; exact ⟨_,.pi r .refl,.dom t⟩
  | cod _ ih => obtain ⟨_,r,t⟩ := ih; exact ⟨_,.pi .refl r,.cod t⟩
  | direct _ h _ ih =>
    obtain ⟨_,r,t⟩ := ih
    exact ⟨_,.lam (h.red.trans r) .refl,.ann t⟩
  | wrap h _ ih =>
    obtain ⟨_,r,t⟩ := ih
    exact ⟨_,.app (.app (.lam (h.red.trans r) .refl) .refl) .refl,.left (.left (.ann t))⟩
  | follow _ k h _ _ ih =>
    obtain ⟨_,r,t⟩ := ih
    exact ⟨_,.lam (k.red.trans (.pi .refl (h.red.trans r))) .refl,.ann (.cod t)⟩

theorem Hit.required (h : Hit i m) (d : D P Γ m T) (l : Lookup Γ i L) : Double L := by
  induction h generalizing Γ T L with
  | here => exact twiceVar d l
  | left _ ih => cases view d with | app f _ _ => exact ih f l
  | right _ ih => cases view d with | app _ a _ => exact ih a l
  | ann _ ih =>
    cases view d with
    | abs _ p _ => obtain ⟨_,a⟩ := domain p; exact ih a l
  | body _ ih => cases view d with | abs b _ _ => exact dropDouble (ih b (.succ l))
  | dom _ ih => cases view d with | prod g _ _ _ => exact ih g l
  | cod _ ih => cases view d with | prod _ g _ _ => exact dropDouble (ih g (.succ l))
  | direct _ h _ ih =>
    cases view d with
    | abs _ p _ =>
      obtain ⟨_,a⟩ := domain p
      exact ih (Subject.reduction a h.red) l
  | wrap h _ ih =>
    cases view d with
    | app f _ _ =>
      cases view f with
      | app g _ _ =>
        cases view g with
        | abs _ p _ =>
          obtain ⟨_,a⟩ := domain p
          exact ih (Subject.reduction a h.red) l
  | follow _ k h _ _ ih =>
    cases view d with
    | abs _ p _ =>
      obtain ⟨_,a⟩ := domain p
      obtain ⟨_,c⟩ := codomain (Subject.reduction a k.red)
      exact dropDouble (ih (Subject.reduction c h.red) (.succ l))

theorem atBinder (h : Hit 0 b) (d : D P (L :: Γ) b T) : Double L :=
  dropDouble (h.required d .zero)


/-- A substitution fixing a younger variable, whose other images do
    not contain that variable. -/
def Protect (i : Nat) (σ : Nat → Tm S) :=
  ∀ j, (j = i ∧ σ j = var i) ∨ ∃ t ρ, (∀ k, ρ k ≠ i) ∧ σ j = Tm.ren (S := S) ρ t

theorem fresh (σ : Nat → Tm S) : Protect 0 (lift σ) := by
  rintro (_|j)
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨σ j,Nat.succ,fun _ => Nat.succ_ne_zero _,rfl⟩

theorem Protect.up (p : Protect i σ) : Protect (i+1) (lift σ) := by
  rintro (_|j)
  · exact .inr ⟨var 0,fun _ => 0,(by intros _ e; cases e),rfl⟩
  rcases p j with ⟨rfl,e⟩|⟨t,ρ,h,e⟩
  · exact .inl ⟨rfl,by rw [lift,e]; rfl⟩
  exact .inr ⟨t,fun k => ρ k + 1,fun k e => h k (Nat.succ.inj e),by rw [lift,e,ren_ren]⟩

private theorem twiceUses (t : Twice i m) : Uses i m := by
  induction t with
  | here => exact .inr (.inl (.inl rfl))
  | left _ ih => exact .inr (.inl ih)
  | right _ ih => exact .inr (.inr ih)
  | ann _ ih | dom _ ih => exact .inl ih
  | body _ ih | cod _ ih => exact .inr ih

theorem Protect.free (p : Protect i σ) (j : Nat) : ¬ May i (σ j) := by
  rintro ⟨t,r,u⟩
  rcases p j with ⟨_,e⟩|⟨x,ρ,h,e⟩
  · rw [e] at r
    have g : t = var i := by
      apply Red.preserve r (Q := fun t => t = var i) _ rfl
      rintro _ _ rfl k; cases k; rfl
    subst t; cases u
  rw [e] at r
  obtain ⟨_,_,rfl⟩ := pullRen r
  obtain ⟨k,q,_⟩ := fromRen (twiceUses u)
  exact h k q

theorem Protect.fixed (p : Protect i σ) (e : m.sub σ = var i) : m = var i := by
  cases m with
  | var j =>
    rcases p j with ⟨rfl,_⟩|⟨x,ρ,h,u⟩
    · rfl
    change σ j = var i at e
    rw [u] at e
    cases x with
    | var k => exact (h k (Tm.var.inj e)).elim
    | _ => cases e
  | _ => cases e

private theorem peel (p : Protect i σ) (r : May i (app f a)) (e : m.sub σ = app f a) :
    ∃ g b, m = app g b ∧ g.sub σ = f ∧ b.sub σ = a := by
  cases m with
  | var j => rw [← e] at r; exact (p.free j r).elim
  | app g b => exact ⟨_,_,rfl,Tm.app.inj e⟩
  | _ => cases e

private theorem origVar (e : m.sub σ = var j) : ∃ k, m = var k := by
  cases m with
  | var => exact ⟨_,rfl⟩
  | _ => cases e

private theorem protectId (p : Protect i σ) (r : May i (ident Y)) (e : m.sub σ = ident Y) :
    ∃ X, m = ident X ∧ X.sub σ = Y := by
  cases m with
  | var j => rw [← e] at r; exact (p.free j r).elim
  | lam A b =>
    obtain ⟨u,v⟩ := Tm.lam.inj e
    cases (fresh σ).fixed v
    exact ⟨_,rfl,u⟩
  | _ => cases e

private theorem dropReady (r : Ready (L.ren Nat.succ)) : Ready L := readyRen r

/-- A trace to a protected binder cannot come from an older image.
    At a codomain we first pull back the trigger, then use ordinary
    typing before the substitution to obtain BOTH head paths. -/
theorem Hit.reflect (h : Hit i n) (p : Protect i σ) (d : D P Γ m T)
    (e : m.sub σ = n) : Hit i m := by
  induction h generalizing σ Γ m T with
  | @here i j a =>
    obtain ⟨g,x,rfl,v,_⟩ := peel p ⟨_,.refl,.here⟩ e
    cases g with
    | var k =>
      rcases p k with ⟨_,w⟩|⟨t,ρ,h,w⟩
      · change σ k = _ at v; rw [w] at v; cases v
      change σ k = _ at v
      rw [w] at v
      cases t with
      | app f _ =>
        have z := (Tm.app.inj v).1
        cases f with
        | var l => exact (h l (Tm.var.inj z)).elim
        | _ => cases z
      | _ => cases v
    | app =>
      obtain ⟨w,r⟩ := Tm.app.inj v
      cases p.fixed w
      obtain ⟨_,rfl⟩ := origVar r
      exact .here
    | _ => cases v
  | @wrap i j Y a A B q v ih =>
    obtain ⟨t,r,u⟩ := v.may
    have c : May i (ident Y) := ⟨_,.lam (q.red.trans r) .refl,.ann u⟩
    obtain ⟨_,_,rfl,w,_⟩ := peel p ⟨_,.app (.app (.lam (q.red.trans r) .refl) .refl)
      .refl,.left (.left (.ann u))⟩ e
    obtain ⟨_,_,rfl,y,z⟩ := peel p ⟨_,.app (.lam (q.red.trans r) .refl) .refl,
      .left (.ann u)⟩ w
    obtain ⟨_,rfl,rfl⟩ := protectId p c y
    obtain ⟨k,rfl⟩ := origVar z
    cases view d with
    | app f _ _ =>
      cases view f with
      | app g b _ =>
        cases view b with
        | varAt l _ =>
          obtain ⟨_,_,s⟩ := (atCall d l).2.2
          cases view g with
          | abs _ a _ =>
            obtain ⟨_,a⟩ := domain a
            exact .wrap s (ih p (Subject.reduction a s.red) (same (mapHead s σ) q rfl rfl))
  | left k ih =>
    obtain ⟨_,_,rfl,z,_⟩ := peel p (Hit.left k).may e
    cases view d with | app f _ _ => exact .left (ih p f z)
  | right k ih =>
    obtain ⟨_,_,rfl,_,z⟩ := peel p (Hit.right k).may e
    cases view d with | app _ a _ => exact .right (ih p a z)
  | ann k ih =>
    cases m with
    | var l => change σ l = _ at e; exact (p.free l (e.symm ▸ (Hit.ann k).may)).elim
    | lam A b =>
      obtain ⟨u,v⟩ := Tm.lam.inj e
      cases view d with
      | abs g z _ =>
        obtain ⟨_,a⟩ := domain z
        exact .ann (ih p a u)
    | _ => cases e
  | body k ih =>
    cases m with
    | var l => change σ l = _ at e; exact (p.free l (e.symm ▸ (Hit.body k).may)).elim
    | lam A b =>
      obtain ⟨u,v⟩ := Tm.lam.inj e
      cases view d with
      | abs g z _ =>
        exact .body (ih p.up g v)
    | _ => cases e
  | dom k ih =>
    cases m with
    | var l => change σ l = _ at e; exact (p.free l (e.symm ▸ (Hit.dom k).may)).elim
    | pi A b =>
      obtain ⟨u,v⟩ := Tm.pi.inj e
      cases view d with
      | prod a g _ _ =>
        exact .dom (ih p a u)
    | _ => cases e
  | cod k ih =>
    cases m with
    | var l => change σ l = _ at e; exact (p.free l (e.symm ▸ (Hit.cod k).may)).elim
    | pi A b =>
      obtain ⟨u,v⟩ := Tm.pi.inj e
      cases view d with
      | prod a g _ _ =>
        exact .cod (ih p.up g v)
    | _ => cases e
  | direct w q k ih =>
    cases m with
    | var l => change σ l = _ at e; exact (p.free l (e.symm ▸ (Hit.direct w q k).may)).elim
    | lam A b =>
      obtain ⟨u,v⟩ := Tm.lam.inj e
      cases view d with
      | abs g z _ =>
        obtain ⟨_,a⟩ := domain z
        subst_vars
        have t := lifted w
        obtain ⟨_,_,s⟩ := dropReady (DirectDemand.required g .zero t)
        exact .direct t s (ih p (Subject.reduction a s.red) (same (mapHead s σ) q rfl rfl))
    | _ => cases e
  | follow w q r k fw ih =>
    cases m with
    | var l => change σ l = _ at e; exact (p.free l (e.symm ▸ (Hit.follow w q r k).may)).elim
    | lam A b =>
      obtain ⟨u,v⟩ := Tm.lam.inj e
      cases view d with
      | abs g z _ =>
        obtain ⟨_,a⟩ := domain z
        have t := fw (fresh σ) g v
        obtain ⟨_,_,s,_,_,h⟩ := atBinder t g
        obtain ⟨_,y⟩ := codomain (Subject.reduction a s.red)
        subst_vars
        obtain ⟨_,eq⟩ := Tm.pi.inj (same (mapHead s σ) q rfl rfl)
        rw [← eq] at r
        exact .follow t s h (ih p.up (Subject.reduction y h.red)
          (same (mapHead h (lift σ)) r rfl rfl))
    | _ => cases e

end FrontierResearch.BlockedCalls
