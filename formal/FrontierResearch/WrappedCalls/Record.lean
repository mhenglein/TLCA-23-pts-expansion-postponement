import FrontierResearch.WrappedCalls.Projection

namespace FrontierResearch.WrappedCalls.Record
open Tm Projection Demand Supply HeadFrame TwinStream Occurrence Regular Uniqueness
universe u
variable {S : Type u} {m n f b a A B X Y Z T : Tm S} {σ : Nat → Tm S} {eq : Bool}
  {P : Spec S} {Γ : List (Tm S)}

/-- Keep every direct demand. Also follow X (arbitrary wrapper) or
    Y (the identity itself). The record stops at an uncleared path. -/
inductive Safe (eq : Bool) : Tm S → Prop
  | var {i : Nat} : Safe eq (var i)
  | sort {s : S} : Safe eq (sort s)
  | app {f a : Tm S} : Safe eq f → Safe eq a → Safe eq (app f a)
  | pi {A B : Tm S} : Safe eq A → Safe eq B → Safe eq (pi A B)
  | lam {A b : Tm S} : Safe eq A → Safe eq b →
      (∀ z, Want eq A b z → Ready z) →
      (∀ z, Want eq A b z → ∀ x y, Head z (pi x y) → Clear eq z → Safe eq (pi x y)) →
      Safe eq (lam A b)

private theorem pullWant (w : Want eq (A.sub σ) (b.sub (lift σ)) Z) :
    (∃ z τ, Extension σ τ ∧ Want eq A b z ∧ z.sub τ = Z ∧
       (Quiet σ (lam A b) → Quiet τ z)) ∨
    ∃ Y, Wrap 0 (b.sub (lift σ)) Y ∧ FromImage σ Y ∧ Z = (if eq then Y else A.sub σ) ∧
      ¬ Quiet σ (lam A b) := by
  cases w with
  | direct d => exact .inl ⟨_,σ,.same,.direct (lifted d),rfl,fun t => t.lam.1⟩
  | wrap h =>
    rcases origin h with ⟨_,τ,r,g,p,c⟩|j
    · cases eq
      · exact .inl ⟨_,σ,.same,.wrap g,rfl,fun t => t.lam.1⟩
      · exact .inl ⟨_,τ,r,.wrap g,p,fun t => c t.lam.2⟩
    · exact .inr ⟨_,h,j.1,rfl,fun t => j.2 t.lam.2⟩

/-- In addition to its ordinary record, a supplied identity may need
    the record of its first product. The condition includes weakenings. -/
def Extra (eq : Bool) (a : Tm S) :=
  ∀ Y, a = ident Y → Ready Y → eq = true ∧
    ∀ x y, Head Y (pi x y) → Clear eq Y → Safe eq (pi x y)

def Images (eq : Bool) (σ : Nat → Tm S) :=
  ∀ i ρ, Back ρ → Safe eq ((σ i).ren ρ) ∧ Extra eq ((σ i).ren ρ)

private theorem varImage (eq : Bool) (i : Nat) :
    Safe eq (S := S) (var i) ∧ Extra eq (S := S) (var i) :=
  ⟨.var,fun _ e => by cases e⟩

private theorem up (d : Images eq σ) : Images eq (lift σ) := by
  rintro (_ | i) ρ r
  · exact varImage _ _
  · rw [lift,ren_ren]
    exact d _ _ (Back.comp (show Back Nat.succ from ⟨Nat.pred,fun _ => rfl⟩) r)

/-- Renamings need no typing. For a genuine identity image it suffices
    to have ordinary typing of the target. -/
def Check (σ : Nat → Tm S) (m : Tm S) :=
  (∀ i Y, σ i ≠ ident Y) ∨ ∃ P Γ T, D P Γ m T

private theorem noUp (h : ∀ i Y, σ i ≠ ident Y) : ∀ i Y, lift σ i ≠ ident Y := by
  intro i y e
  obtain ⟨j,A,_,p,_⟩ := lowerImage (σ := σ) (Y := y) ⟨i,y,id,e,⟨id,fun _ => rfl⟩,
    (Spines.renId _).symm⟩
  exact h j A p

private theorem appCheck (d : Check σ (app f a)) : Check σ f ∧ Check σ a := by
  rcases d with h|⟨P,Γ,T,g⟩
  · exact ⟨.inl h,.inl h⟩
  cases view g with
  | app u v _ => exact ⟨.inr ⟨P,_,_,u⟩,.inr ⟨P,_,_,v⟩⟩

private theorem piCheck (d : Check σ (pi A B)) : Check σ A ∧ Check (lift σ) B := by
  rcases d with h|⟨P,Γ,T,g⟩
  · exact ⟨.inl h,.inl (noUp h)⟩
  cases view g with
  | prod u v _ _ => exact ⟨.inr ⟨P,_,_,u⟩,.inr ⟨P,_,_,v⟩⟩

private theorem lamCheck (d : Check σ (lam A b)) : Check σ A ∧ Check (lift σ) b := by
  rcases d with h|⟨P,Γ,T,g⟩
  · exact ⟨.inl h,.inl (noUp h)⟩
  cases view g with
  | abs u v _ => obtain ⟨_,x⟩ := domain v; exact ⟨.inr ⟨P,_,_,x⟩,.inr ⟨P,_,_,u⟩⟩

private theorem newUse (d : Check σ (lam A b)) (g : Images eq σ)
    (w : Wrap 0 b Y) (j : FromImage σ Y) : Ready Y ∧ eq = true ∧
      ∀ x y, Head Y (pi x y) → Clear eq Y → Safe eq (pi x y) := by
  obtain ⟨i,L,ρ,p,r,rfl⟩ := j
  rcases d with h|⟨P,Γ,T,k⟩
  · exact (h i L p).elim
  cases view k with
  | abs u _ _ =>
    have q := (w.ready u .zero).2
    exact ⟨q,(g i ρ r).2 _ (by rw [p]; rfl) q⟩

private theorem extendImages {τ} (e : Extension σ τ) (g : Images eq σ) : Images eq τ := by
  induction e with
  | same => exact g
  | up _ ih => exact ih (up g)

private theorem extendNo {τ} (e : Extension σ τ)
    (g : ∀ i Y, σ i ≠ ident Y) : ∀ i Y, τ i ≠ ident Y := by
  induction e with
  | same => exact g
  | up _ ih => exact ih (noUp g)

private theorem checkAt {τ} (d : Check σ (lam A b)) (e : Extension σ τ)
    (w : Want eq A b (Z.sub τ)) (k : Head Z (pi X Y)) : Check τ ((pi X Y).sub τ) := by
  rcases d with g|⟨P,_,_,t⟩
  · exact .inl (extendNo e g)
  obtain ⟨_,_,q⟩ := w.typed t
  exact .inr ⟨P,_,_,Subject.reduction q (mapHead k τ).red⟩

def Stored (eq : Bool) (σ : Nat → Tm S) := ∀ i ρ, Back ρ → Safe eq ((σ i).ren ρ)

private theorem upStored (h : Stored eq σ) : Stored eq (lift σ) := by
  rintro (_|i) ρ r
  · exact .var
  · rw [lift,ren_ren]
    exact h _ _ (Back.comp (show Back Nat.succ from ⟨Nat.pred,fun _ => rfl⟩) r)

private theorem extStored {τ} (e : Extension σ τ) (h : Stored eq σ) : Stored eq τ := by
  induction e with
  | same => exact h
  | up _ ih => exact ih (upStored h)

theorem Safe.transfer (h : Safe eq m) (t : Stored eq σ)
    (g : Images eq σ ∨ Quiet σ m) (d : Check σ (m.sub σ)) :
    Safe eq (m.sub σ) := by
  induction h generalizing σ with
  | @var i =>
    have v := t i id ⟨id,fun _ => rfl⟩
    rwa [Spines.renId] at v
  | sort => exact .sort
  | app _ _ u v =>
    obtain ⟨j,k⟩ := appCheck d
    exact .app (u t (g.imp_right (fun q => q.app.1)) j) (v t (g.imp_right (fun q => q.app.2)) k)
  | pi _ _ u v =>
    obtain ⟨j,k⟩ := piCheck d
    exact .pi (u t (g.imp_right (fun q => q.pi.1)) j) (v (upStored t) (g.imp up (fun q => q.pi.2)) k)
  | @lam A b _ _ r _ u v ih =>
    obtain ⟨j,k⟩ := lamCheck d
    refine .lam (u t (g.imp_right (fun q => q.lam.1)) j) (v (upStored t) (g.imp up (fun q => q.lam.2)) k) ?_ ?_
    · intro z w
      rcases pullWant w with ⟨x,τ,_,p,rfl,_⟩|⟨y,e,l,rfl,no⟩
      · exact readySub (r x p) τ
      · obtain ⟨t,b,_⟩ := newUse d (g.resolve_right no) e l
        simp only [b,if_true]; exact t
    · intro z w x y h c
      rcases pullWant w with ⟨z,τ,e₁,p,rfl,rq⟩|⟨z,e,l,rfl,no⟩
      · obtain ⟨a,b,k⟩ := r z p
        rw [same h (mapHead k τ) rfl rfl]
        exact ih z p _ _ k (Projection.reflect c) (extStored e₁ t)
          (g.imp (extendImages e₁) (fun q => (rq q).red k.red)) (checkAt d e₁ w k)
      · obtain ⟨_,t,o⟩ := newUse d (g.resolve_right no) e l
        have b : (if eq then z else A.sub σ) = z := if_pos t
        rw [b] at h c
        exact o _ _ h c

theorem Safe.sub (h : Safe eq m) (g : Images eq σ) (d : Check σ (m.sub σ)) :
    Safe eq (m.sub σ) :=
  h.transfer (fun i ρ r => (g i ρ r).1) (.inl g) d

theorem Safe.ren (h : Safe eq m) (ρ : Nat → Nat) : Safe eq (m.ren ρ) := by
  rw [ren_as_sub]
  exact h.sub (fun _ _ _ => varImage _ _) (.inl (by intros i y e; cases e))

theorem Extra.ren {ρ} (e : Extra eq a) (v : Back ρ) : Extra eq (a.ren ρ) := by
  intro y p r
  cases a with
  | lam L b =>
    obtain ⟨rfl,q⟩ := Tm.lam.inj p
    have w : b = var 0 := by
      cases b with
      | var i => cases i <;> cases q; rfl
      | _ => cases q
    subst b
    obtain ⟨τ,z⟩ := v
    have back : (L.ren ρ).ren τ = L := by
      rw [ren_ren]
      simp only [z]
      exact Spines.renId _
    have t : Ready L := by
      rw [← back,ren_as_sub (L.ren ρ)]
      exact readySub r _
    obtain ⟨yes,k⟩ := e L rfl t
    refine ⟨yes,?_⟩
    intro x y h g
    obtain ⟨_,_,j⟩ := t
    rw [same h (j.ren ρ) rfl rfl]
    rw [ren_as_sub] at g
    exact (k _ _ j (Projection.reflect g)).ren ρ
  | _ => cases p

theorem Safe.inst (d : Safe eq b) (g : Safe eq a) (e : Extra eq a)
    (t : D P Γ (b.inst a) T) : Safe eq (b.inst a) := by
  refine d.sub ?_ (.inr ⟨_,_,_,t⟩)
  rintro (_|i) ρ h
  · exact ⟨g.ren ρ,e.ren h⟩
  · exact varImage _ _

theorem Safe.silent (d : Safe eq b) (g : Safe eq a) (n : ¬ May 0 b)
    (t : D P Γ (b.inst a) T) : Safe eq (b.inst a) := by
  refine d.transfer (σ := single a) ?_ (.inr ?_) (.inr ⟨_,_,_,t⟩)
  · rintro (_|i) ρ _
    · exact g.ren ρ
    · exact .var
  · rintro (_|i) Y p
    · exact n
    · cases p

def ProductRecord (eq : Bool) (P : Spec S) (m : Tm S) :=
  ∀ ⦃Γ T A B⦄, D P Γ m T → Safe eq m → Head m (pi A B) → Safe eq (pi A B)

private theorem feed (d : Feed m a n) (t : D P Γ m T) (g : Safe eq m)
    (k : ∀ Y, a = ident Y → Ready Y → Consume m a n → eq = true ∧ ProductRecord eq P Y) :
    Safe eq n := by
  induction d generalizing T with
  | left _ ih =>
    cases view t with
    | app f _ _ =>
      cases g with
      | app u v => exact .app (ih f u (fun Y p r c => k Y p r (.left c))) v
  | @root L b a =>
    cases g with
    | app u v =>
      cases u with
      | lam _ body _ _ =>
        by_cases y : May 0 b
        case neg => exact body.silent v y (Subject.reduction t .beta)
        apply body.inst v _ (Subject.reduction t .beta)
        intro Y p r
        obtain ⟨yes,q⟩ := k Y p r (.root y)
        subst a
        cases v with
        | lam z _ _ _ =>
          cases view t with
          | app _ w _ =>
            cases view w with
            | abs _ l _ =>
              obtain ⟨_,x⟩ := domain l
              exact ⟨yes,fun _ _ h _ => q x z h⟩

/-- No recursive use of preservation on the new, substituted proof.
    The only subsidiary head evaluations are at actual identity arguments. -/
private theorem path (d : Head m n) (t : D P Γ m T) (g : Safe eq m)
    (r : Ready n) (k : ∀ Y, Active Y m → eq = true ∧ ProductRecord eq P Y) :
    Safe eq n := by
  induction d with
  | nil => exact g
  | @cons m z₀ t₀ s h ih =>
    obtain ⟨a,f⟩ := argument s
    obtain ⟨_,_,z⟩ := r
    have e : ∀ Y, a = ident Y → Ready Y → Consume m a z₀ → eq = true ∧ ProductRecord eq P Y := by
      rintro Y rfl q l
      exact k Y ⟨q,_,_,.nil,l,_,_,h.trans z⟩
    apply ih (Subject.reduction t s.red) (feed f t g e) ⟨_,_,z⟩
    rintro y ⟨q,_,_,u,l,o⟩
    exact k y ⟨q,_,_,.cons s u,l,o⟩

private theorem part {i} (d : Safe eq m) (u : Wrap i m Y) : Safe eq Y := by
  induction u with
  | here =>
    cases d with
    | app f _ =>
      cases f with
      | app j _ => cases j with | lam g _ _ _ => exact g
  | left _ ih => cases d with | app a _ => exact ih a
  | right _ ih => cases d with | app _ b => exact ih b
  | dom _ ih => cases d with | pi x _ => exact ih x
  | cod _ ih => cases d with | pi _ y => exact ih y
  | ann _ ih => cases d with | lam x _ _ _ => exact ih x
  | body _ ih => cases d with | lam _ y _ _ => exact ih y

/-- Build the record of a product without recurring on supplies,
    if every report already comes with its own product record. -/
private theorem components (t : D P Γ m T)
    (g : ∀ Z, Report Z m → ProductRecord true P Z) : Safe true m := by
  induction m generalizing Γ T with
  | sort => exact .sort
  | var => exact .var
  | app f a u v =>
    cases view t with
    | app j k _ =>
      exact .app (u j (fun _ w => g _ (.inl w))) (v k (fun _ w => g _ (.inr w)))
  | pi A b u v =>
    cases view t with
    | prod j k _ _ =>
      exact .pi (u j (fun _ w => g _ (.inl w))) (v k (fun _ w => g _ (.inr w)))
  | lam A b u v =>
    cases view t with
    | abs j k _ =>
      obtain ⟨_,a⟩ := domain k
      have x := u a (fun _ w => g _ (.inr (.inl w)))
      have y := v j (fun _ w => g _ (.inr (.inr w)))
      refine .lam x y (fun _ w => w.ready j) ?_
      intro z w _ _ h _
      have r := g _ (.inl w)
      cases w with
      | direct => exact r a x h
      | wrap o =>
        obtain ⟨_,_,e⟩ := o.typed j
        exact r e (part y o) h

theorem fromProject (P : Spec S) (d : Acc Project m) : ProductRecord true P m := by
  induction d with
  | intro m _ ih =>
    intro Γ T A B t _ h
    exact components (Subject.reduction t h.red) (fun _ r => ih _ ⟨_,_,h,r⟩)

theorem head (d : Clear eq m) (P : Spec S) : ProductRecord eq P m := by
  cases eq
  · intro Γ T A B g w h
    exact path h g w ⟨_,_,.nil⟩ (fun Y r => (d Y r).elim)
  · change Acc Blocked m at d
    induction d with
    | intro m _ ih =>
      intro Γ T A B g w h
      apply path h g w ⟨_,_,.nil⟩
      intro Y r
      by_cases z : Acc Project Y
      · exact ⟨rfl,fromProject P z⟩
      · exact ⟨rfl,ih Y ⟨r,z⟩⟩

theorem ofTyping (eq : Bool) (g : D P Γ m T) : Safe eq m := by
  induction g with
  | ax => exact .sort
  | start => exact .var
  | wk _ _ h _ => exact h.ren Nat.succ
  | prod _ _ _ h k => exact .pi h k
  | app _ _ h k => exact .app h k
  | conv _ _ _ _ h _ => exact h
  | reduce bad => cases bad
  | @abs Γ A b B s g p h k =>
    cases k with
    | pi x _ =>
      refine .lam x h (fun _ w => w.ready g) ?_
      intro z w a c r d
      cases w with
      | direct =>
        obtain ⟨_,t⟩ := domain p
        exact head d P t x r
      | wrap u =>
        cases eq
        · obtain ⟨_,t⟩ := domain p
          exact head d P t x r
        · obtain ⟨_,_,t⟩ := u.typed g
          exact head d P t (part h u) r
end FrontierResearch.WrappedCalls.Record
