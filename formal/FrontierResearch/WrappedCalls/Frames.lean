import FrontierResearch.WrappedCalls.Descent

namespace FrontierResearch.WrappedCalls.Frames
open Tm Regular Uniqueness TwinStream HeadFrame Supply Occurrence Descent
universe u
variable {S : Type u} {m n A B X Y Z P₀ Q b a T : Tm S} {P : Spec S}
  {Γ : List (Tm S)} {σ : Nat → Tm S} {i : Nat}

def outer (A Z X b : Tm S) := pi A (pi Z (app (var 0) (lam X b)))

/-- The call in b may be direct or wrapped, anywhere in b. The next
    annotation sits in a fixed, persistent position of the product. -/
def Visit (X m : Tm S) :=
  ∃ A Z b, Head m (outer A Z X b) ∧ Call false X b

inductive Prefix : Nat → Tm S → Prop
  | stop {m : Tm S} : Prefix 0 m
  | step {i : Nat} {X m : Tm S} : Visit X m → Prefix i X → Prefix (i+1) m

/-- Variables, sorts and arbitrary applications, including redexes.
    No typing or normalization of the images is required. -/
def Plain (σ : Nat → Tm S) :=
  ∀ i, (∀ a b, σ i ≠ pi a b) ∧ (∀ a b, σ i ≠ lam a b)

theorem Plain.up (d : Plain σ) : Plain (lift σ) := by
  rintro (_|i)
  · constructor <;> intros _ _ e <;> cases e
  · obtain ⟨p,l⟩ := d i
    cases h : σ i with
    | pi => exact (p _ _ h).elim
    | lam => exact (l _ _ h).elim
    | _ => constructor <;> intros _ _ e <;> rw [lift,h] at e <;> cases e

private theorem noShift (m : Tm S) : m.ren Nat.succ ≠ var 0 := by
  intro h
  cases m <;> cases h

private theorem spine (h : m.sub (lift σ) = app (var 0) a) :
    ∃ c, m = app (var 0) c ∧ c.sub (lift σ) = a := by
  cases m with
  | var i =>
    cases i with
    | zero => cases h
    | succ i =>
      change (σ i).ren Nat.succ = _ at h
      cases e : σ i with
      | app f b => rw [e] at h; exact (noShift f (Tm.app.inj h).1).elim
      | _ => rw [e] at h; cases h
  | app f c =>
    obtain ⟨p,w⟩ := Tm.app.inj h
    cases f with
    | var i =>
      cases i with
      | zero => exact ⟨_,rfl,w⟩
      | succ i => exact (noShift (σ i) p).elim
    | _ => cases p
  | _ => cases h

private theorem readBack (d : Plain σ)
    (e : m.sub σ = outer A Z X b) (w : Call false X b) :
    ∃ a z x c, m = outer a z x c ∧ x.sub (lift (lift σ)) = X ∧ Call false x c := by
  cases m with
  | var i => exact ((d i).1 _ _ e).elim
  | pi L g =>
    have q := (Tm.pi.inj e).2
    cases g with
    | var i => exact ((d.up i).1 _ _ q).elim
    | pi K t =>
      obtain ⟨c,rfl,p⟩ := spine (Tm.pi.inj q).2
      cases c with
      | var i => exact ((d.up.up i).2 _ _ p).elim
      | lam x f =>
        obtain ⟨u,rfl⟩ := Tm.lam.inj p
        refine ⟨_,_,_,_,rfl,u,?_⟩
        rcases w with v|⟨Y,k,_⟩
        · exact .inl (Demand.lifted v)
        · rcases origin k with ⟨_,_,_,o,_⟩|⟨⟨j,_,_,r,_⟩,_⟩
          · exact .inr ⟨_,o,by intro h; cases h⟩
          · exact ((d.up.up j).2 _ _ r).elim
      | _ => cases p
    | _ => cases q
  | _ => cases e

theorem recoverVisit (d : D P Γ m T) (r : Ready m) (l : Plain σ) (v : Visit X (m.sub σ)) :
    ∃ L K x c s, Head m (outer L K x c) ∧ x.sub (lift (lift σ)) = X ∧
      D P (K :: L :: Γ) x (sort s) ∧ Ready x := by
  obtain ⟨_,_,h⟩ := r
  obtain ⟨_,_,_,f,w⟩ := v
  obtain ⟨a,z,x,c,e,p,k⟩ := readBack l (HeadFrame.same (mapHead h σ) f rfl rfl) w
  rw [e] at h
  obtain ⟨_,u⟩ := codomain (Subject.reduction d h.red)
  obtain ⟨_,t⟩ := codomain u
  cases view t with
  | app _ g _ =>
    cases view g with
    | abs b q _ =>
      obtain ⟨_,j⟩ := domain q
      refine ⟨_,_,_,_,_,h,p,j,?_⟩
      rcases k with k|⟨Y,k,_⟩
      · exact (show Want false x c x from .direct k).ready b
      · exact (show Want false x c x from .wrap k).ready b

/-- This condition even permits reductions to the identical term. -/
def Stable (m : Tm S) := ∀ n, Red m n → n = m

private theorem fixedVar (h : Red (var i) m) : m = var i :=
  h.preserve (Q := fun t => t = var i) (by rintro _ _ rfl p; cases p; rfl) rfl

private theorem smaller (h : Head m (outer A Z X b)) (k : Red m n) (l : Stable n) :
    ∃ x, Red X x ∧ Stable x ∧ mass x + 4 ≤ mass n := by
  obtain ⟨_,p,q⟩ := ((Conv.red h.red).symm.trans (.red k)).join
  cases l _ q
  obtain ⟨_,_,rfl,_,p⟩ := p.pi_inv
  obtain ⟨_,_,rfl,_,p⟩ := p.pi_inv
  obtain ⟨_,_,f,u,t⟩ := Root.fromApp p
  cases fixedVar f
  rcases t with rfl | ⟨_,_,e,_⟩
  · obtain ⟨x,g,rfl,r,_⟩ := Root.fromLam u
    refine ⟨x,r,?_,?_⟩
    · intro y j
      have e := l _ (.pi .refl (.pi .refl (.app .refl (.lam j .refl))))
      exact (Tm.lam.inj (Tm.app.inj (Tm.pi.inj (Tm.pi.inj e).2).2).2).1
    · simp only [mass]; omega
  · cases e

/-- A bound independent of the substituted expressions. Only the
    source must be ordinarily typed, ready and have a stable reduct. -/
theorem bound (d : D P Γ m T) (r : Ready m) (l : Plain σ)
    (k : Red m n) (z : Stable n) (p : Prefix i (m.sub σ)) : 4 * i ≤ mass n := by
  induction i generalizing m T Γ σ n with
  | zero => simp
  | succ i ih =>
    cases p with
    | step v w =>
      obtain ⟨_,_,_,_,_,h,rfl,t,u⟩ := recoverVisit d r l v
      obtain ⟨_,q,g,j⟩ := smaller h k z
      have b := ih t u l.up.up q g w
      omega

theorem noSequence (d : D P Γ m T) (r : Ready m) (l : Plain σ)
    (k : Red m n) (z : Stable n) (W : Nat → Tm S) (e : W 0 = m.sub σ)
    (h : ∀ j, Visit (W (j+1)) (W j)) : False := by
  have f : ∀ i j, Prefix i (W j) := by
    intro i
    induction i with
    | zero => exact fun _ => .stop
    | succ i ih => exact fun j => .step (h j) (ih (j+1))
  have p := f (mass n + 1) 0
  rw [e] at p
  have b := bound d r l k z p
  omega

end FrontierResearch.WrappedCalls.Frames
