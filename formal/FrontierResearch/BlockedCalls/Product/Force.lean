import FrontierResearch.BlockedCalls.Product.Constraint

namespace FrontierResearch.BlockedCalls.Product
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
open WrappedCalls.Projection WrappedCalls.Descent
open FrontierResearch.Loop (Term s arr)
open Delay (P)
open WrappedCalls.Checks (base)
variable {m n f g a b L X Y A B T U V Z : Term} {Γ : List Term}
  {σ τ : Nat → Term} {i : Nat}

/-- The images of the distinguished variable and all other
    variables, including after passing binders. -/
def Fill (σ : Nat → Term) := ∀ i, (∃ j, σ i = var j) ∨ σ i = gen

private theorem up (v : Fill σ) : Fill (lift σ) := by
  rintro (_|i)
  · exact .inl ⟨_,rfl⟩
  rw [lift]
  rcases v i with ⟨_,e⟩|e
  · rw [e]; exact .inl ⟨_,rfl⟩
  rw [e,ren_as_sub,TypeEquation.closed genTyped _]
  exact .inr rfl

private theorem extend (v : Fill σ) (x : Extension σ τ) : Fill τ := by
  induction x with
  | same => exact v
  | up _ ih => exact ih (up v)

private theorem pull (v : Fill σ) (h : Report Y (m.sub σ)) (b : ¬ Acc Project Y) :
    ∃ X τ, Fill τ ∧ Report X m ∧ X.sub τ = Y := by
  induction m generalizing σ with
  | var i =>
    rcases v i with ⟨_,e⟩|e
    · rw [sub,e] at h; cases h
    rw [sub,e] at h
    exact (b (genInput.1 _ h)).elim
  | sort => cases h
  | app _ _ l r =>
    rcases h with h|h
    · obtain ⟨_,_,t,p,e⟩ := l v h; exact ⟨_,_,t,.inl p,e⟩
    obtain ⟨_,_,t,p,e⟩ := r v h; exact ⟨_,_,t,.inr p,e⟩
  | pi _ _ l r =>
    rcases h with h|h
    · obtain ⟨_,_,t,p,e⟩ := l v h; exact ⟨_,_,t,.inl p,e⟩
    obtain ⟨_,_,t,p,e⟩ := r (up v) h; exact ⟨_,_,t,.inr p,e⟩
  | lam _ _ l r =>
    rcases h with w|h|h
    · cases w with
      | direct d => exact ⟨_,_,v,.inl (.direct (lifted d)),rfl⟩
      | wrap t =>
        rcases origin t with ⟨_,_,k,q,e,_⟩|⟨⟨i,_,_,z,_⟩,_⟩
        · exact ⟨_,_,extend v k,.inl (.wrap q),e⟩
        rcases v i with ⟨_,e⟩|e <;> rw [e] at z <;> cases z
    · obtain ⟨_,_,t,p,e⟩ := l v h; exact ⟨_,_,t,.inr (.inl p),e⟩
    obtain ⟨_,_,t,p,e⟩ := r (up v) h; exact ⟨_,_,t,.inr (.inr p),e⟩

/-- The open head has the missing variable with at least k arguments. -/
inductive Spine (i : Nat) : Nat → Term → Prop
  | here : Spine i 0 (var i)
  | more {k : Nat} {f a : Term} : Spine i k f → Spine i (k+1) (app f a)

private theorem uncover (h : WeakHead.Step (m.sub σ) n) (v : Fill σ) :
    (∃ z, WeakHead.Step m z ∧ z.sub σ = n) ∨
      (∃ i k, σ i = gen ∧ Spine i k m) := by
  induction m generalizing n with
  | var i =>
    rcases v i with ⟨_,e⟩|e <;> rw [sub,e] at h <;> cases h
  | app f a ih _ =>
    change WeakHead.Step (app (f.sub σ) (a.sub σ)) n at h
    generalize e : f.sub σ = g at h
    cases h with
    | root =>
      cases f with
      | var i =>
        rcases v i with ⟨_,z⟩|z
        · rw [sub,z] at e; cases e
        exact .inr ⟨_,_,z,.more .here⟩
      | lam => cases e; exact .inl ⟨_,.root,sub_inst _ _ _⟩
      | _ => cases e
    | left t =>
      subst g
      rcases ih t with ⟨_,u,rfl⟩|⟨_,_,z,k⟩
      · exact .inl ⟨_,.left u,rfl⟩
      exact .inr ⟨_,_,z,.more k⟩
  | _ => cases h

private theorem enough {k : Nat} (v : σ i = gen) (p : Spine i k m)
    (r : Ready (m.sub σ)) : 3 ≤ k := by
  obtain ⟨A,B,h⟩ := r
  cases p with
  | here => rw [sub,v] at h; cases h with | cons t _ => cases t
  | more p =>
    cases p with
    | here =>
      rw [sub,sub,v] at h
      have q := suffix (.cons .root .nil) h
      cases q with | cons t _ => cases t
    | more p =>
      cases p with
      | here =>
        rw [sub,sub,sub,v] at h
        have u := suffix (.cons (.left .root) .nil) h
        have q := suffix (.cons .root .nil) u
        cases q with | cons t _ => cases t
      | more => omega

def Forced (m : Term) (σ : Nat → Term) :=
  ∃ n i k, Head m n ∧ σ i = gen ∧ Spine i k n ∧ 3 ≤ k

theorem forced (v : Fill σ) (h : Ready (m.sub σ)) (b : ¬ Ready m) : Forced m σ := by
  obtain ⟨A,B,j⟩ := h
  generalize e : m.sub σ = t at j
  generalize q : pi A B = y at j
  induction j generalizing m with
  | nil =>
    subst_vars
    cases m with
    | pi => exact (b ⟨_,_,.nil⟩).elim
    | var i => rcases v i with ⟨_,w⟩|w <;> rw [sub,w] at q <;> cases q
    | _ => cases q
  | cons r h ih =>
    subst_vars
    rcases uncover r v with ⟨_,p,rfl⟩|⟨i,k,z,p⟩
    · obtain ⟨n,i,k,u,t,l,a⟩ := ih (fun ⟨_,_,j⟩ => b ⟨_,_,.cons p j⟩) rfl rfl
      exact ⟨_,_,_,.cons p u,t,l,a⟩
    exact ⟨_,_,_,.nil,z,p,enough z p ⟨_,_,.cons r h⟩⟩

private theorem images (v : Fill σ) : Images σ := by
  intro i ρ _
  rcases v i with ⟨_,e⟩|e
  · rw [e]
    exact ⟨(by intro _ w; cases w),by intro _ w; cases w⟩
  rw [e,ren_as_sub,TypeEquation.closed genTyped _]
  exact genInput

/-- Until the open head stalls, the open and instantiated choices
    proceed together. At each ready site the open term lacks any
    ordinary typing. The last open report actually forces gen. -/
inductive Trace : Term → (Nat → Term) → Prop
  | stop {m : Term} {σ : Nat → Term} :
      Fill σ → ¬ Ready m → Ready (m.sub σ) → ¬ Acc Project (m.sub σ) →
      Forced m σ → Trace m σ
  | next {m X : Term} {σ τ : Nat → Term} :
      Fill σ → (∀ (Q : Spec Unit) Δ T, ¬ D Q Δ m T) →
      Project X m → Project (X.sub τ) (m.sub σ) →
      ¬ Acc Project (m.sub σ) → Trace X τ → Trace m σ

theorem demand (v : Fill σ) (k : Acc Project m) (b : ¬ Acc Project (m.sub σ)) :
    Trace m σ := by
  induction k generalizing σ with
  | intro m t ih =>
    have a : ∃ y, Project y (m.sub σ) ∧ ¬ Acc Project y := by
      apply Classical.byContradiction
      intro no
      exact b (.intro _ fun y h => Classical.byContradiction fun j => no ⟨y,h,j⟩)
    obtain ⟨y,⟨_,_,j,w⟩,bad⟩ := a
    by_cases r : Ready m
    · have nt : ∀ (Q : Spec Unit) Δ T, ¬ D Q Δ m T :=
        fun _ _ _ d => b (transportProject d r (.intro _ t) (images v))
      obtain ⟨_,_,p⟩ := r
      have e := same j (mapHead p σ) rfl rfl
      rw [e] at w
      obtain ⟨X,τ,h,s,rfl⟩ := pull v w bad
      have z : Project X m := ⟨_,_,p,s⟩
      rw [← e] at w
      exact .next v nt z ⟨_,_,j,w⟩ b (ih _ z h bad)
    have q : Ready (m.sub σ) := ⟨_,_,j⟩
    exact .stop v r q b (forced v q r)

/-- Abstract the one changed occurrence. There is a finite
    synchronized path to a use with at least three arguments. -/
theorem tracePair (h : Pair m n) :
    ∃ A : Term, A.inst waitGen = m ∧ A.inst gen = n ∧ Trace A (single gen) := by
  obtain ⟨A,rfl,rfl⟩ := h.2.2.1.opened
  have v : Fill (single gen) := by
    rintro (_|i)
    · exact .inr rfl
    exact .inl ⟨_,rfl⟩
  exact ⟨_,rfl,rfl,demand v (reflectProject h.2.2.2.1) h.2.2.2.2⟩

end FrontierResearch.BlockedCalls.Product
