import FrontierResearch.BlockedCalls.Minimal

namespace FrontierResearch.BlockedCalls
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
universe u
variable {S : Type u} {m n b a f A B D₀ E T X Y L : Tm S}
  {P : Spec S} {Γ : List (Tm S)} {σ : Nat → Tm S} {i j : Nat}
open WrappedCalls.Projection WrappedCalls.Descent WeakHead

def ReachesLambda (m : Tm S) := ∃ L b, Head m (lam L b)

private theorem functionHead (p : Head (app f a) n)
    (k : (∃ A B, n = pi A B) ∨ (∃ A B, n = lam A B)) :
    ReachesLambda f := by
  generalize e : app f a = m at p
  induction p generalizing f a with
  | nil => rcases k with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> cases e
  | cons s t ih =>
    subst_vars
    cases s with
    | root => exact ⟨_,_,.nil⟩
    | left h =>
      obtain ⟨_,_,j⟩ := ih k rfl
      exact ⟨_,_,.cons h j⟩

/-- The distinguished variable is applied to at least one argument. -/
inductive Applied : Tm S → Prop
  | first {a : Tm S} : Applied (app (var 0) a)
  | more {f a : Tm S} : Applied f → Applied (app f a)

private theorem forces (u : Applied m) (p : Head (m.inst a) n)
    (k : (∃ A B, n = pi A B) ∨ (∃ A B, n = lam A B)) :
    ReachesLambda a := by
  induction u generalizing n with
  | first => exact functionHead p k
  | more _ ih =>
    obtain ⟨_,_,q⟩ := functionHead p k
    exact ih q (.inr ⟨_,_,rfl⟩)

private theorem used (h : Applied m) : Uses 0 m := by
  induction h with
  | first => exact .inl rfl
  | more _ ih => exact .inr (.inl ih)

private theorem inverse (h : Step (m.inst a) n) :
    (∃ t, Step m t ∧ t.inst a = n) ∨ m = var 0 ∨ Applied m := by
  induction m generalizing n with
  | var i =>
    cases i with
    | zero => exact .inr (.inl rfl)
    | succ => cases h
  | app f b ih _ =>
    change Step (app (f.inst a) (b.inst a)) n at h
    generalize e : f.inst a = g at h
    cases h with
    | root =>
      cases f with
      | var i =>
        cases i with
        | zero => exact .inr (.inr .first)
        | succ => cases e
      | lam _ _ =>
        cases e
        exact .inl ⟨_,.root,sub_inst _ _ _⟩
      | _ => cases e
    | left s =>
      subst g
      rcases ih s with ⟨_,r,rfl⟩|rfl|u
      · exact .inl ⟨_,.left r,rfl⟩
      · exact .inr (.inr .first)
      exact .inr (.inr (.more u))
  | _ => cases h

/-- If the instantiated source exposes a product, the first use
    of the substituted variable is classified before substitution. -/
theorem alternatives (d : D P (L :: Γ) m T) (h : Ready (m.inst a)) :
    Ready m ∨ Head m (var 0) ∨ (Ready L ∧ ReachesLambda a ∧ ∃ n, Head m n ∧ Applied n) := by
  obtain ⟨A,B,k⟩ := h
  generalize e : m.inst a = u at k
  generalize w : pi A B = v at k
  induction k generalizing m with
  | nil =>
    subst_vars
    cases m with
    | var i =>
      cases i with
      | zero => exact .inr (.inl .nil)
      | succ => cases w
    | pi => exact .inl ⟨_,_,.nil⟩
    | _ => cases w
  | cons s p ih =>
    subst_vars
    rcases inverse s with ⟨_,t,r⟩|rfl|q
    · rcases ih (Subject.reduction d t.red) r rfl with ⟨_,_,j⟩|j|⟨l,z,_,j,w⟩
      · exact .inl ⟨_,_,.cons t j⟩
      · exact .inr (.inl (.cons t j))
      exact .inr (.inr ⟨l,z,_,.cons t j,w⟩)
    · exact .inr (.inl .nil)
    have l := readyRen (DirectDemand.required d .zero (used q))
    exact .inr (.inr ⟨l,forces q (.cons s p) (.inl ⟨_,_,rfl⟩),_,.nil,q⟩)

/-- Any non-atomic final argument at a least failure has to be
    evaluated as a function. This includes open and dependent calls. -/
theorem Least.last (h : Least P (app f a)) (j : D P Γ f (pi A B))
    (t : D P Γ a A) (z : 0 < mass a) :
    Ready A ∧ ReachesLambda a ∧ ∃ n, Head (app (f.ren Nat.succ) (var 0)) n ∧ Applied n := by
  obtain ⟨_,u⟩ := domain (show ∃ s, D P Γ (pi A B) (sort s) from
    (regular j).resolve_left (by rintro ⟨_,e⟩; cases e)).choose_spec
  let w := app (f.ren Nat.succ) (var 0)
  have g : D P (A :: Γ) w ((B.ren (under Nat.succ)).inst (var 0)) :=
    .app (.wk j u) (.start u)
  have e : w.inst a = app f a := by
    change app ((f.ren Nat.succ).inst a) a = _
    rw [inst_ren_succ]
  rcases alternatives g (e.symm ▸ h.ready : Ready (w.inst a)) with r|r|q
  · have low := h.rigid g r (σ := single a) e
    simp only [w,mass,renameMass] at low
    omega
  · have p := mapHead r (single a)
    rw [← inst,e] at p
    have v := h.smaller ⟨_,_,t⟩ (by simp only [mass]; omega)
    apply False.elim
    apply h.bad
    constructor
    rintro X ⟨_,_,k,b⟩
    exact v.inv ⟨_,_,suffix p k,b⟩
  exact q



private theorem backward (p : Head m n) (h : Acc Project n) : Acc Project m := by
  constructor
  rintro Y ⟨_,_,k,q⟩
  exact h.inv ⟨_,_,suffix p k,q⟩

private theorem uniqueStep {x : Tm S} (h : Step m n) (r : Step m x) : n = x := by
  induction h generalizing x with
  | root => cases r with | root => rfl | left j => cases j
  | left _ ih =>
    cases r with
    | root => contradiction
    | left e => rw [ih e]

/-- The handler need not be open-ready, and may change each time.
    Each unfolding must do at least one actual head contraction. -/
theorem handlers (W F : Nat → Tm S)
    (openTerm : ∀ i, ∃ Γ s T, D P (sort s :: Γ) (F i) T)
    (openAcc : ∀ i, Acc Project (F i))
    (input : ∀ i, Typed P (W (i+1)) ∧ Input (W (i+1)))
    (unfolding : ∀ i, ∃ z, Step (W i) z ∧ Head z ((F i).inst (W (i+1)))) :
    ∀ i, Acc Project (W i) := by
  suffices ∀ {m n}, Head m n → Ready n → ∀ i, Head m (W i) → Acc Project m by
    intro i
    by_cases r : Ready (W i)
    · obtain ⟨_,_,k⟩ := r
      exact this k ⟨_,_,.nil⟩ i .nil
    constructor
    rintro _ ⟨_,_,h,_⟩
    exact (r ⟨_,_,h⟩).elim
  intro m n h r
  obtain ⟨A,B,t⟩ := r
  have p := h.trans t
  clear t h
  generalize e : pi A B = n' at p
  induction p with
  | nil =>
    intro i q
    subst_vars
    obtain ⟨_,s,_⟩ := unfolding i
    have no : ∀ {x}, Head (pi A B) x → x = pi A B := by
      intro x d
      cases d with | nil => rfl | cons g _ => cases g
    rw [no q] at s
    cases s
  | @cons m n t k p ih =>
    intro i v
    obtain ⟨_,w,f⟩ := unfolding i
    have j := v.trans (.cons w f)
    subst t
    have r : Ready ((F i).inst (W (i+1))) := ⟨_,_,suffix j (.cons k p)⟩
    obtain ⟨_,_,_,d⟩ := openTerm i
    rcases alternatives d r with u|u|⟨g,_⟩
    · obtain ⟨⟨_,_,t⟩,a⟩ := input i
      exact backward j (transportProject d u (openAcc i) (singleImage t a))
    · have v' := mapHead u (single (W (i+1)))
      apply backward (.cons k .nil)
      cases v with
      | nil =>
        cases uniqueStep k w
        exact ih rfl (i+1) (f.trans v')
      | cons g v =>
        cases uniqueStep k g
        exact ih rfl (i+1) (v.trans (.cons w (f.trans v')))
    · obtain ⟨_,_,p⟩ := g
      cases p with | cons g _ => cases g

end FrontierResearch.BlockedCalls
