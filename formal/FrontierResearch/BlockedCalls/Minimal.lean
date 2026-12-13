import FrontierResearch.BlockedCalls.Transport

namespace FrontierResearch.BlockedCalls
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
universe u
variable {S : Type u} {m n b a f A B D₀ E T X Y L : Tm S}
  {P : Spec S} {Γ : List (Tm S)} {σ : Nat → Tm S} {i j : Nat}
open WrappedCalls.Projection

/-- A smallest typed failure, minimizing over all contexts and types
    in the same specification. -/
structure Least (P : Spec S) (m : Tm S) : Prop where
  typed : Typed P m
  bad : ¬ Acc Project m
  smaller : ∀ {t}, Typed P t → mass t < mass m → Acc Project t

private theorem findLeast (d : Typed P m) (h : ¬ Acc Project m) :
    ∃ t, Least P t := by
  suffices ∀ k, ∀ x, mass x < k → Typed P x → ¬ Acc Project x → ∃ t, Least P t
    from this _ m (Nat.lt_succ_self _) d h
  intro k
  induction k with
  | zero => intro x e; exact (Nat.not_lt_zero _ e).elim
  | succ k ih =>
    intro x e t b
    apply Classical.byContradiction
    intro no
    apply no
    refine ⟨x,t,b,?_⟩
    intro y u r
    exact Classical.byContradiction fun s =>
      no (ih _ (Nat.lt_of_lt_of_le r (Nat.le_of_lt_succ e)) u s)

theorem least (h : ¬ Universal P Blocked) : ∃ t, Least P t := by
  apply Classical.byContradiction
  intro no
  apply h
  apply (equivalence _).mpr
  intro Γ m T g
  exact Classical.byContradiction fun p => no (findLeast ⟨_,_,g⟩ p)

private theorem inside (w : Wrap i m Y) : mass Y < mass m := by
  induction w <;> simp only [mass,ident] <;> omega

private theorem subterm (r : Report X m) (d : D P Γ m T) : Typed P X ∧ mass X < mass m := by
  induction m generalizing Γ T with
  | var | sort => cases r
  | app f a u v =>
    cases view d with
    | app j k _ =>
      rcases r with r|r
      · obtain ⟨t,l⟩ := u r j; exact ⟨t,by simp only [mass]; omega⟩
      obtain ⟨t,l⟩ := v r k; exact ⟨t,by simp only [mass]; omega⟩
  | pi L b u v =>
    cases view d with
    | prod j k _ _ =>
      rcases r with r|r
      · obtain ⟨t,l⟩ := u r j; exact ⟨t,by simp only [mass]; omega⟩
      obtain ⟨t,l⟩ := v r k; exact ⟨t,by simp only [mass]; omega⟩
  | lam L b u v =>
    cases view d with
    | abs j k _ =>
      obtain ⟨_,a⟩ := domain k
      rcases r with w|r|r
      · refine ⟨w.typed d,?_⟩
        cases w with
        | direct => simp only [mass]; omega
        | wrap w => have q := inside w; simp only [mass,if_true]; omega
      · obtain ⟨t,l⟩ := u r a; exact ⟨t,by simp only [mass]; omega⟩
      obtain ⟨t,l⟩ := v r j; exact ⟨t,by simp only [mass]; omega⟩

theorem Least.input (h : Least P m) (d : D P Γ n T) (e : mass n ≤ mass m) :
    Input n := by
  constructor
  · intro X w
    obtain ⟨t,q⟩ := subterm w d
    exact h.smaller t (Nat.lt_of_lt_of_le q e)
  · rintro Y rfl
    cases view d with
    | abs _ p _ =>
      obtain ⟨_,t⟩ := domain p
      exact h.smaller ⟨_,_,t⟩ (by simp only [ident,mass] at e; omega)

/-- Pad unused substitution entries by variables. No typing is
    required for a substitution, even when the template uses binders. -/
private def Permitted (a : Tm S) := ∀ ρ, Input (a.ren ρ)

private theorem down (h : Permitted (a.ren Nat.succ)) : Permitted a := by
  intro ρ
  have t := h (fun i => ρ (Nat.pred i))
  rw [ren_ren] at t
  exact t

private theorem pairEq {x y u v : Tm S} (f : Tm S → Tm S → Tm S) (p : x = y) (q : u = v) :
    f x u = f y v := by rw [p,q]

private theorem restrict (h : Least P m) (d : D P Γ (n.sub σ) T) (l : mass (n.sub σ) ≤ mass m)
    {τ : Nat → Tm S} (f : ∀ i, Permitted (σ i) → τ i = σ i) :
    n.sub τ = n.sub σ := by
  induction n generalizing T Γ σ τ with
  | var i => exact f i (fun ρ => (h.input d l).typedRen d ρ)
  | sort => rfl
  | app _ _ u v =>
    cases view d with
    | app x y _ =>
      simp only [sub,mass] at l
      exact pairEq app (u x (by omega) f) (v y (by omega) f)
  | pi _ _ u v =>
    cases view d with
    | prod x y _ _ =>
      simp only [sub,mass] at l
      refine pairEq pi (u x (by omega) f) (v y (by omega) ?_)
      rintro (_|i) p
      · rfl
      rw [lift,lift,f i (down p)]
  | lam _ _ u v =>
    cases view d with
    | abs y p _ =>
      obtain ⟨_,x⟩ := domain p
      simp only [sub,mass] at l
      refine pairEq lam (u x (by omega) f) (v y (by omega) ?_)
      rintro (_|i) p
      · rfl
      rw [lift,lift,f i (down p)]

theorem Least.ready (h : Least P m) : Ready m := by
  apply Classical.byContradiction
  intro no
  exact h.bad (.intro _ fun _ ⟨_,_,k,_⟩ => (no ⟨_,_,k⟩).elim)

/-- No smaller, ordinarily typed, already productive expression
    can give this term by ANY simultaneous substitution. -/
theorem Least.rigid (h : Least P m) (d : D P Γ n T) (r : Ready n) (e : n.sub σ = m) :
    mass m ≤ mass n := by
  classical
  apply Nat.le_of_not_lt
  intro lt
  have a := h.smaller ⟨_,_,d⟩ lt
  let τ := fun i => if Permitted (σ i) then σ i else var i
  have g : Images τ := by
    intro i ρ _
    unfold τ
    split
    · exact ‹Permitted (σ i)› ρ
    exact ⟨(by intro _ w; cases w),by intro _ w; cases w⟩
  apply h.bad
  obtain ⟨_,_,t⟩ := h.typed
  subst m
  have q := restrict h t (Nat.le_refl _) (τ := τ) (fun i p => if_pos p)
  rw [← q]
  exact transportProject d r a g

end FrontierResearch.BlockedCalls
