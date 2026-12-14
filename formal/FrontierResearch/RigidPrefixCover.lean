import FrontierResearch.RigidPrefixEdge

namespace FrontierResearch.RigidPrefix
open Tm Regular
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {e s t : S} {A B G : Tm S}
  {u v a b d f g h m n r x y z : Tm S} {σ τ : Nat → Tm S} {i j k l : Nat}

/-- The index counts only binders internal to the expression, plus
    any flexible parameters already supplied on entry. -/
inductive Covered (P : Spec S) : Nat → Tm S → Prop
  | var {k i : _} : Covered P k (var i)
  | sort {k s : _} : Covered P k (sort s)
  | app {k f a : _} : Covered P k f → Covered P k a → Covered P k (app f a)
  | pi {k A B : _} : Covered P k A → Covered P (k+1) B → Covered P k (pi A B)
  | lam {k A b : _} : Accept P k A → Covered P k A → Covered P (k+1) b → Covered P k (lam A b)

theorem Covered.vars (h : Covered P k m) (g : Fixes k l σ)
    (d : ∀ i, ∃ j, σ i = Tm.var j) : Covered P l (m.sub σ) := by
  have up : ∀ {σ : Nat → Tm S}, (∀ i, ∃ j, σ i = Tm.var j) → ∀ i, ∃ j, lift σ i = Tm.var j := by
    intro τ f i
    cases i with
    | zero => exact ⟨_, rfl⟩
    | succ i =>
      obtain ⟨_, e⟩ := f i
      rw [lift, e]
      exact ⟨_, rfl⟩
  induction h generalizing l σ with
  | var =>
    rw [sub, (d _).choose_spec]
    exact .var
  | sort => exact .sort
  | app _ _ i j => exact .app (i g d) (j g d)
  | pi _ _ i j => exact .pi (i g d) (j g.up (up d))
  | lam h _ _ i j => exact .lam (h.move g) (i g d) (j g.up (up d))

theorem Covered.wk (h : Covered P k m) : Covered P (k+1) (sh m) := by
  simp only [sh, ren_as_sub]
  exact h.vars .wk fun _ => ⟨_, rfl⟩

theorem Covered.sub (h : Covered P k m) (g : Fixes k l σ)
    (d : ∀ i, Covered P l (σ i)) : Covered P l (m.sub σ) := by
  have up : ∀ {l} {σ : Nat → Tm S}, (∀ i, Covered P l (σ i)) →
      ∀ i, Covered P (l+1) (lift σ i) := by
    intro l τ x i
    cases i with
    | zero => exact .var
    | succ i => exact (x i).wk
  induction h generalizing l σ with
  | var => exact d _
  | sort => exact .sort
  | app _ _ i j => exact .app (i g d) (j g d)
  | pi _ _ i j => exact .pi (i g d) (j g.up (up d))
  | lam h _ _ i j => exact .lam (h.move g) (i g d) (j g.up (up d))

theorem Covered.red (h : Covered P k m) (r : Red m n) : Covered P k n := by
  induction r generalizing k with
  | refl => exact h
  | trans _ _ i j => exact j (i h)
  | app _ _ i j => cases h with | app u v => exact .app (i u) (j v)
  | pi _ _ i j => cases h with | pi u v => exact .pi (i u) (j v)
  | lam r _ i j => cases h with | lam f u v => exact .lam (f.red r) (i u) (j v)
  | beta =>
    cases h with
    | app u v =>
      cases u with
      | lam _ _ t =>
        apply t.sub (.plug _)
        intro i
        cases i with
        | zero => exact v
        | succ => exact .var

theorem Covered.mark (h : Covered P k m) (r : Erasing.One m n) : Mark P k m n := by
  induction r generalizing k with
  | beta =>
    cases h with
    | app u _ => cases u with | lam f _ _ => exact .beta f.ready (.id _) (.id _)
  | funPos _ i => cases h with | app x _ => exact .app (i x) (.id _)
  | arg _ i => cases h with | app _ x => exact .app (.id _) (i x)
  | ann _ i => cases h with | lam _ x _ => exact .lam (i x) (.id _)
  | body _ i => cases h with | lam _ _ x => exact .lam (.id _) (i x)
  | dom _ i => cases h with | pi x _ => exact .pi (i x) (.id _)
  | cod _ i => cases h with | pi _ x => exact .pi (.id _) (i x)

theorem Covered.fits (h : Covered P k m) (r : Red m n) : Fits P k m n := by
  suffices Covered P k n ∧ Fits P k m n from this.2
  apply Erasing.iterate (G := fun z => Covered P k z ∧ Fits P k m z) _ r ⟨h, .same⟩
  rintro x y t ⟨u, v⟩
  exact ⟨u.red t.red, v.trans (u.mark t).fits⟩

end FrontierResearch.RigidPrefix
