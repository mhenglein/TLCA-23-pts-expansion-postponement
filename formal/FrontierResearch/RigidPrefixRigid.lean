import FrontierResearch.RigidPrefixCover

namespace FrontierResearch.RigidPrefix
open Tm Regular
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {s t : S} {A B T U V G : Tm S}
  {u v a b d f g h m n r w x y z : Tm S} {σ τ : Nat → Tm S} {i j k l : Nat}

/-- No free occurrence from the youngest k variables. -/
def Rigid (k : Nat) (A : Tm S) := ∃ B : Tm S, A = B.ren (fun i => k+i)

theorem Rigid.zero (A : Tm S) : Rigid 0 A := by
  refine ⟨A, ?_⟩
  simp only [Nat.zero_add]
  exact (Spines.renId _).symm

theorem Covered.accept (x : Covered P k A) (h : Rigid k A) : Accept P k A := by
  obtain ⟨B, rfl⟩ := h
  intro l σ V u r
  apply Covered.fits _ r
  let τ : Nat → Tm S := fun i => Tm.var (l + (i-k))
  have g : Fixes k l τ := by intro i; simp [τ]
  have j := x.vars g fun i => ⟨_, rfl⟩
  rw [sub_ren] at j ⊢
  have f : (fun i => σ (k+i)) = fun i => τ (k+i) := funext fun i => (u i).trans (g i).symm
  rwa [f]

/-- Each lambda annotation may use any ambient variable, including in its
    own lambdas, but no variable bound between the root and that lambda. -/
inductive Flat : Nat → Tm S → Prop
  | var {k i : _} : Flat k (var i)
  | sort {k s : _} : Flat k (Tm.sort s)
  | app {k f a : _} : Flat k f → Flat k a → Flat k (app f a)
  | pi {k A B : _} : Flat k A → Flat (k+1) B → Flat k (pi A B)
  | lam {k A b : _} : Rigid k A → Flat k A → Flat (k+1) b → Flat k (lam A b)

theorem Flat.covered (x : Flat k m) : Covered P k m := by
  induction x with
  | var => exact .var
  | sort => exact .sort
  | app _ _ i j => exact .app i j
  | pi _ _ i j => exact .pi i j
  | lam h _ _ i j => exact .lam (i.accept h) i j

theorem Covered.subject (h : Covered P k m) (x : R P Γ m T) (r : Red m n) :
    ∃ U, Red T U ∧ R P Γ n U := by
  suffices Covered P k n ∧ ∃ U, Red T U ∧ R P Γ n U from this.2
  apply Erasing.iterate (G := fun z => Covered P k z ∧ ∃ U, Red T U ∧ R P Γ z U)
    _ r ⟨h, _, .refl, x⟩
  rintro u v t ⟨g, _, d, y⟩
  obtain ⟨_, l, a⟩ := (g.mark t).preserve y
  exact ⟨g.red t.red, _, d.trans l, a⟩

theorem Covered.sorting (h : Covered P k m) (x : R P Γ m (Tm.sort s)) (r : Red m n) :
    R P Γ n (Tm.sort s) := by
  obtain ⟨_, t, y⟩ := h.subject x r
  rwa [t.fromSort] at y

theorem Covered.compare (h : Covered P k T) (w : Conv T U) : Fits P k T U := by
  obtain ⟨_, l, t⟩ := w.join
  have z : Fits P k _ U := Fits.same.cut t
  exact (h.fits l).trans z

theorem Flat.subject (h : Flat 0 m) (x : R P Γ m T) (r : Red m n) :
    ∃ U, Red T U ∧ R P Γ n U :=
  (h.covered (P := P)).subject x r

end FrontierResearch.RigidPrefix
