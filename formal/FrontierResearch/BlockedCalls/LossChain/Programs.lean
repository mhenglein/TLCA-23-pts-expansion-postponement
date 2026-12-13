import FrontierResearch.BlockedCalls.LossChain.Truncation

namespace FrontierResearch.BlockedCalls.LossChain
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
universe u
variable {S : Type u} {m n b a f A B D₀ E T X Y L : Tm S}
  {P : Spec S} {Γ : List (Tm S)} {σ : Nat → Tm S} {i j : Nat}
open WrappedCalls.Projection WrappedCalls.Descent

private theorem parts {x y : Bool} (e : (x && y) = true) : x = true ∧ y = true :=
  (Bool.and_eq_true _ _).mp e

private theorem never (g : FreeOfId m = true) (k : AtSupply L b Y m n) : False := by
  induction k with
  | root => cases (parts (parts g).2).2
  | left _ ih => exact ih (parts g).1

theorem without (g : FreeOfId m = true) (k : Loss P Γ Y m) : False := by
  obtain ⟨_,_,_,_,j,r,_⟩ := k
  exact never (freeHead g j) r

private theorem product (d : D P Γ m T) (r : Book m) (g : FreeOfId m = true)
    (k : Head m (pi A B)) : Book (pi A B) := by
  apply Classical.byContradiction
  intro bad
  have f : Fails m := by
    refine ⟨r,⟨_,_,k⟩,?_⟩
    rintro ⟨_,_,t,w⟩
    exact bad (same t k rfl rfl ▸ w)
  obtain ⟨W,e,h⟩ := infiniteLoss d f
  exact without (by rwa [e]) (h 0)

theorem freeRecord (d : D P Γ m T) (g : FreeOfId m = true) : Book m := by
  induction m generalizing Γ T with
  | var => exact .var
  | sort => exact .sort
  | app _ _ u v =>
    cases view d with
    | app f a _ => exact .app (u f (parts g).1) (v a (parts g).2)
  | pi _ _ u v =>
    cases view d with
    | prod x y _ _ => exact .pi (u x (parts g).1) (v y (parts g).2)
  | lam _ _ u v =>
    cases view d with
    | abs t p _ =>
      obtain ⟨_,l⟩ := domain p
      obtain ⟨x,y⟩ := parts (parts g).1
      have j := u l x
      refine .lam j (v t y) ?_ ?_
      · intro z w A B k
        cases w with
        | direct => exact product l j x k
        | wrap h => exact (noWrap y h).elim
      · intro _ D E k A B h
        obtain ⟨_,r⟩ := codomain (Subject.reduction l k.red)
        cases product l j x k with
        | pi _ q => exact product r q (parts (freeHead x k)).2 h

theorem inputRecord (d : D P (L :: Γ) m T) (f : FreeOfId m = true)
    (t : D P Γ a L) (w : Book a) (k : ∀ Y, a ≠ ident Y) : Book (m.inst a) := by
  apply (freeRecord d f).sub d
  · rintro (_|i) ρ
    · exact w.ren t ρ
    exact .var
  rintro (_|i) Y h
  · exact (k _ h).elim
  cases h

variable {W G : Nat → Tm S} {C : Tm S}

private theorem operators (x : ∀ i, Shut (G i)) (v : ∀ i, Book (G i)) (i k : Nat)
    (ρ : Nat → Nat) : Book ((cut G i k).ren ρ) := by
  induction k generalizing i with
  | zero => exact .var
  | succ k ih => rw [cut,ren,(x i).renames]; exact .app (v i) (ih _)

theorem trials (x : ∀ i, Shut (G i)) (v : ∀ i, Book (G i))
    (d : D P Γ C T) (b : Book C) (k : Nat) : Book (trial C G k) := by
  apply b.sub d
  · rintro (_|i) ρ
    · exact operators x v _ _ _
    exact .var
  rintro (_|i) Y e
  · cases k <;> cases e
  cases e

/-- A failure propagates to every sufficiently long typed truncation
    with the tail still a fresh variable. The new runs stay in that
    variable's extended context. -/
theorem finiteRuns (h : Tower W G) (v : ∀ i, Book (G i)) (d : D P Γ C T)
    (b : Book C) (f : Fails (C.inst (W 0))) :
    ∃ K, ∀ k, K ≤ k → ∀ {Δ L U}, D P Δ (W k) L → D P (L :: Δ) (trial C G k) U →
      Fails (trial C G k) ∧ Run P (L :: Δ) (Loss P (L :: Δ)) := by
  obtain ⟨K,z⟩ := h.obstruction (P := P) C f.2.1 f.2.2
  refine ⟨K,?_⟩
  intro k le Δ L U w t
  obtain ⟨r,j⟩ := z k le
  have q : Fails (trial C G k) := ⟨trials h.operator v d b k,r,j w t⟩
  exact ⟨q,fixed.mpr ⟨_,_,t,q⟩⟩

end FrontierResearch.BlockedCalls.LossChain
