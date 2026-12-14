import FrontierResearch.RigidPrefixRigid

namespace FrontierResearch.RigidPrefix
open Tm Regular
open NormalTelescope (Supply)
open HeadCall (CanType)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e s t : S} {A B X T U V E : Tm S}
  {u a b c d f g h m r w x y z : Tm S} {σ : Nat → Tm S} {i j k l : Nat}

/-- A comparison via a single covered intermediate term suffices.
    No normalization and no sorting of the candidate V is required. -/
def Prepared (P : Spec S) (k : Nat) (A : Tm S) :=
  ∃ X, Fits P k A X ∧ Covered P k X

theorem Covered.prepared (h : Covered P k A) : Prepared P k A := ⟨_, .same, h⟩

theorem Flat.prepared (h : Flat k A) : Prepared P k A := h.covered.prepared

theorem Prepared.use (h : Prepared P k A) (c : Conv V A) : Fits P k A V := by
  obtain ⟨_, g, u⟩ := h
  exact g.trans (u.compare (c.trans g.conv).symm)

theorem Prepared.sub (h : Prepared P k A) (x : R P (A :: Γ) b B) (y : R P Γ a V)
    (c : Conv V A) : ∃ U, Red (B.inst a) U ∧ R P Γ (b.inst a) U :=
  (replace x (k := k) ⟨_, h.use c, y⟩).finish

theorem Prepared.change (h : Prepared P k A) (x : R P (A :: Γ) b B)
    (y : R P Γ V (sort s)) (c : Conv V A) :
    ∃ U, Red B U ∧ R P (V :: Γ) b U := by
  have j : SupplyMap P (k+1) (A :: Γ) (V :: Γ) var := by
    refine ⟨(valid y).extend y, ?_⟩
    intro i T l
    rw [sub_id]
    cases l with
    | zero => exact ⟨_, (h.use c).wk, .start y⟩
    | succ g => exact ⟨_, .same, .wk ((valid y).vars g) y⟩
  simpa only [sub_id] using (supply x j).finish

theorem all (h : Supply P Z Γ σ) (g : ∀ {i A}, Lookup Z i A → Prepared P 0 (A.sub σ))
    (x : R P Z m T) : ∃ U, Red (T.sub σ) U ∧ R P Γ (m.sub σ) U := by
  have u : SupplyMap P 0 Z Γ σ := by
    refine ⟨h.valid, ?_⟩
    intro i A l
    obtain ⟨_, y, c⟩ := h.get l
    exact ⟨_, (g l).use c, y⟩
  exact (supply x u).finish

theorem sorted (h : Supply P Z Γ σ) (g : ∀ {i A}, Lookup Z i A → Flat 0 (A.sub σ))
    (x : R P Z E (sort s)) : R P Γ (E.sub σ) (sort s) := by
  obtain ⟨_, l, y⟩ := all h (fun z => (g z).prepared) x
  have e : Red (sort s) _ := l
  rwa [e.fromSort] at y

theorem Refusal.unprepared (h : Refusal P k Γ A a V) : ¬ Prepared P k A :=
  fun u => h.block (u.use (.symm (.red h.path)))

theorem refuse (x : R P (A :: Γ) b B) (y : R P Γ a V) (r : Red A V)
    (g : ¬ CanType P Γ (b.inst a)) : Refusal P k Γ A a V := by
  obtain ⟨_, h⟩ := ProductHead.previous x
  refine ⟨⟨_, h⟩, y, r, ?_⟩
  intro d
  obtain ⟨_, _, z⟩ := (replace x d).finish
  exact g ⟨_, z⟩

theorem badCall (x : R P Γ (app (lam A b) a) T) (g : ¬ CanType P Γ (b.inst a)) :
    ∃ V, Refusal P 0 Γ A a V := by
  obtain ⟨_, _, f, y, _⟩ := Pair.appInv x
  obtain ⟨_, _, t, w, _⟩ := Repair.generation f
  obtain ⟨_, _, eq, r, _⟩ := t.pi_inv
  cases eq
  exact ⟨_, refuse w y r g⟩

end FrontierResearch.RigidPrefix
