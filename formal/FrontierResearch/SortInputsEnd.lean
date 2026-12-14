import FrontierResearch.SortInputs

namespace FrontierResearch.SortInputs
open Tm Regular
open NormalReturn (call)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p q t : S}
  {A B C L X Y T U V f g b c a d m z w : Tm S} {σ : Nat → Tm S} {j : Nat} {k l : Nat → Bool}

/-- Only a final codomain may be shortened, and only to a sort.
    Different contractions may use different sorts. -/
inductive End : Tm S → Tm S → Prop where
  | same {T : Tm S} : End T T
  | sort {T p : _} : Red T (Tm.sort p) → End T (Tm.sort p)
  | pi {A B X : Tm S} : End B X → End (Tm.pi A B) (Tm.pi A X)

theorem End.red (h : End T U) : Red T U := by
  induction h with
  | same => exact .refl
  | sort k => exact k
  | pi _ j => exact .pi .refl j

theorem End.compose (h : End T U) (k : End U V) : End T V := by
  induction k generalizing T with
  | same => exact h
  | sort g => exact .sort (h.red.trans g)
  | pi _ j =>
    cases h with
    | same => exact .pi (j .same)
    | pi p => exact .pi (j p)

theorem End.sub (h : End T U) (σ : Nat → Tm S) : End (T.sub σ) (U.sub σ) := by
  induction h generalizing σ with
  | same => exact .same
  | sort k => exact .sort (k.sub _)
  | pi _ j => exact .pi (j _)

theorem End.project (h : End T U) (k : Red T X) : ∃ Y, End X Y ∧ Red U Y := by
  induction h generalizing X with
  | same => exact ⟨_, .same, k⟩
  | sort g =>
    obtain ⟨_, x, t⟩ := ((Conv.red k).symm.trans (.red g)).join
    cases t.fromSort
    exact ⟨_, .sort x, .refl⟩
  | pi _ j =>
    obtain ⟨_, _, rfl, x, y⟩ := k.pi_inv
    obtain ⟨_, w, r⟩ := j y
    exact ⟨_, .pi w, .pi x r⟩

theorem End.sorting (h : End T U) (d : R P Γ T (Tm.sort p)) : R P Γ U (Tm.sort p) := by
  induction h generalizing Γ p with
  | same => exact d
  | sort k => exact ChangeSubst.preserves (.tree k .leaf) d
  | pi _ j =>
    obtain ⟨_, _, a, b, r⟩ := Pair.form d
    exact .prod a (j b) r

theorem End.tail (h : ResultTail.Tail (Tm.sort p) T U) : End T U := by
  generalize e : Tm.sort p = m at h
  induction h with
  | same => exact .same
  | endAt c =>
    cases e
    obtain ⟨_, k, y⟩ := c.join
    cases y.fromSort
    exact .sort k
  | literal g => exact .sort g
  | cod _ j => cases e; exact .pi (j rfl)

theorem End.product (h : End (Tm.pi A B) T) : ∃ C, T = Tm.pi A C ∧ End B C := by
  cases h with
  | same => exact ⟨_, rfl, .same⟩
  | sort k => obtain ⟨_, _, w, _⟩ := k.pi_inv; cases w
  | pi w => exact ⟨_, rfl, w⟩

theorem literal (x : R P Γ f (pi (Tm.sort p) B)) : ∃ q, R P Γ (Tm.sort p) (sort q) := by
  rcases regular (Subject.sound x) with ⟨_, e⟩ | ⟨_, h⟩
  · cases e
  obtain ⟨_, t⟩ := domain h
  cases Uniqueness.view t with
  | ax g _ => exact ⟨_, (valid x).sorts g⟩

theorem fireSort (x : R P Γ f (pi (Tm.sort p) B)) (y : R P Γ a (Tm.sort p)) :
    ∃ T, End (B.inst a) T ∧ R P Γ (call true f a) T := by
  cases f with
  | lam L b =>
    obtain ⟨_, u⟩ := literal x
    obtain ⟨_, _, w, d, _⟩ := Repair.generation x
    obtain ⟨_, _, e, l, r⟩ := w.pi_inv
    cases e
    have t : ResultTail.Ready P Γ (Tm.sort p) := ⟨(fun k => by cases k.fromSort), _, u⟩
    obtain ⟨_, v, g⟩ := NeutralSubst.plug t (.red l) d y
    obtain ⟨_, z, k⟩ := (End.tail v).project (r.sub (single a))
    exact ⟨_, z, .reduce rfl g k⟩
  | _ => exact ⟨_, .same, .app x y⟩

end FrontierResearch.SortInputs
