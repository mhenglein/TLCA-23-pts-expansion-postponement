import LiftProduct

namespace FrontierResearch.SortLift
open Tm Regular Uniqueness SortPaths LambdaInput
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)}
  {m n T U A B E X Y a : Tm S} {p q s t i j k l : S} {σ τ : Nat → Tm S}

/-- A fixed cofinal sort and an ordinary sort that fails at some request. -/
def Loss (P : Spec S) (w : S × S) :=
  ∃ Γ m, Stays P Γ m w.1 ∧ D P Γ m (sort w.2) ∧ ¬ Stays P Γ m w.2

theorem Loss.ne (z : Loss P (p,q)) : p ≠ q := by
  obtain ⟨_, _, x, _, h⟩ := z
  rintro rfl
  exact h x

theorem Stays.joint (x : Stays P Γ m p) (d : D P Γ m (sort q)) : Joint P p q := by
  obtain ⟨_, r, z⟩ := x .refl
  exact SortPaths.joint (Subject.sound z) d (Conv.red r).symm

theorem Loss.joint (z : Loss P (p,q)) : Joint P p q := by
  obtain ⟨_, _, x, d, _⟩ := z
  exact Stays.joint x d

/-- Compare a D formation (a,b,p) to (k,l,q). The same output p
    survives cofinally via (i,j,p). Record all three pairs of inputs. -/
structure Fork (P : Spec S) (p q a b i j k l : S) : Prop where
  ne : p ≠ q
  before : P.rule a b p
  after : P.rule i j p
  want : P.rule k l q
  missing : ¬ P.rule i j q
  first : Joint P a k
  second : Joint P b l
  firstNow : Joint P i k
  secondNow : Joint P j l
  firstOld : Joint P i a
  secondOld : Joint P j b

/-- With changed = True the selected input really changes between
    two rules returning p. With False there is no such requirement. -/
inductive Edge (P : Spec S) (changed : Prop) : S × S → S × S → Prop where
  | left {p q a b i j k l} : Fork P p q a b i j k l → i ≠ k →
      (changed → i ≠ a) → Edge P changed (p,q) (i,k)
  | right {p q a b i j k l} : Fork P p q a b i j k l → j ≠ l →
      (changed → j ≠ b) → Edge P changed (p,q) (j,l)

variable {v w : S × S}

theorem Edge.weak (x : Edge P True v w) : Edge P False v w := by
  cases x with
  | left z n _ => exact .left z n False.elim
  | right z n _ => exact .right z n False.elim

/-- A finite walk through losses ending in a changed input. -/
inductive Exit (P : Spec S) : S × S → Prop where
  | last {v w : S × S} : Loss P w → Edge P True v w → Exit P v
  | step {v w : S × S} : Loss P w → Edge P False v w → Exit P w → Exit P v

/-- A descent argument stable under the ordinary substitutions used
    when comparing two derivations of an application. -/
def Via (P : Spec S) (Γ : List (Tm S)) (m : Tm S) (p q : S) :=
  FiniteInputs P → ∀ ⦃Δ σ⦄, MapTo P .ordinary Γ Δ σ →
    Stays P Δ (m.sub σ) p → ¬ Stays P Δ (m.sub σ) q → Exit P (p,q)

theorem Via.prefix (x : Via P Γ n p q) (r : Red m n) : Via P Γ m p q := by
  intro f Δ σ u h bad
  exact x f u (h.red (r.sub σ)) (fun y => bad (y.up (r.sub σ)))

theorem Via.sub (h : Via P Γ m p q) (e : MapTo P .ordinary Γ Δ σ) :
    Via P Δ (m.sub σ) p q := by
  intro f Ξ τ y
  rw [sub_sub]
  refine h f ⟨y.valid, ?_⟩
  intro i T k
  rw [← sub_sub]
  exact transport (e.vars k) y

theorem same : Via P Γ m p p := fun _ _ _ _ h bad => (bad h).elim

theorem literal (h : P.ax s q) : Via P Γ (sort s) p q := by
  intro _ Δ σ _ x bad
  obtain ⟨_, _, d⟩ := x .refl
  apply False.elim
  apply bad
  intro U r
  change Red (sort s) _ at r
  cases r.fromSort
  exact ⟨_, .refl, (valid d).sorts h⟩

end FrontierResearch.SortLift
