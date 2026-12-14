import FrontierResearch.PrincipalSupplyClosed

namespace FrontierResearch.PrincipalSupply
open Tm Regular
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules Tel ClosedSpecializes)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e s t : S}
  {A T E g c a d m n z : Tm S} {σ : Nat → Tm S} {i lo : Nat}

open HeadCall (CanType)
open TwoActual (Input Six)

def NormalJudgments (P : Spec S) :=
  ∀ {Γ m T}, (∀ {i A}, Lookup Γ i A → NF A) → NF m → NF T → D P Γ m T → R P Γ m T

def NormalAssignments (P : Spec S) :=
  ∀ {Γ m T s}, Tel P Γ → NF m → D P Γ m T → D P Γ T (sort s) → Found P Γ m T

def ClosedTerms (P : Spec S) :=
  ∀ {m T}, NF m → D P [] m T → CanType P [] m

def ClosedSort (P : Spec S) (e : S) :=
  ∀ {m}, NF m → D P [] m (sort e) → R P [] m (sort e)

theorem judgments (r : Rules P e) (test : ClosedSpecializes P e) : NormalJudgments P := by
  intro Γ m T h n u d
  obtain ⟨_, x, c⟩ := (normal r test (normalContext r test (valid d) h) n d).matched
  exact .reduce rfl x (u.down c)

theorem closedTerms (r : Rules P e) (lo : Nat) : Six P e lo ↔ ClosedTerms P := by
  rw [← TwoActual.sixth r lo]
  constructor
  · intro t m T n d
    obtain ⟨_, x, _⟩ := (normal r t .nil n d).matched
    exact ⟨_, x⟩
  · intro t Z E σ z x n a
    have v : Input P e Z E σ := ⟨r, z, x, n, a⟩
    exact fromRequest v (t (requestNormal v) (requestTyped v))

theorem closedSort (r : Rules P e) (lo : Nat) : Six P e lo ↔ ClosedSort P e := by
  rw [← TwoActual.sixth r lo]
  constructor
  · intro t m n d
    exact (normal r t .nil n d).sort
  · intro t Z E σ z x n a
    have v : Input P e Z E σ := ⟨r, z, x, n, a⟩
    exact fromQuestion v ⟨_, t (questionNF v) (questionD v)⟩

theorem judgmentTest (r : Rules P e) (lo : Nat) : Six P e lo ↔ NormalJudgments P := by
  refine ⟨fun h => judgments r ((TwoActual.sixth r lo).mpr h), ?_⟩
  intro h
  apply (closedSort r lo).mpr
  intro m n d
  exact h (by intro i A g; cases g) n .sort d

theorem assignmentTest (r : Rules P e) (lo : Nat) : Six P e lo ↔ NormalAssignments P := by
  constructor
  · intro h Γ m T s z n d g
    exact (normal r ((TwoActual.sixth r lo).mpr h) z n d).sorted g
  · intro h
    apply (closedSort r lo).mpr
    intro m n d
    obtain ⟨_, _, x, _, c⟩ := h .nil n d (.ax r.ax)
    exact .reduce rfl x (NF.sort.down c)

theorem normalReduct (r : Rules P e) (test : ClosedSpecializes P e)
    (d : D P Γ m (sort s)) (n : ∀ {i A}, Lookup Γ i A → NF A)
    (h : Red m T) (w : NF T) : R P Γ T (sort s) :=
  judgments r test n w .sort (Subject.reduction d h)

end FrontierResearch.PrincipalSupply
