import FrontierResearch.PairWitness.Terminal
import FrontierResearch.BareResult

namespace FrontierResearch.PairWitness
open Tm Regular BareResult
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {f a T X : Tm S} {r : S}

/-- Count both children of every constructor, including binder annotations. -/
def nodes : Tm S → Nat
  | var _ | sort _ => 1
  | app a b | pi a b | lam a b => 1 + nodes a + nodes b

private theorem pos (m : Tm S) : 0 < nodes m := by
  cases m <;> simp [nodes] <;> omega

private theorem atom (h : nodes X < 3) : Bare X := by
  cases X with
  | var => exact .var
  | sort => exact .sort
  | app x y | pi x y | lam x y =>
    have := pos x
    have := pos y
    simp only [nodes] at h
    omega

private theorem small {s : S} (d : D P Γ T (sort s)) (h : nodes T < 5) : Bare T := by
  cases T with
  | var => exact .var
  | sort => exact .sort
  | lam => exact False.elim (SortPaths.noLambda d)
  | app x y =>
    have := pos x
    have := pos y
    simp only [nodes] at h
    exact .app (atom (by omega)) (atom (by omega))
  | pi x y =>
    have := pos x
    have := pos y
    simp only [nodes] at h
    exact .prod (atom (by omega)) (atom (by omega))

/-- This holds for any R call in any specification. -/
theorem minimal (d : R P Γ (app f a) T) (h : nodes T < 5) :
    ∃ s, R P Γ T (sort s) := by
  obtain ⟨s, t⟩ := Pair.appSort d
  exact ⟨s, (small t h).restore (valid d) t⟩

/-- A witness must avoid *every* lambda-free or smaller reduct. -/
theorem lowerBound {W U : Tm S} (bad : ¬ Answer P Γ W U)
    (d : R P (ctx Γ W U) call T) (b : Red T X) :
    ¬ Bare X ∧ 5 ≤ nodes X := by
  have c := Has.reduce rfl d b
  obtain ⟨s, t⟩ := Pair.appSort c
  constructor
  · exact fun u => bad ⟨X, s, c, u.restore (valid c) t⟩
  · apply Nat.le_of_not_lt
    intro k
    obtain ⟨l, u⟩ := minimal c k
    exact bad ⟨X, l, c, u⟩

theorem sizeTag : nodes (up (tag r)) = 5 := rfl

end FrontierResearch.PairWitness
