import FrontierResearch.PredicateHeadUse

namespace FrontierResearch.PredicateHead
open Tm Regular
open Spines (feed)
open PredicateUse (count)
open FixedPredicate (two)
universe u
variable {S : Type u} {e : S} {a b d f g h m n w x y z : Tm S} {args rest : List (Tm S)}
  {ρ ψ : Nat → Nat} {i j k l : Nat}

theorem missing (w : ρ i ≠ ψ i) (h : m.ren ρ = m.ren ψ) : count i m = 0 := by
  induction m generalizing i ρ ψ with
  | var j =>
    have n : j ≠ i := by rintro rfl; exact w (var.inj h)
    simp [count, n]
  | sort => rfl
  | app _ _ j k =>
    obtain ⟨x,y⟩ := app.inj h
    exact Nat.add_eq_zero_iff.mpr ⟨j w x, k w y⟩
  | lam _ _ j k =>
    obtain ⟨x,y⟩ := lam.inj h
    exact Nat.add_eq_zero_iff.mpr ⟨j w x, k (i := i+1) (fun h => w (Nat.succ.inj h)) y⟩
  | pi _ _ j k =>
    obtain ⟨x,y⟩ := pi.inj h
    exact Nat.add_eq_zero_iff.mpr ⟨j w x, k (i := i+1) (fun h => w (Nat.succ.inj h)) y⟩

theorem preserve (d : Red m n) (h : count i m = 0) : count i n = 0 := by
  let ψ (j : Nat) := if j = i then i+1 else j
  have e : m.ren id = m.ren ψ := by
    rw [ren_as_sub, ren_as_sub]
    exact PredicateUse.agreeExcept h (by intro k g; simp [ψ, g])
  exact missing (ρ := id) (ψ := ψ) (by simp [ψ]) (Thin.through d e)

theorem appendCount (i : Nat) (f : Tm S) (args : List (Tm S)) :
    count i (feed f args) = count i f + (args.map (count i)).sum := by
  induction args generalizing f with
  | nil => simp [feed]
  | cons a rest j => rw [feed, j, count]; simp [Nat.add_assoc]

theorem lowerCount (h : w ∈ args) (i : Nat) : count i w ≤ (args.map (count i)).sum := by
  induction args with
  | nil => cases h
  | cons z rest j =>
    rw [List.map_cons, List.sum_cons]
    cases h with
    | head => exact Nat.le_add_right _ _
    | tail _ g => exact Nat.le_trans (j g) (Nat.le_add_left _ _)

theorem twoEq (m : Tm S) (f g x y : Tm S) (n : count 0 m = 0) (l : count 1 m = 0) :
    m.sub (two f x) = m.sub (two g y) := by
  refine Eq.trans (b := m.sub (two f y)) (PredicateUse.agreeExcept n ?_)
    (PredicateUse.agreeExcept l ?_)
  · rintro (_ | i) h
    · exact (h rfl).elim
    simp only [two, lift, inst_ren_succ]
  · rintro (_ | _ | j) h
    · rfl
    · exact (h rfl).elim
    simp only [two, lift, inst_ren_succ, single]

end FrontierResearch.PredicateHead
