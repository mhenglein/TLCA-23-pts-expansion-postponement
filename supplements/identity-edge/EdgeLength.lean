import EdgeCriterion

namespace FrontierResearch.IdentityEdge
open Tm Regular Root Spines Alternating Pivotal
open FirstGap (Upper Lower)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H)
universe u
variable {S : Type u} {P : Spec S} {e s t : S} {M : Pool S}
  {Γ Δ : List (Tm S)} {ρ : Nat → Nat} {X Y A B T U f d k i m : Tm S} {xs : List (Tm S)}

/-- No list of length zero, one or two can fail at the identity,
    even when every argument is from the entire upper class. -/
theorem short (r : Rules P e) (v : Valid P .only Γ)
    (p : Spine P (Upper P) Γ (H e) xs T) (l : xs.length ≤ 2) :
    Handles P Γ (feed (identity e) xs) T := by
  cases p with
  | nil c => exact changeH (stableNF (ClosedReturn.fixed r).2.1
      (anywhere (ClosedReturn.fixed r).2.2.2 v)) c
  | @cons _ a A B _ rest _ c _ _ entry tail =>
    obtain ⟨j, w⟩ := Uniqueness.piParts (A := sort e) (B := pi (var 0) (var 1)) c
    have eq : Conv (pi a (a.ren Nat.succ)) (B.inst a) := convSub w (Tm.single a)
    have x : Handles P Γ a (sort e) := changeH (entry.2.2.here v).empty j.symm
    cases tail.change eq with
    | nil z =>
      intro V d
      exact expandH (changeH (monomorphic r x) z)
        (show Red (app (identity e) a) (lam a (var 0)) from .beta) d
    | @cons _ b X Y _ more _ y _ _ use finish =>
      obtain ⟨u, t⟩ := Uniqueness.piParts y
      have j' := convSub t (Tm.single b)
      rw [← inst, inst_ren_succ] at j'
      have step : Red (app (app (identity e) a) b) b := .trans (.app .beta .refl) .beta
      cases finish with
      | nil q =>
        intro V d
        exact expandH (changeH (use.2.2.here v).empty (u.symm.trans (j'.trans q))) step d
      | cons => simp only [List.length_cons] at l; omega

def Miss (P : Spec S) (e : S) (n : Nat) :=
  ∃ Γ xs T, Valid P .only Γ ∧ Spine P (Upper P) Γ (H e) xs T ∧ xs.length = n ∧
    ¬ Handles P Γ (feed (identity e) xs) T

theorem minimum (r : Rules P e) {n : Nat} (h : Miss P e n) : 3 ≤ n := by
  obtain ⟨_, _, _, v, p, rfl, x⟩ := h
  exact Nat.le_of_not_gt (fun l => x (short r v p (by omega)))

theorem threeIff (r : Rules P e) : (¬ EP P) ↔ Miss P e 3 := by
  constructor
  · intro n
    obtain ⟨Γ, k, v, u, h⟩ := (failure r).mp n
    refine ⟨Γ, _, _, v, triple (M := high P) r v u (included P (smallK r v)) u
      (upperI r v), rfl, ?_⟩
    intro z
    apply h
    intro V p
    exact z ((run e k).trans p)
  · rintro ⟨Γ, _, _, v, p, _, x⟩ ep
    apply x
    intro V d
    exact (openLow P ((gap r).mp ep Γ v)).2.2.here v p d

end FrontierResearch.IdentityEdge
