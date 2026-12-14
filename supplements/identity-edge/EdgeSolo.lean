import EdgeCycle

namespace FrontierResearch.IdentityEdge
open Tm Regular Root Spines Alternating Pivotal
open FirstGap (Upper Lower)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H)
universe u
variable {S : Type u} {P : Spec S} {e s t : S} {M : Pool S}
  {Γ Δ : List (Tm S)} {ρ : Nat → Nat} {X Y A B T U f d k i m : Tm S} {xs : List (Tm S)}

/-- An entry is either the identity at H or accepts arbitrary suffixes.
    Repetition of identity consumes two arguments before a recursive call. -/
theorem repeatIdentity (r : Rules P e) (v : Valid P .only Γ) (h : Incl M (high P))
    (q : ∀ ⦃a A⦄, usePool M Γ a A →
      (a = identity e ∧ A = H e) ∨ Test P (usePool M) Γ a A)
    (n : Nat) (l : xs.length ≤ n) (p : Spine P (usePool M) Γ (H e) xs U) :
    Handles P Γ (feed (identity e) xs) U := by
  induction n using Nat.strongRecOn generalizing xs U with
  | ind n ih =>
    cases p with
    | nil c => exact changeH (stableNF (ClosedReturn.fixed r).2.1
        (anywhere (ClosedReturn.fixed r).2.2.2 v)) c
    | @cons _ a A B _ rest _ c _ _ entry tail =>
      obtain ⟨j, w⟩ := Uniqueness.piParts (A := sort e) (B := pi (var 0) (var 1)) c
      have eq : Conv (pi a (a.ren Nat.succ)) (B.inst a) := convSub w (Tm.single a)
      have x : Handles P Γ a (sort e) := changeH ((h entry).2.2.here v).empty j.symm
      cases tail.change eq with
      | nil z =>
        intro V d
        exact expandH (changeH (monomorphic r x) z)
          (show Red (app (identity e) a) (lam a (var 0)) from .beta) d
      | @cons _ b X Y _ more _ y _ _ use finish =>
        obtain ⟨u, t⟩ := Uniqueness.piParts y
        have j' := convSub t (Tm.single b)
        rw [← inst, inst_ren_succ] at j'
        have ending := finish.change (u.symm.trans j')
        have next : Handles P Γ (feed b more) U := by
          rcases q use with ⟨rfl, rfl⟩ | ok
          · exact ih more.length (by simp only [List.length_cons] at l; omega)
              (Nat.le_refl _) ending
          · exact ok ending
        have step : Red (app (app (identity e) a) b) b := .trans (.app .beta .refl) .beta
        intro V d
        exact expandH next (feedRed step more) d

theorem alone (r : Rules P e) (v : Valid P .only Γ) :
    F P (add (low P) (point Γ e)) (point Γ e) := by
  let M := add (low P) (point Γ e)
  have inc : Incl M (high P) := by
    rintro x (u | rfl)
    · exact included P u
    · exact upperI r v
  apply passes r v
  intro Δ a A w entry xs T p
  have q : ∀ ⦃m X⦄, usePool M Δ m X →
      (m = identity e ∧ X = H e) ∨ Test P (usePool M) Δ m X := by
    rintro m X (u | eq)
    · right
      intro args B path W d
      exact (openLow P u).2.2.here w (path.mono (fun y => inc y)) d
    · cases eq
      exact .inl ⟨rfl, rfl⟩
  intro W d
  rcases q entry with ⟨rfl, rfl⟩ | t
  · exact repeatIdentity r w inc q xs.length (Nat.le_refl _) p d
  · exact t p d

theorem forward (r : Rules P e) (bad : Bad P Γ e k) :
    Edge P (point Γ e) ⟨Γ, k, K e⟩ := by
  obtain ⟨v, u, n⟩ := bad
  refine ⟨add (low P) (point Γ e), fun _ h => .inl h, ?_, u, alone r v, ?_⟩
  · rintro x (l | rfl)
    · exact included P l
    · exact upperI r v
  · intro t
    apply n
    intro W path
    exact t.2.2.here v (triple r v u (.inl (.inl (smallK r v))) (.inr rfl)
      (.inl (.inr rfl))) ((run e k).trans path)

end FrontierResearch.IdentityEdge
