import EdgeSolo

namespace FrontierResearch.IdentityEdge
open Tm Regular Root Spines Alternating Pivotal
open FirstGap (Upper Lower)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H)
universe u
variable {S : Type u} {P : Spec S} {e s t : S} {M : Pool S}
  {Γ Δ : List (Tm S)} {ρ : Nat → Nat} {X Y A B T U f d k i m : Tm S} {xs : List (Tm S)}

def both (P : Spec S) (Γ : List (Tm S)) (e : S) (k : Tm S) :=
  add (extra P Γ e k) (point Γ e)

theorem safeK (v : Valid P .only Γ) (u : Upper P Γ k (K e))
    (ok : Handles P Γ (app k (identity e)) (sort e)) :
    Test P (usePool (both P Γ e k)) Γ k (K e) := by
  intro xs T p
  cases p with
  | nil c => exact changeH (u.2.2.here v).empty c
  | @cons _ a A B _ rest _ c dp da use tail =>
    obtain ⟨x, y⟩ := Uniqueness.piParts (A := H e) (B := sort e) c
    have t : Conv (sort e) (B.inst a) := convSub y (Tm.single a)
    rcases use with (l | eq) | eq
    · cases tail with
      | nil z =>
        intro W p'
        exact u.2.2.here v (.cons c dp da l (.nil z)) p'
      | cons z => exact (disjoint (t.trans z)).elim
    · cases eq
      exact (apart x).elim
    · cases eq
      intro W p'
      exact atSort ok (tail.change t) p'

/-- For this particular intermediate pool, a failed test can always
    be witnessed by the same three arguments, in the original context. -/
theorem exactTest (r : Rules P e) (v : Valid P .only Γ) (u : Upper P Γ k (K e)) :
    F P (both P Γ e k) (point Γ e) ↔ Handles P Γ (app k (identity e)) (sort e) := by
  constructor
  · intro t W p
    exact t.2.2.here v (triple r v u (.inl (.inl (smallK r v))) (.inl (.inr rfl))
      (.inr rfl)) ((run e k).trans p)
  intro ok
  let M := both P Γ e k
  have inc : Incl M (high P) := by
    rintro x ((l | rfl) | rfl)
    · exact included P l
    · exact u
    · exact upperI r v
  apply passes r v
  intro Δ a A w entry xs T p
  have q : ∀ ⦃m X⦄, usePool M Δ m X →
      (m = identity e ∧ X = H e) ∨ Test P (usePool M) Δ m X := by
    rintro m X ((l | eq) | eq)
    · right
      intro args B path W d
      exact (openLow P l).2.2.here w (path.mono (fun y => inc y)) d
    · cases eq
      exact .inr (safeK v u ok)
    · cases eq
      exact .inl ⟨rfl, rfl⟩
  intro W d
  rcases q entry with ⟨rfl, rfl⟩ | t
  · exact repeatIdentity r w inc q xs.length (Nat.le_refl _) p d
  · exact t p d

theorem exactFailure (r : Rules P e) (v : Valid P .only Γ) (u : Upper P Γ k (K e)) :
    Bad P Γ e k ↔ ¬ F P (both P Γ e k) (point Γ e) :=
  ⟨last r, fun b => ⟨v, u, fun h => b ((exactTest r v u).mpr h)⟩⟩

end FrontierResearch.IdentityEdge
