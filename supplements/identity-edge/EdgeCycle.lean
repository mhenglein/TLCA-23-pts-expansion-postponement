import EdgePass

namespace FrontierResearch.IdentityEdge
open Tm Regular Root Spines Alternating Pivotal
open FirstGap (Upper Lower)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H)
universe u
variable {S : Type u} {P : Spec S} {e s t : S} {M : Pool S}
  {Γ Δ : List (Tm S)} {ρ : Nat → Nat} {X Y A B T U f d k i m : Tm S} {xs : List (Tm S)}

/-- The only entry outside the lower class allowed before adding the identity. -/
def extra (P : Spec S) (Γ : List (Tm S)) (e : S) (k : Tm S) :=
  add (low P) ⟨Γ, k, K e⟩

theorem first (r : Rules P e) (v : Valid P .only Γ) (u : Upper P Γ k (K e)) :
    F P (extra P Γ e k) (point Γ e) := by
  apply passes r v
  apply accept (e := e)
  · rintro x (l | rfl)
    · exact included P l
    · exact u
  · rintro x (l | rfl)
    · exact .inl l
    · exact .inr rfl

theorem upperI (r : Rules P e) (v : Valid P .only Γ) : high P (point Γ e) :=
  passes r v (accept (e := e) (included P) (fun _ h => .inl h))

theorem triple (r : Rules P e) (v : Valid P .only Γ) (u : Upper P Γ k (K e))
    (a : M ⟨Γ, K e, sort e⟩) (b : M ⟨Γ, k, K e⟩) (c : M (point Γ e)) :
    Spine P (usePool M) Γ (H e) [K e, k, identity e] (sort e) := by
  have ht := anywhere (ClosedReturn.fixed r).2.2.1 v
  have it := anywhere (ClosedReturn.fixed r).2.2.2 v
  have g := atK r v
  refine .cons (.red .refl) (Subject.sound ht) (Subject.sound g) a ?_
  change Spine _ _ _ (pi (K e) ((K e).ren Nat.succ)) _ _
  refine .cons (.red .refl) (Subject.sound (.prod g (.wk g g) (r.rule _))) u.1 b ?_
  rw [inst_ren_succ]
  exact .cons (.red .refl) (Subject.sound g) (Subject.sound it) c (.nil (.red .refl))

theorem run (e : S) (k : Tm S) :
    Red (feed (identity e) [K e, k, identity e]) (app k (identity e)) :=
  .trans (.app (.app .beta .refl) .refl) (.app .beta .refl)

/-- A single test at the literal identity. -/
def Bad (P : Spec S) (Γ : List (Tm S)) (e : S) (k : Tm S) :=
  Valid P .only Γ ∧ Upper P Γ k (K e) ∧ ¬ Handles P Γ (app k (identity e)) (sort e)

theorem last (r : Rules P e) (bad : Bad P Γ e k) :
    ¬ F P (add (extra P Γ e k) (point Γ e)) (point Γ e) := by
  obtain ⟨v, u, n⟩ := bad
  intro t
  apply n
  intro W path
  exact t.2.2.here v (triple r v u (.inl (.inl (smallK r v))) (.inl (.inr rfl))
    (.inr rfl)) ((run e k).trans path)

theorem self (r : Rules P e) (bad : Bad P Γ e k) : Edge P (point Γ e) (point Γ e) := by
  have u := bad.2.1
  refine ⟨extra P Γ e k, fun _ h => .inl h, ?_, upperI r bad.1, first r bad.1 u, last r bad⟩
  rintro x (l | rfl)
  · exact included P l
  · exact u

theorem back (r : Rules P e) (bad : Bad P Γ e k) :
    Edge P ⟨Γ, k, K e⟩ (point Γ e) := by
  obtain ⟨v, u, n⟩ := bad
  apply FirstGap.edge (B := sort e)
  exact ⟨v, u, upperI r v, fun t => n t.empty⟩

theorem refute (p : Edge P (point Γ e) (point Γ e)) : ¬ EP P :=
  fun ep => (endpoints p).1.2 (Alternating.collapse ep (endpoints p).1.1)

end FrontierResearch.IdentityEdge
