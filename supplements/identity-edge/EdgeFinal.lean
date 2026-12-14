import EdgeIntro

namespace FrontierResearch.IdentityEdge
open Tm Regular Root Spines Alternating Pivotal
open FirstGap (Upper Lower)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H)
universe u
variable {S : Type u} {P : Spec S} {e s t : S} {M : Pool S}
  {Γ Δ : List (Tm S)} {ρ : Nat → Nat} {X Y A B T U f d k i m : Tm S} {xs : List (Tm S)}

open NormalTelescope (system)

/-- The identity self-edge has one extra entry before adding the
    identity. Both endpoints also point to one another. -/
structure Pattern (P : Spec S) (Γ : List (Tm S)) (e : S) (b : Tm S) : Prop where
  valid : Valid P .only Γ
  split : Separates P Γ e b
  upper : Upper P Γ (lam (H e) b) (K e)
  left : F P (extra P Γ e (lam (H e) b)) (point Γ e)
  right : F P (add (low P) (point Γ e)) (point Γ e)
  joint : ¬ F P (both P Γ e (lam (H e) b)) (point Γ e)
  loop : Edge P (point Γ e) (point Γ e)
  toFn : Edge P (point Γ e) ⟨Γ, lam (H e) b, K e⟩
  fromFn : Edge P ⟨Γ, lam (H e) b, K e⟩ (point Γ e)

theorem pattern (r : Rules P e) : (¬ EP P) ↔ ∃ Γ b, Pattern P Γ e b := by
  constructor
  · intro h
    obtain ⟨Γ, b, y⟩ := (separation r).mp h
    have u := badOfIntro r y
    exact ⟨Γ, b, u.1, y, u.2.1, first r u.1 u.2.1, alone r u.1, last r u,
      self r u, forward r u, back r u⟩
  · rintro ⟨_, _, p⟩
    exact refute p.loop

structure Result (P : Spec S) (e : S) (G : Prop) : Prop where
  accept : G ↔ Accepts P e
  lower : G ↔ ∀ Γ, Valid P .only Γ → low P (point Γ e)
  graph : G ↔ ∀ Γ, ¬ Edge P (point Γ e) (point Γ e)
  separate : (¬ G) ↔ ∃ Γ b, Separates P Γ e b
  exact : (¬ G) ↔ ∃ Γ b, Pattern P Γ e b
  three : (¬ G) ↔ Miss P e 3
  least : ∀ n, Miss P e n → 3 ≤ n

theorem result {G : Prop} (r : Rules P e) (eq : G ↔ EP P) : Result P e G :=
  ⟨eq.trans (criterion r), eq.trans (gap r), eq.trans (graph r),
   (not_congr eq).trans (separation r), (not_congr eq).trans (pattern r),
   (not_congr eq).trans (threeIff r), fun _ => minimum r⟩

theorem fixed (r : Rules P e) : Result P e (EP P) := result r Iff.rfl

theorem universal : Result system none (∀ (I : Type u) (Q : Spec I), EP Q) :=
  result NormalTelescope.rules ⟨NormalTelescope.systemEP,
    fun h => ClosedReturn.universal.mpr (ClosedReturn.necessary h)⟩

theorem single : Result Delay.P () (EP Delay.P) := fixed NormalTelescope.starRules

end FrontierResearch.IdentityEdge
