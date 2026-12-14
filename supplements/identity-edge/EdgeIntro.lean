import EdgeLength

namespace FrontierResearch.IdentityEdge
open Tm Regular Root Spines Alternating Pivotal
open FirstGap (Upper Lower)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H)
universe u
variable {S : Type u} {P : Spec S} {e s t : S} {M : Pool S}
  {Γ Δ : List (Tm S)} {ρ : Nat → Nat} {X Y A B T U f d k i m : Tm S} {xs : List (Tm S)}

/-- The body succeeds after every lower substitution, including those
    in a future context. The last substitution of identity must fail. -/
def Separates (P : Spec S) (Γ : List (Tm S)) (e : S) (b : Tm S) :=
  R P (H e :: Γ) b (sort e) ∧
  (∀ ⦃Δ ρ i⦄, Future P Γ Δ ρ → Lower P Δ i (H e) →
    Handles P Δ ((b.ren (under ρ)).inst i) (sort e)) ∧
  ¬ Handles P Γ (b.inst (identity e)) (sort e)

theorem introOfBad (r : Rules P e) (h : Bad P Γ e k) :
    ∃ b, Red k (lam (H e) b) ∧ Separates P Γ e b := by
  obtain ⟨_, _, rf⟩ := GapTerm.expose (endpoints (back r h)).1
  obtain ⟨v, u, no⟩ := h
  obtain ⟨nf, _, _, id⟩ := ClosedReturn.fixed r
  obtain ⟨_, b, _, _, _, l, w, t, c, q, y, _, _⟩ :=
    Functions.matchBinder (A := H e) (B := sort e) (u.2.2.here v).empty rf
      (anywhere id v) .refl
  cases nf.frozen w
  cases c.fromSort
  have reach : Red k (lam (H e) b) := rf.trans (.lam l t)
  refine ⟨b, reach, .reduce rfl y q, ?_, ?_⟩
  · intro Δ ρ i f a V p
    have g := Subject.sound (atK r f.valid)
    have path : Spine P (Lower P) Δ (K e) [i] (sort e) :=
      .cons (.red .refl) g (openLow P a).1 a (.nil (.red .refl))
    exact u.2.2 f path ((Red.app (reach.ren ρ) .refl).trans (.trans .beta p))
  · intro x
    apply no
    intro W p
    exact expandH x ((Red.app reach .refl).trans .beta) p

theorem badOfIntro {b : Tm S} (r : Rules P e) (h : Separates P Γ e b) :
    Bad P Γ e (lam (H e) b) := by
  obtain ⟨d, u, n⟩ := h
  obtain ⟨_, x⟩ := ProductHead.previous d
  refine ⟨valid x, bindUpper r (Subject.sound x) (Subject.sound d) ?_ u, ?_⟩
  · intro Δ ρ w V p
    change Red (H e) V at p
    cases (ClosedReturn.fixed r).1.frozen p
    exact ⟨_, _, .refl, w.only x⟩
  · intro h
    apply n
    intro V p
    exact h (.trans .beta p)

theorem typed {b : Tm S} (r : Rules P e) (h : Separates P Γ e b) :
    R P Γ (lam (H e) b) (K e) ∧
    R P Γ (app (lam (H e) b) (identity e)) (sort e) ∧
    R P Γ (b.inst (identity e)) (sort e) := by
  have v := (badOfIntro r h).1
  have i := anywhere (ClosedReturn.fixed r).2.2.2 v
  have d : R P Γ (lam (H e) b) (K e) := .abs h.1 (atK r v)
  exact ⟨d, .app (B := sort e) d i, instantiate h.1 i⟩

theorem separation (r : Rules P e) : (¬ EP P) ↔ ∃ Γ b, Separates P Γ e b := by
  rw [failure r]
  constructor
  · rintro ⟨Γ, _, h⟩
    obtain ⟨_, _, q⟩ := introOfBad r h
    exact ⟨Γ, _, q⟩
  · rintro ⟨Γ, _, h⟩
    exact ⟨Γ, _, badOfIntro r h⟩

end FrontierResearch.IdentityEdge
