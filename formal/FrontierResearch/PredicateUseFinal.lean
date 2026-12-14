import FrontierResearch.PredicateUseApplication

namespace FrontierResearch.PredicateUse
open Tm Regular
open NormalTelescope (Rules system)
open ClosedReturn (Lost)
open TwinStream (Head)
open TwoActual (Six)
open PredicateBinder (PairData Failure before after normal)
universe u
variable {S : Type u} {P : Spec S} {e p t : S} {L X I G b a d n : Tm S} {j k l lo : Nat}
  {p₀ r y h u w : Tm S}

open PrincipalSupply (WN)

/-- Every failure, including a predicate with no normal form, forces
    an actual occurrence after exposing the outer abstraction. -/
theorem necessary (r : Rules P e) (v : PairData P e p₀ I L) (l : Lost P [] L) :
    ∃ X b, Head p₀ (lam X b) ∧ 0 < count 0 b ∧ ¬ Covered e 0 b ∧
      ¬ Link 0 (b.inst (before e)) (b.inst (after e)) := by
  obtain ⟨_, _, h, _⟩ := inspect v.exposes
  have no := noLink r v l h
  have k : ¬ Covered e 0 _ := fun d => no (d.link r)
  exact ⟨_, _, h, Nat.pos_of_ne_zero (fun y => k (absent y _)), k, no⟩

theorem oneWeak (r : Rules P e) (lo : Nat) :
    ¬ Six P e lo ↔ Failure P e (fun p => WN p ∧ uses p = 1) := by
  constructor
  · intro h
    obtain ⟨_, _, _, d, ⟨x, _, _, n, _, j⟩, l⟩ := (singleRedex r lo).mp h
    exact ⟨_, _, _, d, ⟨⟨_, j.red, n⟩, x⟩, l⟩
  · rintro ⟨_, _, _, d, ⟨w, _⟩, l⟩
    exact (PredicateBinder.weakTests r lo).bad.mpr ⟨_, _, _, d, w, l⟩

theorem full {G : Prop} (t : PredicateBinder.Tests P e (fun _ => True) G)
    (h : ¬ G → Direct P e) :
    (¬ G ↔ Direct P e) ∧ (¬ G ↔ Failure P e (fun p => uses p = 1)) := by
  have a : Direct P e → Failure P e (fun p => uses p = 1) := by
    rintro ⟨_, _, _, _, _, _, n, d, _, _, l⟩
    exact ⟨_, _, _, d, n, l⟩
  have b : Failure P e (fun p => uses p = 1) → ¬ G := by
    rintro ⟨_, _, _, d, _, l⟩
    exact t.bad.mpr ⟨_, _, _, d, trivial, l⟩
  exact ⟨⟨h, b ∘ a⟩, ⟨a ∘ h, b⟩⟩

theorem universal (lo : Nat) :
    let G := ∀ (I : Type u) (Q : Spec I), EP Q
    (¬ G ↔ Direct system none) ∧ (¬ G ↔ Failure system none (fun p => uses p = 1)) :=
  full (PredicateBinder.universal lo)
    (fun k => direct NormalTelescope.rules ((ActualIdentity.exactUniversal lo).mp k))

theorem single (lo : Nat) :
    (¬ EP Delay.P ↔ Direct Delay.P ()) ∧
      (¬ EP Delay.P ↔ Failure Delay.P () (fun p => uses p = 1)) :=
  full (PredicateBinder.single lo)
    (fun k => direct NormalTelescope.starRules ((ActualIdentity.exactSingle lo).mp k))

end FrontierResearch.PredicateUse
