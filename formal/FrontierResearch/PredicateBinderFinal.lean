import FrontierResearch.PredicateBinderTests

namespace FrontierResearch.PredicateBinder
open Tm Regular
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules system)
open TwoActual (Six)
universe u
variable {S : Type u} {P : Spec S} {e p s t : S} {A L X T I G g d m n : Tm S} {k l lo : Nat}
  {p₀ r y h u w : Tm S}

open PrincipalSupply (WN)

theorem full {G : Prop} (r : Rules P e) (ok : G → EP P)
    (bad : ¬ G → ActualIdentity.Exact P e lo) : Tests P e (fun _ => True) G :=
  tests r (fun h => fullFailure r (bad h)) (fun {_} _ => ⟨trivial, trivial⟩)
    (fun h {_ _} d _ => ContextStep.necessary (ok h) (oldSort r) (newSort r) (one e).red d)
    (fun h {_ _} d _ => ContextStep.necessary (ok h) (mono r).1 (mono r).2.1 (onceStep e).red d)

theorem universal (lo : Nat) :
    Tests system none (fun _ => True) (∀ (I : Type u) (Q : Spec I), EP Q) :=
  full NormalTelescope.rules NormalTelescope.systemEP (ActualIdentity.exactUniversal lo).mp

theorem single (lo : Nat) : Tests Delay.P () (fun _ => True) (EP Delay.P) :=
  full NormalTelescope.starRules id (ActualIdentity.exactSingle lo).mp

theorem weakMove (r : Rules P e) (s : Six P e lo) (x : R P [] X (sort e))
    (n : NF X) (k : Red A X) : Move P A X WN := by
  intro m T y w
  obtain ⟨_, _, l, _, g, _⟩ := FixedPredicate.weak r s x n k w y
  exact ⟨_, l, _, g⟩

theorem weakTests (r : Rules P e) (lo : Nat) : Tests P e WN (Six P e lo) := by
  have bad : ¬ Six P e lo → Failure P e WN := by
    intro h
    obtain ⟨_, _, _, d, n, l⟩ := normalFailure r h
    exact ⟨_, _, _, d, ⟨_, .refl, n⟩, l⟩
  exact tests r bad (fun {_} n => sampleWeak n _)
    (fun s => weakMove r s (newSort r) (normal e).2.2.2 (one e).red)
    (fun s => weakMove r s (mono r).2.1 (mono r).2.2.2.1 (onceStep e).red)

theorem normalTests (r : Rules P e) (lo : Nat) : Tests P e NF (Six P e lo) := by
  have t := weakTests r lo
  exact tests r (normalFailure r) (fun {_} n => sampleNormal n _)
    (fun s {_ _} d n => (t.change.mp s) d ⟨_, .refl, n⟩)
    (fun s {_ _} d n => (t.unary.mp s) d ⟨_, .refl, n⟩)

theorem restriction {G : Prop} (r : Rules P e) (t : Tests P e (fun _ => True) G)
    (lo : Nat) : G ↔ Six P e lo ∧ Compare P e (fun p => ¬ WN p) := by
  constructor
  · intro g
    have h : Compare P e (fun _ => True) := t.compare.mp g
    exact ⟨(weakTests r lo).compare.mpr (fun {_ _ _} d _ => h d trivial),
      fun {_ _ _} d _ => h d trivial⟩
  · rintro ⟨s, h⟩
    apply t.compare.mpr
    intro p₀ I L d _
    by_cases w : WN p₀
    · exact (weakTests r lo).compare.mp s d w
    exact h d w

end FrontierResearch.PredicateBinder
