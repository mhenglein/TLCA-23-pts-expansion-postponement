import IHeadDiverge

namespace FrontierResearch.IdentityHead
open Tm Regular Root Uniqueness
open Spines (Spine feed renId changeH)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H)
open ClosedWorld (K World Lower Upper)
open TwinStream (Head)
open WeakHead (Step)
universe u
variable {S : Type u} {P : Spec S} {e s : S}
  {Γ Δ : List (Tm S)} {ρ : Nat → Nat} {σ : Nat → Tm S} {j : Nat}
  {X Y A B T U f d k i m n b a : Tm S} {xs : List (Tm S)}

open NormalTelescope (system)

/-- Every pair of raw inputs reaches the same external head. The
    list after it is one fixed expression with the two inputs plugged in. -/
def Fixed (Γ : List (Tm S)) (i : Tm S) :=
  ∃ (j : Nat) (ys : List (Tm S)), (∃ A, Lookup Γ j A) ∧ ∀ X b,
    Head (app (app i X) b) (feed (var j) (ys.map (·.sub (supply X b))))

theorem excluded (r : Rules P e) (d : D P Γ i (H e)) (no : ¬ Returns i) :
    Diverges i ∨ Fixed Γ i := by
  by_cases h : Exposes i
  · exact .inr (((split r d h).resolve_left no).fixed)
  · exact .inl (divergence h)

theorem originalCases (r : Rules P e) (fail : ¬ EP P) (v : Valid P .only Γ)
    (l : FirstGap.Lower P Γ i (H e)) : Diverges i ∨ Fixed Γ i :=
  excluded r (Alternating.openLow P l).1 (fun h => fail (originalEnough r v l h))

theorem worldCases (r : Rules P e) (fail : ¬ EP P) (v : World P Γ)
    (l : Lower P Γ i (H e)) : Diverges i ∨ Fixed Γ i :=
  excluded r (ClosedWorld.openLow P l).typed (fun h => fail (enough r v l h))

def Admitted (P : Spec S) (e : S) (i : Tm S) :=
  FirstGap.Lower P [] i (H e) ∨ Lower P [] i (H e)

theorem admittedType (x : Admitted P e i) : D P [] i (H e) := by
  rcases x with l | l
  · exact (Alternating.openLow P l).1
  · exact (ClosedWorld.openLow P l).typed

theorem fromExposure (r : Rules P e) (x : Admitted P e i) (h : Exposes i) : EP P := by
  have z := (identityIff r (admittedType x)).mp ((closed r (admittedType x)).mp h)
  rcases x with l | l
  · exact originalEnough r (ClosedWorld.empty P).valid l z
  · exact enough r (ClosedWorld.empty P) l z

/-- Failure forbids a single weak-head stopping point, even among
    arbitrary reducts after applying additional untyped arguments. -/
theorem closedFailure (r : Rules P e) (fail : ¬ EP P) (x : Admitted P e i) :
    ¬ Normalizes i ∧ ¬ Exposes i ∧ Diverges i := by
  have no : ¬ Exposes i := fun h => fail (fromExposure r x h)
  exact ⟨fun h => no (fromNormal h), no, divergence no⟩

theorem normal (r : Rules P e) : EP P ↔ ∃ i, Admitted P e i ∧ Normalizes i := by
  refine ⟨fun ep => ?_, ?_⟩
  · exact ⟨identity e, .inr (ClosedWorld.collapse ep (ClosedWorld.upperI r)),
      _, .refl, (ClosedReturn.fixed r).2.1⟩
  · rintro ⟨_, x, h⟩
    exact fromExposure r x (fromNormal h)

theorem stops (r : Rules P e) : EP P ↔ ∃ i, Admitted P e i ∧ Exposes i := by
  constructor
  · intro ep
    obtain ⟨i, l, h⟩ := (normal r).mp ep
    exact ⟨i, l, fromNormal h⟩
  · rintro ⟨_, l, y⟩
    exact fromExposure r l y

theorem globalStops : (∀ (I : Type u) (Q : Spec I), EP Q) ↔
    ∃ i, Admitted system none i ∧ Exposes i :=
  ClosedWorld.globalEP.trans (stops NormalTelescope.rules)

theorem starStops : EP Delay.P ↔ ∃ i, Admitted Delay.P () i ∧ Exposes i :=
  stops NormalTelescope.starRules

end FrontierResearch.IdentityHead
