import FrontierResearch.TwoActualShift

namespace FrontierResearch.TwoActual
open Tm Regular
open ClosedReturn (Lost)
open SingleChange (SomeSort)
open Delay (advance)
open LambdaInput (Cofinal)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e t : S} {T E g c d w : Tm S}
  {σ : Nat → Tm S} {k lo : Nat}

theorem noSort : Lost P Γ T ↔ ¬ SomeSort P Γ T :=
  ⟨fun d ⟨_, _, k, x⟩ => d k _ x, SingleChange.lost⟩

theorem Input.sixLoss (v : Input P e Z E σ) (lo : Nat) :
    Lost P [] (advance 6 (sample e lo Z E σ)) ↔ Lost P [] (E.sub σ) := by
  rw [noSort, noSort, v.belowSix]

theorem Input.loss (v : Input P e Z E σ) (lo k : Nat) :
    Lost P [] (advance (6+k) (sample e lo Z E σ)) ↔
    Lost P [] (advance k (stage e Z E σ)) ∨ Lost P [] (E.sub σ) := by
  rw [noSort, noSort, noSort, v.later]
  constructor
  · intro h
    by_cases t : SomeSort P [] (E.sub σ)
    · exact .inl fun w => h ⟨w, t⟩
    exact .inr t
  · rintro (g | g) ⟨x, y⟩
    · exact g x
    exact g y

theorem Input.pull (v : Input P e Z E σ) (w : Cofinal P [] (sample e lo Z E σ)) :
    Cofinal P [] (E.sub σ) := by
  have h : Cofinal P [] (advance 6 (sample e lo Z E σ)) := w.red (Budget.later (Nat.zero_le 6) _)
  rw [v.six] at h
  intro T d
  exact v.readLater (v.ends.trans d) (h (boxRed (v.ends.trans d) .refl))

theorem Input.push (v : Input P e Z E σ) (w : Cofinal P [] (E.sub σ)) (lo : Nat) :
    Cofinal P [] (sample e lo Z E σ) := by
  have c := w.back v.ends
  apply Classical.byContradiction
  intro g
  obtain ⟨k, h⟩ := ClosedReturn.escape g
  obtain ⟨_, _, d, y⟩ := (v.later lo k).mpr
    ⟨c (Budget.later (Nat.zero_le k) _), w .refl⟩
  exact h ((Budget.later (by omega : k ≤ 6+k) _).trans d) _ y

theorem Input.cofinal (v : Input P e Z E σ) (lo : Nat) :
    Cofinal P [] (sample e lo Z E σ) ↔ Cofinal P [] (E.sub σ) :=
  ⟨v.pull, fun h => v.push h lo⟩

def eligible (P : Spec S) (e : S) (lo : Nat) (Z : List (Tm S)) (E : Tm S)
    (σ : Nat → Tm S) :=
  ClosedReturn.Eligible P e (domain e Z E) (run e Z E) (fn e lo Z E σ)

theorem Input.narrow (v : Input P e Z E σ) (h : ¬ Cofinal P [] (E.sub σ)) (lo : Nat) :
    eligible P e lo Z E σ := by
  have d := v.data lo
  have w : ClosedReturn.Miss P e (domain e Z E) (run e Z E) (TwoActual.fn e lo Z E σ) := by
    refine ⟨d, fun c => h (v.pull (lo := lo) ?_)⟩
    apply c.back
    exact ClosedReturn.reveal _ _ _ _
  exact ClosedReturn.eligible (v.long lo).shape (ClosedReturn.Miss.failure v.rules w)

end FrontierResearch.TwoActual
