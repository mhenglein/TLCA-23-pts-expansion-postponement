import FrontierResearch.TwoActualLoss

namespace FrontierResearch.TwoActual
open Tm Regular
open NormalTelescope (prod seven)
open ClosedReturn (Lost)
open SingleChange (SomeSort)
open Delay (advance)
open LambdaInput (Cofinal)
universe u
variable {S : Type u} {P : Spec S} {Z : List (Tm S)} {e p s t : S} {E g a d n w : Tm S}
  {σ : Nat → Tm S} {k l lo : Nat}

/-- Once round six succeeds, seven and eight succeed too. Starting
    at round seven the remaining test is exactly a shift of the core. -/
theorem Input.after (v : Input P e Z E σ) (k : Nat)
    (h : R P [] (advance 6 (sample e lo Z E σ)) (sort e)) :
    (R P [] (advance (7+k) (sample e lo Z E σ)) (sort e) ↔
      ∃ p, R P [] (advance k (core Z E σ)) (sort p)) ∧
    (Lost P [] (advance (7+k) (sample e lo Z E σ)) ↔
      Lost P [] (advance k (core Z E σ))) := by
  have s := (v.atSix lo).mp h
  rw [show 7+k = 6+(k+1) by omega, v.round, v.loss, show advance (k+1) (stage e Z E σ) = advance k (core Z E σ) by rw [advance, v.seven]]
  exact ⟨and_iff_left s, or_iff_left (fun l => (noSort.mp l) s)⟩

theorem Input.missNine (v : Input P e Z E σ)
    (h : R P [] (advance 6 (sample e lo Z E σ)) (sort e))
    (n : ¬ R P [] (advance 9 (sample e lo Z E σ)) (sort e)) :
    DependentDomain.MissSecond P Z σ E := by
  obtain ⟨g, u⟩ := ClosedReturn.runTyped v.rules v.tel v.args
  have t : ClosedReturn.Data P e (prod Z (sort e)) (ClosedReturn.run Z σ)
      (NormalTelescope.abs Z E) := ⟨v.base, g, v.fn, u, v.tel.normalAbs v.normal⟩
  apply DependentDomain.sixMiss v.rules v.tel v.args t
  rw [DependentDomain.sixEq v.rules t]
  exact fun d => n ((v.after 2 h).1.mpr ⟨_, d⟩)

theorem Input.missSix (v : Input P e Z E σ) (h : Lost P [] (E.sub σ)) (lo : Nat) :
    DependentDomain.MissSecond P (TwoActual.pair e Z E) (TwoActual.args e (prod Z E))
      (TwoActual.content e lo Z E σ) :=
  DependentDomain.sixMiss v.rules v.pair v.supply (v.data lo)
    ((v.sixLoss lo).mpr h .refl e)

/-- No sorting eventually is a statement about a particular round,
    without a promised computable bound on the later index. -/
theorem Input.split (v : Input P e Z E σ) (lo : Nat) :
    (¬ Cofinal P [] (E.sub σ)) ↔
      Lost P [] (advance 6 (sample e lo Z E σ)) ∨
      ((∀ k, k ≤ 8 → R P [] (advance k (sample e lo Z E σ)) (sort e)) ∧
        ∃ k, 9 ≤ k ∧ Lost P [] (advance k (sample e lo Z E σ))) := by
  rw [← v.cofinal lo]
  constructor
  · intro d
    by_cases y : SomeSort P [] (E.sub σ)
    · have h : ∀ k, k ≤ 8 → R P [] (advance k (sample e lo Z E σ)) (sort e) := by
        intro k l
        by_cases w : k ≤ 5
        · exact ClosedReturn.firstFive v.rules (v.data lo) k w
        rw [show k = 6+(k-6) by omega]
        exact (v.three lo _ (by omega)).mpr y
      obtain ⟨k, u⟩ := ClosedReturn.escape d
      exact .inr ⟨h, k, Nat.lt_of_not_ge fun l => u .refl _ (h k l), u⟩
    exact .inl ((v.sixLoss lo).mpr (noSort.mpr y))
  · rintro (u | ⟨_, k, _, u⟩) d
    · exact (noSort.mp u) (d (Budget.later (Nat.zero_le 6) _))
    exact (noSort.mp u) (d (Budget.later (Nat.zero_le k) _))

end FrontierResearch.TwoActual
