import MarkerShell

namespace FrontierResearch.SortMarker
open Tm Regular Uniqueness OneEntry OneEntry.Label
open OneEntry.Identity (Q Rules Answer)
open ExtraArgument.Fixed (q NF)
open Guard (Clean Old changeSort back)

universe u
variable {X : OneEntry.Term} {i : L} {I J : L1}

theorem terminal (z : M.ax Q0 i) : False := by
  cases i with
  | none => exact z
  | some p =>
    change Ax (old q) p at z
    cases z with
    | keep k => exact ExtraArgument.Fixed.gate.terminal k

/-- The tag has three axioms. One assignment is inactive, so it
    cannot already be the result sort of the probe application. -/
theorem probeSort (h : R M [] (probe X) (sort i)) : i = none ∨ i = B0 := by
  have d := Subject.sound h
  have z := SortPaths.active (m := once (liftOld X)) (n := witness (liftOld X)) d
  cases view (Subject.reduction d (returns _ _)) with
  | ax r e =>
    cases sortEq e
    change Row i at r
    cases r with
    | self => exact .inl rfl
    | useB => exact .inr rfl
    | useQ =>
      obtain ⟨_, _, _, ax, _⟩ := z
      exact (terminal ax).elim

theorem original (u : R N [] (annotation X) (sort I)) (r : N.rule I b1 J) :
    R M [] (probe X) bTerm := by
  obtain ⟨c, d⟩ := reflect none u (by intro _ z; cases z) (Guard.cleanUp (probe X))
  cases I with
  | none => exact (c rfl).elim
  | some p =>
    change R M [] (back none (Guard.up (probe X))) (sort p) at d
    rw [Guard.backUp] at d
    rcases probeSort d with rfl | rfl
    · cases J <;> exact False.elim r
    · exact d

theorem iffProbe (X : OneEntry.Term) :
    R N [] (shell (annotation X)) (sort b1) ↔ R M [] (probe X) bTerm := by
  constructor
  · intro h
    obtain ⟨_, _, z, r⟩ := readShell h
    exact original z r
  · exact fun h => late (normalAnnotation X) (keep h)

theorem exactShell (x : R Q [] X (sort a)) :
    R N [] (shell (annotation X)) (sort b1) ↔ Answer X :=
  (iffProbe X).trans (pointwise x)

/-- All the variability is in a single annotation. Its own normal
    form is specified. The argument and body are the same fixed sort. -/
def One :=
  ∀ ⦃A⦄, Red A (sort m1) → R N [] (shell A) g →
    D N [] (shell A) (sort b1) → R N [] (shell A) (sort b1)

theorem testOfOne (h : One) : Test := by
  intro X u d
  have r := normalAnnotation X
  exact (iffProbe X).mp (h r (early r (keep (initial u))) (request r (keep d)))

theorem oneCriterion : (∀ (S : Type u) (P : Spec S), EP P) ↔ One := by
  refine ⟨?_, fun h => criterion.mpr (testOfOne h)⟩
  intro ep _ _ z d
  exact byEP (HeadCall.universal.{0}.mpr (HeadCall.universal.mp ep) _ N) z d

end FrontierResearch.SortMarker
