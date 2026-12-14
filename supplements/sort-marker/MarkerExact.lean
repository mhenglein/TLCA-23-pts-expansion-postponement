import MarkerRead

namespace FrontierResearch.SortMarker
open Tm Regular Uniqueness OneEntry OneEntry.Label
open OneEntry.Identity (Q Rules Answer)
open ExtraArgument.Fixed (q NF)
open Guard (Clean Old changeSort back)

variable {X Y Z : OneEntry.Term} {x y f t : TermM}

theorem narrow {s : Label} (h : R Q [] X (sort a)) (d : Red X Y)
    (u : R Q [] Y (sort s)) (r : Rules s b b) : s = b := by
  have j := Same.kinds u (Subject.reduction (Subject.sound h) d)
  cases r with
  | keep z =>
    cases z with
    | right => exact False.elim ((j.mp trivial) : False)
    | inner => rfl

theorem domainB (u : R Q [] X (sort a)) (d : Red (liftOld X) x)
    (g : R M [] (pi x bTerm) bTerm) : Answer X := by
  obtain ⟨_, _, l, k, r⟩ := Pair.form g
  cases bOnly k
  obtain ⟨s, _, rfl, h, y⟩ := inside d l
  cases narrow u h y r
  exact ⟨_, h, y⟩

theorem onceAnswer (u : R Q [] X (sort a))
    (h : R M [] (once (liftOld X)) (pi y bTerm)) : Answer X := by
  obtain ⟨_, _, d, _, e, g⟩ := fromOnce h
  cases e
  exact domainB u d g

theorem twiceAnswer (u : R Q [] X (sort a)) (h : R M [] (twice (liftOld X) t) bTerm) :
    Answer X := by
  obtain ⟨_, _, f, _, r⟩ := Pair.appInv h
  obtain ⟨_, p, d, _, rfl, g⟩ := fromOnce f
  change Red (sort p) bTerm at r
  cases r.fromSort
  exact domainB u d g

theorem pointwise (u : R Q [] X (sort a)) : R M [] (probe X) bTerm ↔ Answer X :=
  ⟨twiceAnswer u, restore u⟩

theorem onceIff (u : R Q [] X (sort a)) :
    (∃ y, R M [] (once (liftOld X)) (pi y bTerm)) ↔ Answer X := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_, h⟩
    exact onceAnswer u h
  · rintro ⟨_, d, v⟩
    exact ⟨_, reach (keep u) (keep v) (Guard.reduces some d)⟩

end FrontierResearch.SortMarker
