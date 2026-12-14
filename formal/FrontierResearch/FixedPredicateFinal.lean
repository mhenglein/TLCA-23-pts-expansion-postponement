import FrontierResearch.FixedPredicateTests

namespace FrontierResearch.FixedPredicate
open Tm Regular
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules)
open ClosedReturn (Lost)
open HeadCall (Recover)
universe u
variable {S : Type u} {P : Spec S} {e p s t : S} {A C X Y T U f g b c a d m n : Tm S}
  {i j k l lo : Nat}

open PrincipalSupply (WN)
open TwoActual (Six)

/-- A move to any fixed normal declaration, also with subsequent
    exact substitution. No normality requirement on the assignment. -/
theorem weak (r : Rules P e) (s : Six P e lo) (x : R P [] X (sort p)) (n : NF X)
    (k : Red A X) (w : WN m) (y : R P [A] m T) :
    ∃ u U, Red m u ∧ NF u ∧ R P [X] u U ∧ Red T U := by
  obtain ⟨_, l, v⟩ := w
  have d := Subject.narrow (.cons .same k x) (Subject.sound y)
  obtain ⟨_, t, c⟩ := (PrincipalSupply.normal r ((TwoActual.sixth r lo).mpr s)
    (.cons .nil n x) v (Subject.reduction d l)).matched
  obtain ⟨_, b, j⟩ := c.join
  exact ⟨_, _, l, v, .reduce rfl t b, j⟩

theorem weakPlug (r : Rules P e) (s : Six P e lo) (x : R P [] X (sort p)) (n : NF X)
    (k : Red A X) (w : WN m) (y : R P [A] m T) (a : R P [] b X) :
    Recover P [] (m.inst b) := by
  obtain ⟨_, _, l, _, g, _⟩ := weak r s x n k w y
  exact ⟨_, l.sub (Tm.single b), _, instantiate g a⟩

theorem nonNormal (r : Rules P e) (s : Six P e lo) (v : Frame P e A Y C)
    (l : Lost P [Y] C) :
    (¬ WN (shortForm e A Y C)) ∧ (¬ WN (subject e A Y C (var 2))) ∧
      ¬ WN (once e A Y C (var 2)) := by
  have d := TwoActual.noSort.mp l
  obtain ⟨t, _, y⟩ := pointwise r v
  obtain ⟨n, _, u⟩ := normal e
  obtain ⟨_, g, i, _, a⟩ := mono r
  refine ⟨?_, fun w => d (y.2.mp (weakPlug r s (atNew r) n (one e).red w
    (before r v) (typed r))), fun w => d ((unary r v).2.2.mp (weakPlug r s g a
      (monoStep e).red w (oldOnce r v) i))⟩
  intro w
  obtain ⟨_, _, j, _, f, _⟩ := weak r s (fixed r).2.2.2.1 u (simpleOne e).red w
    (beforeShort r v)
  exact d (t.2.mp ⟨_, j, _, f⟩)

end FrontierResearch.FixedPredicate
