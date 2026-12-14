import FrontierResearch.FixedPredicateLoss

namespace FrontierResearch.FixedPredicate
open Tm Regular
open NormalTelescope (Rules)
open SingleChange (SomeSort Trial)
open ClosedReturn (Lost)
open HeadCall (Recover)
universe u
variable {S : Type u} {P : Spec S} {e s t : S} {A C X Y T g b c d m : Tm S} {l : Nat}

/-- In the restricted instance both h and the inserted term occur
    just once in the subject. No upper bound on the data A, Y, C. -/
def Failure (P : Spec S) (e : S) :=
  ∃ A Y C, Frame P e A Y C ∧ Lost P [Y] C ∧
    R P [simpleOld e] (shortForm e A Y C) (result e A Y C) ∧
    (¬ Recover P [simple e] (shortForm e A Y C)) ∧
    R P [old e] (subject e A Y C (var 2)) (assignment e A Y C) ∧
    (¬ Recover P [new e] (subject e A Y C (var 2))) ∧
    (¬ Recover P [] ((subject e A Y C (var 2)).inst (actual e))) ∧
    Loss P e (request e A Y C)

theorem force (r : Rules P e) (t : Trial P e) : Failure P e := by
  obtain ⟨_, _, _, v, l⟩ := source r t
  have d := TwoActual.noSort.mp l
  obtain ⟨s, x, y⟩ := pointwise r v
  exact ⟨_, _, _, v, l, beforeShort r v, fun g => d (s.2.mp g), before r v,
    fun g => d (x.2.mp g), fun g => d (y.2.mp g), loss r v l⟩

def Move (P : Spec S) (X Y : Tm S) :=
  ∀ {m T}, R P [X] m T → Recover P [Y] m

def Plug (P : Spec S) (e : S) :=
  ∀ {m T}, R P [old e] m T → Recover P [] (m.inst (actual e))

def Products (P : Spec S) (e : S) :=
  ∀ {m}, R P [] (pi (old e) m) (sort e) → SomeSort P [] (dev (pi (old e) m))

def Calls (P : Spec S) (e : S) :=
  ∀ {m}, R P [] (run e m) (sort e) → SomeSort P [] (dev (run e m))

theorem shortTest (r : Rules P e) (ep : EP P) : Move P (simpleOld e) (simple e) :=
  fun d => ContextStep.necessary ep (fixed r).2.2.2.2 (fixed r).2.2.2.1 (simpleOne e).red d

theorem changeTest (r : Rules P e) (ep : EP P) : Move P (old e) (new e) :=
  fun d => ContextStep.necessary ep (atOld r) (atNew r) (one e).red d

theorem Move.plug (r : Rules P e) (h : Move P (old e) (new e)) : Plug P e := by
  intro m T d
  obtain ⟨_, u, _, v⟩ := h d
  exact ⟨_, u.sub (single _), _, instantiate v (typed r)⟩

theorem Failure.impossible (w : Failure P e) :
    ¬ (Move P (simpleOld e) (simple e) ∨ Move P (old e) (new e) ∨
      Plug P e ∨ Products P e ∨ Calls P e) := by
  obtain ⟨_, _, _, _, _, x, b, y, c, d, l⟩ := w
  rintro (h|h|h|h|h)
  · exact b (h x)
  · exact c (h y)
  · exact d (h y)
  · exact TwoActual.noSort.mp l.productDev (h l.product)
  · exact TwoActual.noSort.mp l.callDev (h l.call)

theorem Failure.notEP (r : Rules P e) (v : Failure P e) : ¬ EP P :=
  fun h => v.impossible (.inl (shortTest r h))

end FrontierResearch.FixedPredicate
