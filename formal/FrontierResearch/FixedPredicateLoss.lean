import FrontierResearch.FixedPredicateExact

namespace FrontierResearch.FixedPredicate
open Tm Regular
open NormalTelescope (Rules Tel anywhere)
open ClosedReturn (Lost)
open SingleChange (tag)
universe u
variable {S : Type u} {P : Spec S} {e p s t : S} {A B C Y f b : Tm S} {l : Nat}

def request (e : S) (A Y C : Tm S) := tag e (assignment e A Y C) (subject e A Y C (var 2))
def run (e : S) (b : Tm S) := app (lam (old e) b) (actual e)

theorem applyActual (r : Rules P e) (y : R P [old e] b (sort e)) :
    R P [] (run e b) (sort e) := by
  have f := Has.abs y (Has.prod (atOld r) ((valid y).sorts r.ax) (r.rule _))
  exact .app (B := sort e) (.reduce rfl f (.pi (one e).red .refl)) (typed r)

theorem probe (r : Rules P e) (v : Frame P e A Y C) :
    R P [old e] (request e A Y C) (sort e) :=
  PrincipalSupply.write r (before r v)
    (anywhere (assignmentTy r v) (Tel.nil.valid.extend (atOld r)))

theorem loses (r : Rules P e) (v : Frame P e A Y C) (l : Lost P [Y] C) :
    Lost P [new e] (request e A Y C) ∧
    Lost P [] ((request e A Y C).inst (actual e)) := by
  have p := pointwise r v
  constructor
  · apply SingleChange.lost
    intro t
    exact TwoActual.noSort.mp l (p.2.1.2.mp (tagged r (Tel.nil.valid.extend (atNew r)) t))
  · apply SingleChange.lost
    intro t
    rw [request, inst, ActualIdentity.tagSub] at t
    exact TwoActual.noSort.mp l (p.2.2.2.mp (tagged r Tel.nil.valid t))

structure Loss (P : Spec S) (e : S) (b : Tm S) : Prop where
  underOld : R P [old e] b (sort e)
  changed : Lost P [new e] b
  supplied : Lost P [] (b.inst (actual e))
  product : R P [] (pi (old e) b) (sort e)
  call : R P [] (run e b) (sort e)
  productDev : Lost P [] (dev (pi (old e) b))
  callDev : Lost P [] (dev (run e b))

theorem loss (r : Rules P e) (v : Frame P e A Y C) (l : Lost P [Y] C) :
    Loss P e (request e A Y C) := by
  have x := probe r v
  obtain ⟨p, s⟩ := loses r v l
  have y : Lost P [] (pi (new e) (request e A Y C)) := ActualIdentity.loseProduct (atNew r) p
  exact ⟨x, p, s, .prod (atOld r) x (r.rule _), applyActual r x,
    SingleChange.lostRed y (Red.pi .refl (Par.id _).triangle.red),
    SingleChange.lostRed s (Par.beta (A := old e) (.id _) (.id (actual e))).triangle.red⟩

end FrontierResearch.FixedPredicate
