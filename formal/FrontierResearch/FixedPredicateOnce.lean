import FrontierResearch.FixedPredicateUnary

namespace FrontierResearch.FixedPredicate
open Tm Regular
open NormalTelescope (Rules Tel anywhere)
open SingleChange (SomeSort tag)
open ClosedReturn (Lost)
universe u
variable {S : Type u} {P : Spec S} {e p q s t : S} {A C Y g b : Tm S} {j l : Nat}

theorem unary (r : Rules P e) (v : Frame P e A Y C) :
    Exact P [fixedTy e] (once e A Y C (var 2)) (SomeSort P [Y] C) ∧
    Exact P [] ((once e A Y C (var 2)).inst (fixedArg e)) (SomeSort P [Y] C) := by
  have s := (fixed r).2.2.2.1
  obtain ⟨_, p, q, _⟩ := mono r
  constructor
  · apply exactIf (checkNew r v)
    intro h
    have g := Tel.nil.valid.extend p
    exact backOnce r v h g ((v.validAt (g.extend (anywhere s g))).vars (thirdVar p _ _))
  · apply exactIf (checkActual r v)
    intro h
    rw [oncePlug r v]
    exact backOnce r v h Tel.nil.valid (anywhere q (v.validAt (Tel.nil.valid.extend s)))

def body (e : S) (A Y C : Tm S) := tag e (onceTy e A Y C) (once e A Y C (var 2))
def call (e : S) (b : Tm S) := app (lam (requestTy e) b) (fixedArg e)

structure UnaryLoss (P : Spec S) (e : S) (b : Tm S) : Prop where
  underOld : R P [requestTy e] b (sort e)
  changed : Lost P [fixedTy e] b
  supplied : Lost P [] (b.inst (fixedArg e))
  product : R P [] (pi (requestTy e) b) (sort e)
  callTyped : R P [] (call e b) (sort e)
  productDev : Lost P [] (dev (pi (requestTy e) b))
  callDev : Lost P [] (dev (call e b))

theorem unaryLoss (r : Rules P e) (v : Frame P e A Y C) (l : Lost P [Y] C) :
    UnaryLoss P e (body e A Y C) := by
  obtain ⟨u, p, q, _⟩ := mono r
  have x : R P [requestTy e] (body e A Y C) (sort e) :=
    PrincipalSupply.write r (oldOnce r v) (anywhere (onceSorted r v) (Tel.nil.valid.extend u))
  have h := unary r v
  have t : Lost P [fixedTy e] (body e A Y C) :=
    SingleChange.lost (fun j => TwoActual.noSort.mp l (h.1.2.mp
      (tagged r (Tel.nil.valid.extend p) j)))
  have s : Lost P [] ((body e A Y C).inst (fixedArg e)) := by
    apply SingleChange.lost
    intro j
    rw [body, inst, ActualIdentity.tagSub] at j
    exact TwoActual.noSort.mp l (h.2.2.mp (tagged r Tel.nil.valid j))
  have y : Lost P [] (pi (fixedTy e) (body e A Y C)) := ActualIdentity.loseProduct p t
  exact ⟨x, t, s, .prod u x (r.rule _), ActualIdentity.reapply r u x (monoStep e).red q,
    SingleChange.lostRed y (Red.pi .refl (Par.id _).triangle.red),
    SingleChange.lostRed s (Par.beta (A := requestTy e) (.id _) (.id (fixedArg e))).triangle.red⟩

end FrontierResearch.FixedPredicate
