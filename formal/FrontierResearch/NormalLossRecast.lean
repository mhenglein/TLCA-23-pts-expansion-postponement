import FrontierResearch.NormalLossLift

namespace FrontierResearch.NormalLoss
open Tm Regular
open NormalTelescope (tail dummy dummySort)
open TwoActual (Input)
open ClosedReturn (Lost)
universe u
variable {S : Type u} {P : Spec S} {Z : List (Tm S)} {e p t : S}
  {A L X U E g b c a d n z : Tm S} {σ τ : Nat → Tm S} {l : Nat}

/-- Both domain sortings are specified. The recovered codomain sort is free. -/
structure Pinned (P : Spec S) (e : S) (Z : List (Tm S)) (A E : Tm S) (σ : Nat → Tm S) :
    Prop where
  formal : R P Z A (sort e)
  instanceAt : ∃ X U t, Red (A.sub (tail σ)) X ∧ Red (E.sub (lift (tail σ))) U ∧
    R P [] X (sort e) ∧ R P [X] U (sort t)

theorem pin (v : Input P e (A :: Z) E σ) (p : PrefixSorted P A E σ)
    (a : Tm S) :
    Pinned P e Z (dummy e A) (change e E) (prepend e a (tail σ)) := by
  obtain ⟨X, U, _, t, l, g, x, z, _⟩ := extract v p
  obtain ⟨_, d⟩ := domain (inputPrefix v).typed
  refine ⟨dummySort v.rules d, dummy e X, change e U, t, ?_, ?_,
    dummySort v.rules x, useTyped v.rules x z⟩
  · rw [dummy, NormalTelescope.arrSub]
    exact .pi .refl (l.ren _)
  · rw [commute]
    exact g.sub _

theorem recast (v : Input P e (A :: Z) E σ) (p : PrefixSorted P A E σ)
    (l : Lost P [] (E.sub σ)) :
    ∃ τ, Input P e (dummy e A :: Z) (change e E) τ ∧
      Pinned P e Z (dummy e A) (change e E) τ ∧ Lost P [] ((change e E).sub τ) := by
  obtain ⟨_, ⟨_, y⟩, c, L, b, _, rfl, n, x, h⟩ := SingleChange.closedDrop v.args p l
  cases v.tel with
  | cons z w d =>
    have t := extend v.rules v.args.older (Has.abs x y) y n c
    refine ⟨_, ⟨v.rules, .cons z (.pi .sort (w.ren _)) (dummySort v.rules d),
      useTyped v.rules d v.typed, useNormal v.normal e, t⟩, pin v p (lam L b), pull h e⟩

end FrontierResearch.NormalLoss
