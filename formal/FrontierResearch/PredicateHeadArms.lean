import FrontierResearch.PredicateHeadShift

namespace FrontierResearch.PredicateHead
open Tm Regular
open NormalTelescope (Rules Tel dummy closed dummySort)
open HeadCall (Recover)
open FirstGap (Upper)
open TwinStream (Head)
open PredicateBinder (before after delay testTy predicate family)
open ClosedReturn (Lost)
open ActualIdentity (ident Crossing)
universe u
variable {S : Type u} {P : Spec S} {e p q s t : S} {C X Y T U V W F : Tm S}
  {u v a d f g h m n r w y z : Tm S} {j k l : Nat}

def trial (e : S) (X Y C W : Tm S) := predicate e W (family e X C) (ident Y)

theorem arms (r : Rules P e) (h : Crossing P e Y C X V) (j : Red X W) :
    Head (app (trial e X Y C W) (before e)) (dummy e (C.inst (delay W (ident Y)))) ∧
    Head (app (trial e X Y C W) (after e)) (dummy e (C.inst (ident Y))) := by
  obtain ⟨_, k⟩ := h.rest
  have w := (ActualIdentity.Route.step (F := fun a => R P [] a (sort e)) h.first h.step k).all j
  have f := PredicateBinder.familyTy r h.first h.body
  have y := ActualIdentity.identity r h.domain
  have g (a : Tm S) := PredicateBinder.expose w (Has.reduce rfl f (.pi j .refl)) a (ident Y)
  simp only [inst, closed y] at g
  exact ⟨(g _).trans ((PredicateBinder.deferred _ _ _ _).trans (PredicateBinder.headDummy _ _ _ _)),
    (g _).trans ((PredicateBinder.immediate _ _ _ _).trans (PredicateBinder.headDummy _ _ _ _))⟩

theorem noResult (r : Rules P e) (h : Head m (dummy e T)) (g : Lost P [] T) :
    ¬ ∃ U, Red m (dummy e U) ∧ ∃ s, R P [] U (sort s) := by
  rintro ⟨_, v, _, d⟩
  exact TwoActual.noSort.mp g (SingleChange.stripDummy Tel.nil.valid
    ⟨_, _, h.factor v, dummySort r d⟩)

theorem noPredicate (r : Rules P e) (h : Crossing P e Y C X V) (W : Tm S) :
    ¬ Recover P [] (dev (trial e X Y C W)) ∧
    ¬ SoundBelow P [] (trial e X Y C W) ∧ ¬ Upper P [] (trial e X Y C W) (testTy e) := by
  obtain ⟨u, y⟩ := cut r h W (ident Y)
  have n := bad h W (ident Y)
  have d : ¬ SoundBelow P [] (trial e X Y C W) := fun t => n (t u.red)
  refine ⟨?_, d, ?_⟩
  · rintro ⟨_, a, w⟩
    exact n ⟨_, y.triangle.red.trans a, w⟩
  intro z
  apply d
  intro m l
  obtain ⟨_, _, p, _, q⟩ := (z.2.2.here Tel.nil.valid).empty l
  exact ⟨_, p, _, q⟩

end FrontierResearch.PredicateHead
