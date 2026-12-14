import FrontierResearch.PredicateHeadProduct

namespace FrontierResearch.PredicateHead
open Tm Regular
open NormalTelescope (Rules)
open Spines (feed)
open TwinStream (Head)
open PredicateBinder (PairData before after delay)
open PredicateUse (Link)
open ClosedReturn (Lost)
open FixedPredicate (two)
universe u
variable {S : Type u} {P : Spec S} {e p t : S} {A L X I F : Tm S}
  {p₀ u v a b f g h m r w x y z : Tm S} {args rest : List (Tm S)} {σ τ : Nat → Tm S}
  {i j k : Nat}

def left (e : S) (X a : Tm S) :=
  two (before e) (delay (X.inst (before e)) (a.inst (before e)))
def right (e : S) (a : Tm S) := two (after e) (a.inst (after e))

theorem enter (h : Head f (lam A b)) (u y : Tm S) :
    Head (app (f.inst u) y) (b.sub (two u y)) := by
  have g := HeadFrame.mapHead h (single u)
  refine (g.left _).trans (.cons .root ?_)
  rw [inst, sub_sub]
  exact .nil

theorem Top.immediateBody (h : Top e p₀ X F a) (k : Head F (lam A b)) :
    Head (app p₀ (after e)) (b.sub (right e a)) :=
  h.imm.trans (enter k _ _)

theorem Top.deferredBody (h : Top e p₀ X F a) (k : Head F (lam A b)) :
    Head (app p₀ (before e)) (b.sub (left e X a)) :=
  h.defers.trans (enter k _ _)

theorem residual (h : Top e p₀ X F a) (k : Head F (lam A b))
    (j : Head b (feed (var 0) args)) :
    Head (app p₀ (before e))
      (feed (a.inst (before e)) (args.map (·.sub (left e X a)))) ∧
    Head (app p₀ (after e))
      (feed (a.inst (after e)) (args.map (·.sub (right e a)))) := by
  have y := (h.deferredBody k).trans (HeadFrame.mapHead j _)
  have z := (h.immediateBody k).trans (HeadFrame.mapHead j _)
  rw [UpperCall.feedSub] at y z
  exact ⟨y.trans (byHead (.cons .root .nil) _), z⟩

theorem linkFeed (h : Link 0 f g) (k : ∀ w ∈ args, Link 0 (w.sub σ) (w.sub τ)) :
    Link 0 (feed f (args.map (·.sub σ))) (feed g (args.map (·.sub τ))) := by
  induction args generalizing f g with
  | nil => exact h
  | cons a rest i =>
    exact i (h.app (k a (.head _))) (fun _ x => k _ (.tail _ x))

theorem survivor (r : Rules P e) (v : PairData P e p₀ I L)
    (lost : Lost P [] L) (h : Top e p₀ X F a) (k : Head F (lam A b))
    (j : Head b (feed (var 0) args)) (y : Link 0 (a.inst (before e)) (a.inst (after e))) :
    ∃ w ∈ args, ¬ Link 0 (w.sub (left e X a)) (w.sub (right e a)) := by
  apply Classical.byContradiction
  intro t
  obtain ⟨w, z⟩ := residual h k j
  apply TwoActual.noSort.mp lost
  apply PredicateUse.rescue r v w z.red
  exact linkFeed y (fun _ m => Classical.byContradiction (fun p => t ⟨_, m, p⟩))

end FrontierResearch.PredicateHead
