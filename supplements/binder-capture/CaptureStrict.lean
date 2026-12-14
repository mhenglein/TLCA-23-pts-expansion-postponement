import CaptureOpen

/-! The extra freedom in the last substitution strictly enlarges
the restricted comparison, even among actual pairs in the one-sort system. -/
namespace FrontierResearch.BinderCapture
open Tm Regular Loop Delay
open ExtraArgument.Fixed (NF NonLam)
open PrincipalSupply (WN)
open ContextStep (sh)
open NormalTelescope (starRules)
open Delay (P)

open PredicateBinder (after base testTy PairData delay)
open HeadDelivery (Closure Call Test)
open HeadDelivery.Control (template skeleton skeletonNF fn)
open NormalTelescope (dummy)

theorem openPath : TwinStream.Head (app template (after ())) (dummy () (var 0)) := by
  apply TwinStream.Head.cons .root
  exact (PredicateBinder.immediate () s fn (var 0)).trans
    (PredicateBinder.headDummy () s (var 0) (var 0))

theorem openProbe {m : Term} (h : R P [] m s) :
    OpenCall P () (HeadDelivery.Control.probe m) := by
  have v := (valid top).extend top
  have c : NeutralReflect.Covered P [s] :=
    ⟨_, _, NeutralReflect.basic v (NeutralReflect.weakCons (fun k => by cases k) ⟨_, .refl, .sort⟩)⟩
  have x : MapTo P .only [s] [] (Tm.single m) := by
    refine ⟨valid h, ?_⟩
    intro i T k
    cases k with
    | zero => exact h
    | succ q => cases q
  have b := NormalTelescope.anywhere (PredicateBinder.baseSort starRules) v
  have a := NormalTelescope.anywhere (PredicateBinder.both starRules).2 v
  have w := NormalTelescope.anywhere (PredicateBinder.testSort starRules) v
  have j : Closure P [s] (app template (after ())) s :=
    .app (B := s) (.nf skeletonNF (Subject.sound skeleton) (Subject.sound w))
      (.nf (PredicateBinder.normal ()).2.1 (Subject.sound a) (Subject.sound b))
  refine ⟨_, _, _, _, c, x, j.typed, ⟨_, .refl, j⟩, openPath, ?_⟩
  change app (HeadDelivery.Control.probe (sh m)) (after ()) = _
  rw [sh, NormalTelescope.closedRen h]

theorem strict : PairData P () probe (delay s witness) witness ∧
    R P [] witness s ∧ OpenCall P () probe ∧ ¬ Call P () probe ∧ ¬ Test P () probe ∧
    Outside probe ∧ Outside (app probe (after ())) ∧ Outside witness := by
  have k : ¬ Call P () probe := fun ⟨_, j, g⟩ => notCall ⟨_, j, closure g⟩
  exact ⟨data, typed, openProbe typed, k, fun g => k (g.call starRules), notProbe, notCall, outside⟩

end FrontierResearch.BinderCapture
