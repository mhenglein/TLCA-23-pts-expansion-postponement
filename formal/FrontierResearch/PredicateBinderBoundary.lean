import FrontierResearch.PredicateBinderFeed

namespace FrontierResearch.PredicateBinder
open Tm Regular
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules prod dummy tail closeProd)
open TwoActual (Input Six)
universe u
variable {S : Type u} {P : Spec S} {Z : List (Tm S)} {e p t : S}
  {A X U I E f g b a d n z : Tm S} {σ : Nat → Tm S} {j k l lo : Nat} {r y h : Tm S}

open NormalLoss (Pinned)

theorem packedRed (v : Input P e (A :: Z) E σ) :
    Red (app (packed e Z A E σ) (before e))
      (dummy e ((E.sub (lift (tail σ))).inst (delay (A.sub (tail σ)) (σ 0)))) := by
  have d := closeProd v.rules v.tel (v.tel.valid.sorts v.rules.ax)
  have f := (ClosedReturn.runTyped v.rules v.tel v.args).1
  have h := (expose d f (before e) (bundled e Z A E)).trans (deferred _ _ _ _)
  have k : Red (delay (prod (A :: Z) (sort e)) ((bundled e Z A E).inst (before e)))
      ((bundled e Z A E).inst (before e)) := .beta
  exact (h.red.trans (.app .refl k)).trans
    ((run v _).trans ((deferred _ _ _ _).trans (headDummy _ _ _ _))).red

theorem comparison (v : Input P e (A :: Z) E σ) (p : Pinned P e Z A E σ) :
    NF (packed e Z A E σ) ∧ ∃ I, PairData P e (packed e Z A E σ) I (E.sub σ) := by
  obtain ⟨X, U, _, l, g, x, z⟩ := p.instanceAt
  obtain ⟨_, a, h⟩ := v.args.get .zero
  rw [sub_ren] at h
  have j := FixedPredicate.delayId v.rules x a (h.trans (.red l))
  have d : Red (delay (A.sub (tail σ)) (σ 0)) (delay X (σ 0)) :=
    .app (.lam l .refl) .refl
  have b := (g.sub _).trans (Root.arg U d)
  obtain ⟨t, n⟩ := packedTy v p.formal
  exact ⟨n, _, t, (packedRed v).trans (.pi .refl (b.ren _)), ⟨_, instantiate z j⟩,
    packedHead v⟩

theorem normalFailure (r : Rules P e) (h : ¬ Six P e lo) : Failure P e NF := by
  obtain ⟨_, _, _, _, v, p, l⟩ := NormalLoss.boundary r h
  obtain ⟨_, y, k, z⟩ := NormalLoss.recast v p l
  obtain ⟨n, _, d⟩ := comparison y k
  exact ⟨_, _, _, d, n, z⟩

end FrontierResearch.PredicateBinder
