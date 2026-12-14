import FrontierResearch.PolyReturnSeparate

namespace FrontierResearch.PolyReturn
open Tm Regular
open ExtraArgument.Fixed (NF)
open NormalTelescope (Tel Supply anywhere)
open ClosedReturn (H identity)
open FreshApplied (Fresh)
universe u
variable {S : Type u} {P : Spec S} {e q s t : S} {B T f g b c a d z : Tm S} {i j k l : Nat}

open ClosedReturn (applyId)
open DependentDomain (fixed)

def newAt (P : Spec S) (e : S) (T : Tm S) :=
  R P [] T (sort e) ∧ Fits P e [] (identity e) T ∧
    ¬ VisibleArgument.Accepts P [] (identity e) T ∧
    ∀ i, ¬ Conv T (FreshApplied.family e i)

theorem control (w : Fresh P e) (d : R P [] (app f a) (sort e)) (c : Conv (app f a) (H e)) :
    newAt P e (app f a) := by
  have h : Follows [true] (pi (var 0) (var 1) : Tm S) := ⟨_, .refl, .down .here⟩
  refine ⟨d, ⟨_, (Tree.idType _).family _, c, (ClosedReturn.fixed w.base).2.2.2⟩,
    fun g => g.elim (unseen h c) (apart h c), ?_⟩
  intro i k
  have y := NF.sort.down (Uniqueness.piParts (c.symm.trans k)).1.symm
  obtain ⟨_, _, g, _⟩ := y.pi_inv
  cases g

def request (e : S) (x : Tm S) := app (app x (sort e)) (H e)

def both (e : S) (_ : Nat) := identity e

theorem pair (w : Fresh P e) :
    Tel P [request e (var 0), H e] ∧ Supply P [request e (var 0), H e] [] (both e) ∧
    newAt P e (request e (identity e)) ∧ newAt P e (dev (request e (identity e))) := by
  obtain ⟨nh, ni, x, y⟩ := ClosedReturn.fixed w.base
  have s : R P [] (sort e) (sort e) := .ax w.ax
  have g : R P [H e] (var 0) (H e) := .start x
  have j := applyId g ((valid g).sorts w.ax) (anywhere x (valid g))
  have z : Tel P [request e (var 0), H e] :=
    .cons (.cons .nil nh x) (.app (.app .var .sort (by intro _ _ q; cases q)) nh
      (by intro _ _ q; cases q)) j
  have r : Red (request e (identity e)) (app (lam (sort e) (var 0)) (H e)) :=
    .app (.beta (b := lam (var 0) (var 0))) .refl
  have t : Red (app (lam (sort e) (var 0)) (H e)) (H e) := .beta
  have v : Supply P [request e (var 0), H e] [] (both e) := by
    refine ⟨valid x, fun _ _ => ni, ?_⟩
    intro i T l
    cases l with
    | zero => exact ⟨_, y, (Conv.red (r.trans t)).symm⟩
    | succ l =>
      cases l with
      | zero => exact ⟨_, y, .red .refl⟩
      | succ l => cases l
  have k : R P [] (app (lam (sort e) (var 0)) (H e)) (sort e) :=
    .app (B := sort e) (.abs (.start s) (.prod s (.wk s s) (w.rule _))) x
  refine ⟨z, v, control w (applyId y s x) (.red (r.trans t)), ?_⟩
  change newAt P e (app (lam (sort e) (var 0)) (dev (H e)))
  rw [fixed nh]
  exact control w k (.red t)

end FrontierResearch.PolyReturn
