import FrontierResearch.FixedPredicateIdentity

namespace FrontierResearch.FixedPredicate
open Tm Regular
open NormalTelescope (Rules Tel anywhere)
open SingleChange (SomeSort)
open HeadCall (CanType Recover)
open TwinStream (Head)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e p s t : S}
  {A C Y U f g b a d n : Tm S} {j l : Nat}

theorem checkOnce (r : Rules P e) (v : Frame P e A Y C)
    (g : Valid P .only Δ) (u : Track P (Y :: simple e :: Δ) (app f (var 1)) (simple e))
    (h : still (app f (var 1))) (y : Recover P Δ (once e A Y C f)) : SomeSort P [Y] C := by
  have j := anywhere (fixed r).2.2.2.1 g
  have d : Track P _ _ _ := trackBind u h A (family e A C)
  rw [plainSub, sub, sub, two0, two1] at d
  exact read r v (g.extend j) (openLam j y) d (still.app (h.app _) _)

theorem checkNew (r : Rules P e) (v : Frame P e A Y C)
    (y : Recover P [fixedTy e] (once e A Y C (var 2))) : SomeSort P [Y] C := by
  have x := (mono r).2.1
  have g := Tel.nil.valid.extend x
  have j : Track P [Y, simple e, fixedTy e] (var 2) (fixedTy e) :=
    variableAt (thirdVar x _ _)
  have d : Track P _ _ _ := j.neutral .nil (varStill _) (var 1)
  rw [inst_ren_succ] at d
  exact checkOnce r v g d (still.app (varStill _) _) y

theorem checkActual (r : Rules P e) (v : Frame P e A Y C)
    (y : Recover P [] ((once e A Y C (var 2)).inst (fixedArg e))) : SomeSort P [Y] C := by
  rw [oncePlug r v] at y
  have h := Track.call (P := P) (Γ := [Y, simple e]) (trackId (simple e)) (a := var 1) .nil
  rw [inst_ren_succ] at h
  have j := secondVar (fixed r).2.2.2.1 Y
  have t : Track P [Y, simple e] (app (fixedArg e) (var 1)) (simple e) := by
    intro n U l d
    exact h (variableAt j) l d
  have p : Head (app (fixedArg e) (var 1)) (var 1) := .cons .root .nil
  exact checkOnce r v Tel.nil.valid t (still.ofHead p (varStill 1)) y

theorem backOnce (r : Rules P e) (v : Frame P e A Y C) (h : SomeSort P [Y] C)
    (g : Valid P .only Δ) (x : R P (Y :: simple e :: Δ) f (fixedTy e)) :
    CanType P Δ (once e A Y C f) := by
  have s := (fixed r).2.2.2.1
  have b := anywhere s g
  have w := valid x
  have d := Has.app x (w.vars (SingleChange.includeVars (secondVar s _) Δ))
  rw [inst_ren_succ] at d
  have j := useSimple d (anywhere v.left w) (anywhere (v.pred r) w)
  obtain ⟨_, _, l, y⟩ := h
  obtain ⟨a, t⟩ := conclude r v (g.extend b) j l y
  exact ⟨_, .abs a (.prod b t (r.rule _))⟩

end FrontierResearch.FixedPredicate
