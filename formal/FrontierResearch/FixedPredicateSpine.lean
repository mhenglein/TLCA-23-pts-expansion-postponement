import FrontierResearch.FixedPredicateActual

namespace FrontierResearch.FixedPredicate
open Tm Regular
open NormalTelescope (Rules dummy dummySort)
open TwinStream (Head)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e q t : S}
  {A C Y T U F f g a d n : Tm S} {i k l : Nat}

theorem trackBind (v : Track P Γ f (bind e T)) (h : still f) (A F : Tm S) :
    Track P Γ (twoArgs f A F) (T.sub (two A F)) := by
  have u : Track P Γ (app f A) (pi (predTy e A) (T.sub (lift (single A)))) :=
    v.neutral .nil h A
  rw [show T.sub (two A F) = (T.sub (lift (single A))).inst F from (sub_sub T _ _).symm]
  intro n U k d
  exact u.neutral .nil (h.app A) F k d

theorem trackSimple (l : Lookup Γ i (simple e)) (A F : Tm S) :
    Track P Γ (twoArgs (var i) A F) (plain A F) := by
  have g : Track P Γ _ _ := trackBind (variableAt l) (varStill i) A F
  rwa [plainSub, sub, sub, two0, two1] at g

theorem trackNew (l : Lookup Γ i (new e)) (A F a : Tm S) :
    Track P Γ (useAt (var i) A F a) (plain A F) := by
  have g : Track P Γ _ _ := trackBind (variableAt l) (varStill i) A F
  rw [NormalTelescope.arrSub, plainSub, sub, sub, two0, two1] at g
  have y : Track P Γ _ _ := g.neutral .nil (still.app (still.app (varStill i) A) F) a
  rwa [inst_ren_succ] at y

def finish (e : S) (f : Tm S) := app (app f (var 0)) (sort e)

theorem throughVar (v : Track P Γ f (plain A F)) (h : still f) :
    Track P Γ (app f (var 0)) (app F (var 0)) := by
  have g : Track P Γ _ _ := v.neutral .nil h (var 0)
  rwa [plainInst] at g

theorem head (r : Rules P e) (v : Frame P e A Y C) :
    Head (app (family e A C) (var 0)) (dummy e C) := by
  have t : Head (app (family e A C) (var 0)) ((dummy e C).inst (var 0)) :=
    .cons .root .nil
  obtain ⟨_, x⟩ := v.body
  have q := NormalTelescope.scope (dummySort r x) (single (var 0)) var (by
    intro i h
    cases i with
    | zero => rfl
    | succ i => simp at h)
  rwa [inst, q, sub_id] at t

theorem trackEnd (r : Rules P e) (x : Frame P e A Y C)
    (v : Track P Γ f (sectionTy e A C)) (h : still f) :
    Track P Γ (finish e f) C := by
  have g : Track P Γ _ _ := Track.neutral (throughVar v h) (head r x) (h.app _) (sort e)
  rwa [inst_ren_succ] at g

end FrontierResearch.FixedPredicate
