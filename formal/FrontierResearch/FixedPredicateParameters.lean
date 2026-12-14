import FrontierResearch.FixedPredicateTyping

namespace FrontierResearch.FixedPredicate
open Tm Regular
open NormalTelescope (Rules applyConv)
open NormalReturn (arr)
open ActualIdentity (ident)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e : S} {A Y T F f g c z : Tm S}
  {i : Nat}

def two (A F : Tm S) : Nat → Tm S := fun i => (lift (single A) i).inst F

theorem two0 (A F : Tm S) : two A F 0 = F := rfl
theorem two1 (A F : Tm S) : two A F 1 = A := inst_ren_succ _ _

theorem openBind (x : R P Γ f (bind e T)) (y : R P Γ A (sort e)) (z : R P Γ F (predTy e A)) :
    R P Γ (app (app f A) F) (T.sub (two A F)) := by
  have g : R P Γ (app f A) (pi (predTy e A) (T.sub (lift (single A)))) := .app x y
  have v := Has.app g z
  rwa [inst, sub_sub] at v

theorem startOld (x : R P Γ f (old e)) (y : R P Γ A (sort e)) (z : R P Γ F (predTy e A)) :
    R P Γ (app (app f A) F) (arr (plain A F) (delayed A F)) := by
  have g := openBind x y z
  rwa [NormalTelescope.arrSub, plainSub, delayedSub, sub, sub, two0, two1] at g

theorem startSimple (x : R P Γ f (simpleOld e)) (y : R P Γ A (sort e))
    (z : R P Γ F (predTy e A)) : R P Γ (app (app f A) F) (delayed A F) := by
  have g := openBind x y z
  rwa [delayedSub, sub, sub, two0, two1] at g

theorem send (x : R P Γ f (delayed A F)) (y : R P Γ z Y) (c : Conv Y A) :
    R P Γ (app f z) (app F (app (ident A) z)) := by
  have g := applyConv x y c
  rwa [delayedInst] at g

theorem delayId (r : Rules P e) (x : R P Γ A (sort e)) (y : R P Γ z Y) (c : Conv Y A) :
    R P Γ (app (ident A) z) A := by
  have g := applyConv (idTy r x) y c
  rwa [inst_ren_succ] at g

end FrontierResearch.FixedPredicate
