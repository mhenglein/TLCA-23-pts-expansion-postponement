import FrontierResearch.PredicateBinder

namespace FrontierResearch.PredicateBinder
open Tm Regular
open NormalTelescope (Rules applyConv)
open NormalReturn (arr)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e t : S} {A B Y F f g a d z : Tm S}
  {j k : Nat} {r y u : Tm S}

open FixedPredicate (arrowTy predForm idTy)

theorem baseSort (r : Rules P e) : R P [] (base e) (sort e) := by
  have v : R P [sort e] (var 0) (sort e) := .start (.ax r.ax)
  exact .prod (.ax r.ax) (arrowTy r (predForm r v) (predForm r v)) (r.rule _)

theorem testSort (r : Rules P e) : R P [] (testTy e) (sort e) :=
  predForm r (baseSort r)

theorem both (r : Rules P e) :
    R P [] (before e) (base e) ∧ R P [] (after e) (base e) := by
  have x : R P [] (sort e) (sort e) := .ax r.ax
  have a : R P [sort e] (var 0) (sort e) := .start x
  have g := predForm r a
  have y : R P [predTy (var 0) e, sort e] (var 1) (sort e) := .wk a g
  have f : R P [var 1, predTy (var 0) e, sort e] (var 1) (predTy (var 2) e) :=
    .wk (.start g) y
  have z := Has.start y
  have d := FixedPredicate.delayId r (Has.wk y y) z (.red .refl)
  have t := arrowTy r g g
  have u := predForm r y
  exact ⟨.abs (.abs (.abs (.app (B := sort e) f d) u) t) (baseSort r),
    .abs (.abs (.abs (.app (B := sort e) f z) u) t) (baseSort r)⟩

theorem typedDecl (r : Rules P e) (x : R P [] g (base e)) :
    R P [] (declares e g) (sort e) := by
  have t := testSort r
  exact .prod t (.app (B := sort e) (.start t) (.wk x t)) (r.rule _)

theorem oldSort (r : Rules P e) : R P [] (old e) (sort e) :=
  typedDecl r (both r).1

theorem newSort (r : Rules P e) : R P [] (new e) (sort e) :=
  typedDecl r (both r).2

theorem use (v : R P Γ f (base e)) (x : R P Γ A (sort e))
    (y : R P Γ F (predTy A e)) (u : R P Γ a Y) (k : Conv Y A) :
    R P Γ (applyTo f A F a) (sort e) := by
  have z := Has.app (B := arr (predTy (var 0) e) (predTy (var 0) e)) v x
  rw [inst, NormalTelescope.arrSub] at z
  have j := Has.app z y
  rw [inst_ren_succ] at j
  exact applyConv j u k

end FrontierResearch.PredicateBinder
