import FrontierResearch.TwoActualPair

namespace FrontierResearch.TwoActual
open Tm Regular
open ExtraArgument.Fixed (NF)
open NormalTelescope (prod feed closedRen anywhere)
open ClosedReturn (H)
open SingleChange (tag)
universe u
variable {S : Type u} {P : Spec S} {Z : List (Tm S)} {e q t : S} {E f g b a : Tm S}
  {σ : Nat → Tm S} {j k : Nat}

def inner (e : S) (Z : List (Tm S)) (E : Tm S) (σ : Nat → Tm S) :=
  pi (prod Z E) (tag e (feed Z σ (pass e Z E (var 2)))
    (feed Z σ (app (var 1) (var 0))))

theorem Input.sortInner (v : Input P e Z E σ) :
    R P (TwoActual.pair e Z E) (inner e Z E σ) (sort e) := by
  have y := anywhere v.y v.pair.valid
  have g := v.pair.valid.extend y
  have k : R P (prod Z E :: TwoActual.pair e Z E) (var 2) (H e) := g.vars (.succ (.succ .zero))
  have a := ActualIdentity.supplyLonger v.args g
  have h := a.use v.base (v.atVar k)
  have q := Has.wk (Has.start v.decl.1) y
  rw [second, ren_ren, NormalReturn.arrRen, closedRen v.y] at q
  have b := Has.app q (g.vars (SingleChange.firstVar v.y _))
  rw [inst_ren_succ] at b
  exact .prod y (SingleChange.oldTag v.rules h (v.consume b)) (v.rules.rule _)

theorem Input.nfInner (v : Input P e Z E σ) : NF (inner e Z E σ) := by
  obtain ⟨u, j⟩ := v.nfPass 2
  have h := (v.args.normal u j).1
  have t := (v.args.normal (f := app (var 1) (var 0))
    (.app .var .var (by intro _ _ eq; cases eq)) (by intro _ _ eq; cases eq)).1
  exact .pi (v.tel.normalProd v.normal) (.pi (NormalTelescope.checkNF e h)
    (.app .var ((NF.lam NF.sort (t.ren _)).ren _) (by intro _ _ eq; cases eq)))

end FrontierResearch.TwoActual
