import FrontierResearch.DependentReadExamples
import FrontierResearch.PrefixControl

namespace FrontierResearch.DependentRead
open Tm Regular
open NormalTelescope (applyConv closedRen)
open BareResult (Bare)
open NormalReturn (arr)
open FreshApplied (Fresh)
open ActualIdentity (ident)
universe u
variable {S : Type u} {P : Spec S} {e p q t : S} {U : Tm S} {u v a b g h r w x y : Tm S}
  {j k : Nat}

open PrefixCalls (Match Rigid)
open PrefixCalls.Control (wide slim formation locked)
open DelayedTree (AtLevel)

def before (e : S) := arr (wide e) (testType e)
def after (e : S) := arr (slim e) (testType e)

theorem rigid (w : Fresh P e) : Rigid 0 (before e) := by
  intro U p
  cases p with
  | pi x y =>
    cases (locked e) x
    cases ((testBare w).rename Nat.succ).fixed y.red
    rfl

theorem newRule (w : Fresh P e) :
    R P [after e] (app (ident (before e)) (var 0)) (before e) ∧
    Pass P e (app (ident (before e)) (var 0)) (var 0) ∧
    ¬ Match P [after e] (before e) (var 0) := by
  have v := testFamily w
  obtain ⟨g, h⟩ := formation w.base.toRules
  have fn : Family P e (after e) := prefixArrow w h v
  have ty := formed w fn
  have t := formed w v
  have old : R P [] (before e) (sort e) := .prod g (.wk t g) (w.rule _)
  have a := Has.start ty
  rw [closedRen ty] at a
  have r : Red (before e) (after e) := .pi (PrefixCalls.Control.step e) .refl
  have bare : Bare (after e) := .prod
    (.prod .sort (.prod (.prod .var .sort) (.prod .var (.prod .sort (.app .var .var)))))
    ((testBare w).rename _)
  have u := NormalTelescope.anywhere (ActualIdentity.identity w.base old) (valid a)
  have q := applyConv u a (Conv.red r).symm
  rw [inst_ren_succ] at q
  refine ⟨q, .beta (b := var 0) (familyAllows w fn (bareNormal bare) (.red r)) .var .var, ?_⟩
  rintro ⟨_, _, k, j, b⟩
  cases Bare.var.fixed k
  have y := Pair.varInv b .zero
  rw [closedRen ty] at y
  cases Rigid.walk (rigid w) j
  cases bare.fixed y

end FrontierResearch.DependentRead
