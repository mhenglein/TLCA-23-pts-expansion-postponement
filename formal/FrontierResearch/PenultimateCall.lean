import FrontierResearch.PenultimateLoss

namespace FrontierResearch.Penultimate
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Rules applyConv tail abs seven skip dummy dummySort checkSorted
  genericSeven arrSub check checkRen checkSub)
open InteriorSupply (ann inner redex)
open NormalReturn (arrRen)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p t : S} {A Y T U W : Tm S}
  {u v a c g m r w y z : Tm S} {τ : Nat → Tm S} {j k : Nat}

def twice (m : Tm S) := sh (sh m)
def binder (e : S) (U : Tm S) := sh (check e U)
def innerBody (e : S) (U : Tm S) := lam (binder e U) (seven e)
def call (e : S) (U : Tm S) := redex (dummy e U) (innerBody e U) (var 1)

theorem abstractPair (r : Rules P e) (u : R P Γ U (sort e)) :
    R P Γ (lam (dummy e U) (innerBody e U)) (pi (dummy e U) (pi (binder e U) (sort e))) := by
  have a := dummySort r u
  have k := Has.wk (checkSorted r u) a
  have t := Has.prod k (((valid k).extend k).sorts r.ax) (r.rule _)
  exact .abs (.abs (genericSeven r u) t) (.prod a t (r.rule _))

theorem exactCall (r : Rules P e) (u : R P Γ U (sort e))
    (v : R P Γ (var 1) T) (k : Conv T (dummy e U)) :
    R P Γ (call e U) (pi (check e U) (sort e)) := by
  have p := applyConv (abstractPair r u) v k
  rw [inst, sub, binder, sh, ← inst, inst_ren_succ] at p
  exact p

theorem entered (r : Rules P e) (u : R P Γ U (sort e))
    (w : R P Γ W (sort e)) (c : Conv W (dummy e U)) :
    R P (endWith Γ W U e) (app (call e (twice U)) (var 0)) (sort e) := by
  have t := Has.wk (checkSorted r u) w
  have a := Has.wk (Has.start w) t
  have y := Has.wk (Has.wk u w) t
  have g := Spines.convRen (Spines.convRen c Nat.succ) Nat.succ
  unfold dummy at g
  rw [arrRen, arrRen] at g
  have z := exactCall r y a g
  have j := Has.start t
  have eq : twice (check e U) = check e (twice U) := by
    unfold twice sh
    rw [checkRen, checkRen]
  unfold twice sh at eq
  rw [eq] at j
  exact .app z j

theorem twoSub (A Y : Tm S) (τ : Nat → Tm S) :
    A.sub (tail (skip [Y] (lift (lift τ)))) = twice (A.sub τ) := by
  unfold twice sh
  rw [ren_sub, ren_sub]
  rfl

theorem annEq (e : S) (U : Tm S) (τ : Nat → Tm S) :
    ann [binder e U] (lift (lift τ)) (dummy e U) = dummy e (twice (U.sub τ)) := by
  unfold ann dummy
  rw [arrSub, twoSub U]
  rfl

theorem innerEq (e : S) (U : Tm S) (τ : Nat → Tm S) :
    inner [binder e U] (lift (lift τ)) (seven e) = innerBody e (twice (U.sub τ)) := by
  unfold inner innerBody binder
  rw [abs, abs, sub, sub_ren_succ, checkSub, twoSub]
  rfl

end FrontierResearch.Penultimate
