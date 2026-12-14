import FrozenLocal

namespace FrontierResearch.Frozen
open Tm Regular
open NormalTelescope (applyConv)
open Uniqueness (piParts)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e : S}
  {L U z C : Tm S}
open HeadCall (Recover)
open ReturnSite (rhs guardAt)

private theorem frozenVar {i} {V : Tm S} (h : Red (var i) V) : V = var i := by
  apply h.preserve (Q := fun t => t = var i)
  · intro a b r q
    cases r
    cases q
    rfl
  · rfl

theorem rigidLoss {C : Tm S}
    (r : NormalTelescope.Rules P e)
    (l : R P Γ L (sort e))
    (x : R P Γ z U)
    (no : ∀ ⦃v T s⦄,
      Red z v → R P Γ v T → R P Γ T (sort s) → False)
    (eq : C = pi (sort e) (pi (var 0) (ReturnSite.rhs e))) :
    ¬ HeadCall.Recover P (C :: Γ)
        (NormalTelescope.wrap e
          (app (app (var 0) (ContextStep.sh L))
               (ContextStep.sh z))) := by
  intro h
  obtain ⟨n, V, p, body, nt, ns⟩ := ContextForce.sortedBody r.ax h
  obtain ⟨v, w, bodyEq, lv, wz⟩ := ContextForce.rigid body
  rw [bodyEq] at nt
  obtain ⟨A, B, ft, wt, bt⟩ := Pair.appInv nt
  obtain ⟨D, E, vt, v1t, et⟩ := Pair.appInv ft
  have cRed : Red (C.ren Nat.succ) (pi D E) := Pair.varInv vt (.zero)
  rw [eq] at cRed
  obtain ⟨D', E', ceq, rd, re⟩ := cRed.pi_inv
  cases ceq
  cases rd.fromSort
  obtain ⟨X, Y, eeq, rx, ry⟩ := re.pi_inv
  cases eeq
  change Red (var 0) X at rx
  have rx' := frozenVar rx
  cases rx'
  change Red (ReturnSite.rhs e) Y at ry
  change Red (pi v (Y.sub (lift (single v)))) (pi A B) at et
  obtain ⟨A', B', abEq, rv, rb⟩ := et.pi_inv
  cases abEq
  have tail : Red ((Y.sub (lift (single v))).sub (single w)) V :=
    (rb.sub (single w)).trans bt
  have middle : Red (((ReturnSite.rhs e).sub (lift (single v))).sub (single w)) V := by
    exact ((ry.sub (lift (single v))).sub (single w)).trans tail
  have targetEq :
      (((ReturnSite.rhs e).sub (lift (single v))).sub (single w)) =
        ReturnSite.guardAt e v w := by
    unfold ReturnSite.rhs
    rw [ReturnSite.guardSub, ReturnSite.guardSub]
    simp only [sub, lift, single]
    rw [← Tm.inst, Tm.inst_ren_succ]
  have shGuardEq :
      sh (ReturnSite.guardAt e L z) =
        ReturnSite.guardAt e (sh L) (sh z) := by
    change (ReturnSite.guardAt e L z).ren Nat.succ =
      ReturnSite.guardAt e (L.ren Nat.succ) (z.ren Nat.succ)
    rw [Tm.ren_as_sub, ReturnSite.guardSub]
    rw [← Tm.ren_as_sub, ← Tm.ren_as_sub]
  have dummyRed :
      Red (NormalTelescope.dummy e (sh L))
        (NormalTelescope.dummy e v) := by
    unfold NormalTelescope.dummy NormalReturn.arr
    exact .pi .refl (lv.ren Nat.succ)
  have wrapRed :
      Red (NormalTelescope.wrap e (sh z))
        (NormalTelescope.wrap e w) := by
    unfold NormalTelescope.wrap ContextStep.sh
    exact .lam .refl (wz.ren Nat.succ)
  have readRed :
      Red (ReturnSite.readAt e (sh L) (sh z))
        (ReturnSite.readAt e v w) := by
    unfold ReturnSite.readAt
    exact .pi (.pi dummyRed .refl) (.app .refl (wrapRed.ren Nat.succ))
  have guardRed :
      Red (ReturnSite.guardAt e (sh L) (sh z))
        (ReturnSite.guardAt e v w) := by
    unfold ReturnSite.guardAt
    exact .pi readRed .refl
  have guarded : Red (sh (ReturnSite.guardAt e L z)) V := by
    rw [shGuardEq]
    have tail' : Red (ReturnSite.guardAt e v w) V := by
      rw [← targetEq]
      exact middle
    exact guardRed.trans tail'
  exact (ReturnSite.guardLoss (L := L) r x no)
    (ContextForce.drop (valid l) ⟨_, guarded, _, ns⟩)

end FrontierResearch.Frozen
