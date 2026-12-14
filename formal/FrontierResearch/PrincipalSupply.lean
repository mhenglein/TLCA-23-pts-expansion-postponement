import FrontierResearch.SortInputsFinal

namespace FrontierResearch.PrincipalSupply
open Tm Regular
open ExtraArgument.Fixed (NF)
open ContextStep (sh)
open NormalTelescope (Rules Tel dummy wrap dummySort closeAbs closedRen)
open PrefixCalls (Walk)
open DelayedTree (Stable)
open ActualIdentity (copy)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p s : S} {A T g a m n z : Tm S}
  {σ : Nat → Tm S} {ρ : Nat → Nat} {i j k l : Nat}

theorem up (h : Walk k m n) : Walk (k+1) (sh m) (sh n) := by
  unfold sh
  rw [ren_as_sub, ren_as_sub]
  exact h.sub (fun j l => ⟨_, Nat.succ_le_succ l, rfl⟩)

theorem pushed (h : NF m) : Stable (some 1) (sh m) :=
  (Stable.top (fun r => h.frozen r)).ren
    (ρ := Nat.succ) (fun _ l => ⟨_, Nat.succ_le_succ l, rfl⟩)

theorem copyStep (a : NF A)
    (x : R P [] (NormalTelescope.abs Γ (lam A m)) T)
    (p : Walk 0 (copy Γ (lam A m)) (lam A m)) :
    Walk 1 (copy (A :: Γ) m) m := by
  have j := (up p).app (Walk.nil (m := var 0))
  have k := Walk.contract (.nil (m := sh A)) (pushed a)
    (m.ren (under Nat.succ)) (var 0)
  rw [ContextStep.cancel] at k
  unfold copy sh at j
  rw [NormalTelescope.feedRen, closedRen x] at j
  exact j.trans k

theorem top (h : Walk 1 m n) : Walk 0 m n := by
  have k := h.sub (l := 0) (σ := var) (fun i _ => ⟨_, Nat.zero_le _, rfl⟩)
  rwa [sub_id, sub_id] at k

theorem copyWalk (r : Rules P e) (h : Tel P Γ)
    (x : R P Γ m T) (y : R P Γ T (sort e)) : Walk 1 (copy Γ m) m := by
  induction h generalizing m T with
  | nil => exact .nil
  | cons z n a i =>
    have w := Has.prod a y (r.rule _)
    have g := Has.abs x w
    exact copyStep n (closeAbs r z g w) (top (i g w))

theorem copyDummy (r : Rules P e) (h : Tel P Γ)
    (x : R P Γ m T) (y : R P Γ T (sort s)) :
    Walk 1 (app (copy Γ (wrap e m)) (sort e)) m := by
  have w : R P Γ (wrap e m) (dummy e T) :=
    .abs (.wk x (h.valid.sorts r.ax)) (dummySort r y)
  have k := (copyWalk r h w (dummySort r y)).app (Walk.nil (m := sort e))
  have a := Walk.contract (.nil (m := sort e)) (pushed (m := sort e) .sort)
    (m.ren Nat.succ) (sort e)
  rw [inst_ren_succ] at a
  exact k.trans a

end FrontierResearch.PrincipalSupply
