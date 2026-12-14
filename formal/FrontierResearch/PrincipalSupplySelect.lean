import FrontierResearch.PrincipalSupplyLocal

namespace FrontierResearch.PrincipalSupply
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open NormalTelescope (Rules Tel prod Params Later Model raised lifted dummy wrap dummySort
  closeAbs)
open PrefixCalls (Walk)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p q t : S}
  {X T U F M f g b c a d m n z : Tm S} {σ : Nat → Tm S} {ρ : Nat → Nat} {i j k l : Nat}
  {w v : Params P}

structure CopyAt (w : Params P) (Γ : List (Tm S)) (m M X : Tm S) : Prop where
  typed : R P (Γ ++ w.ctx) M X
  nf : NF M
  head : NonLam M
  back : Walk 1 (M.sub (lifted Γ w.sub)) m

theorem CopyAt.upward (x : CopyAt w Γ m M X) (z : Tel P Γ) (h : Later w v ρ) :
    CopyAt v Γ m (M.ren (raised Γ ρ)) (X.ren (raised Γ ρ)) := by
  have u := (localsOf z w).shift h x.typed
  have j := h.spec Γ M
  rw [fixedMove z] at u j
  exact ⟨u, x.nf.ren _, NonLam.ren x.head _, by rw [j]; exact x.back⟩

theorem telescopeConv (Γ : List (Tm S)) (h : Conv T U) :
    Conv (prod Γ T) (prod Γ U) := by
  obtain ⟨_, l, r⟩ := h.join
  exact (Conv.red (SingleChange.packRed Γ l)).trans (.symm (.red (SingleChange.packRed Γ r)))

theorem selectorConv (z : Tel P Γ) (c : Conv U (X.sub (lifted Γ σ))) :
    Conv (prod Γ (dummy e U)) ((prod Γ (dummy e X)).sub σ) := by
  rw [ActualIdentity.prodSub z.valid, dummy, dummy, NormalTelescope.arrSub]
  apply telescopeConv
  obtain ⟨_, l, g⟩ := c.join
  exact (Conv.red (.pi .refl (l.ren Nat.succ))).trans (.symm (.red (.pi .refl (g.ren Nat.succ))))

theorem select (r : Rules P e) (z : Tel P Γ) (n : NF m) (a : Found P Γ m T)
    (d : Model w Γ T t X) :
    ∃ v ρ F, Later w v ρ ∧ CopyAt v Γ m F (X.ren (raised Γ ρ)) := by
  obtain ⟨U, _, x, y, c⟩ := a
  let q := NormalTelescope.abs Γ (wrap e m)
  have b : R P Γ (wrap e m) (dummy e U) :=
    .abs (.wk x (z.valid.sorts r.ax)) (dummySort r y)
  have j : R P [] q (prod Γ (dummy e U)) := closeAbs r z b (dummySort r y)
  have g := (localsOf z w).pack r (dummySort r d.typed)
  have u : NF q := z.normalAbs (.lam .sort (n.ren _))
  let v := w.extend (z.normalProd (.pi .sort (d.nf.ren _))) g u j
    (selectorConv z (c.trans (.symm (.red d.red))))
  have l : Later w v Nat.succ := w.later _ _ _ _ _
  obtain ⟨_, t, i, k, p⟩ := openAt (v := v) (f := var 0) (ρ := Nat.succ) (T := dummy e X) z
    (Has.start g) NF.var (by intro _ _ eq; cases eq) j rfl
  refine ⟨_, _, _, l, NormalTelescope.dummyApply t r, .app i .sort k,
    (by intro _ _ eq; cases eq), ?_⟩
  rw [sub, p]
  exact copyDummy r z x y

end FrontierResearch.PrincipalSupply
