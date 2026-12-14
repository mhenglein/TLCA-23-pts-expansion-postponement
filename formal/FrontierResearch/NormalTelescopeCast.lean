import FrontierResearch.NormalTelescopeClosure

namespace FrontierResearch.NormalTelescope
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j : Nat}
open NormalReturn (arr arrRen)
variable {w v u : Params P} {ψ : Nat → Nat}

/-- Add one parameter whose actual argument applies a closed function to
    all the old actuals. Its type uses a sorted reduct from the test. -/
theorem castClosed (r : Rules P e) (test : ClosedSpecializes P e)
    (x : R P w.ctx X (sort e)) (y : R P w.ctx Y (sort e)) (g : R P w.ctx m X)
    (nx : NF X) (ny : NF Y) (nm : NF m) (c : Conv (X.sub w.sub) (Y.sub w.sub)) :
    ∃ v ρ f, Later w v ρ ∧ R P v.ctx f (Y.ren ρ) ∧ NF f ∧ NonLam f ∧
      Red (f.sub v.sub) (m.sub w.sub) := by
  let C := prod w.ctx X
  let W := abs w.ctx m
  let q := lam C (feed w.ctx (fun i => sh (w.sub i)) (var 0))
  have hc : R P [] C (sort e) := closeProd r w.tel x
  have hw : R P [] W C := closeAbs r w.tel g x
  have nc : NF C := w.tel.normalProd nx
  have nw : NF W := w.tel.normalAbs nm
  obtain ⟨U, s, p, b⟩ := test w.tel x nx w.args
  have j := Has.start hc
  rw [closedRen hc] at j
  have h := (w.args.up hc).use hc j
  rw [← ren_sub] at h
  have qt : R P [] q (arr C U) :=
    .abs (.reduce rfl h (p.ren Nat.succ)) (.prod hc (.wk b hc) (r.left s))
  have nq : NF q := .lam nc ((w.args.up hc).neutral 0).1
  have a := anywhere hc w.tel.valid
  have d : R P w.ctx (arr C Y) (sort e) := .prod a (.wk y a) (r.rule _)
  have na : NF (arr C Y) := .pi nc (ny.ren _)
  have eq : Conv (arr C U) ((arr C Y).sub w.sub) := by
    rw [arrSub, closed hc]
    obtain ⟨_, i, j⟩ := ((Conv.red p).symm.trans c).join
    exact .trans (.red (.pi .refl (i.ren _))) (.symm (.red (.pi .refl (j.ren _))))
  have l := w.later na d nq qt eq
  have t := Has.start d
  rw [arrRen, closedRen hc] at t
  have z := Has.app t (anywhere hw (valid t))
  rw [inst_ren_succ] at z
  refine ⟨_, _, _, l, z, .app .var nw (by intro _ _ eq; cases eq),
    (by intro _ _ eq; cases eq), ?_⟩
  change Red ((app (var 0) W).sub (add q w.sub)) _
  rw [sub, closed hw, sub, add]
  apply Red.beta.trans
  unfold inst
  rw [feedSub, sub, single]
  have arg : (fun i => (sh (w.sub i)).sub (single W)) = w.sub := by
    funext i; exact inst_ren_succ _ _
  rw [arg]
  have v := beta w.ctx w.sub m
  rw [closed hw] at v
  exact v

/-- With local binders, first close the two assignments over the
    locals and a dummy. The resulting representative has a neutral head. -/
theorem Locals.cast (d : Locals w Γ Δ) (r : Rules P e) (test : ClosedSpecializes P e)
    (x : R P (Δ ++ w.ctx) X (sort s)) (y : R P (Δ ++ w.ctx) Y (sort t))
    (g : R P (Δ ++ w.ctx) m X) (nx : NF X) (ny : NF Y) (nm : NF m)
    (c : Conv (X.sub (lifted Δ w.sub)) (Y.sub (lifted Δ w.sub))) :
    ∃ v ρ f, Later w v ρ ∧ R P (move Δ ρ ++ v.ctx) f (Y.ren (raised Δ ρ)) ∧
      NF f ∧ NonLam f ∧
      Red (f.sub (lifted (move Δ ρ) v.sub)) (m.sub (lifted Δ w.sub)) := by
  have b := dummySort r x
  have j : R P (Δ ++ w.ctx) (wrap e m) (dummy e X) :=
    .abs (.wk g ((valid x).sorts r.ax)) b
  obtain ⟨v, ρ, f, h, a, n, k, q⟩ := castClosed (w := w) r test (d.pack r b)
    (d.pack r (dummySort r y)) (d.lambda r j b)
    (d.nprod (.pi .sort (nx.ren _))) (d.nprod (.pi .sort (ny.ren _)))
    (d.nabs (.lam .sort (nm.ren _))) (d.conv (dummyConv e c))
  obtain ⟨g, u, i, l, p⟩ := d.reopen h (m := wrap e m) a n k q
  exact ⟨_, _, _, h, dummyApply u r, .app i .sort l, (by intro _ _ eq; cases eq),
    dummyBeta p⟩

end FrontierResearch.NormalTelescope
