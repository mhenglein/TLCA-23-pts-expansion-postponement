import FrontierResearch.PrincipalSupply

namespace FrontierResearch.PrincipalSupply
open Tm Regular
open ExtraArgument.Fixed (NF)
open ContextStep (sh)
open NormalTelescope (Rules dummy wrap dummySort)
open PrefixCalls (Walk)
open SingleChange (tag SomeSort)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p q t : S}
  {T U f g b c a d m n z : Tm S} {j k l : Nat}

/-- Recover a sorted assignment, in the requested conversion class. -/
def Found (P : Spec S) (Γ : List (Tm S)) (m T : Tm S) :=
  ∃ U p, R P Γ m U ∧ R P Γ U (sort p) ∧ Conv U T

theorem Found.change (h : Found P Γ m T) (c : Conv T U) : Found P Γ m U := by
  obtain ⟨_, _, x, y, t⟩ := h
  exact ⟨_, _, x, y, t.trans c⟩

theorem write (r : Rules P e) (x : R P Γ m T) (y : R P Γ T (sort p)) :
    R P Γ (tag e T m) (sort e) := by
  have h := dummySort r y
  have u : R P Γ (NormalTelescope.check e T) (sort e) :=
    .prod h (.wk ((valid h).sorts r.ax) h) (r.rule _)
  have w := Has.abs (Has.wk x ((valid y).sorts r.ax)) h
  exact .prod u (.app (.start u) (.wk w u)) (r.rule _)

theorem readWrap (r : Rules P e) (x : R P Γ (wrap e m) U)
    (d : Red (dummy e T) U) : Found P Γ m T := by
  obtain ⟨_, _, j, y, h⟩ := Repair.generation x
  obtain ⟨_, _, rfl, _, p⟩ := d.pi_inv
  obtain ⟨_, _, k, _, q⟩ := j.pi_inv
  cases k
  obtain ⟨_, b⟩ := codomain h
  have z := (valid h).sorts r.ax
  have f := instantiate y z
  have g := instantiate b z
  rw [sh, inst_ren_succ] at f
  have c := p.sub (single (sort e))
  rw [← inst, inst_ren_succ] at c
  exact ⟨_, _, f, g, (Conv.red (q.sub (single (sort e)))).trans (.symm (.red c))⟩

theorem read (r : Rules P e) (v : Valid P .only Γ) (n : NF m)
    (d : SomeSort P Γ (tag e T m)) : Found P Γ m T := by
  obtain ⟨_, _, k, y⟩ := d
  obtain ⟨_, _, rfl, a, b⟩ := k.pi_inv
  have w : NF (app (var 0) (sh (wrap e m))) :=
    .app .var ((NF.lam NF.sort (n.ren _)).ren _) (by intro _ _ eq; cases eq)
  cases w.frozen b
  obtain ⟨_, z⟩ := codomain y
  obtain ⟨_, _, t, u, _⟩ := Pair.appInv z
  obtain ⟨_, _, l, h, _⟩ := ((a.ren Nat.succ).trans (Pair.varInv t .zero)).pi_inv
  cases l
  have j := Thin.drop v u (m := wrap e m) .refl
  have g := h.ren Nat.pred
  rw [Thin.lower] at g
  rw [Thin.lower] at j
  exact readWrap r j g

theorem tagWalk (h : Walk 0 m n) : Walk 0 (tag e T m) (tag e T n) := by
  have w : Walk 0 (wrap e m) (wrap e n) := .lam .nil (up h)
  exact .pi .nil (.app .nil (up w))

theorem project (h : Walk 0 m n) (x : SomeSort P Γ m) : SomeSort P Γ n := by
  obtain ⟨_, _, u, d⟩ := x
  obtain ⟨_, p, q⟩ := h.project u
  exact ⟨_, _, q, p.sorting d⟩

end FrontierResearch.PrincipalSupply
