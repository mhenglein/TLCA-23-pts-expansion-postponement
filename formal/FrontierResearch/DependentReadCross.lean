import FrontierResearch.DependentReadPass

namespace FrontierResearch.DependentRead
open Tm Regular
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {e p q t : S} {X Y T U : Tm S}
  {u a c d g h m n r y z : Tm S} {i j k l : Nat}

theorem Pass.par (h : Pass P e m n) : Par m n := by
  induction h with
  | var => exact .var
  | sort => exact .sort
  | app _ _ i j => exact .app i j
  | lam _ _ i j => exact .lam i j
  | pi _ _ i j => exact .pi i j
  | beta _ _ _ i j => exact .beta i j

theorem Pass.cross (u : Pass P e T U) (r : Par T X) :
    ∃ Y, Pass P e X Y ∧ Red U Y := by
  induction u generalizing X with
  | var => cases r; exact ⟨_, .var, .refl⟩
  | sort => cases r; exact ⟨_, .sort, .refl⟩
  | pi _ _ i j =>
    cases r with
    | pi l k =>
      obtain ⟨_, z, p⟩ := i l
      obtain ⟨_, y, q⟩ := j k
      exact ⟨_, .pi z y, .pi p q⟩
  | lam _ _ i j =>
    cases r with
    | lam l k =>
      obtain ⟨_, z, p⟩ := i l
      obtain ⟨_, y, q⟩ := j k
      exact ⟨_, .lam z y, .lam p q⟩
  | app _ _ i j =>
    cases r with
    | app l k =>
      obtain ⟨_, z, p⟩ := i l
      obtain ⟨_, y, q⟩ := j k
      exact ⟨_, .app z y, .app p q⟩
    | beta l k =>
      obtain ⟨_, z, p⟩ := i (.lam (.id _) l)
      obtain ⟨_, y, q⟩ := j k
      cases z with
      | lam _ t => exact ⟨_, t.inst y, (Red.app p q).trans .beta⟩
  | beta g _ _ i j =>
    cases r with
    | app l k =>
      cases l with
      | lam h t =>
        obtain ⟨_, z, p⟩ := i t
        obtain ⟨_, y, q⟩ := j k
        exact ⟨_, .beta (g.red h.red) z y, (p.sub (single _)).trans (Root.arg _ q)⟩
    | beta l k =>
      obtain ⟨_, z, p⟩ := i l
      obtain ⟨_, y, q⟩ := j k
      exact ⟨_, z.inst y, (p.sub (single _)).trans (Root.arg _ q)⟩

theorem Pass.project (u : Pass P e T U) (r : Red T X) :
    ∃ Y, Pass P e X Y ∧ Red U Y := by
  apply r.preserve (Q := fun z => ∃ y, Pass P e z y ∧ Red U y) _ ⟨_, u, .refl⟩
  rintro _ _ ⟨_, g, d⟩ p
  obtain ⟨_, c, t⟩ := g.cross p
  exact ⟨_, c, d.trans t⟩

theorem Pass.left (u : Pass P e (sh m) n) : ∃ a, Pass P e m a ∧ n = sh a := by
  obtain ⟨_, _, rfl⟩ := Subject.pull m Nat.succ u.par
  have t := u.ren Nat.pred
  rw [sh, Thin.lower, Thin.lower] at t
  exact ⟨_, t, rfl⟩

end FrontierResearch.DependentRead
