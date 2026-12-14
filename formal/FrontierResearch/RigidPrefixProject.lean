import FrontierResearch.RigidPrefixMark

namespace FrontierResearch.RigidPrefix
open Tm Regular
universe u
variable {S : Type u} {P : Spec S} {p q t : S} {X Y : Tm S} {u c g h m n r w y z : Tm S}
  {i j k l : Nat}

theorem Mark.cross (u : Mark P k m n) (r : Par m X) :
    ∃ Y, Mark P k X Y ∧ Red n Y := by
  induction u generalizing X with
  | var => cases r; exact ⟨_, .var, .refl⟩
  | sort => cases r; exact ⟨_, .sort, .refl⟩
  | pi _ _ i j =>
    cases r with
    | pi l w =>
      obtain ⟨_, z, p⟩ := i l
      obtain ⟨_, y, q⟩ := j w
      exact ⟨_, .pi z y, .pi p q⟩
  | lam _ _ i j =>
    cases r with
    | lam l w =>
      obtain ⟨_, z, p⟩ := i l
      obtain ⟨_, y, q⟩ := j w
      exact ⟨_, .lam z y, .lam p q⟩
  | app _ _ i j =>
    cases r with
    | app l w =>
      obtain ⟨_, z, p⟩ := i l
      obtain ⟨_, y, q⟩ := j w
      exact ⟨_, .app z y, .app p q⟩
    | beta l w =>
      obtain ⟨_, z, p⟩ := i (.lam (.id _) l)
      obtain ⟨_, y, q⟩ := j w
      cases z with
      | lam _ t => exact ⟨_, t.inst y, (Red.app p q).trans .beta⟩
  | beta g _ _ i j =>
    cases r with
    | app l w =>
      cases l with
      | lam h t =>
        obtain ⟨_, z, p⟩ := i t
        obtain ⟨_, y, q⟩ := j w
        exact ⟨_, .beta (g.red h.red t.red w.red) z y, (p.sub (single _)).trans (Root.arg _ q)⟩
    | beta l w =>
      obtain ⟨_, z, p⟩ := i l
      obtain ⟨_, y, q⟩ := j w
      exact ⟨_, z.inst y, (p.sub (single _)).trans (Root.arg _ q)⟩

theorem Mark.project (u : Mark P k m n) (r : Red m X) :
    ∃ Y, Mark P k X Y ∧ Red n Y := by
  apply r.preserve (Q := fun z => ∃ y, Mark P k z y ∧ Red n y) _ ⟨_, u, .refl⟩
  rintro _ _ ⟨_, g, w⟩ p
  obtain ⟨_, c, t⟩ := g.cross p
  exact ⟨_, c, w.trans t⟩

end FrontierResearch.RigidPrefix
