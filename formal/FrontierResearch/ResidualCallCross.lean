import FrontierResearch.ResidualCallSub

namespace FrontierResearch.ResidualCall
open Tm Regular
open NormalTelescope (prod)
open Uniqueness (view)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {p q t : S} {X Y T : Tm S}
  {u a b c d f g h m n r x y z : Tm S} {i j k l : Nat} {H : Source S}

theorem Mark.cross (u : Mark P H Γ m n) (r : Par m X) (d : D P Γ m T) :
    ∃ Y, Mark P H Γ X Y ∧ Red n Y := by
  induction u generalizing X T with
  | var => cases r; exact ⟨_, .var, .refl⟩
  | sort => cases r; exact ⟨_, .sort, .refl⟩
  | pi _ _ i j =>
    cases view d with
    | prod a b _ _ =>
      cases r with
      | pi l k =>
        obtain ⟨_, z, p⟩ := i l a
        obtain ⟨_, y, q⟩ := j k b
        have c := y.change (Subject.parallel b k) (VisibleArgument.lowerMap a l.red)
        exact ⟨_, .pi z c, .pi p q⟩
  | lam _ _ i j =>
    cases view d with
    | abs b h _ =>
      obtain ⟨_, a⟩ := domain h
      cases r with
      | lam l k =>
        obtain ⟨_, z, p⟩ := i l a
        obtain ⟨_, y, q⟩ := j k b
        have c := y.change (Subject.parallel b k) (VisibleArgument.lowerMap a l.red)
        exact ⟨_, .lam z c, .lam p q⟩
  | app _ _ i j =>
    cases view d with
    | app f a _ =>
      cases r with
      | app l k =>
        obtain ⟨_, z, p⟩ := i l f
        obtain ⟨_, y, q⟩ := j k a
        exact ⟨_, .app z y, .app p q⟩
      | beta l k =>
        obtain ⟨_, _, _, b, x⟩ := call d
        obtain ⟨_, z, p⟩ := i (.lam (.id _) l) f
        obtain ⟨_, y, q⟩ := j k a
        cases z with
        | lam _ t =>
          exact ⟨_, t.inst y (Subject.parallel b l) (Subject.parallel x k),
            (Red.app p q).trans .beta⟩
  | beta g _ _ i j =>
    obtain ⟨_, _, a, b, x⟩ := call d
    cases r with
    | app l k =>
      cases l with
      | lam h t =>
        obtain ⟨_, z, p⟩ := i t b
        obtain ⟨_, y, q⟩ := j k x
        have c := z.change (Subject.parallel b t) (VisibleArgument.lowerMap a h.red)
        exact ⟨_, .beta (g.red h.red t.red k.red) c y, (p.sub (single _)).trans (Root.arg _ q)⟩
    | beta l k =>
      obtain ⟨_, z, p⟩ := i l b
      obtain ⟨_, y, q⟩ := j k x
      exact ⟨_, z.inst y (Subject.parallel b l) (Subject.parallel x k),
        (p.sub (single _)).trans (Root.arg _ q)⟩

theorem Mark.project (u : Mark P H Γ m n) (r : Red m X) (d : D P Γ m T) :
    ∃ Y, Mark P H Γ X Y ∧ Red n Y := by
  suffices D P Γ X T ∧ ∃ Y, Mark P H Γ X Y ∧ Red n Y from this.2
  apply r.preserve (Q := fun z => D P Γ z T ∧ ∃ y, Mark P H Γ z y ∧ Red n y)
    _ ⟨d, _, u, .refl⟩
  rintro _ _ ⟨x, _, g, k⟩ p
  obtain ⟨_, c, t⟩ := g.cross p x
  exact ⟨Subject.parallel x p, _, c, k.trans t⟩

end FrontierResearch.ResidualCall
