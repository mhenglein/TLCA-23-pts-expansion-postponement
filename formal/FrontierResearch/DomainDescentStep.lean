import FrontierResearch.DomainDescent

namespace FrontierResearch.DomainDescent
open Tm Regular
open ResidualCall (Source Site Failure Block Fits Answer)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {p s t o : S} {A X Y U V G : Tm S}
  {u v a b d f g h m n r w x y z : Tm S} {i j k l : Nat} {H : Source S}

theorem locate (r : Erasing.One m n) : ∃ H, Site H m n := by
  induction r with
  | beta => exact ⟨_, .root⟩
  | funPos _ i => obtain ⟨_, s⟩ := i; exact ⟨_, .fn s⟩
  | arg _ i => obtain ⟨_, s⟩ := i; exact ⟨_, .arg s⟩
  | ann _ i => obtain ⟨_, s⟩ := i; exact ⟨_, .ann s⟩
  | body _ i => obtain ⟨_, s⟩ := i; exact ⟨_, .body s⟩
  | dom _ i => obtain ⟨_, s⟩ := i; exact ⟨_, .dom s⟩
  | cod _ i => obtain ⟨_, s⟩ := i; exact ⟨_, .cod s⟩

theorem cut {Q : Tm S → Prop} (t : Red m n) (h : Q m) (k : ¬ Q n) :
    ∃ X Y H, Red m X ∧ Site H X Y ∧ Red Y n ∧ Q X ∧ ¬ Q Y := by
  have g : Q n ∨ ∃ X Y H, Red m X ∧ Site H X Y ∧ Red Y n ∧ Q X ∧ ¬ Q Y := by
    suffices Red m n ∧ (Q n ∨ ∃ X Y H, Red m X ∧ Site H X Y ∧ Red Y n ∧ Q X ∧ ¬ Q Y) from this.2
    apply Erasing.iterate (G := fun z => Red m z ∧
      (Q z ∨ ∃ X Y H, Red m X ∧ Site H X Y ∧ Red Y z ∧ Q X ∧ ¬ Q Y)) _ t ⟨.refl, .inl h⟩
    rintro x y r ⟨u, z⟩
    refine ⟨u.trans r.red, ?_⟩
    rcases z with j | ⟨_, _, _, l, v, b, w⟩
    · by_cases a : Q y
      · exact .inl a
      obtain ⟨_, s⟩ := locate r
      exact .inr ⟨_, _, _, u, s, .refl, j, a⟩
    · exact .inr ⟨_, _, _, l, v, b.trans r.red, w⟩
  exact g.resolve_left k

def Switch (P : Spec S) (Γ : List (Tm S)) (A V a : Tm S) (H : Source S) :=
  ∃ X Y s, Red A X ∧ Site H X Y ∧ Red Y V ∧ D P Γ X (sort s) ∧
    D P Γ a X ∧ ¬ Answer P Γ a X ∧ Answer P Γ a Y ∧ Block P Γ X Y ∧
    Miss P (H.over Γ) Γ X a ∧ Failure P (H.over Γ)

theorem Miss.failure (u : Miss P H Γ X a) : Failure P H := by
  obtain ⟨_, _, _, _, _, _, _, x, n, _, d, o⟩ := u
  exact o.bad (ResidualCall.fail fun w => n (ResidualCall.keepSort w x (d.mark (Subject.sound x))))

theorem switch (h : R P Γ A (sort s)) (r : Red A V) (y : R P Γ a V)
    (k : ¬ Answer P Γ a A) : ∃ H, Switch P Γ A V a H := by
  have g : Answer P Γ a V := ⟨_, .same, y⟩
  obtain ⟨X, Y, H, l, t, j, n, b⟩ := cut (Q := fun U => ¬ Answer P Γ a U) r k (fun z => z g)
  have v := Classical.byContradiction b
  have z := t.event.one.red
  have f : Block P Γ X Y := by
    apply Classical.byContradiction
    intro p
    obtain ⟨_, d, u⟩ := v
    exact n ⟨_, (show Fits P Γ X Y from ⟨.red z, p⟩).trans d, u⟩
  have d := Subject.reduction (Subject.sound h) l
  have u := Has.conv rfl (Subject.sound y) d (.symm (.red (z.trans j)))
  have o := miss f .refl (t.mark d) d u
  exact ⟨_, _, _, _, l, t, j, d, u, n, v, f, o, o.failure⟩

end FrontierResearch.DomainDescent
