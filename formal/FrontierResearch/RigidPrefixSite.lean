import FrontierResearch.RigidPrefixCarry

namespace FrontierResearch.RigidPrefix
open Tm Regular
open NormalTelescope (feed)
open ResidualCall (Source Site)
universe u
variable {S : Type u} {P : Spec S} {e t : S} {A X Y V W : Tm S} {u v a d g h m n r w x : Tm S}
  {i j k l : Nat} {H : Source S}

theorem Mark.fits (r : Mark P k m n) : Fits P k m n := by
  have v : Closed P (fun l X Y => ∃ W, Mark P l X W ∧ Red Y W) := {
    conv := by
      rintro _ _ _ ⟨_, g, t⟩
      exact (Conv.red g.red).trans (.symm (.red t))
    move := by
      rintro _ _ _ _ _ ⟨_, g, t⟩ u
      exact ⟨_, g.move u, t.sub _⟩
    cut := by
      rintro _ _ _ _ ⟨_, g, t⟩ u
      obtain ⟨_, j, d⟩ := g.project u
      exact ⟨_, j, t.trans d⟩
    test := by
      rintro _ _ _ _ _ ⟨_, g, t⟩ x
      exact ⟨_, t, g.sorting x, _, g, .refl⟩
    feed := by
      rintro _ _ _ _ ⟨_, g, t⟩ a
      cases g with
      | pi _ w => exact ⟨_, _, t, _, w.inst (.id a), .refl⟩
  }
  exact v.fits ⟨_, r, .refl⟩

def Local (P : Spec S) (k : Nat) (H : Source S) :=
  Ready P (k + H.ctx.length) H.ann H.body H.arg

theorem mark (r : Site H m n) (h : Local P k H) : Mark P k m n := by
  induction r generalizing k with
  | root => exact .beta h (.id _) (.id _)
  | fn _ i => exact .app (i h) (.id _)
  | arg _ i => exact .app (.id _) (i h)
  | ann _ i => exact .lam (i h) (.id _)
  | dom _ i => exact .pi (i h) (.id _)
  | body _ i =>
    refine .lam (.id _) (i ?_)
    simp only [Local, Source.over, List.length_append, List.length_cons, List.length_nil,
      Nat.add_right_comm k 1, Nat.add_assoc, Nat.zero_add] at h ⊢
    exact h
  | cod _ i =>
    refine .pi (.id _) (i ?_)
    simp only [Local, Source.over, List.length_append, List.length_cons, List.length_nil,
      Nat.add_right_comm k 1, Nat.add_assoc, Nat.zero_add] at h ⊢
    exact h

theorem first (r : Red A V) (h : ¬ Fits P k A V) :
    ∃ X Y H, Red A X ∧ Site H X Y ∧ Red Y V ∧ Fits P k A X ∧
      ¬ Fits P k X Y ∧ ¬ Local P k H := by
  obtain ⟨_, _, _, t, d, u, g, e⟩ := DomainDescent.cut (Q := Fits P k A) r .same h
  have n := fun w => e (g.trans w)
  exact ⟨_, _, _, t, d, u, g, n, fun w => n (mark d w).fits⟩

end FrontierResearch.RigidPrefix
