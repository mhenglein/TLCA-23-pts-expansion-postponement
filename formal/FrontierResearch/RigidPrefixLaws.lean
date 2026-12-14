import FrontierResearch.RigidPrefix

namespace FrontierResearch.RigidPrefix
open Tm Regular
open NormalTelescope (feed)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {s t : S} {A B X Y T U V W F M N : Tm S}
  {u v a b d f g h r w x y z : Tm S} {σ : Nat → Tm S} {i j k l : Nat}

abbrev Relation (S : Type u) := Nat → Tm S → Tm S → Prop

structure Closed (P : Spec S) (F : Relation S) : Prop where
  conv : ∀ {k T U}, F k T U → Conv T U
  move : ∀ {k l T U σ}, F k T U → Fixes k l σ → F l (T.sub σ) (U.sub σ)
  cut : ∀ {k T U X}, F k T U → Red T X → F k X U
  test : ∀ {Γ k T U s}, F k T U → R P Γ T (sort s) → ∃ W, Red U W ∧ R P Γ W (sort s) ∧ F k T W
  feed : ∀ {k A B U}, F k (pi A B) U → ∀ a, ∃ X Y, Red U (pi X Y) ∧ F k (B.inst a) (Y.inst a)

theorem Closed.fits {F : Relation S} (v : Closed P F) (h : F k T U) : Fits P k T U := by
  refine ⟨v.conv h, ?_⟩
  intro b
  induction b with
  | move j _ i => exact i (v.move h j)
  | cut r _ i => exact i (v.cut h r)
  | test x _ i =>
    obtain ⟨_, r, y, g⟩ := v.test h x
    exact i _ r y g
  | feed x _ i =>
    obtain ⟨_, _, r, g⟩ := v.feed h x
    exact i _ _ r g

theorem Fits.same : Fits P k T T := by
  have v : Closed P (fun _ X Y => Red Y X) := {
    conv h := .symm (.red h)
    move h _ := h.sub _
    cut h t := h.trans t
    test h x := ⟨_, h, x, .refl⟩
    feed h _ := ⟨_, _, h, .refl⟩
  }
  exact v.fits .refl

theorem Fits.trans (h : Fits P k T U) (j : Fits P k U V) : Fits P k T V := by
  have v : Closed P (fun l X Y => ∃ W, Fits P l X W ∧ Fits P l W Y) := {
    conv := by rintro _ _ _ ⟨_, f, g⟩; exact f.conv.trans g.conv
    move := by rintro _ _ _ _ _ ⟨_, f, g⟩ d; exact ⟨_, f.move d, g.move d⟩
    cut := by rintro _ _ _ _ ⟨_, f, g⟩ d; exact ⟨_, f.cut d, g⟩
    test := by
      rintro _ _ _ _ _ ⟨_, f, g⟩ x
      obtain ⟨_, l, y, u⟩ := f.test x
      obtain ⟨_, t, z, w⟩ := (g.cut l).test y
      exact ⟨_, t, z, _, u, w⟩
    feed := by
      rintro _ _ _ _ ⟨_, f, g⟩ x
      obtain ⟨_, _, l, _, u⟩ := f.feed x
      obtain ⟨_, _, t, _, w⟩ := (g.cut l).feed x
      exact ⟨_, _, t, _, u, w⟩
  }
  exact v.fits ⟨_, h, j⟩

theorem Fits.cod (h : Fits P (k+1) B U) : Fits P k (pi A B) (pi A U) := by
  refine ⟨Uniqueness.piCod _ h.conv, ?_⟩
  intro b
  generalize eq : pi A B = M at b
  generalize eu : pi A U = N at b
  have r : Red N (pi A U) := by rw [eu]; exact .refl
  clear eu
  induction b generalizing A B U with
  | move j _ i =>
    subst_vars
    exact i (h.move j.up) rfl (r.sub _)
  | cut t _ i =>
    subst_vars
    obtain ⟨_, _, rfl, l, v⟩ := t.pi_inv
    exact i (h.cut v) rfl (r.trans (.pi l .refl))
  | test y _ i =>
    subst_vars
    obtain ⟨_, _, a, d, rule⟩ := Pair.form y
    obtain ⟨_, t, u, g⟩ := h.test d
    exact i _ (r.trans (.pi .refl t)) (.prod a u rule) g rfl .refl
  | feed a t _ =>
    cases eq
    exact (h.move (.plug a)).win (t _ _ r)

end FrontierResearch.RigidPrefix
