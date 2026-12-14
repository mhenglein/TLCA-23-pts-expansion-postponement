import FrontierResearch.ResidualCallChallenge

namespace FrontierResearch.ResidualCall
open Tm Regular
open ContextStep (sh)
open NormalTelescope (feed)
open FreshApplied (Fresh)
open DependentRead (Trace)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p s t : S} {A X Y T U V W : Tm S}
  {u v a b c f g h r w x y z : Tm S} {i j k l : Nat}

theorem Fits.expand (h : Fits P Γ T U) (r : Red V U) : Fits P Γ T V := by
  refine ⟨h.conv.trans (.symm (.red r)), ?_⟩
  intro b
  induction b generalizing U with
  | move j _ i => exact i (h.move j) (r.sub _)
  | cut t _ i => exact i (h.cut t) r
  | test x k _ =>
    obtain ⟨_, l, y, g⟩ := h.test x
    exact g.win (k _ (r.trans l) y)
  | feed x c k _ =>
    obtain ⟨_, _, l, _, g⟩ := h.feed x c
    exact g.win (k _ _ (r.trans l))

theorem Fits.same : Fits P Γ T T := by
  have v : Closed P (fun _ X Y => Red Y X) := {
    conv h := .symm (.red h)
    move h _ := h.sub _
    cut h t := h.trans t
    test h x := ⟨_, h, x, .refl⟩
    feed h _ _ := ⟨_, _, h, .refl⟩
  }
  exact v.fits .refl

theorem Fits.trans (h : Fits P Γ T U) (j : Fits P Γ U V) : Fits P Γ T V := by
  have v : Closed P (fun Γ X Y => ∃ W, Fits P Γ X W ∧ Fits P Γ W Y) := {
    conv := by rintro _ _ _ ⟨_, f, g⟩; exact f.conv.trans g.conv
    move := by rintro _ _ _ _ _ ⟨_, f, g⟩ k; exact ⟨_, f.move k, g.move k⟩
    cut := by rintro _ _ _ _ ⟨_, f, g⟩ k; exact ⟨_, f.cut k, g⟩
    test := by
      rintro _ _ _ _ ⟨_, f, g⟩ x
      obtain ⟨_, l, y, u⟩ := f.test x
      obtain ⟨_, t, z, w⟩ := (g.cut l).test y
      exact ⟨_, t, z, _, u, w⟩
    feed := by
      rintro _ _ _ _ _ _ ⟨_, f, g⟩ x c
      obtain ⟨_, _, l, p, u⟩ := f.feed x c
      obtain ⟨_, _, t, _, w⟩ := (g.cut l).feed x p
      exact ⟨_, _, t, _, u, w⟩
  }
  exact v.fits ⟨_, h, j⟩

theorem Fits.wk (h : Fits P Γ T U) (x : R P Γ A (sort s)) :
    Fits P (A :: Γ) (sh T) (sh U) := by
  simp only [sh, ren_as_sub]
  apply h.move
  have a := Subject.sound x
  refine ⟨(valid a).extend a, ?_⟩
  intro i X l
  rw [← ren_as_sub]
  exact .wk ((valid a).vars l) a

theorem Fits.trace (w : Fresh P e) (h : Trace P e Γ T U) : Fits P Γ T U := by
  have v : Closed P (fun Γ X Y => ∃ W, Red Y W ∧ Trace P e Γ X W) := {
    conv := by rintro _ _ _ ⟨_, r, f⟩; exact f.conv.trans (.symm (.red r))
    move := by rintro _ _ _ _ _ ⟨_, r, f⟩ k; exact ⟨_, r.sub _, f.move k⟩
    cut := by
      rintro _ _ _ _ ⟨_, r, f⟩ k
      obtain ⟨_, g, j⟩ := f.project k
      exact ⟨_, r.trans j, g⟩
    test := by
      rintro _ _ _ _ ⟨_, r, f⟩ x
      exact ⟨_, r, f.sorted w x, _, .refl, f⟩
    feed := by
      rintro _ _ _ _ _ _ ⟨_, r, f⟩ x c
      obtain ⟨_, _, rfl, _, g⟩ := f.expose x c
      exact ⟨_, _, r, _, .refl, g⟩
  }
  exact v.fits ⟨_, .refl, h⟩

end FrontierResearch.ResidualCall
