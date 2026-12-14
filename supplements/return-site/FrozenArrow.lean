import FrozenSupply
import ReturnOnly

namespace FrontierResearch.Frozen
open Tm Regular
open NormalTelescope (applyConv)
open Uniqueness (piParts)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {G Γ Δ Z : List (Tm S)} {s t : S} {A B X Y T U V W F : Tm S}
  {u v a b c f g h n r x y z m : Tm S} {σ τ : Nat → Tm S} {i j l : Nat}
open FreshApplied (Fresh)
open ReturnSite (input lhs rhs argument first second actual place)
variable {e p : S} {L M : Tm S}

/-- Interpret a fixed term at the end of any extension. -/
def old (Γ : List (Tm S)) (T : Tm S) := T.ren (fun i => i + Γ.length)

theorem oldMove (j : Shift P G Γ Δ σ) (T : Tm S) :
    (old Γ T).sub σ = old Δ T := by
  unfold old
  rw [sub_ren, ren_as_sub]
  congr 1
  funext i
  exact j.fixed i

theorem oldType (v : Valid P .only (Γ ++ G)) (h : R P G T (sort e)) :
    R P (Γ ++ G) (old Γ T) (sort e) := by
  induction Γ with
  | nil =>
    change R P G (T.ren id) (sort e)
    rwa [Spines.renId]
  | cons A Γ i =>
    obtain ⟨_, a⟩ := ProductHead.previous (v.vars .zero)
    have u := Has.wk (i (valid a)) a
    unfold old at *
    rw [ren_ren] at u
    exact u

/-- At these arrows any feed forgets the domain and gives e on
    both sides. Moving through an extension preserves the old type. -/
theorem arrow (w : Fresh P e) (u : R P G (pi B (sort e)) (sort e))
    (c : Conv (pi A (sort e)) (pi B (sort e))) :
    Fits P G [] (pi A (sort e)) (pi B (sort e)) := by
  refine ⟨c, ?_⟩
  suffices ∀ {Γ L U}, Block P G Γ L U → U = old Γ (pi B (sort e)) →
      Conv L U → (∃ X, L = pi X (sort e)) → False by
    intro h
    exact this h (Spines.renId _).symm c ⟨_, rfl⟩
  intro Γ L U b
  induction b with
  | move j _ i =>
    rintro rfl h ⟨_, rfl⟩
    exact i (oldMove j _) (convSub h _) ⟨_, rfl⟩
  | cut t _ i =>
    rintro rfl h ⟨_, rfl⟩
    obtain ⟨_, _, rfl, _, k⟩ := t.pi_inv
    cases k.fromSort
    exact i rfl ((Conv.red t).symm.trans h) ⟨_, rfl⟩
  | test x _ i =>
    rintro rfl h j
    have y := oldType (valid x) u
    cases w.isolated _ (SortPaths.joint (Subject.sound x) (Subject.sound y) h)
    exact i _ .refl y rfl h j
  | feed _ _ k _ =>
    rintro rfl _ ⟨_, g⟩
    cases g
    exact (Fits.same (T := sort e)).win (k _ _ .refl)

theorem identity (w : Fresh P e) : Fits P (input e) [] (lhs e) (rhs e) :=
  arrow w (second w.base) (.red (place e).event.one.red)

theorem answered (w : Fresh P e) : Answer P (input e) [] (argument e) (lhs e) :=
  ⟨_, identity w, actual w.base⟩

end FrontierResearch.Frozen
