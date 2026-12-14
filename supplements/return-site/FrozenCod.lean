import FrozenChallenge

namespace FrontierResearch.Frozen
open Tm Regular
open NormalTelescope (applyConv)
open Uniqueness (piParts)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {G Γ Δ Z : List (Tm S)} {s t : S} {A B X Y T U V W F : Tm S}
  {u v a b c f g h n r x y z m : Tm S} {σ τ : Nat → Tm S} {i j l : Nat}

theorem Shift.one (x : D P (Γ ++ G) a A) : Shift P G (A :: Γ) Γ (single a) :=
  ⟨Barrier.one x, fun _ => rfl⟩

theorem Fits.lower (h : Fits P G (A :: Γ) B U) (x : D P (Γ ++ G) A (sort s))
    (d : Red A X) : Fits P G (X :: Γ) B U := by
  have j : Shift P G (A :: Γ) (X :: Γ) var :=
    ⟨VisibleArgument.lowerMap x d, fun _ => rfl⟩
  simpa only [sub_id] using h.move j

theorem Fits.cod (h : Fits P G (A :: Γ) B U) (x : D P (Γ ++ G) A (sort s)) :
    Fits P G Γ (pi A B) (pi A U) := by
  refine ⟨Uniqueness.piCod _ h.conv, ?_⟩
  intro b
  generalize eq : pi A B = M at b
  generalize eu : pi A U = N at b
  have r : Red N (pi A U) := by rw [eu]; exact .refl
  clear eu
  induction b generalizing A B U with
  | move j _ i =>
    subst_vars
    have a := transport x j.ordinary
    exact i (h.move (j.up a)) a rfl (r.sub _)
  | cut t _ i =>
    subst_vars
    obtain ⟨_, _, rfl, l, k⟩ := t.pi_inv
    have g := (h.cut k).lower x l
    exact i g (Subject.reduction x l) rfl (r.trans (.pi l .refl))
  | test y _ i =>
    subst_vars
    obtain ⟨_, _, a, d, rule⟩ := Pair.form y
    obtain ⟨_, t, u, g⟩ := h.test d
    exact i _ (r.trans (.pi .refl t)) (.prod a u rule) g x rfl .refl
  | feed y c k _ =>
    cases eq
    exact (h.move (Shift.one (.conv rfl (Subject.sound y) x c))).win (k _ _ r)

def Answer (P : Spec S) (G Γ : List (Tm S)) (m T : Tm S) :=
  ∃ U, Fits P G Γ T U ∧ R P (Γ ++ G) m U

theorem Answer.finish (x : Answer P G Γ m T) : ∃ U, Red T U ∧ R P (Γ ++ G) m U := by
  obtain ⟨_, k, y⟩ := x
  obtain ⟨_, g, j⟩ := k.conv.join
  exact ⟨_, g, .reduce rfl y j⟩

theorem Answer.sort (x : Answer P G Γ m (Tm.sort s)) : R P (Γ ++ G) m (Tm.sort s) := by
  obtain ⟨_, r, y⟩ := x.finish
  rwa [r.fromSort] at y

theorem Answer.app (f₀ : Answer P G Γ f (pi A B)) (a₀ : Answer P G Γ a A) :
    Answer P G Γ (app f a) (B.inst a) := by
  obtain ⟨_, k, x⟩ := f₀
  obtain ⟨_, j, y⟩ := a₀
  obtain ⟨_, _, r, c, h⟩ := k.feed y j.conv.symm
  exact ⟨_, h, applyConv (.reduce rfl x r) y c⟩

end FrontierResearch.Frozen
