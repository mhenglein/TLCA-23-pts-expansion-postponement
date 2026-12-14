import FrontierResearch.ResidualCallLaws

namespace FrontierResearch.ResidualCall
open Tm Regular
open NormalTelescope (applyConv feed)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {s t : S} {A B T U M N : Tm S}
  {u a b c d f g h m r x y : Tm S} {i j k l : Nat}

theorem Fits.cod (h : Fits P (A :: Γ) B U) (x : D P Γ A (sort s)) :
    Fits P Γ (pi A B) (pi A U) := by
  refine ⟨Uniqueness.piCod _ h.conv, ?_⟩
  intro b
  generalize eq : pi A B = M at b
  generalize eu : pi A U = N at b
  have r : Red N (pi A U) := by rw [eu]; exact .refl
  clear eu
  induction b generalizing A B U with
  | move j _ i =>
    subst_vars
    have a := transport x j
    exact i (h.move (extend j a)) a rfl (r.sub _)
  | cut t _ i =>
    subst_vars
    obtain ⟨_, _, rfl, l, k⟩ := t.pi_inv
    have g := (h.cut k).change (VisibleArgument.lowerMap x l)
    exact i g (Subject.reduction x l) rfl (r.trans (.pi l .refl))
  | test y _ i =>
    subst_vars
    obtain ⟨_, _, a, d, rule⟩ := Pair.form y
    obtain ⟨_, t, u, g⟩ := h.test d
    exact i _ (r.trans (.pi .refl t)) (.prod a u rule) g x rfl .refl
  | feed y c k _ =>
    cases eq
    exact (h.move (Barrier.one (.conv rfl y x c))).win (k _ _ r)

def Answer (P : Spec S) (Γ : List (Tm S)) (m T : Tm S) :=
  ∃ U, Fits P Γ T U ∧ R P Γ m U

theorem Answer.finish (x : Answer P Γ m T) : ∃ U, Red T U ∧ R P Γ m U := by
  obtain ⟨_, k, y⟩ := x
  obtain ⟨_, g, j⟩ := k.conv.join
  exact ⟨_, g, .reduce rfl y j⟩

theorem Answer.sort (x : Answer P Γ m (Tm.sort s)) : R P Γ m (Tm.sort s) := by
  obtain ⟨_, r, y⟩ := x.finish
  rwa [r.fromSort] at y

theorem Answer.app (f₀ : Answer P Γ f (pi A B)) (a₀ : Answer P Γ a A) :
    Answer P Γ (app f a) (B.inst a) := by
  obtain ⟨_, k, x⟩ := f₀
  obtain ⟨_, j, y⟩ := a₀
  obtain ⟨_, _, r, c, h⟩ := k.feed (Subject.sound y) j.conv.symm
  exact ⟨_, h, applyConv (.reduce rfl x r) y c⟩

end FrontierResearch.ResidualCall
