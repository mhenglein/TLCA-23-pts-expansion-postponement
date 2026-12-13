import FrontierResearch.HeadCall

namespace FrontierResearch.RootSubst
open Tm Regular HeadCall Universal
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {A X B T b a v w : Tm S}

/-- Only a declaration, with no product rule or specified body type
    at the output. A and X can be related by conversion in either direction. -/
def Substitution (P : Spec S) :=
  ∀ {Γ A b T a X}, R P (A :: Γ) b T → R P Γ a X → Conv A X →
    Recover P Γ (b.inst a)

theorem ordinary (d : R P (A :: Γ) b T) (k : R P Γ a X) (c : Conv A X) :
    D P Γ (b.inst a) (T.inst a) := by
  obtain ⟨_, h⟩ := ProductHead.previous d
  exact instantiate (Subject.sound d)
    (.conv rfl (Subject.sound k) (Subject.sound h) c.symm)

theorem necessary (h : EP P) : Substitution P := by
  intro Γ A b T a X d k c
  obtain ⟨_, _, u⟩ := Repair.drop (h _ _ _ (ordinary d k c))
  exact ⟨_, .refl, _, u⟩

theorem test (h : Substitution P) : Test P := by
  intro Γ A b a T d
  obtain ⟨_, _, f, x, _⟩ := Pair.appInv d
  obtain ⟨_, _, r, g, _⟩ := Repair.generation f
  obtain ⟨_, _, eq, t, _⟩ := r.pi_inv
  cases eq
  exact h g x (.red t)

theorem criterion :
    (∀ (S : Type u) (P : Spec S), EP P) ↔
    (∀ (S : Type u) (P : Spec S), Substitution P) :=
  ⟨fun h _ _ => necessary (h _ _), fun h => HeadCall.criterion.mpr (fun _ _ => test (h _ _))⟩

theorem universal :
    (∀ (S : Type u) (P : Spec S), EP P) ↔ Substitution Ω :=
  HeadCall.universal.trans ⟨fun h => necessary (fixed.mpr h), test⟩

/-- If the body and argument can ever meet at one declaration, their
    reductions may be entirely independent. -/
theorem meet (r : Red b w) (s : Red a v) (d : R P (X :: Γ) w T) (g : R P Γ v X) :
    Recover P Γ (b.inst a) :=
  ⟨_, (r.sub (single a)).trans (Root.arg w s), _, instantiate d g⟩

/-- A single call, with a sorted original domain and a strict mismatch.
    Every reduct of the contractum lacks every R typing. No pair of
    separately reduced terms can meet at any intermediate declaration. -/
def Bad (P : Spec S) :=
  ∃ Γ A b a T X B s, R P Γ (app (lam A b) a) T ∧
    R P (A :: Γ) b B ∧ R P Γ A (sort s) ∧ R P Γ a X ∧ Red A X ∧
    D P Γ (b.inst a) T ∧
    (∀ v U, Red (b.inst a) v → ¬ R P Γ v U) ∧
    ∀ w v Y E, Red b w → Red a v → R P Γ v Y → ¬ R P (Y :: Γ) w E

theorem failure (bad : ¬ EP P) : Bad Ω := by
  apply Classical.byContradiction
  intro no
  apply bad
  suffices h : Test Ω from HeadCall.universal.mpr h S P
  intro Γ A b a T d
  apply Classical.byContradiction
  intro miss
  obtain ⟨_, _, f, k, _⟩ := Pair.appInv d
  obtain ⟨_, _, r, g, p⟩ := Repair.generation f
  obtain ⟨_, _, eq, t, _⟩ := r.pi_inv
  cases eq
  obtain ⟨_, z⟩ := domain p
  exact no ⟨_, _, _, _, _, _, _, _, d, g, z, k, t,
    Subject.reduction (Subject.sound d) .beta,
    fun _ _ e u => miss ⟨_, e, _, u⟩, fun _ _ _ _ l j x y => miss (meet l j y x)⟩

theorem refute (w : Bad P) : ¬ EP P := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, o, no, _⟩ := w
  intro ep
  obtain ⟨_, _, d⟩ := Repair.drop (ep _ _ _ o)
  exact no _ _ .refl d

end FrontierResearch.RootSubst
