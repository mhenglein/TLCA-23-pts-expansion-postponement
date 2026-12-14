import FrontierResearch.ResidualCallCriterion

namespace FrontierResearch.ResidualCall
open Tm Regular
open Delay (advance)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {s t : S} {A T U M : Tm S}
  {u v a b d f g h m n r x y z : Tm S} {i j k l : Nat} {H : Source S}

def Through (P : Spec S) (Γ : List (Tm S)) (M : Tm S) :=
  ∀ k A n, Site A (advance k M) n → Returns P (A.full.over Γ)

theorem Round.reply (r : Round M m n)
    (h : ∀ A y, Site A M y → Returns P (A.full.over Γ)) (t : R P Γ m T) :
    ∃ U, Red T U ∧ R P Γ n U := by
  induction r generalizing T with
  | nil => exact ⟨_, .refl, t⟩
  | one a b => exact preserve (h _ _ a) t (b.mark (Subject.sound t))
  | join _ _ i j =>
    obtain ⟨_, x, y⟩ := i t
    obtain ⟨_, u, z⟩ := j y
    exact ⟨_, x.trans u, z⟩

theorem allRounds (h : Through P Γ M) (t : R P Γ M T) (k : Nat) :
    ∃ U, Red T U ∧ R P Γ (advance k M) U := by
  induction k with
  | zero => exact ⟨_, .refl, t⟩
  | succ k j =>
    obtain ⟨_, x, y⟩ := j
    obtain ⟨_, u, z⟩ := (round _).reply (h k) y
    rw [Budget.compose k 1]
    exact ⟨_, x.trans u, z⟩

theorem handles (h : Through P Γ M) (t : R P Γ M T) :
    Root.Handles P Γ M T := by
  intro v d
  obtain ⟨k, l⟩ := Parallel.count d
  obtain ⟨_, u, z⟩ := allRounds h t k
  exact ⟨_, _, Delay.bound l, u, z⟩

theorem originalSort (h : Through P Γ M) (t : R P Γ M (sort s))
    (k : Nat) : R P Γ (advance k M) (sort s) := by
  obtain ⟨_, g, y⟩ := allRounds h t k
  rwa [g.fromSort] at y

theorem finalTest (P : Spec S) : EP P ↔ ∀ H, Returns P H := by
  constructor
  · exact fun h _ => exactReturns h
  · intro h
    apply Root.sufficient
    intro Γ A b a T U x l
    exact handles (fun _ _ _ _ => h _) x (.trans .beta l)

theorem redex (P : Spec S) : ¬ EP P ↔ ∃ H, Failure P H := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro k
    exact h ((finalTest P).mpr fun H =>
      @Classical.byContradiction (Returns P H) fun n => k ⟨_, fail n⟩)
  · rintro ⟨_, f⟩ h
    exact failure.mpr f (exactReturns h)

end FrontierResearch.ResidualCall
