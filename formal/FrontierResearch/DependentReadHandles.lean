import FrontierResearch.DependentReadControl

namespace FrontierResearch.DependentRead
open Tm Regular
open FreshApplied (Fresh)
open Delay (advance)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e s t : S} {A T U M : Tm S}
  {u v a b d g h m n r w x y z : Tm S} {i j k l : Nat} {path : Address}

/-- The hypothesis examines only complete developments of the
    subject. It gives a response even to off-path reductions. -/
def Through (P : Spec S) (e : S) (M : Tm S) :=
  ∀ k A n, Event A (advance k M) n → Allows P e (dev A)

theorem Series.reply (w : Fresh P e) (r : Series M m n)
    (h : ∀ A y, Event A M y → Allows P e (dev A)) (t : R P Γ m T) :
    ∃ U, Red T U ∧ R P Γ n U := by
  induction r generalizing T with
  | nil => exact ⟨_, .refl, t⟩
  | one a b => exact preserve w t (b.pass (h _ _ a))
  | join _ _ i j =>
    obtain ⟨_, x, y⟩ := i t
    obtain ⟨_, u, z⟩ := j y
    exact ⟨_, x.trans u, z⟩

theorem allRounds (w : Fresh P e) (h : Through P e M) (t : R P Γ M T) (k : Nat) :
    ∃ U, Red T U ∧ R P Γ (advance k M) U := by
  induction k with
  | zero => exact ⟨_, .refl, t⟩
  | succ k j =>
    obtain ⟨_, x, y⟩ := j
    obtain ⟨_, u, z⟩ := (series _).reply w (h k) y
    rw [Budget.compose k 1]
    exact ⟨_, x.trans u, z⟩

theorem handles (w : Fresh P e) (h : Through P e M) (t : R P Γ M T) :
    Root.Handles P Γ M T := by
  intro v d
  obtain ⟨k, l⟩ := Parallel.count d
  obtain ⟨_, u, z⟩ := allRounds w h t k
  exact ⟨_, _, Delay.bound l, u, z⟩

theorem originalSort (w : Fresh P e) (h : Through P e M) (t : R P Γ M (sort s))
    (k : Nat) : R P Γ (advance k M) (sort s) := by
  obtain ⟨_, g, y⟩ := allRounds w h t k
  rwa [g.fromSort] at y

end FrontierResearch.DependentRead
