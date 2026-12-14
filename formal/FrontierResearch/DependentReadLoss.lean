import FrontierResearch.DependentReadEvent

namespace FrontierResearch.DependentRead
open Tm Regular
open ExtraArgument.Fixed (NF)
open FreshApplied (Fresh)
open Delay (advance)
open SingleChange (SomeSort)
open ClosedReturn (Lost)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p s t : S} {A Y M : Tm S}
  {u v a b c d f g h m n w x y z : Tm S} {i j k l : Nat}

def ChangeAt (P : Spec S) (e : S) (Q : Tm S → Prop) (M : Tm S) :=
  ∃ A n u v, Event A M n ∧ Red M u ∧ Event (dev A) u v ∧ Red v (dev M) ∧
    Q u ∧ ¬ Q v ∧ ¬ Allows P e (dev A) ∧ ¬ Allows P e A ∧
    ∀ Y, Family P e Y → NF Y → ¬ Conv A Y

def First (P : Spec S) (e : S) (Q : Tm S → Prop) (M : Tm S) (i : Nat) :=
  (∀ j, j ≤ i → Q (advance j M)) ∧ ¬ Q (advance (i+1) M) ∧
    ChangeAt P e Q (advance i M)

theorem first (w : Fresh P e) {Q : Tm S → Prop}
    (h : ∀ {x y}, Q x → Pass P e x y → Q y)
    (a : Q M) (n : ¬ Q (advance k M)) : ∃ i, i < k ∧ First P e Q M i := by
  induction k using Nat.strongRecOn with
  | ind k j =>
    cases k with
    | zero => exact (n a).elim
    | succ k =>
      by_cases g : ∀ u, u ≤ k → Q (advance u M)
      · rw [Budget.compose k 1] at n
        change ¬ Q (dev (advance k M)) at n
        obtain ⟨A, _, _, _, d, l, t, z, x, y⟩ := (series _).cut (g k (Nat.le_refl _)) n
        have f : ¬ Allows P e (dev A) := fun b => y (h x (t.pass b))
        have b : ¬ Allows P e A := fun p => f (p.red (Par.id _).triangle.red)
        refine ⟨k, Nat.lt_succ_self k, g, ?_, A, _, _, _, d, l, t, z, x, y, f, b,
          fun _ c v m => b (familyAllows w c v m)⟩
        rw [Budget.compose k 1]
        exact n
      · have z : ∃ u, u ≤ k ∧ ¬ Q (advance u M) := by
          apply Classical.byContradiction
          intro d
          exact g fun u l => Classical.byContradiction (fun v => d ⟨u, l, v⟩)
        obtain ⟨u, l, p⟩ := z
        obtain ⟨i, a, v⟩ := j u (by omega) p
        exact ⟨i, by omega, v⟩

/-- The first miss of the original sort need not be permanent. -/
theorem twoLosses (w : Fresh P e)
    (y : R P Γ M (sort s)) (n : Lost P Γ (advance k M)) :
    ∃ i j, i ≤ j ∧ j < k ∧ First P e (fun x => R P Γ x (sort s)) M i ∧
      First P e (SomeSort P Γ) M j := by
  obtain ⟨j, l, t⟩ := first w (Q := SomeSort P Γ) (sortedReduct w)
    ⟨_, _, .refl, y⟩ (TwoActual.noSort.mp n)
  obtain ⟨i, g, d⟩ := first w (Q := fun x => R P Γ x (sort s)) (keepSort w) y
    (k := j+1) (fun h => t.2.1 ⟨_, _, .refl, h⟩)
  exact ⟨i, j, by omega, l, d, t⟩

theorem perpetuity (w : Fresh P e) (x : R P Γ M (sort s))
    (h : ∀ k A n, Event A (advance k M) n → Allows P e (dev A)) :
    LambdaInput.Cofinal P Γ M := by
  apply Classical.byContradiction
  intro t
  obtain ⟨_, u⟩ := ClosedReturn.escape t
  obtain ⟨_, _, _, _, v, _⟩ := twoLosses w x u
  obtain ⟨_, _, _, _, d, _, _, _, _, _, b, _⟩ := v.2.2
  exact b (h _ _ _ d)

end FrontierResearch.DependentRead
