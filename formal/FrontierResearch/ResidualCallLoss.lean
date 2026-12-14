import FrontierResearch.ResidualCallSplit

namespace FrontierResearch.ResidualCall
open Tm Regular
open Delay (advance)
open SingleChange (SomeSort)
open ClosedReturn (Lost)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p q s t o : S} {T M : Tm S}
  {u v a b c d g h n r w x y z : Tm S} {i j k l : Nat} {H : Source S}

def Change (P : Spec S) (Γ : List (Tm S)) (Q : Tm S → Prop) (M : Tm S) :=
  ∃ H n u v, Site H M n ∧ Red M u ∧ Site H.full u v ∧ Red v (dev M) ∧
    Q u ∧ ¬ Q v ∧ (∃ T, D P (H.ctx ++ Γ) H.term T) ∧
    (∃ T, D P (H.full.ctx ++ Γ) H.full.term T) ∧ Failure P (H.full.over Γ) ∧
    (∀ {s}, R P Γ u (sort s) → ∃ T, R P (H.full.ctx ++ Γ) H.full.term T) ∧
    (¬ SomeSort P Γ v → ∀ {x s}, Red u x → R P Γ x (sort s) → Actual P (H.full.over Γ) Γ x v s)

def First (P : Spec S) (Γ : List (Tm S)) (Q : Tm S → Prop) (M : Tm S) (i : Nat) :=
  (∀ j, j ≤ i → Q (advance j M)) ∧ ¬ Q (advance (i+1) M) ∧
    Change P Γ Q (advance i M)

theorem first {Q : Tm S → Prop} (y : D P Γ M T)
    (h : ∀ {H x z}, Returns P H → D P Γ x T → Q x → Mark P H Γ x z → Q z)
    (a : Q M) (n : ¬ Q (advance k M)) : ∃ i, i < k ∧ First P Γ Q M i := by
  induction k using Nat.strongRecOn with
  | ind k j =>
    cases k with
    | zero => exact (n a).elim
    | succ k =>
      by_cases g : ∀ u, u ≤ k → Q (advance u M)
      · rw [Budget.compose k 1] at n
        change ¬ Q (dev (advance k M)) at n
        obtain ⟨_, _, _, _, d, l, t, z, x, b⟩ := (round _).cut (g k (Nat.le_refl _)) n
        have e := Subject.reduction y (Budget.steps k M).red
        have c := Subject.reduction e l
        have r := t.mark c
        refine ⟨k, Nat.lt_succ_self k, g, ?_, _, _, _, _, d, l, t, z, x, b,
          d.typed e, t.typed c, fail fun w => b (h w c x r),
          fun j => t.rtyped j, fun o {_ _} p q => lost r p q o c⟩
        rw [Budget.compose k 1]
        exact n
      · have z : ∃ u, u ≤ k ∧ ¬ Q (advance u M) := by
          apply Classical.byContradiction
          intro d
          exact g fun u l => Classical.byContradiction (fun v => d ⟨u, l, v⟩)
        obtain ⟨u, l, p⟩ := z
        obtain ⟨i, a, v⟩ := j u (by omega) p
        exact ⟨i, by omega, v⟩

theorem twoLosses (y : R P Γ M (sort s)) (n : Lost P Γ (advance k M)) :
    ∃ i j, i ≤ j ∧ j < k ∧ First P Γ (fun x => R P Γ x (sort s)) M i ∧
      First P Γ (SomeSort P Γ) M j := by
  obtain ⟨j, l, t⟩ := first (Subject.sound y) (Q := SomeSort P Γ)
    (fun w d x r => keepSome w x r d) ⟨_, _, .refl, y⟩ (TwoActual.noSort.mp n)
  obtain ⟨i, g, d⟩ := first (Subject.sound y) (Q := fun x => R P Γ x (sort s))
    (fun w _ x r => keepSort w x r) y (k := j+1) (fun h => t.2.1 ⟨_, _, .refl, h⟩)
  exact ⟨i, j, by omega, l, d, t⟩

end FrontierResearch.ResidualCall
