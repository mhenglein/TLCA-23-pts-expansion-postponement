import FrontierResearch.SortTransfer
import FrontierResearch.ManySorts

namespace FrontierResearch.SortPathTest
open Tm SortPaths SortTransfer

/-- The only axioms are 0:0, 0:1, 2:3 and 2:4. -/
def P : Spec Nat where
  ax a b := (a = 0 ∧ b ≤ 1) ∨ (a = 2 ∧ (b = 3 ∨ b = 4))
  rule a b c := (a = 0 ∧ b ≤ 1 ∧ c = 0) ∨
    (a = 0 ∧ (b = 3 ∨ b = 4) ∧ c = b) ∨ (a = 3 ∧ b = 4 ∧ c = 3)

private theorem group {p q} (j : Joint P p q) :
    (p ≤ 1 ↔ q ≤ 1) ∧ (p = 2 ↔ q = 2) := by
  induction j with
  | diag => exact ⟨Iff.rfl, Iff.rfl⟩
  | ax l r | prod l r _ _ _ _ => simp only [P] at l r; omega

private theorem onlyPath {p q} (h : Route P (Start P) p q) : p = 0 ∧ q = 1 := by
  induction h with
  | base h =>
    obtain ⟨ne, ⟨_, _, _, l, _⟩, j⟩ := h
    have g := group j
    simp only [P] at l
    omega
  | left _ _ r _ _ i => simp only [P] at r; omega
  | right ne l r _ _ i => simp only [P] at l r; omega

theorem safe : Safe P := by
  intro p q s t h r
  obtain ⟨rfl, rfl⟩ := onlyPath h
  refine ⟨0, Or.inl ⟨?_, by decide, rfl⟩⟩
  simp only [P] at r
  omega

/-- The reachable pair really loses a sort under inverse reduction.
    The missing product at (3,3) concerns a different pair. -/
theorem actual : Miss P .ordinary 0 1 ∧ Miss P .only 0 1 := by
  suffices ∀ k, Miss P k 0 1 from ⟨this _, this _⟩
  intro k
  let z : Tm Nat := sort 0
  have h : Has P k [] z z := .ax (Or.inl ⟨rfl, by decide⟩)
  have w : Has P k [] (pi z z) z :=
    .prod h (.wk h h) (.inl ⟨rfl, by decide, rfl⟩)
  refine ⟨[], lam z z, z, z, .app (B := z) (.abs (.wk h h) w) h,
    .beta, .ax (.inl ⟨rfl, by decide⟩), ?_⟩
  intro d
  have g : D P [] (app (lam z z) z) (sort 1) := by
    cases k
    · exact d
    · exact Subject.sound d
  obtain ⟨_, _, _, l, _⟩ := active g
  simp [P] at l

theorem positive : (¬ Uniqueness.Functional P) ∧ (¬ Uniqueness.Products P) ∧
    (R P [] (sort 2) (sort 3) ∧ R P [] (sort 2) (sort 4)) ∧
    P.rule 3 4 3 ∧ (¬ ∃ t, P.rule 3 3 t) ∧
    (EP P ↔ EP Delay.P) ∧ (EP P ↔ Pair.Test P) := by
  have a : P.ax 2 3 := .inr ⟨rfl, .inl rfl⟩
  have b : P.ax 2 4 := .inr ⟨rfl, .inr rfl⟩
  have missing : ¬ ∃ t, P.rule 3 3 t := by simp [P]
  exact ⟨fun h => (by decide : (3:Nat) ≠ 4) (h.ax a b), fun h => missing (h 3 3),
    ⟨.ax a, .ax b⟩, .inr (.inr ⟨rfl,rfl,rfl⟩), missing,
    ⟨Collapse.contains (o := 0) (.inl ⟨rfl, by decide⟩)
      (.inl ⟨rfl, by decide, rfl⟩), oneSort safe⟩, pair safe⟩

/-- The C016 example forces rejection. It still satisfies EP. -/
theorem negative : EP ManySorts.P ∧ ¬ Safe ManySorts.P ∧
    ¬ Accepts ManySorts.P (Miss ManySorts.P .ordinary) :=
  ⟨ManySorts.ep, fun h => ManySorts.notReflects (reflect h),
    fun h => ManySorts.notReflects (Reflection.reflection (reforms h))⟩

end FrontierResearch.SortPathTest
