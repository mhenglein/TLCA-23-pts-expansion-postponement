import FrontierResearch.SortRepair

namespace FrontierResearch.SortRepairTest
open Tm SortRepair

def P : Spec Nat where
  ax x y := (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 3)
  rule a b c := (a = 0 ∧ b = 0 ∧ (c = 1 ∨ c = 2)) ∨
    (a = 0 ∧ b = 3 ∧ c = 4) ∨ (a = 1 ∧ b = 0 ∧ c = 4)

def z : Tm Nat := sort 0
def T := pi z z
def M := app (lam z T) z
def B : Tm Nat := app (var 0) z

private theorem base : R P [] z z := .ax (.inl ⟨rfl, rfl⟩)
private theorem first : R P [] T (sort 1) :=
  .prod base (.wk base base) (.inl ⟨rfl, rfl, .inl rfl⟩)
private theorem second : R P [] T (sort 2) :=
  .prod base (.wk base base) (.inl ⟨rfl, rfl, .inr rfl⟩)
private theorem call : R P [] M (sort 1) := by
  have w : R P [] (sort 1) (sort 3) := .ax (.inr ⟨rfl, rfl⟩)
  have k : R P [] (pi z (sort 1)) (sort 4) :=
    .prod base (.wk w base) (.inr (.inl ⟨rfl, rfl, rfl⟩))
  exact .app (B := sort 1) (.abs (.wk first base) k) base

private theorem path : Red M T := .beta

theorem both : Pair.Test P ∧ Across P := by
  apply criterion.mp
  apply Ranks.postponement (r := id)
  intro s t u r
  simp only [P, id] at r ⊢
  omega

/-- Two changed declarations. The left application cannot take sort 2
    until it reduces. The result is an explicit product with that sort. -/
theorem strict :
    Along P [M,M] [T,T] ∧ R P [M,M] M (sort 1) ∧ R P [T,T] T (sort 2) ∧
    Conv M T ∧ (1:Nat) ≠ 2 ∧ Cases M T ∧ ¬ D P [M,M] M (sort 2) ∧
    Reach P [M,M] M 2 := by
  have a : R P [M] M (sort 1) := .wk call call
  have b : R P [T] T (sort 2) := .wk second second
  have n : Along P [M] [T] := .step .same call second (.red path)
  refine ⟨.step n a b (.red path), .wk a a, .wk b b, .red path, by decide,
    .left, ?_, T, path, .wk (.wk second call) a⟩
  intro d
  obtain ⟨_, _, _, h, _⟩ := SortPaths.active d
  simp [P] at h

/-- A dependent codomain uses the new variable. No rule takes 2 on
    the left. This is a result about its sorting under the new binder. -/
theorem moved :
    R P [] (pi M B) (sort 4) ∧ R P [] T (sort 2) ∧
    (¬ ∃ a b, P.rule 2 a b) ∧ ∃ C s, Red B C ∧ R P [T] C (sort s) := by
  have f : R P [M] (var 0) M := .start call
  have h : R P [M] B z := .app (B := z) (.reduce rfl f path) (.wk base call)
  have w : R P [] (pi M B) (sort 4) :=
    .prod call h (.inr (.inr ⟨rfl, rfl, rfl⟩))
  exact ⟨w, second, by simp [P], MoveBinder.change both.1 w second (.red path)⟩

end FrontierResearch.SortRepairTest
