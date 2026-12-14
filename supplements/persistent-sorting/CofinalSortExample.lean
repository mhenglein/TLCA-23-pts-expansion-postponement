import CofinalSort
import CloudPilot23

namespace FrontierResearch.CofinalSort.Example
open Tm SortPaths

inductive Level
  | e | c | a | b | p | q

open Level

inductive Ax : Level → Level → Prop
  | ee : Ax e e
  | ca : Ax c a
  | cb : Ax c b
  | aa : Ax a a
  | bb : Ax b b
  | pe : Ax p e

inductive Ru : Level → Level → Level → Prop
  | ee : Ru e e e
  | ea : Ru e a e
  | eb : Ru e b e
  | ap : Ru a e p
  | bp : Ru b e p
  | bq : Ru b e q
  | pp : Ru p e p
  | qp : Ru q e p
  | qq : Ru q e q

def P : Spec Level := ⟨Ax, Ru⟩

variable {i j k l : Level}

private theorem atE (h : Ru i j k) : k = e ↔ i = e := by
  cases h <;> simp

private theorem jointE (h : Joint P i j) : i = e ↔ j = e := by
  induction h with
  | diag => exact Iff.rfl
  | ax x y => cases x <;> cases y <;> simp
  | prod u v _ _ t _ => exact (atE u).trans (t.trans (atE v).symm)

private theorem output (h : Possible P i j) : i = p ∨ i = q := by
  obtain ⟨_, t, _⟩ := h.diag
  have ne : i ≠ e := fun u => h.ne (u.trans ((jointE h.pair).mp u).symm)
  cases t with
  | stop => exact (h.ne rfl).elim
  | left _ r | right _ r => cases r <;> simp_all

private theorem impossible (h : Possible P i j) (t : Active P j)
    (u : Ru k l i) (no : ¬ Ru k l j) : False := by
  have ne : j ≠ e := fun v => h.ne (((jointE h.pair).mpr v).trans v.symm)
  obtain ⟨_, z, _⟩ := h.diag
  have y : j = p := by
    obtain ⟨_, _, _, ax, _⟩ := t
    cases z with
    | stop => exact (h.ne rfl).elim
    | left _ _ r | right _ _ r => cases r <;> cases ax <;> simp_all
  subst j
  rcases output h with rfl | rfl
  · exact h.ne rfl
  · cases u with
    | bq => exact no .bp
    | qq => exact no .qp

def ranking : Ranking P where
  rank _ _ := 0
  top _ := 0
  bound := by intros; exact Nat.le_refl _
  down := by
    intro _ _ _ _ h _ edge
    refine ⟨Nat.le_refl _, fun t => ?_⟩
    cases edge with
    | dom u _ _ _ no | cod u _ _ _ no _ => exact (impossible h t u no).elim

theorem noConflict (lo : Nat) : ¬ LambdaInput.Conflict P lo := ranking.noConflict lo

theorem ab : Joint P a b := .ax Ax.ca Ax.cb

theorem unstable : ¬ ∀ {i j k}, Joint P i j → P.ax i k → P.ax j k := by
  intro h
  have z := h ab Ax.aa
  cases z

theorem incompatible : ¬ CloudPilot23.Compatible P := by
  have w : CloudPilot23.Twin P a b :=
    ⟨ab, e, e, .diag _, ⟨_, _, Ax.aa, Ru.ea⟩, ⟨_, _, Ax.bb, Ru.eb⟩⟩
  intro u
  obtain ⟨_, _, x, _, r⟩ := u Ru.ap Ru.bq ab (.diag e)
  rcases x with rfl | ⟨_, v⟩
  · cases r
  · exact v w

/-- The static edge really is a self-loop. Its target q is inactive. -/
theorem loop : Edge P p q p q :=
  .dom Ru.pp Ru.qq (.prod Ru.bp Ru.bq (.diag b) (.diag e)) (.diag e) (by intro h; cases h)

theorem possible : Possible P p q := by
  have j : Joint P p q := .prod Ru.ap Ru.bq ab (.diag e)
  have n : p ≠ q := by intro h; cases h
  refine ⟨n, j, .base ⟨n, ⟨_, _, _, Ax.pe, Ru.ee⟩, j⟩,
    e, .right n Ru.ap Ru.bq ab (.diag e) (.stop _), ?_⟩
  exact fun h => h (RuleRoute.Reach.refl _ _) ⟨_, _, _, Ax.ee, Ru.ee⟩

def U : Tm Level := pi (sort c) (sort e)

theorem inhabited : R P [] U (sort p) ∧ R P [] U (sort q) ∧
    R P [U] (var 0) U := by
  have a' : R P [] (sort c) (sort a) := .ax Ax.ca
  have b' : R P [] (sort c) (sort b) := .ax Ax.cb
  have t : R P [] (sort e) (sort e) := .ax Ax.ee
  have r : R P [] U (sort p) := .prod a' (.wk t a') Ru.ap
  exact ⟨r, .prod b' (.wk t b') Ru.bq, .start r⟩

end FrontierResearch.CofinalSort.Example
