import FrontierResearch.DomainTable
import FrontierResearch.PairedSortTest

namespace FrontierResearch.DomainTest
open Tm SortPaths SortTransfer PairedSort NormalDomain

inductive Level
  | p | i
open Level

inductive Ax : Level → Level → Prop
  | pp : Ax p p
  | pi : Ax p i
  | ii : Ax i i

inductive Ru (extra : Bool) : Level → Level → Level → Prop
  | first : Ru extra p i p
  | second : Ru extra p i i
  | last : extra = true → Ru extra i i i

def table (extra : Bool) : Spec Level := ⟨Ax, Ru extra⟩

/-- Both rules used by the path have a common closed instance. -/
theorem inhabited (b : Bool) :
    let T : Tm Level := pi (sort p) (sort p)
    R (table b) [] T (sort p) ∧ R (table b) [] T (sort i) ∧
      ¬ ∃ t, (table b).rule p p t := by
  have x : R (table b) [] (sort p) (sort p) := .ax Ax.pp
  have y : R (table b) [] (sort p) (sort i) := .ax Ax.pi
  refine ⟨.prod x (.wk y x) Ru.first, .prod x (.wk y x) Ru.second, ?_⟩
  rintro ⟨_,g⟩
  cases g

private theorem trigger (b : Bool) :
    Route (table b) (Start (table b)) p i ∧ Path (table b) p i p ∧
      ¬ FamilyRoute.Inert (table b) p := by
  have a : Active (table b) p := ⟨_, _, _, Ax.pi, Ru.first⟩
  have ne : p ≠ i := by intro h; cases h
  exact ⟨.base ⟨ne, a, .ax Ax.pp Ax.pi⟩,
    .left ne Ru.first Ru.second (.diag p) (.diag i) (.stop p),
    fun h => h (RuleRoute.Reach.refl _ _) a⟩

theorem oldFails (b : Bool) : ¬ PairedFit.Guard (table b) := by
  obtain ⟨a, d, g⟩ := trigger b
  exact fun h => (inhabited b).2.2 (h a d g Ru.first)

theorem column : DomainTable.Column (table true) i where
  ax := Ax.ii
  rule := by
    rintro (_|_) _
    · exact Ru.second
    · exact Ru.last rfl

theorem strict : ¬ PairedFit.Guard (table true) ∧ Condition (table true) ∧
    (EP (table true) ↔ Pair.Test (table true)) :=
  ⟨oldFails true, DomainTable.condition column, DomainTable.pair column⟩

/-- A positive answer on this table would settle the one-sort case. -/
theorem diagonalCase (h : Pair.Test (table true)) : EP Delay.P :=
  Collapse.contains (o := i) Ax.ii (Ru.last rfl) (strict.2.2.mpr h)

/-- Removing just (i,i,i) eliminates support without changing the trigger. -/
theorem negative : ¬ Condition (table false) := by
  obtain ⟨a, d, g⟩ := trigger false
  intro h
  rcases h a d g Ru.first with l | ⟨_, _, _, _, _, _, r⟩
  · exact (inhabited false).2.2 l
  · cases r with | last bad => cases bad

/-- The previous seven-sort example passes without support for every rule.
    There is no outgoing axiom from the realized product result q. -/
theorem terminal :
    let P := PairedFit.Test.spec
    Condition P ∧ P.rule .i .i .q ∧ ¬ Support P .i .q ∧
      R P [] (pi (sort .c) (sort .c)) (sort .q) ∧ ¬ ∃ t, P.ax .q t := by
  refine ⟨ofGuard PairedFit.Test.passes, PairedFit.Test.Ru.ii, ?_,
    PairedFit.Test.inhabited.2.1, ?_⟩
  · rintro ⟨_, _, _, _, _, r, _⟩
    cases r
  · rintro ⟨_, h⟩
    cases h

/-- Simply normalizing the old domain can add a sort. The representative
    excludes this new sort in its own extension. -/
theorem newSort :
    let P := PairedSortTest.table false
    let Γ := [sort PairedSortTest.Level.c]
    let M := PairedSortTest.M
    let T := PairedSortTest.T
    Red M T ∧ R P Γ T (sort .q) ∧ ¬ R P Γ M (sort .q) ∧
      ∃ Ξ ρ N, Extra P Γ Ξ ρ ∧ BareResult.Bare N ∧ R P Ξ N (sort .p) ∧ ¬ R P Ξ N (sort .q) := by
  obtain ⟨a, b, l, r⟩ := PairedSortTest.exampleBoth false
  obtain ⟨_, _, N, d, n, g, j⟩ := representative a (Regular.valid a)
  exact ⟨l, r, fun h => b (Subject.sound h), _, _, N, d, n, g,
    fun h => b (Subject.sound (j h))⟩

end FrontierResearch.DomainTest
