import FrontierResearch.SingletonTest

namespace FrontierResearch.OneEntry
open Tm Regular ExtraArgument.Fixed Label
open PairWitness (hide box up)
open Erasing (One)

namespace Control
def I : T := app (lam E E) E
def U := hide e E E E
def V := box e I
def W := box e E

theorem square : Square (sort a) (up (put U)) (up (put V)) (up (put W)) := by
  have d : R Θ [] E E := .ax gate.base
  have l := Has.wk d d
  have f := Has.prod d l gate.self
  have i : R Θ [] I E := .app (B := E) (.abs l f) d
  have v : R Θ [] V (sort q) := .prod d (.wk i d) gate.other
  have u : R Θ [] U E := .app (B := E) (.abs (.prod l (.wk l l) gate.self) f) d
  exact ⟨loose u,strict v,shifted (U := U) (V := W) .beta,
    shifted (U := V) (V := W) (.cod .beta)⟩

/-- The left product really needs to change. Its unreduced application
    cannot have the old terminal sort, even in ordinary typing. -/
theorem mismatch : ¬ R P [] (wrap U) (sort b) := by
  intro h
  obtain ⟨_,_,f,y,k⟩ := Pair.form h
  cases Uniqueness.view (Subject.sound f) with
  | ax ax c =>
    cases Uniqueness.sortEq c
    cases ax
    cases k
    obtain ⟨_,_,_,j,_⟩ := SortPaths.active (Subject.sound y)
    cases j with
    | keep t => exact gate.terminal t

theorem answer : R P [] (wrap W) (sort b) ∧ HeadCall.CanType P [wrap U] N := by
  have d : R Θ [] E E := .ax gate.base
  have w := strict (V := W) (Has.prod d (.wk d d) gate.other)
  exact ⟨w,(demand square.first).mpr ⟨_,.pi .refl square.left.red,w⟩⟩

/-- Validity by itself would be too weak an input. -/
theorem missing : R P [] (sort a) (sort a) ∧ ¬ HeadCall.CanType P [sort a] N := by
  have f : R P [] (sort a) (sort a) := .ax Ax.first
  refine ⟨f,fun y => ?_⟩
  obtain ⟨_,h,w⟩ := (demand f).mp y
  rw [h.fromSort] at w
  cases Uniqueness.view (Subject.sound w) with
  | ax ax c =>
    cases Uniqueness.sortEq c
    cases ax

end Control
end FrontierResearch.OneEntry
