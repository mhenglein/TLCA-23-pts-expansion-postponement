import FrontierResearch.SameSubjectPairs

namespace FrontierResearch.OneEntry.Same
open Tm Label Regular ExtraArgument.Fixed
open Identity (Q Rules)
open Control (U V W)
open PairWitness (up)

/-- Changing the last sort below a lambda, then consuming that
    lambda by application. Only the product rules supply the change. -/
def twice : Term := app (lam (sort a) (up (wrap W))) (sort a)

theorem application :
    R Q [] twice (sort a) ∧ D Q [] twice (sort b) ∧ R Q [] twice (sort b) := by
  have s : R Q [] (sort a) (sort a) := .ax Ax.first
  have x : R Q [] (wrap W) (sort a) := by
    have d : R Θ [] E E := .ax gate.base
    exact Identity.extend (loose (U := W) (.prod d (.wk d d) gate.self))
  have y := Identity.extend Control.answer.1
  have v : R Q [] twice (sort a) :=
    .app (B := sort a) (.abs (.wk x s) (.prod s (.wk s s) Rules.self)) s
  have m : D Q [] (sort b) (sort b) := .ax Ax.second
  have i := Subject.sound s
  have w : D Q [] twice (sort b) := .app (B := sort b)
    (.abs (.wk (Subject.sound y) i) (.prod i (.wk m i) (Rules.keep Rule.outer))) i
  exact ⟨v,w,promote v w⟩

/-- The first product at a is convertible to a product at b. Even
    ordinary typing at b of that same first product is impossible. -/
theorem incomparable :
    R Q [] (wrap U) (sort a) ∧ R Q [] (wrap V) (sort b) ∧ Conv (wrap U) (wrap V) ∧
    ¬ Red (wrap U) (wrap V) ∧ ¬ Red (wrap V) (wrap U) ∧
    Meet Q (wrap U) (wrap V) ∧ ¬ D Q [] (wrap U) (sort b) := by
  have x := Identity.extend Control.square.first
  have y := Identity.extend Control.square.second
  obtain ⟨_,_,m,k⟩ := Identity.fork
  refine ⟨x,y,Control.square.conv,fun l => m ((Identity.matching x).mpr l),k,
    ⟨wrap W,.pi .refl Control.square.left.red,.pi .refl Control.square.right.red,
      _,Identity.extend Control.answer.1⟩,?_⟩
  intro d
  obtain ⟨_,_,z,w,h⟩ := Pair.form (promote x d)
  cases Uniqueness.view (Subject.sound z) with
  | ax ax c =>
    cases Uniqueness.sortEq c
    cases ax
    cases h
    rename_i f
    cases f
    obtain ⟨_,_,e⟩ := literal (Subject.sound w)
    cases e

theorem changed :
    Red (wrap V) (wrap W) ∧ R Q [] (wrap W) (sort a) ∧ R Q [] (wrap W) (sort b) := by
  have l : Red (wrap V) (wrap W) := .pi .refl Control.square.right.red
  have d : R Θ [] E E := .ax gate.base
  have x := Identity.extend (loose (U := W) (.prod d (.wk d d) gate.self))
  exact ⟨l,x,below x incomparable.2.1 l⟩

end FrontierResearch.OneEntry.Same
