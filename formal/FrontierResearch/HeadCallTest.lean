import FrontierResearch.RootSubst
import FrontierResearch.ConstantTest

namespace FrontierResearch.HeadCallTest
open Tm Regular Uniqueness HeadCall WeakHead Universal
open Erasing (e erase Term)

section
open ConstantTest.Strict

/-- The argument cannot be used at the annotation, and the original
    assignment does not survive. The remaining argument still works. -/
theorem strict : R Ω Γ before T ∧ (¬ R Ω Γ b B) ∧ Step before after ∧
    (¬ R Ω Γ after T) ∧ Recover Ω Γ after ∧
    R Ω Γ (app before e) B ∧ R Ω Γ (app after e) e := by
  have h : R Ω [] e e := .ax trivial
  have a : R Ω Γ e e := .wk h h
  exact ⟨initial, domainMismatch.2.2, .root, notExact,
    ⟨_, .refl, _, reduced.2.2⟩, .app (B := B) initial a, .app (B := e) reduced.2.2 a⟩

end

def P : Spec Nat := ⟨fun _ _ => True, fun _ _ _ => True⟩
def z : Tm Nat := sort 0
def o : Tm Nat := sort 1
def L := app (lam z z) z
def f := lam L z

/-- The old domain and the new one must be aligned. The two result
    sorts cannot be aligned. Both typings really exist in R. -/
theorem different : R P [] f (pi z z) ∧ R P [] f (pi L o) ∧
    ¬ Conv (pi z z) (pi L o) ∧
    R P [] (app f z) z ∧ R P [] (app f z) o ∧ ¬ Conv z o := by
  have a : R P [] z z := .ax trivial
  have b : R P [] o z := .ax trivial
  have c : R P [] z o := .ax trivial
  have l : R P [] L z :=
    .app (B := z) (.abs (.wk a a) (.prod (u := 0) a (.wk a a) trivial)) a
  have d : Red L z := .beta
  have g : R P [] f (pi L z) := .abs (.wk a l) (.prod (u := 0) l (.wk a l) trivial)
  have h : R P [] f (pi L o) := .abs (.wk c l) (.prod (u := 0) l (.wk b l) trivial)
  have g' : R P [] f (pi z z) := .reduce rfl g (.pi d .refl)
  have h' : R P [] f (pi z o) := .reduce rfl h (.pi d .refl)
  have bad : ¬ Conv z o := fun p => (by decide : (0:Nat) ≠ 1) (sortEq p)
  exact ⟨g', h, fun u => bad (piParts u).2, .app (B := z) g' a, .app (B := o) h' a, bad⟩

/-- A step below a product is not a weak-head step. -/
theorem stopped : Red (pi e (erase e)) (pi e e) ∧
    ¬ ∃ v, Step (pi e (erase e)) v := by
  refine ⟨.pi .refl (.beta (b := e)), ?_⟩
  rintro ⟨_, h⟩
  cases h

end FrontierResearch.HeadCallTest
