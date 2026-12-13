import FrontierResearch.HeadTable

namespace FrontierResearch.HeadTest
open Tm Regular ProductHead Universal
open Erasing (e erase Term)
universe u

/-- Every exposure of one application has a sorted body in D, while
    no exposure has a body with even one R typing at any type. -/
def Bad : Prop :=
  ∃ Γ f a p A B, R Ω Γ (app f a) (sort p) ∧ Red (app f a) (pi A B) ∧
    ∀ {X Y}, Red (app f a) (pi X Y) →
      (∃ q, D Ω (X :: Γ) Y (sort q)) ∧ ∀ U, ¬ R Ω (X :: Γ) Y U

theorem failure {S : Type u} {P : Spec S} (bad : ¬ EP P) : Bad := by
  apply Classical.byContradiction
  intro no
  apply bad
  suffices h : Test Ω from HeadTable.criterion.mpr h S P
  intro Γ f a T A B d r
  obtain ⟨p, g⟩ := input d r
  apply Classical.byContradiction
  intro miss
  refine no ⟨Γ, f, a, p, A, B, g, r, ?_⟩
  intro X Y t
  exact ⟨codomain (Subject.reduction (Subject.sound d) t),
    fun U w => miss ⟨X, Y, U, t, w⟩⟩

theorem refute (bad : Bad) : ¬ EP Ω := by
  obtain ⟨_, _, _, _, _, _, d, r, h⟩ := bad
  intro ep
  obtain ⟨_, _, _, u, t⟩ := forget (necessary ep) d r
  exact (h u).2 _ t

def Y := erase e
def W := app (lam e (pi e Y)) e

private theorem base : R Ω [] e e := .ax trivial
private theorem body : R Ω [] Y e := Erasing.accept base
private theorem prod : R Ω [] (pi e Y) e := .prod base (.wk body base) trivial
private theorem fn : R Ω [] (lam e (pi e Y)) (pi e e) :=
  .abs (.wk prod base) (.prod (u := none) base (.wk base base) trivial)

/-- Choose a product strictly earlier than the supplied product. -/
theorem early :
    R Ω [] W e ∧ Red W (pi e e) ∧
    Red W (pi e Y) ∧ R Ω [e] Y e ∧ ¬ Red (pi e e) (pi e Y) := by
  have r : Red W (pi e Y) := .beta (b := pi e Y)
  have p : Red Y e := .beta (b := e)
  refine ⟨.app (B := e) fn base, r.trans (.pi .refl p), r, .wk body base, ?_⟩
  intro u
  obtain ⟨_, _, t, _, k⟩ := u.pi_inv
  cases t
  cases k.fromSort

/-- Typability of an application alone does not force a product head. -/
theorem noProduct : R Ω [] Y e ∧ ∀ A B, ¬ Red Y (pi A B) := by
  refine ⟨body, ?_⟩
  intro A B r
  have k : Red e (pi A B) := belowRoot (b := e) r
  cases k.fromSort

/-- Reaching a product alone does not imply typability of the input. -/
theorem noInput :
    Red (app (lam e (pi e Y)) (app e e)) (pi e Y) ∧
    ∀ T, ¬ R Ω [] (app (lam e (pi e Y)) (app e e)) T := by
  refine ⟨.beta (b := pi e Y), ?_⟩
  intro T h
  obtain ⟨_, _, _, t, _⟩ := Pair.appInv h
  obtain ⟨_, _, f, _, _⟩ := Pair.appInv t
  cases Uniqueness.view (Subject.sound f) with
  | ax _ c =>
    obtain ⟨_, r, q⟩ := c.join
    obtain ⟨_, _, eq, _⟩ := q.pi_inv
    rw [r.fromSort] at eq
    cases eq

end FrontierResearch.HeadTest
