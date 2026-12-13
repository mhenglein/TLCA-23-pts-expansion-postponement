import FrontierResearch.NeutralSubst

namespace FrontierResearch.NeutralCase
open Tm Regular SortWitness Uniqueness HeadCall Universal
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {A X T B a b v Y : Tm S} {p : S}

/-- Neither the reduct nor either of the two successive assignments
    needs to be prescribed. The last type need not be a sort. -/
def Twice (P : Spec S) (Γ : List (Tm S)) (a : Tm S) :=
  ∃ v Y, Red a v ∧ R P Γ v Y ∧ CanType P Γ Y

theorem recover (d : R P (A :: Γ) b B) (g : R P Γ a X) (c : Conv A X)
    (u : NoPi A) (w : NoSort A) (t : Twice P Γ a) : Recover P Γ (b.inst a) := by
  obtain ⟨v, Y, r, y, _, k⟩ := t
  have j := c.trans (uniqueAt (transferPi u c) (transferSort w c)
    (Subject.reduction (Subject.sound g) r) (Subject.sound y))
  rcases regular (Subject.sound y) with ⟨_, e⟩ | ⟨_, h⟩
  · cases e
    exact False.elim (transferSort w j .refl)
  obtain ⟨_, l⟩ := ProductHead.someSort k h
  obtain ⟨_, _, z⟩ := NeutralSubst.substitute (transferPi u j) l j d y
  exact ⟨_, Root.arg b r, _, z⟩

/-- The input type has an R-sorted expansion. There is no body in this test. -/
def Other (P : Spec S) :=
  ∀ {Γ A a X s}, R P Γ A (sort s) → R P Γ a X → Red A X →
    NoPi A → NoSort A → Twice P Γ a

/-- Keep only annotations exposing a product, excluding the previously
    settled trees and calls admitting independent repairs. -/
def Function (P : Spec S) :=
  ∀ {Γ A b a T L E}, R P Γ (app (lam A b) a) T → Red A (pi L E) →
    (∀ Y, Red A Y → ¬ TypeChange.Tree Y) → ChangeDomain.Apart P Γ b a →
    Recover P Γ (b.inst a)

theorem necessary (h : EP P) : Function P ∧ Other P := by
  constructor
  · exact fun {_ _ _ _ _ _ _} d _ _ _ => HeadCall.forget (HeadCall.necessary h) d
  · intro Γ A a X s d k r _ _
    obtain ⟨_, e, t⟩ := Repair.drop (h _ _ _ (Subject.reduction (Subject.sound d) r))
    cases e.fromSort
    exact ⟨_, _, .refl, k, _, t⟩

theorem combine (h : Function P ∧ Other P) : ChangeDomain.Remaining P := by
  intro Γ A b a T B X s call d k g r tree apart
  by_cases t : ∃ L E, Red A (pi L E)
  · obtain ⟨_, _, e⟩ := t
    exact h.1 call e tree apart
  have u : NoPi A := fun l => t ⟨_, _, l⟩
  have w : NoSort A := fun l => tree _ l .leaf
  exact recover d g (.red r) u w (h.2 k g r u w)

theorem criterion : (∀ (S : Type u) (P : Spec S), EP P) ↔ Function Ω ∧ Other Ω :=
  HeadCall.universal.trans
    ⟨fun t => necessary (HeadCall.fixed.mpr t), fun h => ChangeDomain.restrict (combine h)⟩

private theorem variableType {i} (g : Valid P .only Γ) (l : Lookup Γ i A) :
    CanType P Γ A := by
  induction l with
  | zero =>
    obtain ⟨_, x⟩ := ProductHead.previous (g.vars .zero)
    exact ⟨_, .wk x x⟩
  | succ _ ih =>
    obtain ⟨_, x⟩ := ProductHead.previous (g.vars .zero)
    obtain ⟨_, y⟩ := ih (valid x)
    exact ⟨_, .wk y x⟩

/-- Failure of the second test forces applications throughout the entire
    reduction cone of the argument and of every one of its R assignments. -/
theorem trapped (g : R P Γ a X) (u : NoPi X) (w : NoSort X) (bad : ¬ Twice P Γ a)
    (r : Red a v) :
    (∃ f z, v = app f z) ∧
    ∀ Y, R P Γ v Y → ∀ Z, Red Y Z → (∃ f z, Z = app f z) ∧ ¬ CanType P Γ Z := by
  have d := Subject.reduction (Subject.sound g) r
  constructor
  · cases view d with
    | varAt l _ => exact False.elim (bad ⟨_, _, r, (valid g).vars l, variableType (valid g) l⟩)
    | ax _ c | prod _ _ _ c => exact False.elim (transferSort w c.symm .refl)
    | abs _ _ c => exact False.elim (transferPi u c.symm .refl)
    | app => exact ⟨_, _, rfl⟩
  · intro Y y Z z
    have no : ¬ CanType P Γ Z := fun k => bad ⟨_, _, r, .reduce rfl y z, k⟩
    refine ⟨?_, no⟩
    have c := (uniqueAt u w d (Subject.sound y)).trans (.red z)
    rcases regular (Subject.sound (.reduce rfl y z)) with ⟨_, e⟩ | ⟨_, t⟩
    · cases e
      exact False.elim (transferSort w c .refl)
    cases view t with
    | varAt l _ => exact False.elim (no ⟨_, (valid g).vars l⟩)
    | ax => exact False.elim (transferSort w c .refl)
    | prod => exact False.elim (transferPi u c .refl)
    | abs => exact False.elim (SortPaths.noLambda t)
    | app => exact ⟨_, _, rfl⟩

end FrontierResearch.NeutralCase
