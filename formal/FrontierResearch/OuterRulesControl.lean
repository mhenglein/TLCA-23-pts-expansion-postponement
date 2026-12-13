import FrontierResearch.OuterRulesRoot
import FrontierResearch.SingletonControl

namespace FrontierResearch.OneEntry.Outer
open Tm Regular ExtraArgument.Fixed Label
open PairWitness (up)
open Control (U V W)
open Erasing (One)

private theorem oldSort : R P [] E₀ E₀ := .ax (Ax.keep gate.base)

private theorem both : R P [] (wrap W) (sort a) ∧ R P [] (wrap W) (sort b) := by
  have d : R Θ [] E E := .ax gate.base
  exact ⟨loose (U := W) (.prod d (.wk d d) gate.self),Control.answer.1⟩

theorem prefixExample :
    Square E₀ (up (wrap U)) (up (wrap V)) (up (wrap W)) ∧
    ¬ R P [] (pi E₀ (up (wrap U))) (sort b) := by
  have x := oldSort
  refine ⟨⟨.prod x (.wk Control.square.first x) Rule.left,
    .prod x (.wk Control.square.second x) Rule.right, .cod .beta, .cod (.cod .beta)⟩,?_⟩
  intro h
  obtain ⟨_,_,z,y,t⟩ := Pair.form h
  have o := (compare x z (.red .refl)).mp trivial
  cases t with
  | right =>
    have w := Thin.drop (valid x) y (Red.refl (t := up (wrap U)))
    unfold up at w
    rw [Thin.lower] at w
    exact Control.mismatch w
  | strict | inner => exact (show False from o).elim

/-- Both derivations use a fresh domain, with two different sorts.
    The left product already has the requested sort. -/
theorem doubleExample :
    Square (wrap W) (up (wrap V)) (up (wrap V)) (up (wrap W)) ∧
    R P [] (pi (wrap W) (up (wrap V))) (sort b) := by
  obtain ⟨x,y⟩ := both
  have h := Has.prod (P := P) y (.wk Control.square.second y) Rule.inner
  exact ⟨⟨.prod x (.wk Control.square.second x) Rule.outer, h,
    .cod (.cod .beta), .cod (.cod .beta)⟩,h⟩

private theorem literal {t : Term} (d : R P [] E₀ t) : ∃ s, t = sort s := by
  generalize eg : ([] : List Term) = Γ, em : E₀ = m at d
  induction d with
  | ax => exact ⟨_,rfl⟩
  | reduce _ _ l i =>
    obtain ⟨_,rfl⟩ := i eg em
    exact ⟨_,l.fromSort⟩
  | conv bad => cases bad
  | start | wk => cases eg
  | _ => cases em

def H : Term := app (lam E₀ E₀) E₀
def L : Term := app (lam H (pi E₀ (var 1))) E₀
def V₁ : Term := pi E₀ H
def W₁ : Term := pi E₀ E₀

/-- The argument is used. No reduct has its declared type.
    Even so, the root step gives a full answer. -/
theorem usedExample :
    R P [] L E₀ ∧ R P [] V₁ Q₀ ∧ One L W₁ ∧ One V₁ W₁ ∧
    (¬ ∃ Z, Red E₀ Z ∧ R P [] Z H) ∧ R P [] W₁ Q₀ := by
  have i := oldSort
  have j := Has.wk i i
  have v : R P [] H E₀ := .app (B := E₀) (.abs j (.prod i j (Rule.keep gate.self))) i
  have y : R P [H] (var 0) E₀ := .reduce rfl (.start v) .beta
  have e := Has.wk i v
  have f : R P [] (lam H (pi E₀ (var 1))) (pi H E₀) :=
    .abs (.prod e (.wk y e) (Rule.keep gate.self)) (.prod v e (Rule.keep gate.self))
  refine ⟨.app (B := E₀) (.reduce rfl f (.pi .beta .refl)) i,
    .prod i (.wk v i) (Rule.keep gate.other),.beta,.cod .beta,?_,
    .prod i j (Rule.keep gate.other)⟩
  rintro ⟨_,r,h⟩
  rw [r.fromSort] at h
  obtain ⟨_,l⟩ := literal h
  cases l

end FrontierResearch.OneEntry.Outer
