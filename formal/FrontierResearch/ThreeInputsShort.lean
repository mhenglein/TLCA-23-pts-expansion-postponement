import FrontierResearch.ThreeInputsVia

namespace FrontierResearch.ThreeInputs
open Tm Regular
open ContextStep (sh)
open NormalReturn (arr)
open ExtraArgument.Fixed (NF)
open ClosedReturn (H)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p q s t : S} {A T U : Tm S}
  {u v a b c d f g h m y z : Tm S} {j k l : Nat}

theorem noZero (h : R P (H e :: Γ) (var 0) (sort s)) : False := by
  obtain ⟨_, _, eq, _⟩ := (Pair.varInv h .zero).pi_inv
  cases eq

theorem one (h : R P (H e :: Γ) (app (var 0) A) T) :
    Red (arr A A) T := by
  obtain ⟨_, _, f, _, y⟩ := Pair.appInv h
  have v : NF ((H e).ren Nat.succ) := .pi .sort (.pi .var .var)
  have eq := v.frozen (Pair.varInv f .zero)
  cases eq
  exact y

theorem noOne (h : R P (H e :: Γ) (app (var 0) A) (sort s)) : False := by
  obtain ⟨_, _, eq, _⟩ := (one h).pi_inv
  cases eq

/-- No normality or independence of the first input is required. -/
theorem two (h : R P (H e :: Γ) (app (app (var 0) A) f) T) :
    ∃ U, Red T U ∧ R P (H e :: Γ) f U := by
  obtain ⟨_, _, k, y, g⟩ := Pair.appInv h
  obtain ⟨_, _, eq, d, c⟩ := (one k).pi_inv
  cases eq
  have j := c.sub (single f)
  rw [← inst, inst_ren_succ] at j
  obtain ⟨_, l, m⟩ := ((Conv.red (j.trans g)).symm.trans (.red d)).join
  exact ⟨_, l, .reduce rfl y m⟩

theorem twoSort (h : R P (H e :: Γ) (app (app (var 0) A) (sh f)) (sort s)) :
    R P Γ f (sort s) := by
  obtain ⟨_, l, m⟩ := two h
  cases l.fromSort
  obtain ⟨_, p⟩ := ProductHead.previous ((valid m).vars .zero)
  have j := Thin.drop (valid p) m (m := f) .refl
  rwa [Thin.lower] at j

theorem threeSort (h : R P (H e :: Γ) (spine (var 0) A (sh f) (sh b)) (sort s)) :
    R P Γ (app f b) (sort s) := by
  obtain ⟨_, _, k, y, g⟩ := Pair.appInv h
  obtain ⟨_, l, m⟩ := two k
  obtain ⟨_, _, eq, j, t⟩ := l.pi_inv
  cases eq
  obtain ⟨_, p, q⟩ := ((Conv.red g).symm.trans (.red (t.sub (single (sh b))))).join
  cases p.fromSort
  have u := Has.reduce rfl (Has.app m (Has.reduce rfl y j)) q
  obtain ⟨_, a⟩ := ProductHead.previous ((valid u).vars .zero)
  have z := Thin.drop (valid a) u (m := app f b) .refl
  change R P Γ (((app f b).ren Nat.succ).ren Nat.pred) (sort s) at z
  rwa [Thin.lower] at z

end FrontierResearch.ThreeInputs
