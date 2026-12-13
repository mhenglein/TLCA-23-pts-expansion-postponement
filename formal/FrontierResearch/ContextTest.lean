import FrontierResearch.ContextForce
import FrontierResearch.ConstantTest

namespace FrontierResearch.ContextTest
open Tm Regular Universal ContextStep ContextInput ContextForce HeadCall
open Erasing (e erase Term One)

def A := erase e
def F := lam A (var 0)
def H := checker none A e
def Γ := [H, e]
def W := before A (var 0)
def J := after A (var 0)
def m : Term := subject none (var 1)
def T := pi e (app (app (var 2) (var 3)) (app F (var 3)))
def U := pi e (app (app (var 2) (var 3)) (var 3))

private theorem base : R Ω [] e e := .ax trivial
private theorem x : R Ω [] A e := Erasing.accept base
private theorem p : R Ω [] (pi A e) e := .prod x (.wk base x) trivial
private theorem funType : R Ω [] F (pi A e) :=
  .abs (.reduce rfl (.start x) (Erasing.erases e).red) p
private theorem check : R Ω [] H e := prepare rules p
private theorem check' : R Ω [e] H e := .wk check base
private theorem h : R Ω Γ (var 0) H := .start check'
private theorem w : R Ω Γ A e := .wk (.wk x base) check'
private theorem l : R Ω Γ F (pi A e) := .wk (.wk funType base) check'
private theorem v : R Ω Γ (var 1) e := .wk (.start base) check'

theorem premises : R Ω Γ W e ∧ R Ω Γ J e ∧ One W J ∧ ¬ R Ω Γ (var 1) A := by
  have z : R Ω (A :: Γ) (var 0) e := .reduce rfl (.start w) (Erasing.erases e).red
  obtain ⟨i, j⟩ := formations rules w h l z
  refine ⟨i, j, one _ _, ?_⟩
  intro d
  have r : Red e A := Pair.varInv d (.succ .zero)
  cases r.fromSort

theorem initial : R Ω (W :: Γ) m T :=
  input rules h l premises.1 v (Erasing.erases e).red

theorem changed : R Ω (J :: Γ) m U ∧ R Ω (J :: Γ) T e ∧ Red T U := by
  have a : R Ω Γ (app (var 0) (var 1)) (pi e e) :=
    .app (B := pi e e) (.reduce rfl h (.pi (Erasing.erases e).red .refl)) v
  have b : R Ω Γ (app F (var 1)) e :=
    .app (B := e) (.reduce rfl l (.pi (Erasing.erases e).red .refl)) v
  have z := premises.2.1
  have r : R Ω (J :: Γ) e e := (valid z).extend z |>.sorts trivial
  have d : R Ω (J :: Γ) (app (var 0) (var 2)) (app (app (var 1) (var 2)) (var 2)) :=
    .app (B := app (app (var 2) (var 0)) (var 0))
      (.reduce rfl (.start z) (.pi (Erasing.erases e).red .refl)) (.wk v z)
  refine ⟨.abs (.wk d r) (.prod (t := none) (u := none) r ?_ trivial), .prod (t := none) r ?_ trivial,
    .pi .refl (.app .refl (.beta (b := var 0)))⟩
  · exact .wk (.wk (.app (B := e) a v) z) r
  · exact .wk (.wk (.app (B := e) a b) z) r

/-- The old type itself is well sorted in the new context. Yet no
    reduction-only proof assigns it there. -/
theorem notExact : ¬ R Ω (J :: Γ) m T := by
  intro d
  obtain ⟨_, _, r, k, _⟩ := Repair.generation d
  obtain ⟨_, _, eq, _, t⟩ := r.pi_inv
  cases eq
  have q : R Ω (J :: Γ) e e := (valid d).sorts trivial
  have y : R Ω (J :: Γ) (app (var 0) (var 2))
      (app (app (var 1) (var 2)) (app F (var 2))) :=
    instantiate (.reduce rfl k t) q
  obtain ⟨_, _, eq, _, u⟩ := rigid (result (a := var 1) .refl y)
  cases eq
  have bad : Red (var 2) (app F (var 2)) := u
  have n := bad.preserve (Q := fun z => z = var 2) (by rintro _ _ rfl j; cases j; rfl) rfl
  cases n

theorem exactFinal : Final Ω (J :: Γ) m T :=
  .inr ⟨_, _, changed.1, changed.2.1, changed.2.2⟩

def useG : Term := app (var 0) (var 2)
def oldResult := app (app (var 1) (var 2)) (app F (var 2))
def newResult : Term := app (app (var 1) (var 2)) (var 2)

/-- The application-only test has an actual input. In the changed
    context the earlier type remains sorted but cannot be assigned. -/
theorem two :
    One oldResult newResult ∧ R Ω (W :: Γ) useG oldResult ∧ R Ω (W :: Γ) oldResult e ∧
    R Ω (J :: Γ) oldResult e ∧ R Ω (J :: Γ) useG newResult ∧
    (¬ R Ω (J :: Γ) useG oldResult) ∧ NeutralCase.Twice Ω (J :: Γ) useG := by
  obtain ⟨y, z⟩ := useBefore h l premises.1 v (Erasing.erases e).red
  have g : R Ω (J :: Γ) useG newResult :=
    useAfter (h := var 0) (b := var 0) premises.2.1 v (Erasing.erases e).red
  have a : R Ω Γ (app (var 0) (var 1)) (pi e e) :=
    .app (B := pi e e) (.reduce rfl h (.pi (Erasing.erases e).red .refl)) v
  have u : R Ω (J :: Γ) newResult e := .wk (.app (B := e) a v) premises.2.1
  refine ⟨.arg (.beta (b := var 0)), y, .wk z premises.1, .wk z premises.2.1, g, ?_,
    _, _, .refl, g, _, u⟩
  intro bad
  have d : R Ω (J :: Γ) e e := (valid bad).sorts trivial
  exact notExact (.abs (.wk bad d) changed.2.1)

/-- The new result type is normal, so it cannot reduce to the old one. -/
theorem strict : ¬ Red newResult oldResult := by
  intro r
  obtain ⟨_, _, eq, _, u⟩ := rigid r
  cases eq
  have n := u.preserve (Q := fun z => z = var 2) (by rintro _ _ rfl j; cases j; rfl) rfl
  cases n

end FrontierResearch.ContextTest
