import FrontierResearch.ConstantTable

namespace FrontierResearch.ConstantTest
open Tm Regular Universal ConstantCall ConstantTable
open Erasing (One e erase sample Term)
universe u

theorem failure {S : Type u} {P : Spec S} (bad : ¬ EP P) :
    ∃ Γ s B b, R Ω [] (sample Γ (source s B b)) e ∧
      One (sample Γ (source s B b)) (sample Γ (target s B b)) ∧
      D Ω [] (sample Γ (target s B b)) e ∧ ¬ R Ω [] (sample Γ (target s B b)) e := by
  apply Classical.byContradiction
  intro no
  apply bad
  suffices h : ClosedTest from ConstantTable.criterion.mpr h S P
  intro Γ s B b d
  apply Classical.byContradiction
  intro miss
  have step := closedStep Γ s B b
  exact no ⟨Γ,s,B,b,d,step,Subject.reduction (Subject.sound d) step.red,miss⟩

section
variable {X : Type u} {Q : Spec X} {Γ : List (Tm X)} {B b T : Tm X} {s : X}

/-- At an exact match no change in the assigned result is needed. -/
theorem matched (d : R Q Γ (app (first s B) b) T) (a : R Q Γ b B) :
    R Q Γ (lam (sort s) (b.ren Nat.succ)) T := by
  obtain ⟨_,_,f,_,r⟩ := Pair.appInv d
  obtain ⟨_,_,p,k,_⟩ := Repair.generation f
  obtain ⟨_,_,eq,_,t⟩ := p.pi_inv
  cases eq
  exact .reduce rfl (instantiate k a) ((t.sub (single b)).trans r)

/-- Any admissible argument already has the required historical
    final derivation, even if the exact R judgment fails. -/
theorem argument (d : R Q Γ (app (first s B) b) T) :
    ∃ C q, R Q Γ b C ∧ Red B C ∧ R Q Γ B (sort q) ∧ Final Q Γ b B := by
  obtain ⟨C,_,f,k,_⟩ := Pair.appInv d
  obtain ⟨_,_,p,_,w⟩ := Repair.generation f
  obtain ⟨_,_,eq,r,_⟩ := p.pi_inv
  cases eq
  obtain ⟨q,z⟩ := domain w
  exact ⟨_,q,k,r,z,.inr ⟨_,q,k,z,r⟩⟩

theorem rootFailure (bad : ¬ EP Q) :
    ∃ Γ s B b T, R Ω Γ (app (first s B) b) T ∧
      Final Ω Γ b B ∧ (¬ R Ω Γ b B) ∧ D Ω Γ (lam (sort s) (b.ren Nat.succ)) T ∧
      (∀ U, Red T U → ¬ R Ω Γ (lam (sort s) (b.ren Nat.succ)) U) := by
  apply Classical.byContradiction
  intro no
  apply bad
  suffices h : RootTest Ω from ConstantTable.rootCriterion.mpr h X Q
  intro Δ t A a V d
  apply Classical.byContradiction
  intro miss
  obtain ⟨_,_,_,_,_,p⟩ := argument d
  have r : Red (app (first t A) a) (lam (sort t) (a.ren Nat.succ)) :=
    .beta (b := lam (sort t) (var 1))
  exact no ⟨Δ,t,A,a,V,d,p,(fun h => miss ⟨_,.refl,matched d h⟩),
    Subject.reduction (Subject.sound d) r,fun U j h => miss ⟨U,j,h⟩⟩

end

/- A concrete strict mismatch. The codomain of K b need not be
    assignable after the step, even though it has a sort. -/
namespace Strict

def B := erase e
def Γ := [e]
def b : Term := var 0
def T := wrap none B
def U := pi e e
def before := app (first none B) b
def after := lam e (var 1)

private theorem z : R Ω [] e e := .ax trivial
private theorem w : R Ω Γ e e := .wk z z
private theorem v : R Ω Γ B e := .wk (Erasing.accept z) z
private theorem x : R Ω Γ b e := .start z

theorem domainMismatch : R Ω Γ b e ∧ Red B e ∧ ¬ R Ω Γ b B := by
  refine ⟨x,(Erasing.erases _).red,?_⟩
  intro h
  have r : Red e B := Pair.varInv h (.zero (A := e))
  cases r.fromSort

theorem typeSorted : R Ω Γ T e := .prod w (.wk v w) trivial

theorem initial : R Ω Γ before T := by
  have j : R Ω (B :: Γ) e e := .wk w v
  have k : R Ω (B :: Γ) (pi e B) e := .prod j (.wk (.wk v v) j) trivial
  have g : R Ω (B :: Γ) (lam e (var 1)) (pi e B) := .abs (.wk (.start v) j) k
  have f : R Ω Γ (first none B) (pi B T) := .abs g (.prod (u := none) v k trivial)
  have y := Has.reduce rfl f (.pi (show Red B e from (Erasing.erases e).red) .refl)
  exact Has.app y x

theorem reduced : One before after ∧ Red T U ∧ R Ω Γ after U := by
  have r : R Ω Γ U e := .prod w (.wk w w) trivial
  exact ⟨.beta (b := lam e (var 1)), .pi .refl ((Erasing.erases e).red),
    .abs (.wk x w) r⟩

theorem notExact : ¬ R Ω Γ after T := by
  intro h
  obtain ⟨E,_,r,g,_⟩ := Repair.generation h
  have z' : Red e E := Pair.varInv g (.succ (.zero (A := e)))
  obtain ⟨_,_,eq,_,q⟩ := r.pi_inv
  cases eq
  have y : Red e B := z'.trans q
  cases y.fromSort

theorem finalRequired : Final Ω Γ after T ∧ ¬ R Ω Γ after T :=
  ⟨.inr ⟨U,none,reduced.2.2,typeSorted,reduced.2.1⟩,notExact⟩

theorem both :
    R Ω [] (sample Γ (source none B b)) e ∧ R Ω [] (sample Γ (target none B b)) e := by
  have h : R Ω Γ (outer none B) (pi T e) :=
    .abs (.wk w typeSorted) (.prod (u := none) typeSorted (.wk w typeSorted) trivial)
  have a : R Ω Γ (source none B b) e := .app (B := e) h initial
  have y := Has.reduce rfl h (.pi reduced.2.1 .refl)
  have d : R Ω Γ (target none B b) e := .app (B := e) y reduced.2.2
  exact ⟨Erasing.pack a, Erasing.pack d⟩

end Strict
end FrontierResearch.ConstantTest
