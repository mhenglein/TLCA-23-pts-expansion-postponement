import FrontierResearch.WeakHead
import FrontierResearch.HeadTable
import FrontierResearch.SortPaths

namespace FrontierResearch.HeadCall
open Tm Regular Parallel WeakHead
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {A B b a T m n X Y : Tm S}

def CanType (P : Spec S) (Γ : List (Tm S)) (m : Tm S) :=
  ∃ U, R P Γ m U

def Recover (P : Spec S) (Γ : List (Tm S)) (m : Tm S) :=
  ∃ v, Red m v ∧ CanType P Γ v

/-- Neither the returned term nor its type is prescribed. -/
def Test (P : Spec S) :=
  ∀ {Γ A b a T}, R P Γ (app (lam A b) a) T → Recover P Γ (b.inst a)

/-- The initial proposal for Q026 also tracks the original type. -/
def Below (P : Spec S) :=
  ∀ {Γ A b a T}, R P Γ (app (lam A b) a) T → Reach P Γ (b.inst a) T

theorem necessary (h : EP P) : Below P :=
  fun {_ _ _ _ _} d => Root.necessary h _ _ _ _ _ _ d .refl

theorem forget (h : Below P) : Test P := by
  intro Γ A b a T d
  obtain ⟨_, _, l, _, k⟩ := h d
  exact ⟨_, l, _, k⟩

/-- A retyped function may have an entirely different result type.
    Its domain still accepts the original argument after reductions. -/
theorem suffix (old : D P Γ m (pi X Y)) (r : Recover P Γ m)
    (h : R P Γ a X) : Recover P Γ (app m a) := by
  obtain ⟨_, e, _, g⟩ := r
  have d := Subject.reduction old e
  obtain ⟨_, _, l, k⟩ := SortPaths.commonDomain d (Subject.sound g)
  exact ⟨_, .app e .refl, _, .app (.reduce rfl g l) (.reduce rfl h k)⟩

theorem step (test : Test P) (s : Step m n) (h : R P Γ m T) :
    Recover P Γ n := by
  induction s generalizing T with
  | root => exact test h
  | left j i =>
    obtain ⟨_, _, f, y, _⟩ := Pair.appInv h
    exact suffix (Subject.reduction (Subject.sound f) j.red) (i f) y

theorem expose (test : Test P) (d : R P Γ m T) (r : Red m (pi A B)) :
    ∃ X Y, Red m (pi X Y) ∧ CanType P Γ (pi X Y) := by
  apply finish (G := CanType P Γ) (standard r) _ .refl ⟨_, d⟩
  rintro u v ⟨_, g⟩ s
  exact step test s g

theorem body (test : Test P) : ProductHead.Test P := by
  intro Γ f a T A B d r
  obtain ⟨_, _, path, _, p⟩ := expose test d r
  obtain ⟨_, b⟩ := codomain p
  exact ⟨_, _, _, path, b⟩

theorem criterion :
    (∀ (S : Type u) (P : Spec S), EP P) ↔ (∀ (S : Type u) (P : Spec S), Test P) :=
  ⟨fun h _ _ => forget (necessary (h _ _)),
   fun h => HeadPair.criterion.mpr (fun _ _ => body (h _ _))⟩

theorem fixed : EP Universal.Ω ↔ Test Universal.Ω :=
  ⟨fun h => forget (necessary h), fun t => HeadTable.fixed.mpr (body t)⟩

theorem single : EP Delay.P ↔ Test Delay.P :=
  ⟨fun h => forget (necessary h), fun t => HeadPair.single.mpr (body t)⟩

theorem universal :
    (∀ (S : Type u) (P : Spec S), EP P) ↔ Test Universal.Ω :=
  HeadTable.criterion.trans (HeadTable.fixed.symm.trans fixed)

theorem belowCriterion :
    (∀ (S : Type u) (P : Spec S), EP P) ↔ Below Universal.Ω :=
  universal.trans ⟨fun h => necessary (fixed.mpr h), forget⟩

end FrontierResearch.HeadCall
