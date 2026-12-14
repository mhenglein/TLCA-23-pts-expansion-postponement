import DomainDouble
import CloudPilot23
import CofinalSort

namespace FrontierResearch.DomainLists
open Tm Regular Uniqueness SortPaths SortRecovery
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {m a A B C X Y T U V : Tm S} {p q r s t i j : S} {xs ys : List S}


/-- Jointly possible first inputs of rules must agree. The other
    inputs, outputs and axiom rows are unrestricted. -/
def RigidInputs (P : Spec S) :=
  ∀ ⦃a b c d e f⦄, P.rule a b c → P.rule d e f → Joint P a d → a = d

theorem Match.rigid (h : Match P xs ys) (x : Forms P p xs s) (y : Forms P q ys t)
    (g : RigidInputs P) : xs = ys := by
  induction h generalizing s t with
  | nil => rfl
  | cons j _ ih =>
    cases x with
    | more a b =>
      cases y with
      | more c d =>
        cases g a c j
        rw [ih b d]

theorem ofRigid (g : RigidInputs P) : CompatibleLists P := by
  intro p q i j xs ys s t _ _ h x y
  cases x with
  | more _ b =>
    cases y with
    | more r d =>
      cases h.rigid b d g
      exact ⟨_, .inr (.more r d)⟩

/-- Even with functional axiom rows, one rule pair gives a
    nontrivial Joint. A third rule closes a changed-input loop. -/
inductive Three : Bool → Bool → Bool → Prop where
  | zero : Three false false false
  | extra : Three false false true
  | one : Three false true true

def table : Spec Bool := ⟨Eq, Three⟩

theorem rigid : RigidInputs table := by
  intro _ _ _ _ _ _ f g _
  cases f <;> cases g <;> rfl

theorem accepts : CompatibleLists table := ofRigid rigid

theorem pair : Joint table true false := .prod Three.extra Three.zero (.diag _) (.diag _)

theorem unstable : ¬ AxStable table := by
  intro h
  cases h pair rfl

theorem twin : CloudPilot23.Twin table true false :=
  ⟨pair, false, false, .diag _, ⟨_, _, rfl, Three.one⟩, ⟨_, _, rfl, Three.zero⟩⟩

theorem incompatible : ¬ CloudPilot23.Compatible table := by
  intro h
  obtain ⟨a, b, _, y, r⟩ := h Three.one Three.zero (.diag _) pair
  have k : b = true := by
    rcases y with z | ⟨_, z⟩
    · exact z
    · exact (z twin).elim
  cases k
  cases r

theorem possible : CofinalSort.Possible table true false := by
  have z : Active table true := ⟨_, _, _, rfl, Three.one⟩
  have h : true ≠ false := by decide
  refine ⟨h, pair, .base ⟨h, z, pair⟩, false, ?_, ?_⟩
  · exact .left h Three.one Three.zero (.diag _) pair (.stop _)
  · exact fun g => g (RuleRoute.Reach.refl _ _) ⟨_, _, _, rfl, Three.zero⟩

theorem noRanking (r : CofinalSort.Ranking table) : False := by
  have edge : CofinalSort.Edge table true false true false :=
    .cod Three.one Three.zero (.diag _) pair (by intro miss; cases miss) (by intro miss; cases miss)
  have active : Active table false := ⟨_, _, _, rfl, Three.zero⟩
  exact (Nat.lt_irrefl _) ((r.down possible possible edge).2 active)

def z : Tm Bool := sort false
def o : Tm Bool := sort true
def amb : Tm Bool := pi z z
def ex : Tm Bool := app (app (lam z (lam z amb)) z) z

/-- The same written two-argument call really has both sorts. -/
theorem control : R table [] ex z ∧ R table [] ex o := by
  have a : R table [] z z := .ax rfl
  have b : R table [] o o := .ax rfl
  have c : R table [] amb z := .prod a (.wk a a) Three.zero
  have d : R table [] amb o := .prod a (.wk a a) Three.extra
  have g : R table [] (pi z z) z := .prod a (.wk a a) Three.zero
  have h : R table [] (pi z o) o := .prod a (.wk b a) Three.one
  have l : R table [] (lam z (lam z amb)) (pi z (pi z z)) :=
    .abs (.wk (.abs (.wk c a) g) a) (.prod a (.wk g a) Three.zero)
  have k : R table [] (lam z (lam z amb)) (pi z (pi z o)) :=
    .abs (.wk (.abs (.wk d a) h) a) (.prod a (.wk h a) Three.one)
  exact ⟨.app (B := z) (.app (B := pi z z) l a) a,
    .app (B := o) (.app (B := pi z o) k a) a⟩

theorem controlPeak : Balanced ex :=
  .call (.call (.deep (.intro (.intro .prod))))

theorem recovers {Γ : List (Tm Bool)} {m T U : Tm Bool} (x : R table Γ m T)
    (y : D table Γ m U) : Repair.Infer table Γ m U := infer accepts x y

end FrontierResearch.DomainLists
