import Recovery
import FrontierResearch.CloudPilot23
import FrontierResearch.SortTransfer
import FrontierResearch.PairedFit
import FrontierResearch.Slot

/-! A connected, inhabited three-sort control.  It satisfies axiom stability
    but fails the old table tests and the semantic Reforms hypothesis itself. -/
namespace FrontierResearch.SortRecovery.Examples
open Tm Regular Uniqueness SortPaths

inductive Label | z | o | t
open Label

inductive Ax : Label → Label → Prop
  | zz : Ax z z
  | oz : Ax o z
  | tt : Ax t t

inductive Rule : Label → Label → Label → Prop
  | self : Rule z z z
  | other : Rule z z o
  | lower : Rule z o z
  | outer : Rule t o t

def table : Spec Label := ⟨Ax, Rule⟩

/-- Joint pairs never cross between t and the other two sorts. -/
theorem side {p q} (j : Joint table p q) : p = t ↔ q = t := by
  induction j with
  | diag => rfl
  | ax a b => cases a <;> cases b <;> simp
  | prod a b _ _ i _ => cases a <;> cases b <;> simp_all

theorem stable : AxStable table := by
  intro p q r j a
  have h := side j
  cases a <;> cases q <;> first | exact Ax.zz | exact Ax.oz | exact Ax.tt | simp_all

theorem jointZO : Joint table z o :=
  .prod Rule.self Rule.other (.diag _) (.diag _)

theorem jointOZ : Joint table o z :=
  .prod Rule.other Rule.self (.diag _) (.diag _)

theorem twinOZ : CloudPilot23.Twin table o z :=
  ⟨jointOZ, z, z, .diag _, ⟨z, z, Ax.oz, Rule.self⟩,
    ⟨z, z, Ax.zz, Rule.self⟩⟩

/-- The ordered pair 010 -> 001 would need the absent rule 011. -/
theorem notCompatible : ¬ CloudPilot23.Compatible table := by
  intro h
  obtain ⟨s, u, a, b, r⟩ := h Rule.lower Rule.other (.diag _) jointOZ
  have hs : s = z := by
    rcases a with x | ⟨x, _⟩ <;> exact x
  have hu : u = o := by
    rcases b with x | ⟨_, no⟩
    · exact x
    · exact (no twinOZ).elim
  cases hs
  cases hu
  cases r

theorem activeZ : Active table z := ⟨z, z, z, Ax.zz, Rule.self⟩

/-- SortTransfer would require a rule 20* because 212 is present. -/
theorem notSafe : ¬ SortTransfer.Safe table := by
  intro h
  have start : SortTransfer.Start table z o :=
    ⟨(fun e => by cases e), activeZ, jointZO⟩
  obtain ⟨_, r⟩ := h (.base start) Rule.outer
  cases r

/-- The weaker C050 test fails too: 01 has a path to active diagonal 00. -/
theorem notGuard : ¬ PairedFit.Guard table := by
  intro h
  have start : SortTransfer.Start table z o :=
    ⟨(fun e => by cases e), activeZ, jointZO⟩
  have path : PairedSort.Path table z o z :=
    .left (fun e => by cases e) Rule.self Rule.other (.diag _) (.diag _) (.stop _)
  have noninert : ¬ FamilyRoute.Inert table z := fun g =>
    g (RuleRoute.Reach.refl _ _) activeZ
  obtain ⟨_, r⟩ := h (.base start) path noninert Rule.outer
  cases r

def T : Tm Label := pi (sort z) (sort z)
def I : Tm Label := lam (sort z) (var 0)
def E : Tm Label := app I T

/-- The ambiguous product and the cross-component rule are both inhabited. -/
theorem typings {Γ : List (Tm Label)} (v : Valid table .only Γ) :
    R table Γ T (sort z) ∧ R table Γ T (sort o) ∧
    R table Γ I T ∧ R table Γ E (sort z) ∧
    R table Γ (pi (sort t) T) (sort t) := by
  have a : R table Γ (sort z) (sort z) := v.sorts Ax.zz
  have b : R table Γ (sort t) (sort t) := v.sorts Ax.tt
  have d : R table Γ T (sort z) := .prod a (.wk a a) Rule.self
  have e : R table Γ T (sort o) := .prod a (.wk a a) Rule.other
  have i : R table Γ I T := .abs (.start a) d
  exact ⟨d, e, i, .app (B := sort z) i d, .prod b (.wk e b) Rule.outer⟩

theorem reduces : Red E T := .beta

/-- This is a negative derivability proof, not a bounded search. -/
theorem noOrdinaryOne {Γ : List (Tm Label)} : ¬ D table Γ E (sort o) := by
  intro d
  cases view d with
  | app f _ c =>
    have h := (piParts (Slot.identityType f)).2
    have k := convSub h (single T)
    have impossible : o = z := sortEq (c.symm.trans k)
    cases impossible

theorem boundary :
    R table [] E (sort z) ∧ Red E T ∧ R table [] T (sort o) ∧
    ¬ D table [] E (sort o) := by
  have v := valid (Has.ax Ax.zz : R table [] (sort z) (sort z))
  have h := typings v
  exact ⟨h.2.2.2.1, reduces, h.2.1, noOrdinaryOne⟩

/-- Axiom stability does not imply the semantic hypothesis used by Reflection. -/
theorem notReforms : ¬ Reforms table := by
  intro reforms
  have z : R table [] (sort t) (sort t) := .ax Ax.tt
  have empty := typings (valid z)
  have extended := typings ((valid z).extend z)
  have body : D table [sort t] I E :=
    .conv rfl (Subject.sound extended.2.2.1)
      (Subject.sound extended.2.2.2.1) (.symm (.red reduces))
  obtain ⟨_, formed⟩ := reforms (Subject.sound empty.2.2.2.2) body (.red reduces)
  cases view formed with
  | prod domain codomain rule _ =>
    cases view domain with
    | ax a c =>
      cases a
      cases sortEq c
      cases rule
      exact noOrdinaryOne codomain

theorem separation :
    AxStable table ∧ ¬ CloudPilot23.Compatible table ∧
    ¬ SortTransfer.Safe table ∧ ¬ PairedFit.Guard table ∧ ¬ Reforms table :=
  ⟨stable, notCompatible, notSafe, notGuard, notReforms⟩

/-- The earlier Compatible class is not contained in the new class either. -/
theorem oldNotStable : ¬ AxStable CloudPilot23.table := by
  intro h
  have j : Joint CloudPilot23.table CloudPilot23.Label.e CloudPilot23.Label.q :=
    .prod CloudPilot23.Rule.self CloudPilot23.Rule.other (.diag _) (.diag _)
  have impossible := h j (show CloudPilot23.table.ax CloudPilot23.Label.e
    CloudPilot23.Label.e from rfl)
  cases impossible

theorem incomparable :
    (AxStable table ∧ ¬ CloudPilot23.Compatible table) ∧
    (CloudPilot23.Compatible CloudPilot23.table ∧ ¬ AxStable CloudPilot23.table) :=
  ⟨⟨stable, notCompatible⟩,
    ⟨CloudPilot23.compatible CloudPilot23.separated, oldNotStable⟩⟩

/-- The new theorem excludes the conflict mechanism in the three-sort example. -/
theorem exampleNoConflict (lo : Nat) : ¬ LambdaInput.Conflict table lo :=
  noConflict stable lo

end FrontierResearch.SortRecovery.Examples
