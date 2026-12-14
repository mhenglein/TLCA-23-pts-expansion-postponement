import FrontierResearch.FreshAppliedUse

namespace FrontierResearch.FreshApplied
open Tm Regular
open SortPaths (Joint)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e q r s t : S}
  {A B L H Y g b a d z w : Tm S} {i j k l : Nat}

theorem missed (w : Fresh P e) (h : VisibleArgument.Obstruction P Γ a A b)
    (i : Nat) : ¬ Conv A (family e i) := by
  intro v
  obtain ⟨_, _, _, _, _, l, _, k, x, _, y, bad⟩ := h
  obtain ⟨_, _, z⟩ := replace w ((Conv.red l).symm.trans v) (.red k) x y
  exact bad ⟨_, .refl, _, z⟩

theorem fixedAbsent (w : Fresh P e) (h : SingleChange.Change P Γ A Y b) (i : Nat) :
    ¬ Conv A (family e i) := by
  intro v
  obtain ⟨_, y⟩ := h.after
  obtain ⟨_, g⟩ := h.before
  obtain ⟨_, x⟩ := codomain g
  obtain ⟨_, k, t⟩ := move w v h.compatible y x
  rw [k.fromSort] at t
  exact h.no .refl _ t

open Guard (extendBy)

theorem freshAx {L H : S → Prop} {s t : Option S} (h : (extendBy P L H).ax s t) :
    s = none ↔ t = none := by
  cases s <;> cases t <;> simp_all [extendBy]

theorem freshRule {L H : S → Prop} {s t r : Option S}
    (h : (extendBy P L H).rule s t r) : r = none ↔ (s = none ∨ t = none) := by
  cases s <;> cases t <;> cases r <;> simp_all [extendBy]

theorem separate {L H : S → Prop} {s t : Option S} (j : Joint (extendBy P L H) s t) :
    s = none ↔ t = none := by
  induction j with
  | diag => rfl
  | ax x y => exact (freshAx x).symm.trans (freshAx y)
  | prod x y _ _ i j => rw [freshRule x, freshRule y, i, j]

theorem extend (P : Spec S) : Fresh (extendBy P (fun _ => True) (fun _ => True)) none :=
  ⟨⟨⟨trivial, by rintro (_ | _) <;> trivial⟩, by rintro (_ | _) <;> trivial⟩,
    fun _ h => (separate h).mpr rfl⟩

theorem omega : Fresh NormalTelescope.system none := extend Universal.Ω

theorem star : Fresh Delay.P () := ⟨NormalTelescope.starRules, fun _ _ => rfl⟩

def incomplete : Spec Bool := ⟨fun _ _ => True, fun _ _ _ => False⟩

def mixed := extendBy incomplete (fun _ => True) (fun _ => True)

theorem scope : Fresh mixed none ∧ ¬ Uniqueness.Functional mixed ∧
    ¬ ∃ q, mixed.rule (some true) (some false) q := by
  refine ⟨extend incomplete, ?_, ?_⟩
  · intro k
    have x := k.ax (s := some true) (t := some false) (u := some true) trivial trivial
    cases x
  · rintro ⟨_ | _, h⟩ <;> cases h

def overlap : Spec Bool := ⟨fun _ _ => True, fun _ _ _ => True⟩

def ctx : List (Tm Bool) := [pi (sort true) (sort false)]

/-- Dropping isolation invalidates the domain comparison itself.
    The argument has another assignment that makes the application work. -/
theorem overlapTest :
    NormalTelescope.Rules overlap false ∧ ¬ Fresh overlap false ∧
    Mask false (sort true) (sort true) ∧ Mask false (sort true) (sort false) ∧
    D overlap ctx (var 0) (pi (sort true) (sort false)) ∧
    D overlap ctx (sort false) (sort false) ∧
    D overlap ctx (app (var 0) (sort false)) (sort false) ∧
    ¬ Conv (sort false) (sort true) := by
  have y : D overlap [] (sort true) (sort false) := .ax trivial
  have u : D overlap [] (pi (sort true) (sort false)) (sort false) :=
    .prod y (.wk (.ax (t := false) trivial) y) trivial
  have d : D overlap ctx (var 0) (pi (sort true) (sort false)) := .start u
  refine ⟨⟨⟨trivial, fun _ => trivial⟩, fun _ => trivial⟩, ?_, .sort, .cut, d,
    .wk (.ax trivial) u, .app (B := sort false) d (.wk (.ax trivial) u), ?_⟩
  · intro h
    cases h.isolated true (.ax (a := false) trivial trivial)
  · intro h
    cases Uniqueness.sortEq h

end FrontierResearch.FreshApplied
