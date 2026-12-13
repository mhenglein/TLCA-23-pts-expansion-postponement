import FrontierResearch.ExtraArgument.Early.Demand
import FrontierResearch.PairWitness.Minimal

namespace FrontierResearch.ExtraArgument.Early
open Tm Regular
open HeadCall (CanType)
open PairWitness (up Gate nodes extend old last testSort)
open Guard (changeSort)
open ContextInput (Rules)

universe u v
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {V U m T : Tm S} {e q r p : S}

private theorem pos (m : Tm S) : 0 < nodes m := by
  cases m <;> simp only [nodes] <;> repeat first | exact Nat.zero_lt_one | apply Nat.add_pos_left

/-- This counts the subject, including annotations, with no size bound
    on the context or assigned type. -/
theorem smaller (v : Valid P .only Γ) (d : D P Γ m T) (h : nodes m < 3) : CanType P Γ m := by
  cases m with
  | var i =>
    cases Uniqueness.view d with | varAt l _ => exact ⟨_,v.vars l⟩
  | sort s =>
    cases Uniqueness.view d with | ax a _ => exact ⟨_,v.sorts a⟩
  | app x y | lam x y | pi x y =>
    exact False.elim ((Nat.not_le_of_lt h) (Nat.add_le_add (Nat.add_le_add_left (pos x) 1) (pos y)))

theorem threeNodes (r : S) : nodes (lastArg r) = 3 := rfl

theorem fixedNormal (h : Red (lastArg r) T) : T = lastArg r := by
  apply h.preserve (Q := fun w => w = lastArg r) _ rfl
  rintro _ _ rfl b
  cases b with | lam l m => cases l; cases m; rfl

/-- The left hand side is (λz:V.λd:r.z) x where x is the newest variable.
    V already existed before x. -/
def before (r : S) (V : Tm S) := app (lam (up V) (lastArg r)) (var 0)

theorem contract (r : S) (V : Tm S) : Erasing.One (before r V) (lastArg r) :=
  .beta (b := lastArg r)

theorem beforeTyped (g : Gate P e q r) (v : R P Γ V (sort q))
    (u : R P Γ U (sort p)) (c : Conv V U) : CanType P (U :: Γ) (before r V) := by
  have a := Has.wk v u
  have z := Has.start a
  have s := (valid z).sorts g.start
  have b := Has.prod s (.wk (.wk a a) s) g.left
  have f := Has.abs (Has.abs (.wk z s) b) (.prod a b g.right)
  obtain ⟨_, l, k⟩ := c.join
  exact ⟨_, .app (.reduce rfl f (.pi (l.ren Nat.succ) .refl))
    (.reduce rfl (.start u) (k.ren Nat.succ))⟩

def FixedTerm (P : Spec S) (r : S) :=
  ∀ {Γ T}, Valid P .only Γ → D P Γ (lastArg r) T → CanType P Γ (lastArg r)

def FixedRoot (P : Spec S) (r : S) :=
  ∀ {Γ U V T}, R P (U :: Γ) (before r V) T → CanType P (U :: Γ) (lastArg r)

theorem termRoot (h : FixedTerm P r) : FixedRoot P r :=
  fun d => h (valid d) (Subject.reduction (Subject.sound d) (contract _ _).red)

theorem smallOfRoot (z : Rules P e) (h : FixedRoot (extend P e) testSort) : SmallTest P e := by
  intro Γ A b a i u
  have g := PairWitness.gate z.ax (z.rule e)
  have t := PairWitness.embed e i
  have s := (valid t).sorts g.base
  have v := Has.prod s (.wk t s) g.other
  have y := PairWitness.embed e u
  rw [PairWitness.hideMap] at y
  have step : Erasing.One (app (app (var 0) a) (app (lam A b) a))
      ((ContextStep.tagged (var 0) b).inst a) := .arg .beta
  have j := PairWitness.one step
  rw [Guard.instanceEq] at j
  obtain ⟨_, pre⟩ := beforeTyped g v y (PairWitness.join _ _ j.red)
  unfold accepts
  rw [List.map_cons, PairWitness.hideMap]
  exact h pre

abbrev fixedTable := extend Universal.Ω none

theorem rootCriterion : (∀ (I : Type v) (M : Spec I), EP M) ↔ FixedRoot fixedTable testSort := by
  rw [HeadCall.universal]
  constructor
  · intro h Γ U V T d
    have step := Subject.reduction (Subject.sound d) (contract _ _).red
    obtain ⟨_, _, result⟩ := Repair.drop (HeadCall.universal.{0}.mpr h _ _ _ _ _ step)
    exact ⟨_, result⟩
  · exact fun h => fromLast ContextForce.rules (smallOfRoot ContextForce.rules h)

theorem termCriterion : (∀ (I : Type v) (M : Spec I), EP M) ↔ FixedTerm fixedTable testSort := by
  constructor
  · intro h Γ T _ d
    have ep := HeadCall.universal.{0}.mpr (HeadCall.universal.mp h)
    obtain ⟨_, _, t⟩ := Repair.drop (ep _ _ _ _ _ d)
    exact ⟨_, t⟩
  · exact fun h => rootCriterion.mpr (termRoot h)

end FrontierResearch.ExtraArgument.Early
