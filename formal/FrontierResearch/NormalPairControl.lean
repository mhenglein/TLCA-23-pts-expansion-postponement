import FrontierResearch.NormalPairTest
import FrontierResearch.SortArgumentControl

namespace FrontierResearch.NormalPair.Control
open Tm Regular Erasing Universal
open PairWitness (ctx hide)
open NormalIdentity (family checker)
open TypedDiamond.Control (A)

-- Both steps are strict. The domain is a product and W is an application.
def V := family none A
def W := hide none e e e
def K := checker none A
abbrev Δ := ctx [K] (fn none V) W

theorem inhabited :
    Input Ω none [K] V W ∧ V ≠ W ∧
    (∀ T, R Ω Δ PairWitness.call T ↔ T = output none) ∧
    R Ω Δ (output none) e ∧ ¬ R Ω Δ PairWitness.call e := by
  obtain ⟨w,i,t,_⟩ := SortArgument.Control.inhabited
  have d : Input Ω none [K] V W := prepare ContextForce.rules i w t
  have s : R Ω [W,K] e e := ((valid d.argument).extend d.argument).sorts trivial
  have v : R Ω [W,K] (SortArgument.call none) e :=
    .app (B := e) (.reduce rfl (.start d.argument) .beta) s
  have l : R Ω [W,K] (SortArgument.five none) (pi e e) :=
    .abs (.wk v s) (.prod (u := none) s (.wk s s) trivial)
  have k : R Ω [W,K] (var 1) K := (valid s).vars (.succ .zero)
  have u : R Ω [W,K] (body none) e :=
    .app (B := e) (.reduce rfl k (.pi (.pi .refl .beta) .refl)) l
  exact ⟨d,(show V ≠ W from fun h => by cases h),fun _ => assignment d,.wk u (.wk d.function d.argument),
    fun h => by cases (assignment d).mp h⟩

end FrontierResearch.NormalPair.Control
