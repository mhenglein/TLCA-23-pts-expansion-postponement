import FrontierResearch.ExtraArgument.Early.Rigid
import FrontierResearch.ExtraArgument.Early.Short

open FrontierResearch Tm Regular
open FrontierResearch.ExtraArgument.Early
open FrontierResearch.ExtraArgument.Literal (ctx Env Means table W B T thunk)
open PairWitness (up Answer call)
open PairWitness.Controls (S Q E q r)
universe v

-- All stages, the literal annotation and the nonconstant packed argument.
example :
    ∃ w : Nat → T, ∀ i, R Q ctx (w i) E ∧
      (∃ a, Red (w i) (pi (w (i+1)) (app (app (var 1) a) (lam (sort r) (var 1)))) ∧
        ∀ z, ¬ Conv a (up z)) ∧
      ∀ {U p}, R Q ctx U (sort p) → Conv (w (i+1)) U →
        ∃ X t, R Q (PairWitness.ctx ctx (w i) U) call X ∧
          R Q (PairWitness.ctx ctx (w i) U) X (sort t) := stream

example {φ : Env} (g : Means table φ) (i : Nat) {U : T} {p : S}
    (u : R Q ctx U (sort p)) (c : Conv (W φ (i+1)) U) :
    let result := up (app (up (B φ (i+1))) (var 0))
    R Q (PairWitness.ctx ctx (W φ i) U) call result ∧
    R Q (PairWitness.ctx ctx (W φ i) U) result E := actual g i u c

example {φ : Env} (g : Means table φ) (i : Nat) {U : T} {p : S}
    (u : R Q ctx U (sort p)) (c : Conv (W φ (i+1)) U) :
    Red (W φ i) (product φ i) ∧ Red (product φ i) (late φ i) ∧
    Answer Q ctx (W φ i) U ∧ Answer Q ctx (product φ i) U ∧
    (Answer Q ctx (late φ i) U ↔ ∃ X, R Q (U :: ctx) (lam (sort r) (var 1)) X) :=
  compare g i u c

example {φ : Env} (g : Means table φ) (i : Nat) {U : T} {p : S}
    (u : R Q ctx U (sort p)) (c : Conv (W φ (i+1)) U) :
    Answer Q ctx (late φ i) U ↔ ∃ X, Red U X ∧ R Q ctx X (sort q) := lateCriterion g i u c

example {φ : Env} (g : Means table φ) (i : Nat) :
    Answer Q ctx (late φ i) (W φ (i+1)) := lateSelf g i
example : ¬ ∃ X, R Q [E] thunk X := noProduct

-- A local two-argument head is admissible. An unchecked external one
-- and a codomain outside the table both fail the syntactic test.
private def sample (i : Nat) : Code := lam (sort 0) (app (app (var i) (var 0)) (var 0))
private def headType (i : Nat) : Code := pi (sort 0) (pi (sort 0) (sort i))
example : test 8 [headType 0] (sample 1) = true := rfl
example : test 8 [] (sample 1) = false := rfl
example : test 8 [headType 9] (sample 1) = false := rfl
example : test 1 [headType 0] (sample 1) = false := rfl

-- Only old declarations appear, even in the three-sort conclusion.
example : EP Delay.P ↔ ∀ {Γ A b a},
    R Delay.P Γ (PairWitness.hide () A b a) (sort ()) →
    ∃ X, R Q ((PairWitness.hide () A b a :: Γ).map (Guard.changeSort PairWitness.old))
      (lam (sort r) (var 1)) X := threeSort

example : (∀ (I : Type v) (P : Spec I), EP P) ↔ ∀ {Γ A b a},
    R Universal.Ω Γ (PairWitness.hide none A b a) (sort none) →
    ∃ X, R (PairWitness.extend Universal.Ω none)
      ((PairWitness.hide none A b a :: Γ).map (Guard.changeSort PairWitness.old))
      (lam (sort PairWitness.testSort) (var 1)) X := universal

local notation "Θ" => PairWitness.extend Universal.Ω none
local notation "N" => lam (sort (PairWitness.testSort (S := Universal.Code))) (var 1)

example : (∀ (I : Type v) (P : Spec I), EP P) ↔ ∀ {Γ T},
    Valid Θ .only Γ → D Θ Γ N T → ∃ X, R Θ Γ N X := termCriterion

example : (∀ (I : Type v) (P : Spec I), EP P) ↔ ∀ {Γ U V T},
    R Θ (U :: Γ) (app (lam (up V) N) (var 0)) T → ∃ X, R Θ (U :: Γ) N X := rootCriterion

example : PairWitness.nodes N = 3 := threeNodes _
example {I : Type v} {P : Spec I} {Γ m T} (h : Valid P .only Γ) (d : D P Γ m T)
    (small : PairWitness.nodes m < 3) : ∃ X, R P Γ m X := smaller h d small

#print axioms FrontierResearch.ExtraArgument.Early.demand
#print axioms FrontierResearch.ExtraArgument.Early.lastOfEP
#print axioms FrontierResearch.ExtraArgument.Early.recoverBody
#print axioms FrontierResearch.ExtraArgument.Early.restrictInput
#print axioms FrontierResearch.ExtraArgument.Early.fromLast
#print axioms FrontierResearch.ExtraArgument.Early.threeSort
#print axioms FrontierResearch.ExtraArgument.Early.universal
#print axioms FrontierResearch.ExtraArgument.Early.xReady
#print axioms FrontierResearch.ExtraArgument.Early.pReady
#print axioms FrontierResearch.ExtraArgument.Early.xSupply
#print axioms FrontierResearch.ExtraArgument.Early.readPlus
#print axioms FrontierResearch.ExtraArgument.Early.readStep
#print axioms FrontierResearch.ExtraArgument.Early.pSupply
#print axioms FrontierResearch.ExtraArgument.Early.Frame.next
#print axioms FrontierResearch.ExtraArgument.Early.Frame.fixed
#print axioms FrontierResearch.ExtraArgument.Early.Frame.Ready.domains
#print axioms FrontierResearch.ExtraArgument.Early.Frame.Ready.valid
#print axioms FrontierResearch.ExtraArgument.Early.Frame.iterate
#print axioms FrontierResearch.ExtraArgument.Early.changeArgument
#print axioms FrontierResearch.ExtraArgument.Early.early
#print axioms FrontierResearch.ExtraArgument.Early.covered
#print axioms FrontierResearch.ExtraArgument.Early.allR
#print axioms FrontierResearch.ExtraArgument.Early.familyR
#print axioms FrontierResearch.ExtraArgument.Early.both
#print axioms FrontierResearch.ExtraArgument.Early.actual
#print axioms FrontierResearch.ExtraArgument.Early.testPasses
#print axioms FrontierResearch.ExtraArgument.Early.reveal
#print axioms FrontierResearch.ExtraArgument.Early.rigidTyped
#print axioms FrontierResearch.ExtraArgument.Early.lateTyped
#print axioms FrontierResearch.ExtraArgument.Early.forced
#print axioms FrontierResearch.ExtraArgument.Early.lateCriterion
#print axioms FrontierResearch.ExtraArgument.Early.lateSelf
#print axioms FrontierResearch.ExtraArgument.Early.stream
#print axioms FrontierResearch.ExtraArgument.Early.compare
#print axioms FrontierResearch.ExtraArgument.Early.noProduct
#print axioms FrontierResearch.ExtraArgument.Early.validBase
#print axioms FrontierResearch.ExtraArgument.Early.hStart
#print axioms FrontierResearch.ExtraArgument.Early.cStart
#print axioms FrontierResearch.ExtraArgument.Early.hShape
#print axioms FrontierResearch.ExtraArgument.Early.cShape
#print axioms FrontierResearch.ExtraArgument.Early.smaller
#print axioms FrontierResearch.ExtraArgument.Early.threeNodes
#print axioms FrontierResearch.ExtraArgument.Early.fixedNormal
#print axioms FrontierResearch.ExtraArgument.Early.contract
#print axioms FrontierResearch.ExtraArgument.Early.beforeTyped
#print axioms FrontierResearch.ExtraArgument.Early.termRoot
#print axioms FrontierResearch.ExtraArgument.Early.smallOfRoot
#print axioms FrontierResearch.ExtraArgument.Early.rootCriterion
#print axioms FrontierResearch.ExtraArgument.Early.termCriterion
#print axioms FrontierResearch.ExtraArgument.Early.hTyped
#print axioms FrontierResearch.ExtraArgument.Early.cTyped
#print axioms FrontierResearch.ExtraArgument.Early.opens
#print axioms FrontierResearch.ExtraArgument.Early.ordinary
#print axioms FrontierResearch.ExtraArgument.Early.rawTyped
#print axioms FrontierResearch.ExtraArgument.Early.bodyTyped
#print axioms FrontierResearch.ExtraArgument.Early.atSort
#print axioms FrontierResearch.ExtraArgument.Early.sortedOf
#print axioms FrontierResearch.ExtraArgument.Early.exactApp
#print axioms FrontierResearch.ExtraArgument.Early.varCan
#print axioms FrontierResearch.ExtraArgument.Early.Loose.can
#print axioms FrontierResearch.ExtraArgument.Early.Loose.shift
#print axioms FrontierResearch.ExtraArgument.Early.Supply.lifted
#print axioms FrontierResearch.ExtraArgument.Early.Slots.more
#print axioms FrontierResearch.ExtraArgument.Early.closedName
#print axioms FrontierResearch.ExtraArgument.Early.checked
